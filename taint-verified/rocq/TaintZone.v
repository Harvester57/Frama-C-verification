(** * TaintZone: Hptmap_core-backed canonical Patricia-tree memory zones for [Taint_core].

    Replaces the sorted-list [ModelVerified.MemoryZone.zone] inside
    [single_taint_state] with a canonical Patricia tree [ptree int_intervals]
    from [HptmapVerified], parameterized by pure hash-consing [intern] and
    O(1) subtree-sharing [fast_eq] / [val_fast_eq] callbacks.

    Provides bi-directional bridges [tzone_to_zone] / [zone_to_tzone] to
    [ModelVerified.ModelTypes.zone] so [LmapBitwise] and [TaintCompCertBridge]
    interoperate seamlessly without modifying [model-verified/].

    Every theorem in this module is strictly axiom-free
    ([Closed under the global context]). *)

From Stdlib Require Import ZArith List Bool Lia.
From HptmapVerified Require Import
  HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptSet.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone LmapBitwise.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Structural equality on [int_intervals] & sorted base helpers   *)
(** ========================================================================= *)

Fixpoint itv_list_eqb (l1 l2 : list (Z * Z)) : bool :=
  match l1, l2 with
  | [], [] => true
  | (a1, b1) :: r1, (a2, b2) :: r2 =>
      Z.eqb a1 a2 && Z.eqb b1 b2 && itv_list_eqb r1 r2
  | _, _ => false
  end.

Definition itv_eqb (s1 s2 : int_intervals) : bool :=
  match s1, s2 with
  | IItvBot, IItvBot => true
  | IItvTop, IItvTop => true
  | IItvList l1, IItvList l2 => itv_list_eqb l1 l2
  | _, _ => false
  end.

Lemma itv_list_eqb_eq : forall l1 l2,
  itv_list_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [| [a1 b1] r1 IH]; intros [| [a2 b2] r2]; simpl;
    try (split; [intro H; try reflexivity; discriminate | intro H; try reflexivity; discriminate]).
  rewrite !andb_true_iff, !Z.eqb_eq, IH. split.
  - intros [[-> ->] ->]. reflexivity.
  - intro H. inversion H; subst. repeat split; reflexivity.
Qed.

Lemma itv_eqb_eq : forall s1 s2, itv_eqb s1 s2 = true <-> s1 = s2.
Proof.
  intros [| | l1] [| | l2]; simpl;
    try (split; [intro H; try reflexivity; discriminate | intro H; try reflexivity; discriminate]).
  rewrite itv_list_eqb_eq. split; [intro H; subst; reflexivity | intro H; inversion H; reflexivity].
Qed.

Lemma itv_eqb_refl : forall s, itv_eqb s s = true.
Proof. intro s. apply itv_eqb_eq. reflexivity. Qed.

Definition ls_of_list (l : list Z) : list Z :=
  fold_left (fun acc b => ls_add b acc) l [].

Lemma ls_of_list_aux_sorted : forall l acc,
  CvalTypes.sorted_strict acc ->
  CvalTypes.sorted_strict (fold_left (fun a b => ls_add b a) l acc).
Proof.
  induction l as [| x r IH]; intros acc Hacc; simpl; [exact Hacc |].
  apply IH. apply ls_add_sorted. exact Hacc.
Qed.

Lemma ls_of_list_aux_in : forall l acc k,
  CvalTypes.sorted_strict acc ->
  (In k (fold_left (fun a b => ls_add b a) l acc) <-> In k acc \/ In k l).
Proof.
  induction l as [| x r IH]; intros acc k Hacc; simpl; [tauto |].
  rewrite IH by (apply ls_add_sorted; exact Hacc).
  rewrite ls_add_in by exact Hacc.
  split; [intros [[-> | H] | H]; auto | intros [H | [<- | H]]; auto].
Qed.

Lemma ls_of_list_sorted : forall l, CvalTypes.sorted_strict (ls_of_list l).
Proof. intro l. apply ls_of_list_aux_sorted. exact I. Qed.

Lemma ls_of_list_in : forall l k, In k (ls_of_list l) <-> In k l.
Proof.
  intros l k. unfold ls_of_list. rewrite ls_of_list_aux_in by exact I.
  simpl. tauto.
Qed.

Definition bs_of_ptree {V : Type} (m : ptree V) : base_set :=
  CvalTypes.BSFin (ls_of_list (map fst (pt_to_list m))).

Lemma bs_of_ptree_wf : forall V (m : ptree V),
  wf_ptree m ->
  (forall b v, pt_find b m = Some v -> 0 <= b) ->
  wf_bs (bs_of_ptree m).
Proof.
  intros V m Hwf Hpos. unfold bs_of_ptree. apply wf_bs_fin_iff.
  split; [apply ls_of_list_sorted |].
  intros b Hb. rewrite ls_of_list_in in Hb.
  apply in_map_iff in Hb as [[k v] [Heq Hin]]. simpl in Heq. subst k.
  apply (pt_to_list_In_iff m Hwf) in Hin. exact (Hpos b v Hin).
Qed.

Lemma bs_of_ptree_mem : forall V (m : ptree V) b,
  wf_ptree m ->
  (bs_mem b (bs_of_ptree m) <-> exists v, pt_find b m = Some v).
Proof.
  intros V m b Hwf. unfold bs_of_ptree; simpl.
  rewrite ls_of_list_in, in_map_iff. split.
  - intros [[k v] [Heq Hin]]. simpl in Heq. subst k.
    exists v. apply (pt_to_list_In_iff m Hwf). exact Hin.
  - intros [v Hv]. exists (b, v). split; [reflexivity |].
    apply (pt_to_list_In_iff m Hwf). exact Hv.
Qed.

(** ========================================================================= *)
(** Section 2: Patricia-backed zone type, well-formedness, and concretization *)
(** ========================================================================= *)

Inductive tzone : Type :=
| TZTop (bs : base_set) (org : origin)
| TZMap (m : ptree int_intervals).

Definition wf_tzone (z : tzone) : Prop :=
  match z with
  | TZTop bs _ => wf_bs bs
  | TZMap m =>
      wf_ptree m /\
      forall b s, pt_find b m = Some s -> 0 <= b /\ wf_itvs s /\ s <> IItvBot
  end.

Definition gamma_tzone (z : tzone) (b : base_id) (p : Z) : Prop :=
  match z with
  | TZTop bs _ => bs_mem b bs
  | TZMap m =>
      match pt_find b m with
      | Some s => gamma_itvs s p
      | None => False
      end
  end.

Definition itv_memb (p : Z) (s : int_intervals) : bool :=
  match s with
  | IItvBot => false
  | IItvTop => true
  | IItvList l => existsb (fun r => (fst r <=? p) && (p <=? snd r)) l
  end.

Lemma itv_memb_spec : forall p s, itv_memb p s = true <-> gamma_itvs s p.
Proof.
  intros p [| | l]; simpl;
    [split; [discriminate | intros []]
    | split; [intros _; exact I | intros _; reflexivity] |].
  induction l as [| [lo hi] r IH]; simpl; [split; [discriminate | intros []] |].
  rewrite orb_true_iff, andb_true_iff, !Z.leb_le, IH. tauto.
Qed.

Definition tzone_memb (z : tzone) (b : base_id) (p : Z) : bool :=
  match z with
  | TZTop CvalTypes.BSTop _ => 0 <=? b
  | TZTop (CvalTypes.BSFin l) _ => existsb (Z.eqb b) l
  | TZMap m =>
      match pt_find b m with
      | Some s => itv_memb p s
      | None => false
      end
  end.

Lemma tzone_memb_spec : forall z b p,
  tzone_memb z b p = true <-> gamma_tzone z b p.
Proof.
  intros [[| l] o | m] b p; simpl.
  - apply Z.leb_le.
  - apply existsb_eqb_iff.
  - destruct (pt_find b m) as [s |] eqn:Ef.
    + apply itv_memb_spec.
    + split; [discriminate | intros []].
Qed.

(** ========================================================================= *)
(** Section 3: Bridges between [tzone] and [ModelTypes.zone]                  *)
(** ========================================================================= *)

Definition tzone_to_zone (tz : tzone) : zone :=
  match tz with
  | TZTop bs o => ZTop bs o
  | TZMap m =>
      fold_left (fun acc kv => z_add (fst kv) (snd kv) acc) (pt_to_list m) z_bottom
  end.

Definition zone_to_tzone_hc (intern : ptree int_intervals -> ptree int_intervals)
  (z : zone) : tzone :=
  match z with
  | ZTop bs o => TZTop bs o
  | ZMap m =>
      TZMap (fold_left
               (fun acc kv =>
                  if itv_is_bottom (snd kv) then acc
                  else pt_add_hc intern (fst kv) (snd kv) acc)
               m pt_empty)
  end.

Definition zone_to_tzone (z : zone) : tzone :=
  zone_to_tzone_hc (fun x => x) z.

Lemma tzone_to_zone_aux_wf : forall l acc,
  wf_zone acc ->
  (forall b s, In (b, s) l -> 0 <= b /\ wf_itvs s) ->
  wf_zone (fold_left (fun a kv => z_add (fst kv) (snd kv) a) l acc).
Proof.
  induction l as [| [b s] r IH]; intros acc Hacc Hl; simpl; [exact Hacc |].
  apply IH.
  - destruct (Hl b s (or_introl eq_refl)) as [Hb Hs].
    apply z_add_wf; assumption.
  - intros b' s' Hin. apply Hl; right; exact Hin.
Qed.

Lemma tzone_to_zone_aux_gamma : forall l m b p,
  wf_zone (ZMap m) ->
  NoDup (map fst l) ->
  (forall b0 s0, In (b0, s0) l -> 0 <= b0 /\ wf_itvs s0 /\ s0 <> IItvBot) ->
  (forall b0, In b0 (map fst l) -> forall p0, ~ gamma_zone (ZMap m) b0 p0) ->
  (gamma_zone (fold_left (fun a kv => z_add (fst kv) (snd kv) a) l (ZMap m)) b p <->
   gamma_zone (ZMap m) b p \/ exists s, In (b, s) l /\ gamma_itvs s p).
Proof.
  induction l as [| [b0 s0] r IH]; intros m b p Hm Hnd Hl Hdisj; cbn [fold_left map fst snd] in *.
  - split; [intro H; left; exact H | intros [H | [s [[] _]]]; exact H].
  - inversion Hnd as [| ? ? Hnot0 Hndr]; subst.
    destruct (Hl b0 s0 (or_introl eq_refl)) as (Hb0 & Hs0 & Hnb0).
    assert (Hadd_wf : wf_zone (z_add b0 s0 (ZMap m))) by (apply z_add_wf; assumption).
    assert (Hadd_map : exists m1, z_add b0 s0 (ZMap m) = ZMap m1).
    { unfold z_add. destruct (itv_is_bottom s0); eexists; reflexivity. }
    destruct Hadd_map as [m1 Em1]. rewrite Em1 in *.
    assert (Hdisj1 : forall b1, In b1 (map fst r) -> forall p1, ~ gamma_zone (ZMap m1) b1 p1).
    { intros b1 Hin1 p1 Hg1. rewrite <- Em1 in Hg1.
      apply z_add_map_iff in Hg1; [| exact Hm].
      destruct Hg1 as [[Heq _] | [_ Hgm]].
      - subst b1. contradiction.
      - exact (Hdisj b1 (or_intror Hin1) p1 Hgm). }
    rewrite (IH m1 b p Hadd_wf Hndr (fun b1 s1 Hin => Hl b1 s1 (or_intror Hin)) Hdisj1).
    rewrite <- Em1. rewrite z_add_map_iff by exact Hm.
    split.
    + intros [[[Heq Hs] | [Hne Hgm]] | [s [Hinr Hs]]].
      * subst b0. right. exists s0. split; [left; reflexivity | exact Hs].
      * left. exact Hgm.
      * right. exists s. split; [right; exact Hinr | exact Hs].
    + intros [Hgm | [s [[Heq | Hinr] Hs]]].
      * destruct (Z.eqb_spec b b0) as [-> | Hne].
        -- exfalso. exact (Hdisj b0 (or_introl eq_refl) p Hgm).
        -- left. right. split; assumption.
      * inversion Heq; subst. left. left. split; [reflexivity | exact Hs].
      * right. exists s. split; assumption.
Qed.

Lemma sorted_encoded_nodup : forall V (l : list (Z * V)),
  sorted_encoded l -> NoDup (map fst l).
Proof.
  intros V l Hs.
  assert (Hlt_in : forall k1 (v1 : V) r k2 (v2 : V),
            sorted_encoded ((k1, v1) :: r) -> In (k2, v2) r -> encode_key k1 < encode_key k2).
  { intros k1 v1 r. revert k1 v1.
    induction r as [| [ka va] r' IHr]; intros k1 v1 k2 v2 Hs' Hin; [contradiction |].
    inversion Hs' as [| | ? ? ? ? ? Hlt Hr]; subst.
    destruct Hin as [Heq | Hin].
    - inversion Heq; subst. exact Hlt.
    - pose proof (IHr ka va k2 v2 Hr Hin). lia. }
  induction Hs as [| k v | k1 v1 k2 v2 r Hlt Hr IH]; simpl.
  - constructor.
  - constructor; [intros [] | constructor].
  - constructor; [| exact IH].
    intro Hin. destruct Hin as [Heq | Hin]; [subst; lia |].
    apply in_map_iff in Hin as [[k' v'] [Heq Hin]]. simpl in Heq. subst k'.
    pose proof (Hlt_in k1 v1 ((k2, v2) :: r) k1 v' (se_cons _ _ _ _ _ Hlt Hr) (or_intror Hin)).
    lia.
Qed.

Theorem tzone_to_zone_wf : forall tz,
  wf_tzone tz -> wf_zone (tzone_to_zone tz).
Proof.
  intros [bs o | m] Hwf; simpl in *; [exact Hwf |].
  destruct Hwf as [Hm Hf].
  apply tzone_to_zone_aux_wf; [apply z_bottom_wf |].
  intros b s Hin. apply (pt_to_list_In_iff m Hm) in Hin.
  destruct (Hf b s Hin) as (Hb & Hs & _). split; assumption.
Qed.

Theorem tzone_to_zone_gamma : forall tz b p,
  wf_tzone tz ->
  (gamma_zone (tzone_to_zone tz) b p <-> gamma_tzone tz b p).
Proof.
  intros [bs o | m] b p Hwf; [simpl; tauto |].
  destruct Hwf as [Hm Hf].
  unfold tzone_to_zone, z_bottom.
  assert (Hnd : NoDup (map fst (pt_to_list m)))
    by (apply sorted_encoded_nodup; apply pt_to_list_sorted; exact Hm).
  rewrite tzone_to_zone_aux_gamma;
    [| apply z_bottom_wf | exact Hnd
     | intros b0 s0 Hin; apply (pt_to_list_In_iff m Hm) in Hin; exact (Hf b0 s0 Hin)
     | intros b0 _ p0; apply z_bottom_empty].
  simpl. split.
  - intros [Hbot | [s [Hin Hs]]].
    + destruct Hbot as [s0 [Hdisc _]]; discriminate.
    + apply (pt_to_list_In_iff m Hm) in Hin. rewrite Hin. exact Hs.
  - destruct (pt_find b m) as [s |] eqn:Ef; [| intros []].
    intro Hs. right. exists s. split; [apply (pt_to_list_In_iff m Hm); exact Ef | exact Hs].
Qed.

Lemma zone_to_tzone_aux_spec : forall intern l acc,
  (forall x, intern x = x) ->
  wf_ptree acc ->
  NoDup (map fst l) ->
  (forall b s, pt_find b acc = Some s -> 0 <= b /\ wf_itvs s /\ s <> IItvBot) ->
  (forall b s, In (b, s) l -> 0 <= b /\ wf_itvs s /\ s <> IItvBot) ->
  (forall b, In b (map fst l) -> pt_find b acc = None) ->
  let res := fold_left
               (fun a kv => if itv_is_bottom (snd kv) then a
                            else pt_add_hc intern (fst kv) (snd kv) a)
               l acc in
  wf_ptree res /\
  (forall b,
     pt_find b res =
     match pt_find b acc with
     | Some s => Some s
     | None =>
         match find (fun kv => Z.eqb (fst kv) b) l with
         | Some (_, s) => Some s
         | None => None
         end
     end) /\
  (forall b s, pt_find b res = Some s -> 0 <= b /\ wf_itvs s /\ s <> IItvBot).
Proof.
  intros intern l. induction l as [| [b0 s0] r IH]; intros acc Hintern Hacc Hnd Hacc_p Hl_p Hdisj; simpl.
  - split; [exact Hacc | split; [intro b; destruct (pt_find b acc); reflexivity | exact Hacc_p]].
  - inversion Hnd as [| ? ? Hnot0 Hndr]; subst.
    destruct (Hl_p b0 s0 (or_introl eq_refl)) as (Hb0 & Hs0 & Hnb0).
    assert (Hnb_b : itv_is_bottom s0 = false) by (destruct s0; simpl in *; congruence).
    rewrite Hnb_b.
    assert (Hacc1_wf : wf_ptree (pt_add_hc intern b0 s0 acc))
      by (apply wf_pt_add_hc; assumption).
    assert (Hacc1_p : forall b s, pt_find b (pt_add_hc intern b0 s0 acc) = Some s ->
                                  0 <= b /\ wf_itvs s /\ s <> IItvBot).
    { intros b s Hf. rewrite pt_find_add_hc in Hf by assumption.
      destruct (Z.eqb_spec b b0) as [-> | Hne].
      - inversion Hf; subst. repeat split; assumption.
      - exact (Hacc_p b s Hf). }
    assert (Hdisj1 : forall b, In b (map fst r) -> pt_find b (pt_add_hc intern b0 s0 acc) = None).
    { intros b Hin. rewrite pt_find_add_hc by assumption.
      destruct (Z.eqb_spec b b0) as [-> | Hne]; [contradiction |].
      exact (Hdisj b (or_intror Hin)). }
    destruct (IH (pt_add_hc intern b0 s0 acc) Hintern Hacc1_wf Hndr Hacc1_p
                (fun b s Hin => Hl_p b s (or_intror Hin)) Hdisj1) as (Hwf & Hfind & Hp).
    split; [exact Hwf | split; [| exact Hp]].
    intro b. rewrite Hfind, pt_find_add_hc by assumption.
    destruct (Z.eqb_spec b b0) as [-> | Hne].
    + rewrite (Hdisj b0 (or_introl eq_refl)), Z.eqb_refl. reflexivity.
    + destruct (Z.eqb_spec b0 b) as [Heq | _]; [congruence |].
      reflexivity.
Qed.

Lemma sorted_keys_nodup_z : forall A (m : list (Z * A)),
  sorted_keys m -> NoDup (map fst m).
Proof.
  intros A m Hs.
  assert (Hgen : forall l, CvalTypes.sorted_strict l -> NoDup l).
  { induction l as [| x r IH]; simpl; [constructor |].
    destruct r as [| y r']; [constructor; [intros [] | constructor] |].
    intros [Hxy Hr]. constructor; [| apply IH; exact Hr].
    intro Hin.
    assert (Hlt_all : forall a b l0, a < b -> CvalTypes.sorted_strict (b :: l0) ->
                                    In a (b :: l0) -> False).
    { intros a b0 l0. revert b0. induction l0 as [| c l1 IHl]; intros b0 Hab Hs0 Hin0.
      - destruct Hin0 as [Heq | []]; lia.
      - destruct Hin0 as [Heq | Hin1]; [lia |].
        destruct Hs0 as [Hbc Hs1]. apply (IHl c); [lia | exact Hs1 | exact Hin1]. }
    exact (Hlt_all x y r' Hxy Hr Hin). }
  exact (Hgen (map fst m) Hs).
Qed.

Theorem zone_to_tzone_hc_spec : forall intern z,
  (forall x, intern x = x) ->
  wf_zone z ->
  wf_tzone (zone_to_tzone_hc intern z) /\
  (forall b p, gamma_tzone (zone_to_tzone_hc intern z) b p <-> gamma_zone z b p).
Proof.
  intros intern [bs o | m] Hintern Hwf; [simpl; split; [exact Hwf | intros; tauto] |].
  apply wf_zmap_iff in Hwf as [Hs Hf].
  assert (Hnd : NoDup (map fst m)) by (apply sorted_keys_nodup_z; exact Hs).
  assert (Hl_p : forall b s, In (b, s) m -> 0 <= b /\ wf_itvs s /\ s <> IItvBot).
  { intros b s Hin. apply Hf. apply (am_find_In _ _ _ _ Hs). exact Hin. }
  destruct (zone_to_tzone_aux_spec intern m pt_empty Hintern wf_pt_empty Hnd
              (fun _ _ H => ltac:(discriminate)) Hl_p (fun _ _ => eq_refl))
    as (Hwf_t & Hfind & Hp).
  unfold zone_to_tzone_hc, wf_tzone, gamma_tzone.
  split; [split; assumption |].
  intros b p. rewrite Hfind. cbn [pt_find pt_empty pt_find_aux].
  destruct (find (fun kv => Z.eqb (fst kv) b) m) as [[b' s] |] eqn:Ef.
  - apply find_some in Ef as [Hin Heq]. simpl in Heq.
    apply Z.eqb_eq in Heq. subst b'.
    apply (am_find_In _ _ _ _ Hs) in Hin.
    rewrite gamma_zmap_iff, Hin. tauto.
  - rewrite gamma_zmap_iff.
    destruct (am_find b m) as [s |] eqn:Eam; [| tauto].
    apply (am_find_In _ _ _ _ Hs) in Eam.
    pose proof (find_none _ _ Ef _ Eam) as Hneq. simpl in Hneq.
    rewrite Z.eqb_refl in Hneq. discriminate.
Qed.

Theorem zone_to_tzone_wf : forall z, wf_zone z -> wf_tzone (zone_to_tzone z).
Proof. intros z Hz. exact (proj1 (zone_to_tzone_hc_spec _ z (fun _ => eq_refl) Hz)). Qed.

Theorem zone_to_tzone_gamma : forall z b p,
  wf_zone z -> (gamma_tzone (zone_to_tzone z) b p <-> gamma_zone z b p).
Proof. intros z b p Hz. exact (proj2 (zone_to_tzone_hc_spec _ z (fun _ => eq_refl) Hz) b p). Qed.

(** ========================================================================= *)
(** Section 4: Core Patricia-backed zone operations & [Hptmap_core] hooks     *)
(** ========================================================================= *)

Definition tz_bottom : tzone := TZMap pt_empty.
Definition tz_top : tzone := TZTop CvalTypes.BSTop 0.

Definition tz_is_bottom (z : tzone) : bool :=
  match z with
  | TZMap Empty => true
  | _ => false
  end.

Definition tz_inject_hc (intern : ptree int_intervals -> ptree int_intervals)
  (b : base_id) (s : int_intervals) : tzone :=
  if itv_is_bottom s then tz_bottom
  else TZMap (pt_singleton_hc intern b s).

Definition tz_inject (b : base_id) (s : int_intervals) : tzone :=
  tz_inject_hc (fun x => x) b s.

Definition tz_add_hc (intern : ptree int_intervals -> ptree int_intervals)
  (b : base_id) (s : int_intervals) (z : tzone) : tzone :=
  if itv_is_bottom s then
    match z with
    | TZTop CvalTypes.BSTop _ => z
    | TZTop (CvalTypes.BSFin l) o => TZTop (CvalTypes.BSFin (ls_remove b l)) o
    | TZMap m => TZMap (pt_remove_hc intern b m)
    end
  else
    match z with
    | TZTop CvalTypes.BSTop _ => z
    | TZTop (CvalTypes.BSFin l) o => TZTop (CvalTypes.BSFin (ls_add b l)) o
    | TZMap m => TZMap (pt_add_hc intern b s m)
    end.

Definition tz_add (b : base_id) (s : int_intervals) (z : tzone) : tzone :=
  tz_add_hc (fun x => x) b s z.

Definition tz_find (b : base_id) (z : tzone) : int_intervals :=
  match z with
  | TZTop bs _ =>
      match bs with
      | CvalTypes.BSTop => if 0 <=? b then IItvTop else IItvBot
      | CvalTypes.BSFin l => if existsb (Z.eqb b) l then IItvTop else IItvBot
      end
  | TZMap m =>
      match pt_find b m with
      | Some s => s
      | None => IItvBot
      end
  end.

(** Unconditionally idempotent pointwise combinators for O(1) [fast_eq] sharing. *)
Definition itv_join_op (s1 s2 : int_intervals) : int_intervals :=
  if itv_eqb s1 s2 then s1 else itv_join s1 s2.

Definition itv_narrow_op (s1 s2 : int_intervals) : option int_intervals :=
  if itv_eqb s1 s2 then Some s1 else itv_nonbot (itv_narrow s1 s2).

Definition itv_diff_op (s1 s2 : int_intervals) : option int_intervals :=
  if itv_eqb s1 s2 then None else itv_nonbot (itv_diff s1 s2).

Definition itv_intersects_op (s1 s2 : int_intervals) : bool :=
  if itv_eqb s1 s2 then true else itv_intersects s1 s2.

Definition tz_join_hc (intern : ptree int_intervals -> ptree int_intervals)
  (feq : ptree int_intervals -> ptree int_intervals -> bool)
  (veq : int_intervals -> int_intervals -> bool)
  (z1 z2 : tzone) : tzone :=
  match z1, z2 with
  | TZTop bs1 o1, TZTop bs2 _ => TZTop (bs_union bs1 bs2) o1
  | TZTop bs o, TZMap m | TZMap m, TZTop bs o => TZTop (bs_union bs (bs_of_ptree m)) o
  | TZMap m1, TZMap m2 =>
      TZMap (pt_join_hc intern feq veq (fun _ s1 s2 => itv_join_op s1 s2) m1 m2)
  end.

Definition tz_join (z1 z2 : tzone) : tzone :=
  tz_join_hc (fun x => x) (fun _ _ => false) (fun _ _ => false) z1 z2.

Definition tz_narrow_hc (intern : ptree int_intervals -> ptree int_intervals)
  (feq : ptree int_intervals -> ptree int_intervals -> bool)
  (veq : int_intervals -> int_intervals -> bool)
  (z1 z2 : tzone) : tzone :=
  match z1, z2 with
  | TZTop bs1 o1, TZTop bs2 _ => TZTop (bs_inter bs1 bs2) o1
  | TZTop bs _, TZMap m | TZMap m, TZTop bs _ =>
      match bs with
      | CvalTypes.BSTop => TZMap m
      | CvalTypes.BSFin l =>
          TZMap (pt_filter_hc intern (fun b _ => existsb (Z.eqb b) l) m)
      end
  | TZMap m1, TZMap m2 =>
      TZMap (pt_inter_hc intern feq veq (fun _ s1 s2 => itv_narrow_op s1 s2) m1 m2)
  end.

Definition tz_narrow (z1 z2 : tzone) : tzone :=
  tz_narrow_hc (fun x => x) (fun _ _ => false) (fun _ _ => false) z1 z2.

Definition tz_diff_hc (intern : ptree int_intervals -> ptree int_intervals)
  (feq : ptree int_intervals -> ptree int_intervals -> bool)
  (veq : int_intervals -> int_intervals -> bool)
  (z1 z2 : tzone) : tzone :=
  match z1, z2 with
  | TZTop _ _, _ => z1
  | TZMap _, TZTop CvalTypes.BSTop _ => tz_bottom
  | TZMap m1, TZTop (CvalTypes.BSFin l) _ =>
      TZMap (pt_filter_hc intern (fun b _ => negb (existsb (Z.eqb b) l)) m1)
  | TZMap m1, TZMap m2 =>
      TZMap (pt_generic_merge_hc intern
               (fun a b => if feq a b then Some Empty else None)
               (fun t => t)
               (fun _ => Empty)
               (fun _ s1 s2 => if veq s1 s2 then None else itv_diff_op s1 s2)
               m1 m2)
  end.

Definition tz_diff (z1 z2 : tzone) : tzone :=
  tz_diff_hc (fun x => x) (fun _ _ => false) (fun _ _ => false) z1 z2.

Definition tz_is_included_hc
  (feq : ptree int_intervals -> ptree int_intervals -> bool)
  (veq : int_intervals -> int_intervals -> bool)
  (z1 z2 : tzone) : bool :=
  match z1, z2 with
  | TZTop bs1 _, TZTop bs2 _ => bs_included bs1 bs2
  | TZTop _ _, TZMap _ => false
  | TZMap m1, TZTop bs2 _ =>
      match bs2 with
      | CvalTypes.BSTop => true
      | CvalTypes.BSFin l =>
          forallb (fun kv => existsb (Z.eqb (fst kv)) l) (pt_to_list m1)
      end
  | TZMap m1, TZMap m2 =>
      pt_is_included feq veq (fun s1 s2 => itv_eqb s1 s2 || itv_is_included s1 s2) m1 m2
  end.

Definition tz_is_included (z1 z2 : tzone) : bool :=
  tz_is_included_hc (fun _ _ => false) (fun _ _ => false) z1 z2.

Definition tz_intersects_hc
  (feq : ptree int_intervals -> ptree int_intervals -> bool)
  (veq : int_intervals -> int_intervals -> bool)
  (z1 z2 : tzone) : bool :=
  match z1, z2 with
  | TZTop bs1 _, TZTop bs2 _ => bs_intersects bs1 bs2
  | TZTop bs _, TZMap m | TZMap m, TZTop bs _ =>
      match bs with
      | CvalTypes.BSTop => negb (pt_is_empty m)
      | CvalTypes.BSFin l =>
          existsb (fun kv => existsb (Z.eqb (fst kv)) l) (pt_to_list m)
      end
  | TZMap m1, TZMap m2 =>
      pt_binary_predicate Pred_Existential
        (fun a b => if feq a b then (if pt_is_empty a then FD_False else FD_True) else FD_Unknown)
        (fun _ s1 s2 => if veq s1 s2 then true else itv_intersects_op s1 s2)
        (fun _ => false)
        (fun _ => false)
        m1 m2
  end.

Definition tz_intersects (z1 z2 : tzone) : bool :=
  tz_intersects_hc (fun _ _ => false) (fun _ _ => false) z1 z2.

Definition tz_filter_base_hc (intern : ptree int_intervals -> ptree int_intervals)
  (fb : base_id -> bool) (z : tzone) : tzone :=
  match z with
  | TZTop CvalTypes.BSTop _ => z
  | TZTop (CvalTypes.BSFin l) o => TZTop (CvalTypes.BSFin (ls_filter fb l)) o
  | TZMap m => TZMap (pt_filter_hc intern (fun b _ => fb b) m)
  end.

Definition tz_filter_base (fb : base_id -> bool) (z : tzone) : tzone :=
  tz_filter_base_hc (fun x => x) fb z.

Definition tz_filter_pset_hc (intern : ptree int_intervals -> ptree int_intervals)
  (ps : pset) (z : tzone) : tzone :=
  match z with
  | TZTop CvalTypes.BSTop _ => z
  | TZTop (CvalTypes.BSFin l) o => TZTop (CvalTypes.BSFin (ls_filter (fun b => ps_mem b ps) l)) o
  | TZMap m => TZMap (pt_inter_with_shape_hc intern ps m)
  end.

Definition tz_remove_pset_hc (intern : ptree int_intervals -> ptree int_intervals)
  (ps : pset) (z : tzone) : tzone :=
  match z with
  | TZTop CvalTypes.BSTop _ => z
  | TZTop (CvalTypes.BSFin l) o =>
      TZTop (CvalTypes.BSFin (ls_filter (fun b => negb (ps_mem b ps)) l)) o
  | TZMap m => TZMap (pt_diff_with_shape_hc intern ps m)
  end.

Definition tz_of_bases_hc (intern : ptree int_intervals -> ptree int_intervals)
  (env : model_env) (bases : list base_id) : tzone :=
  zone_to_tzone_hc intern (z_of_bases env bases).

Definition tz_of_bases (env : model_env) (bases : list base_id) : tzone :=
  tz_of_bases_hc (fun x => x) env bases.

(** ========================================================================= *)
(** Section 5: Well-formedness, soundness, and [_hc] canonical equality       *)
(** ========================================================================= *)

Lemma wf_pt_filter_hc : forall {V : Type} intern (pred : Z -> V -> bool) t,
  (forall x, intern x = x) -> wf_ptree t -> wf_ptree (pt_filter_hc intern pred t).
Proof. intros V intern pred t Hi Hwf. exact (proj1 (pt_filter_hc_wf_and_find intern pred t Hi Hwf)). Qed.

Lemma pt_find_filter_hc : forall {V : Type} intern (pred : Z -> V -> bool) t k,
  (forall x, intern x = x) -> wf_ptree t ->
  pt_find k (pt_filter_hc intern pred t) =
  match pt_find k t with Some v => if pred k v then Some v else None | None => None end.
Proof. intros V intern pred t k Hi Hwf. exact (proj2 (pt_filter_hc_wf_and_find intern pred t Hi Hwf) k). Qed.

Theorem tz_bottom_wf : wf_tzone tz_bottom.
Proof. split; [exact wf_pt_empty | intros b s H; discriminate]. Qed.

Theorem tz_top_wf : wf_tzone tz_top.
Proof. exact I. Qed.

Theorem tz_bottom_empty : forall b p, ~ gamma_tzone tz_bottom b p.
Proof. intros b p H. exact H. Qed.

Theorem tz_top_full : forall b p, 0 <= b -> gamma_tzone tz_top b p.
Proof. intros b p Hb. exact Hb. Qed.

Theorem tz_is_bottom_sound : forall z,
  tz_is_bottom z = true -> forall b p, ~ gamma_tzone z b p.
Proof.
  intros [bs o | [| k v | pr br l r]] H b p; simpl in H; try discriminate.
  exact (tz_bottom_empty b p).
Qed.

Theorem tz_inject_hc_eq : forall intern b s,
  (forall x, intern x = x) ->
  tz_inject_hc intern b s = tz_inject b s.
Proof.
  intros intern b s Hintern. unfold tz_inject, tz_inject_hc.
  destruct (itv_is_bottom s); [reflexivity |].
  unfold pt_singleton_hc. rewrite Hintern. reflexivity.
Qed.

Theorem tz_inject_wf : forall b s, 0 <= b -> wf_itvs s -> wf_tzone (tz_inject b s).
Proof.
  intros b s Hb Hs. unfold tz_inject, tz_inject_hc, pt_singleton_hc.
  destruct (itv_is_bottom s) eqn:Eb; [apply tz_bottom_wf |].
  split; [constructor; constructor |].
  intros b' s' Hf. unfold pt_find in Hf; simpl in Hf.
  destruct (Z.eqb_spec b' b) as [-> | _]; [| discriminate].
  inversion Hf; subst s'. repeat split; try assumption.
  destruct s; simpl in Eb; congruence.
Qed.

Theorem tz_inject_iff : forall b s b' p,
  gamma_tzone (tz_inject b s) b' p <-> b' = b /\ gamma_itvs s p.
Proof.
  intros b s b' p. unfold tz_inject, tz_inject_hc, pt_singleton_hc.
  destruct (itv_is_bottom s) eqn:Eb; simpl.
  - destruct s; simpl in Eb; try discriminate; simpl; tauto.
  - unfold pt_find; simpl. destruct (Z.eqb_spec b' b) as [-> | Hne].
    + tauto.
    + split; [intros [] | intros [Heq _]; congruence].
Qed.

Theorem tz_add_hc_eq : forall intern b s z,
  (forall x, intern x = x) ->
  wf_tzone z ->
  tz_add_hc intern b s z = tz_add b s z.
Proof.
  intros intern b s [[| l] o | m] Hintern Hwf; unfold tz_add, tz_add_hc;
    destruct (itv_is_bottom s); try reflexivity; f_equal;
    destruct Hwf as [Hm _].
  - apply wf_ptree_canonical;
      [apply wf_pt_remove_hc; assumption
      | apply wf_pt_remove_hc; [intro; reflexivity | exact Hm] |].
    intro k. rewrite !pt_find_remove_hc by (assumption || (intro; reflexivity)). reflexivity.
  - apply wf_ptree_canonical;
      [apply wf_pt_add_hc; assumption
      | apply wf_pt_add_hc; [intro; reflexivity | exact Hm] |].
    intro k. rewrite !pt_find_add_hc by (assumption || (intro; reflexivity)). reflexivity.
Qed.

Theorem tz_add_wf : forall b s z,
  0 <= b -> wf_itvs s -> wf_tzone z -> wf_tzone (tz_add b s z).
Proof.
  intros b s [[| l] o | m] Hb Hs Hwf; unfold tz_add, tz_add_hc;
    destruct (itv_is_bottom s) eqn:Eb; simpl in *; try exact Hwf.
  - apply wf_bs_fin_iff in Hwf as [S P]. apply wf_bs_fin_iff.
    split; [apply ls_remove_sorted; exact S |].
    intros k Hk. apply ls_remove_in in Hk; [apply P; exact (proj2 Hk) | exact S].
  - apply wf_bs_fin_iff in Hwf as [S P]. apply wf_bs_fin_iff.
    split; [apply ls_add_sorted; exact S |].
    intros k Hk. apply ls_add_in in Hk; [| exact S].
    destruct Hk as [-> | Hk]; [exact Hb | apply P; exact Hk].
  - destruct Hwf as [Hm Hf]. split; [apply wf_pt_remove_hc; [intro; reflexivity | exact Hm] |].
    intros k v Hk. rewrite pt_find_remove_hc in Hk by ((intro; reflexivity) || exact Hm).
    destruct (Z.eqb k b); [discriminate | exact (Hf k v Hk)].
  - destruct Hwf as [Hm Hf]. split; [apply wf_pt_add_hc; [intro; reflexivity | exact Hm] |].
    intros k v Hk. rewrite pt_find_add_hc in Hk by ((intro; reflexivity) || exact Hm).
    destruct (Z.eqb_spec k b) as [-> | Hne].
    + inversion Hk; subst v. repeat split; try assumption.
      destruct s; simpl in Eb; congruence.
    + exact (Hf k v Hk).
Qed.

Theorem tz_add_map_iff : forall b s m b' p,
  wf_tzone (TZMap m) ->
  (gamma_tzone (tz_add b s (TZMap m)) b' p <->
   (b' = b /\ gamma_itvs s p) \/ (b' <> b /\ gamma_tzone (TZMap m) b' p)).
Proof.
  intros b s m b' p [Hm _]. unfold tz_add, tz_add_hc.
  destruct (itv_is_bottom s) eqn:Eb; simpl.
  - destruct s; simpl in Eb; try discriminate.
    rewrite pt_find_remove_hc by ((intro; reflexivity) || exact Hm).
    destruct (Z.eqb_spec b' b) as [-> | Hne]; simpl; [tauto |].
    split; [intro H; right; split; assumption | intros [[_ []] | [_ H]]; exact H].
  - rewrite pt_find_add_hc by ((intro; reflexivity) || exact Hm).
    destruct (Z.eqb_spec b' b) as [-> | Hne].
    + split; [intro H; left; split; [reflexivity | exact H]
            | intros [[_ H] | [Hne _]]; [exact H | congruence]].
    + split; [intro H; right; split; assumption
            | intros [[Heq _] | [_ H]]; [congruence | exact H]].
Qed.

Theorem tz_find_wf : forall b z, wf_tzone z -> wf_itvs (tz_find b z).
Proof.
  intros b [[| l] o | m] Hwf; simpl in *.
  - destruct (0 <=? b); [apply itv_top_wf | apply itv_bottom_wf].
  - destruct (existsb (Z.eqb b) l); [apply itv_top_wf | apply itv_bottom_wf].
  - destruct Hwf as [_ Hf]. destruct (pt_find b m) as [s |] eqn:Ef.
    + exact (proj1 (proj2 (Hf b s Ef))).
    + apply itv_bottom_wf.
Qed.

Theorem tz_find_sound : forall b z p,
  gamma_itvs (tz_find b z) p <-> gamma_tzone z b p.
Proof.
  intros b [[| l] o | m] p; simpl.
  - destruct (Z.leb_spec 0 b); simpl; [split; [intros _; exact H | intros _; exact I]
                                     | split; [intros [] | intros H0; lia]].
  - destruct (existsb (Z.eqb b) l) eqn:Eb; simpl.
    + apply existsb_eqb_iff in Eb. tauto.
    + apply existsb_eqb_false in Eb. tauto.
  - destruct (pt_find b m); simpl; tauto.
Qed.

Theorem tz_join_hc_eq : forall intern feq veq z1 z2,
  (forall x, intern x = x) ->
  (forall a b, feq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, veq v1 v2 = true -> v1 = v2) ->
  wf_tzone z1 -> wf_tzone z2 ->
  tz_join_hc intern feq veq z1 z2 = tz_join z1 z2.
Proof.
  intros intern feq veq [bs1 o1 | m1] [bs2 o2 | m2] Hintern Hfeq Hveq H1 H2;
    try reflexivity.
  unfold tz_join, tz_join_hc. f_equal.
  destruct H1 as [Hm1 _], H2 as [Hm2 _].
  assert (Hidem : forall (_ : Z) s, itv_join_op s s = s)
    by (intros _ s; unfold itv_join_op; rewrite itv_eqb_refl; reflexivity).
  destruct (pt_join_hc_spec intern feq veq (fun _ s1 s2 => itv_join_op s1 s2)
              Hintern Hfeq Hveq Hidem m1 m2 Hm1 Hm2) as [Hwa Hfa].
  destruct (pt_join_hc_spec (fun x => x) (fun _ _ => false) (fun _ _ => false)
              (fun _ s1 s2 => itv_join_op s1 s2)
              (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
              (fun _ _ H => ltac:(discriminate)) Hidem m1 m2 Hm1 Hm2) as [Hwb Hfb].
  apply wf_ptree_canonical; [exact Hwa | exact Hwb |].
  intro k. rewrite Hfa, Hfb. reflexivity.
Qed.

Theorem tz_join_wf : forall z1 z2,
  wf_tzone z1 -> wf_tzone z2 -> wf_tzone (tz_join z1 z2).
Proof.
  intros [bs1 o1 | m1] [bs2 o2 | m2] H1 H2; simpl in *.
  - apply bs_union_wf; assumption.
  - destruct H2 as [Hm2 Hf2]. apply bs_union_wf; [exact H1 |].
    apply bs_of_ptree_wf; [exact Hm2 | intros b v Hv; exact (proj1 (Hf2 b v Hv))].
  - destruct H1 as [Hm1 Hf1]. apply bs_union_wf; [exact H2 |].
    apply bs_of_ptree_wf; [exact Hm1 | intros b v Hv; exact (proj1 (Hf1 b v Hv))].
  - destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
    assert (Hidem : forall (_ : Z) s, itv_join_op s s = s)
      by (intros _ s; unfold itv_join_op; rewrite itv_eqb_refl; reflexivity).
    destruct (pt_join_hc_spec (fun x => x) (fun _ _ => false) (fun _ _ => false)
                (fun _ s1 s2 => itv_join_op s1 s2)
                (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                (fun _ _ H => ltac:(discriminate)) Hidem m1 m2 Hm1 Hm2) as [Hwf Hfind].
    split; [exact Hwf |].
    intros b s Hf. rewrite Hfind in Hf.
    destruct (pt_find b m1) as [s1 |] eqn:E1, (pt_find b m2) as [s2 |] eqn:E2; try discriminate.
    + inversion Hf; subst. destruct (Hf1 b s1 E1) as (Hb1 & Hw1 & Hn1).
      destruct (Hf2 b s2 E2) as (_ & Hw2 & _).
      unfold itv_join_op. destruct (itv_eqb s1 s2); [repeat split; assumption |].
      repeat split; [exact Hb1 | apply itv_join_wf; assumption | apply itv_join_nonbot; exact Hn1].
    + inversion Hf; subst. exact (Hf1 b s E1).
    + inversion Hf; subst. exact (Hf2 b s E2).
Qed.

Theorem tz_join_sound : forall z1 z2 b p,
  wf_tzone z1 -> wf_tzone z2 ->
  (gamma_tzone z1 b p \/ gamma_tzone z2 b p) ->
  gamma_tzone (tz_join z1 z2) b p.
Proof.
  intros [bs1 o1 | m1] [bs2 o2 | m2] b p H1 H2 [Hg | Hg]; simpl in *.
  - apply bs_union_mem; [exact H1 | exact H2 | left; exact Hg].
  - apply bs_union_mem; [exact H1 | exact H2 | right; exact Hg].
  - destruct H2 as [Hm2 Hf2].
    apply bs_union_mem;
      [exact H1 | apply bs_of_ptree_wf; [exact Hm2 | intros k v Hv; exact (proj1 (Hf2 k v Hv))] | left; exact Hg].
  - destruct H2 as [Hm2 Hf2].
    apply bs_union_mem;
      [exact H1 | apply bs_of_ptree_wf; [exact Hm2 | intros k v Hv; exact (proj1 (Hf2 k v Hv))] | right].
    apply bs_of_ptree_mem; [exact Hm2 |].
    destruct (pt_find b m2) as [s |] eqn:E2; [exists s; reflexivity | contradiction].
  - destruct H1 as [Hm1 Hf1].
    apply bs_union_mem;
      [exact H2 | apply bs_of_ptree_wf; [exact Hm1 | intros k v Hv; exact (proj1 (Hf1 k v Hv))] | right].
    apply bs_of_ptree_mem; [exact Hm1 |].
    destruct (pt_find b m1) as [s |] eqn:E1; [exists s; reflexivity | contradiction].
  - destruct H1 as [Hm1 Hf1].
    apply bs_union_mem;
      [exact H2 | apply bs_of_ptree_wf; [exact Hm1 | intros k v Hv; exact (proj1 (Hf1 k v Hv))] | left; exact Hg].
  - destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
    assert (Hidem : forall (_ : Z) s, itv_join_op s s = s)
      by (intros _ s; unfold itv_join_op; rewrite itv_eqb_refl; reflexivity).
    destruct (pt_join_hc_spec (fun x => x) (fun _ _ => false) (fun _ _ => false)
                (fun _ s1 s2 => itv_join_op s1 s2)
                (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                (fun _ _ H => ltac:(discriminate)) Hidem m1 m2 Hm1 Hm2) as [_ Hfind].
    rewrite Hfind.
    destruct (pt_find b m1) as [s1 |] eqn:E1; [| contradiction].
    destruct (pt_find b m2) as [s2 |] eqn:E2; [| exact Hg].
    unfold itv_join_op. destruct (itv_eqb s1 s2); [exact Hg |].
    apply itv_join_iff; [exact (proj1 (proj2 (Hf1 b s1 E1))) | exact (proj1 (proj2 (Hf2 b s2 E2))) | left; exact Hg].
  - destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
    assert (Hidem : forall (_ : Z) s, itv_join_op s s = s)
      by (intros _ s; unfold itv_join_op; rewrite itv_eqb_refl; reflexivity).
    destruct (pt_join_hc_spec (fun x => x) (fun _ _ => false) (fun _ _ => false)
                (fun _ s1 s2 => itv_join_op s1 s2)
                (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                (fun _ _ H => ltac:(discriminate)) Hidem m1 m2 Hm1 Hm2) as [_ Hfind].
    rewrite Hfind.
    destruct (pt_find b m2) as [s2 |] eqn:E2; [| contradiction].
    destruct (pt_find b m1) as [s1 |] eqn:E1; [| exact Hg].
    unfold itv_join_op. destruct (itv_eqb s1 s2) eqn:Eeq.
    + apply itv_eqb_eq in Eeq. subst s2. exact Hg.
    + apply itv_join_iff; [exact (proj1 (proj2 (Hf1 b s1 E1))) | exact (proj1 (proj2 (Hf2 b s2 E2))) | right; exact Hg].
Qed.

Theorem tz_narrow_hc_eq : forall intern feq veq z1 z2,
  (forall x, intern x = x) ->
  (forall a b, feq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, veq v1 v2 = true -> v1 = v2) ->
  wf_tzone z1 -> wf_tzone z2 ->
  tz_narrow_hc intern feq veq z1 z2 = tz_narrow z1 z2.
Proof.
  intros intern feq veq [bs1 o1 | m1] [bs2 o2 | m2] Hintern Hfeq Hveq H1 H2;
    unfold tz_narrow, tz_narrow_hc; try reflexivity.
  - destruct bs1; [reflexivity | f_equal].
    destruct H2 as [Hm2 _].
    apply wf_ptree_canonical; [apply wf_pt_filter_hc; assumption | apply wf_pt_filter_hc; [intro; reflexivity | exact Hm2] |].
    intro k. rewrite !pt_find_filter_hc by (assumption || (intro; reflexivity)). reflexivity.
  - destruct bs2; [reflexivity | f_equal].
    destruct H1 as [Hm1 _].
    apply wf_ptree_canonical; [apply wf_pt_filter_hc; assumption | apply wf_pt_filter_hc; [intro; reflexivity | exact Hm1] |].
    intro k. rewrite !pt_find_filter_hc by (assumption || (intro; reflexivity)). reflexivity.
  - f_equal. destruct H1 as [Hm1 _], H2 as [Hm2 _].
    assert (Hidem : forall (_ : Z) s, itv_narrow_op s s = Some s)
      by (intros _ s; unfold itv_narrow_op; rewrite itv_eqb_refl; reflexivity).
    destruct (pt_inter_hc_spec intern feq veq (fun _ s1 s2 => itv_narrow_op s1 s2)
                Hintern Hfeq Hveq Hidem m1 m2 Hm1 Hm2) as [Hwa Hfa].
    destruct (pt_inter_hc_spec (fun x => x) (fun _ _ => false) (fun _ _ => false)
                (fun _ s1 s2 => itv_narrow_op s1 s2)
                (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                (fun _ _ H => ltac:(discriminate)) Hidem m1 m2 Hm1 Hm2) as [Hwb Hfb].
    apply wf_ptree_canonical; [exact Hwa | exact Hwb |].
    intro k. rewrite Hfa, Hfb. reflexivity.
Qed.

Theorem tz_narrow_wf : forall z1 z2,
  wf_tzone z1 -> wf_tzone z2 -> wf_tzone (tz_narrow z1 z2).
Proof.
  intros [bs1 o1 | m1] [bs2 o2 | m2] H1 H2; simpl in *.
  - apply bs_inter_wf; assumption.
  - destruct bs1 as [| l]; [exact H2 |].
    destruct H2 as [Hm2 Hf2].
    split; [apply wf_pt_filter_hc; [intro; reflexivity | exact Hm2] |].
    intros b s Hf. rewrite pt_find_filter_hc in Hf by ((intro; reflexivity) || exact Hm2).
    destruct (pt_find b m2) as [s0 |] eqn:E2; [| discriminate].
    destruct (existsb (Z.eqb b) l); [| discriminate].
    inversion Hf; subst. exact (Hf2 b s E2).
  - destruct bs2 as [| l]; [exact H1 |].
    destruct H1 as [Hm1 Hf1].
    split; [apply wf_pt_filter_hc; [intro; reflexivity | exact Hm1] |].
    intros b s Hf. rewrite pt_find_filter_hc in Hf by ((intro; reflexivity) || exact Hm1).
    destruct (pt_find b m1) as [s0 |] eqn:E1; [| discriminate].
    destruct (existsb (Z.eqb b) l); [| discriminate].
    inversion Hf; subst. exact (Hf1 b s E1).
  - destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
    assert (Hidem : forall (_ : Z) s, itv_narrow_op s s = Some s)
      by (intros _ s; unfold itv_narrow_op; rewrite itv_eqb_refl; reflexivity).
    destruct (pt_inter_hc_spec (fun x => x) (fun _ _ => false) (fun _ _ => false)
                (fun _ s1 s2 => itv_narrow_op s1 s2)
                (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                (fun _ _ H => ltac:(discriminate)) Hidem m1 m2 Hm1 Hm2) as [Hwf Hfind].
    split; [exact Hwf |].
    intros b s Hf. rewrite Hfind in Hf.
    destruct (pt_find b m1) as [s1 |] eqn:E1, (pt_find b m2) as [s2 |] eqn:E2; try discriminate.
    destruct (Hf1 b s1 E1) as (Hb1 & Hw1 & Hn1), (Hf2 b s2 E2) as (_ & Hw2 & _).
    unfold itv_narrow_op in Hf. destruct (itv_eqb s1 s2).
    + inversion Hf; subst. repeat split; assumption.
    + apply itv_nonbot_some in Hf as [-> Hnb].
      repeat split; [exact Hb1 | apply itv_narrow_wf; assumption | exact Hnb].
Qed.

Theorem tz_narrow_sound : forall z1 z2 b p,
  wf_tzone z1 -> wf_tzone z2 ->
  gamma_tzone z1 b p -> gamma_tzone z2 b p ->
  gamma_tzone (tz_narrow z1 z2) b p.
Proof.
  intros [bs1 o1 | m1] [bs2 o2 | m2] b p H1 H2 Hg1 Hg2; simpl in *.
  - apply bs_inter_mem; assumption.
  - destruct bs1 as [| l]; [exact Hg2 |].
    destruct H2 as [Hm2 _]. simpl in *.
    rewrite pt_find_filter_hc by ((intro; reflexivity) || exact Hm2).
    destruct (pt_find b m2) as [s |] eqn:E2; [| contradiction].
    apply existsb_eqb_iff in Hg1. rewrite Hg1. exact Hg2.
  - destruct bs2 as [| l]; [exact Hg1 |].
    destruct H1 as [Hm1 _]. simpl in *.
    rewrite pt_find_filter_hc by ((intro; reflexivity) || exact Hm1).
    destruct (pt_find b m1) as [s |] eqn:E1; [| contradiction].
    apply existsb_eqb_iff in Hg2. rewrite Hg2. exact Hg1.
  - destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
    assert (Hidem : forall (_ : Z) s, itv_narrow_op s s = Some s)
      by (intros _ s; unfold itv_narrow_op; rewrite itv_eqb_refl; reflexivity).
    destruct (pt_inter_hc_spec (fun x => x) (fun _ _ => false) (fun _ _ => false)
                (fun _ s1 s2 => itv_narrow_op s1 s2)
                (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                (fun _ _ H => ltac:(discriminate)) Hidem m1 m2 Hm1 Hm2) as [_ Hfind].
    rewrite Hfind.
    destruct (pt_find b m1) as [s1 |] eqn:E1; [| contradiction].
    destruct (pt_find b m2) as [s2 |] eqn:E2; [| contradiction].
    unfold itv_narrow_op. destruct (itv_eqb s1 s2); [exact Hg1 |].
    assert (Hn : gamma_itvs (itv_narrow s1 s2) p).
    { apply itv_narrow_iff; [exact (proj1 (proj2 (Hf1 b s1 E1))) | exact (proj1 (proj2 (Hf2 b s2 E2))) | split; assumption]. }
    destruct (itv_nonbot (itv_narrow s1 s2)) as [s |] eqn:Enb.
    + apply itv_nonbot_some in Enb as [-> _]. exact Hn.
    + unfold itv_nonbot in Enb. destruct (itv_narrow s1 s2); simpl in *; try discriminate; exact Hn.
Qed.

Lemma tz_diff_hc_map_spec : forall intern feq veq m1 m2,
  (forall x, intern x = x) ->
  (forall a b, feq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, veq v1 v2 = true -> v1 = v2) ->
  wf_ptree m1 -> wf_ptree m2 ->
  let res := pt_generic_merge_hc intern
               (fun a b => if feq a b then Some Empty else None)
               (fun t => t) (fun _ => Empty)
               (fun _ s1 s2 => if veq s1 s2 then None else itv_diff_op s1 s2)
               m1 m2 in
  wf_ptree res /\
  forall k,
    pt_find k res =
    match pt_find k m1, pt_find k m2 with
    | None, _ => None
    | Some s1, None => Some s1
    | Some s1, Some s2 => itv_diff_op s1 s2
    end.
Proof.
  intros intern feq veq m1 m2 Hintern Hfeq Hveq Hm1 Hm2.
  assert (Hres :
    wf_ptree (pt_generic_merge_hc intern
                (fun a b => if feq a b then Some Empty else None)
                (fun t => t) (fun _ => Empty)
                (fun _ s1 s2 => if veq s1 s2 then None else itv_diff_op s1 s2)
                m1 m2) /\
    forall k,
      pt_find k (pt_generic_merge_hc intern
                   (fun a b => if feq a b then Some Empty else None)
                   (fun t => t) (fun _ => Empty)
                   (fun _ s1 s2 => if veq s1 s2 then None else itv_diff_op s1 s2)
                   m1 m2) =
      merge_spec (fun _ v => Some v) (fun _ _ => None)
        (fun _ s1 s2 => if veq s1 s2 then None else itv_diff_op s1 s2)
        k (pt_find k m1) (pt_find k m2)).
  { apply pt_generic_merge_hc_spec; try assumption.
    - intros t Hwf. split; [exact Hwf |]. intro k. destruct (pt_find k t); reflexivity.
    - intros t Hwf. split; [exact wf_pt_empty |]. intro k. destruct (pt_find k t); reflexivity.
    - intros a b r Hwa Hwb Hfs. destruct (feq a b) eqn:E; [| discriminate].
      inversion Hfs; subst r. split; [exact wf_pt_empty |].
      intro k. rewrite (Hfeq a b E k). unfold merge_spec.
      destruct (pt_find k b) as [s |]; [| reflexivity].
      destruct (veq s s); [reflexivity |].
      unfold itv_diff_op. rewrite itv_eqb_refl. reflexivity. }
  destruct Hres as [Hwf Hfind]. split; [exact Hwf |].
  intro k. rewrite Hfind. unfold merge_spec.
  destruct (pt_find k m1) as [s1 |], (pt_find k m2) as [s2 |]; try reflexivity.
  destruct (veq s1 s2) eqn:Ev; [| reflexivity].
  apply Hveq in Ev. subst s2. unfold itv_diff_op. rewrite itv_eqb_refl. reflexivity.
Qed.

Theorem tz_diff_hc_eq : forall intern feq veq z1 z2,
  (forall x, intern x = x) ->
  (forall a b, feq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, veq v1 v2 = true -> v1 = v2) ->
  wf_tzone z1 -> wf_tzone z2 ->
  tz_diff_hc intern feq veq z1 z2 = tz_diff z1 z2.
Proof.
  intros intern feq veq [bs1 o1 | m1] [bs2 o2 | m2] Hintern Hfeq Hveq H1 H2;
    unfold tz_diff, tz_diff_hc; try reflexivity.
  - destruct bs2; [reflexivity | f_equal].
    destruct H1 as [Hm1 _].
    apply wf_ptree_canonical; [apply wf_pt_filter_hc; assumption | apply wf_pt_filter_hc; [intro; reflexivity | exact Hm1] |].
    intro k. rewrite !pt_find_filter_hc by (assumption || (intro; reflexivity)). reflexivity.
  - f_equal. destruct H1 as [Hm1 _], H2 as [Hm2 _].
    destruct (tz_diff_hc_map_spec intern feq veq m1 m2 Hintern Hfeq Hveq Hm1 Hm2) as [Hwa Hfa].
    destruct (tz_diff_hc_map_spec (fun x => x) (fun _ _ => false) (fun _ _ => false) m1 m2
                (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                (fun _ _ H => ltac:(discriminate)) Hm1 Hm2) as [Hwb Hfb].
    apply wf_ptree_canonical; [exact Hwa | exact Hwb |].
    intro k. rewrite Hfa, Hfb. reflexivity.
Qed.

Theorem tz_diff_wf : forall z1 z2,
  wf_tzone z1 -> wf_tzone z2 -> wf_tzone (tz_diff z1 z2).
Proof.
  intros [bs1 o1 | m1] [[| l2] o2 | m2] H1 H2; simpl in *; try exact H1.
  - apply tz_bottom_wf.
  - destruct H1 as [Hm1 Hf1].
    split; [apply wf_pt_filter_hc; [intro; reflexivity | exact Hm1] |].
    intros b s Hf. rewrite pt_find_filter_hc in Hf by ((intro; reflexivity) || exact Hm1).
    destruct (pt_find b m1) as [s0 |] eqn:E1; [| discriminate].
    destruct (negb (existsb (Z.eqb b) l2)); [| discriminate].
    inversion Hf; subst. exact (Hf1 b s E1).
  - destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
    destruct (tz_diff_hc_map_spec (fun x => x) (fun _ _ => false) (fun _ _ => false) m1 m2
                (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                (fun _ _ H => ltac:(discriminate)) Hm1 Hm2) as [Hwf Hfind].
    split; [exact Hwf |].
    intros b s Hf. rewrite Hfind in Hf.
    destruct (pt_find b m1) as [s1 |] eqn:E1; [| discriminate].
    destruct (pt_find b m2) as [s2 |] eqn:E2.
    + destruct (Hf1 b s1 E1) as (Hb1 & Hw1 & _), (Hf2 b s2 E2) as (_ & Hw2 & _).
      unfold itv_diff_op in Hf. destruct (itv_eqb s1 s2); [discriminate |].
      apply itv_nonbot_some in Hf as [-> Hnb].
      repeat split; [exact Hb1 | apply itv_diff_wf; assumption | exact Hnb].
    + inversion Hf; subst. exact (Hf1 b s E1).
Qed.

Theorem tz_diff_sound : forall z1 z2 b p,
  wf_tzone z1 -> wf_tzone z2 ->
  gamma_tzone z1 b p -> ~ gamma_tzone z2 b p ->
  gamma_tzone (tz_diff z1 z2) b p.
Proof.
  intros [bs1 o1 | m1] [[| l2] o2 | m2] b p H1 H2 Hg1 Hng2; simpl in *; try exact Hg1.
  - destruct H1 as [Hm1 Hf1].
    destruct (pt_find b m1) as [s1 |] eqn:E1; [| contradiction].
    exfalso. apply Hng2. exact (proj1 (Hf1 b s1 E1)).
  - destruct H1 as [Hm1 _].
    rewrite pt_find_filter_hc by ((intro; reflexivity) || exact Hm1).
    destruct (pt_find b m1) as [s1 |] eqn:E1; [| contradiction].
    assert (Hnb : existsb (Z.eqb b) l2 = false) by (apply existsb_eqb_false; exact Hng2).
    rewrite Hnb. simpl. exact Hg1.
  - destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
    destruct (tz_diff_hc_map_spec (fun x => x) (fun _ _ => false) (fun _ _ => false) m1 m2
                (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                (fun _ _ H => ltac:(discriminate)) Hm1 Hm2) as [_ Hfind].
    rewrite Hfind.
    destruct (pt_find b m1) as [s1 |] eqn:E1; [| contradiction].
    destruct (pt_find b m2) as [s2 |] eqn:E2; [| exact Hg1].
    unfold itv_diff_op. destruct (itv_eqb s1 s2) eqn:Eeq.
    + apply itv_eqb_eq in Eeq. subst s2. exfalso. exact (Hng2 Hg1).
    + assert (Hd : gamma_itvs (itv_diff s1 s2) p).
      { apply itv_diff_sound;
          [exact (proj1 (proj2 (Hf1 b s1 E1))) | exact (proj1 (proj2 (Hf2 b s2 E2))) | exact Hg1 | exact Hng2]. }
      destruct (itv_nonbot (itv_diff s1 s2)) as [s |] eqn:Enb.
      * apply itv_nonbot_some in Enb as [-> _]. exact Hd.
      * unfold itv_nonbot in Enb. destruct (itv_diff s1 s2); simpl in *; try discriminate; exact Hd.
Qed.

Theorem tz_diff_map : forall z1 z2 b p,
  wf_tzone z1 -> wf_tzone z2 ->
  gamma_tzone (tz_diff z1 z2) b p -> gamma_tzone z1 b p.
Proof.
  intros [bs1 o1 | m1] [[| l2] o2 | m2] b p H1 H2 Hg; simpl in *; try exact Hg.
  - contradiction.
  - destruct H1 as [Hm1 _].
    rewrite pt_find_filter_hc in Hg by ((intro; reflexivity) || exact Hm1).
    destruct (pt_find b m1) as [s1 |] eqn:E1; [| contradiction].
    destruct (negb (existsb (Z.eqb b) l2)); [exact Hg | contradiction].
  - destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
    destruct (tz_diff_hc_map_spec (fun x => x) (fun _ _ => false) (fun _ _ => false) m1 m2
                (fun _ => eq_refl) (fun _ _ H => ltac:(discriminate))
                (fun _ _ H => ltac:(discriminate)) Hm1 Hm2) as [_ Hfind].
    rewrite Hfind in Hg.
    destruct (pt_find b m1) as [s1 |] eqn:E1; [| contradiction].
    destruct (pt_find b m2) as [s2 |] eqn:E2; [| exact Hg].
    unfold itv_diff_op in Hg. destruct (itv_eqb s1 s2); [contradiction |].
    destruct (itv_nonbot (itv_diff s1 s2)) as [s |] eqn:Enb; [| contradiction].
    apply itv_nonbot_some in Enb as [-> _].
    eapply itv_diff_reduce;
      [exact (proj1 (proj2 (Hf1 b s1 E1))) | exact (proj1 (proj2 (Hf2 b s2 E2))) | exact Hg].
Qed.

Theorem tz_is_included_hc_eq : forall feq veq z1 z2,
  (forall a b, feq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, veq v1 v2 = true -> v1 = v2) ->
  wf_tzone z1 -> wf_tzone z2 ->
  tz_is_included_hc feq veq z1 z2 = tz_is_included z1 z2.
Proof.
  intros feq veq [bs1 o1 | m1] [bs2 o2 | m2] Hfeq Hveq H1 H2; try reflexivity.
  unfold tz_is_included, tz_is_included_hc.
  destruct H1 as [Hm1 _], H2 as [Hm2 _].
  assert (Hrefl : forall s, (itv_eqb s s || itv_is_included s s) = true)
    by (intro s; rewrite itv_eqb_refl; reflexivity).
  apply eq_true_iff_eq.
  rewrite pt_is_included_iff by assumption.
  rewrite pt_is_included_iff by (assumption || (intros ? ? H; discriminate)).
  reflexivity.
Qed.

Theorem tz_is_included_refl : forall z, wf_tzone z -> tz_is_included z z = true.
Proof.
  intros [[| l] o | m] Hwf; simpl.
  - reflexivity.
  - rewrite forallb_forall. intros b Hb. apply existsb_eqb_iff. exact Hb.
  - destruct Hwf as [Hm _].
    apply pt_is_included_iff; try assumption; try (intros ? ? H; discriminate).
    + intro s. rewrite itv_eqb_refl. reflexivity.
    + intros k v Hv. exists v. split; [exact Hv | rewrite itv_eqb_refl; reflexivity].
Qed.

Theorem tz_is_included_sound : forall z1 z2,
  wf_tzone z1 -> wf_tzone z2 ->
  tz_is_included z1 z2 = true ->
  forall b p, gamma_tzone z1 b p -> gamma_tzone z2 b p.
Proof.
  intros [bs1 o1 | m1] [bs2 o2 | m2] H1 H2 Hi b p Hg; simpl in *; try discriminate.
  - exact (bs_included_sound bs1 bs2 b H1 Hi Hg).
  - destruct H1 as [Hm1 Hf1]. destruct (pt_find b m1) as [s1 |] eqn:E1; [| contradiction].
    destruct bs2 as [| l2]; simpl.
    + exact (proj1 (Hf1 b s1 E1)).
    + rewrite forallb_forall in Hi.
      apply existsb_eqb_iff.
      apply (Hi (b, s1)). apply (pt_to_list_In_iff m1 Hm1). exact E1.
  - destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
    rewrite pt_is_included_iff in Hi;
      try assumption; try (intros ? ? H; discriminate);
      [| intro s; rewrite itv_eqb_refl; reflexivity].
    destruct (pt_find b m1) as [s1 |] eqn:E1; [| contradiction].
    destruct (Hi b s1 E1) as (s2 & E2 & Hsub).
    rewrite E2. apply orb_true_iff in Hsub as [Heq | Hinc].
    + apply itv_eqb_eq in Heq. subst s2. exact Hg.
    + apply (itv_is_included_iff s1 s2 (proj1 (proj2 (Hf1 b s1 E1))) (proj1 (proj2 (Hf2 b s2 E2))));
        assumption.
Qed.

Lemma tz_intersects_hc_map_spec : forall feq veq m1 m2,
  (forall a b, feq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, veq v1 v2 = true -> v1 = v2) ->
  wf_ptree m1 -> wf_ptree m2 ->
  pt_binary_predicate Pred_Existential
    (fun a b => if feq a b then (if pt_is_empty a then FD_False else FD_True) else FD_Unknown)
    (fun _ s1 s2 => if veq s1 s2 then true else itv_intersects_op s1 s2)
    (fun _ => false) (fun _ => false)
    m1 m2 = true <->
  exists k s1 s2, pt_find k m1 = Some s1 /\ pt_find k m2 = Some s2 /\ itv_intersects_op s1 s2 = true.
Proof.
  intros feq veq m1 m2 Hfeq Hveq Hm1 Hm2.
  rewrite (pt_binary_predicate_spec Pred_Existential _ _ _ _ (fun _ _ => false) (fun _ _ => false));
    try assumption.
  - simpl. split.
    + intros [k Hk].
      destruct (pt_find k m1) as [s1 |] eqn:E1, (pt_find k m2) as [s2 |] eqn:E2;
        try contradiction; try discriminate.
      exists k, s1, s2. repeat split; try assumption.
      destruct (veq s1 s2) eqn:Ev; [apply Hveq in Ev; subst s2; unfold itv_intersects_op; rewrite itv_eqb_refl; reflexivity | exact Hk].
    + intros (k & s1 & s2 & E1 & E2 & Hi). exists k. rewrite E1, E2.
      destruct (veq s1 s2); [reflexivity | exact Hi].
  - intros t _. split; [discriminate | intros (k & a & _ & H); discriminate].
  - intros t _. split; [discriminate | intros (k & b & _ & H); discriminate].
  - intros a b Hwa Hwb. split; intro Hdf.
    + destruct (feq a b) eqn:Ef; [| discriminate].
      destruct (pt_is_empty a) eqn:Ee; [discriminate |].
      destruct a as [| k v | p br l r]; simpl in Ee; try discriminate.
      * exists k. assert (Ha : pt_find k (Leaf k v) = Some v) by (unfold pt_find; simpl; rewrite Z.eqb_refl; reflexivity).
        rewrite <- (Hfeq _ _ Ef k), Ha.
        destruct (veq v v); [reflexivity | unfold itv_intersects_op; rewrite itv_eqb_refl; reflexivity].
      * destruct (pt_to_list (Branch p br l r)) as [| [k v] rest] eqn:El.
        -- exfalso.
           assert (Hemp : Branch p br l r = Empty).
           { apply wf_ptree_canonical; [exact Hwa | exact wf_pt_empty |].
             intro k0. destruct (pt_find k0 (Branch p br l r)) as [v0 |] eqn:Ek0; [| reflexivity].
             pose proof (proj2 (pt_to_list_In_iff _ Hwa k0 v0) Ek0) as Hin.
             rewrite El in Hin. contradiction. }
           discriminate.
        -- assert (Ha : pt_find k (Branch p br l r) = Some v).
           { apply (pt_to_list_In_iff _ Hwa). rewrite El. left. reflexivity. }
           exists k. rewrite <- (Hfeq _ _ Ef k), Ha.
           destruct (veq v v); [reflexivity | unfold itv_intersects_op; rewrite itv_eqb_refl; reflexivity].
    + destruct (feq a b) eqn:Ef; [| discriminate].
      destruct (pt_is_empty a) eqn:Ee; [| discriminate].
      destruct a; simpl in Ee; try discriminate.
      intros [k Hk]. simpl in Hk.
      destruct (pt_find k b); try contradiction; discriminate.
Qed.

Theorem tz_intersects_hc_eq : forall feq veq z1 z2,
  (forall a b, feq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, veq v1 v2 = true -> v1 = v2) ->
  wf_tzone z1 -> wf_tzone z2 ->
  tz_intersects_hc feq veq z1 z2 = tz_intersects z1 z2.
Proof.
  intros feq veq [bs1 o1 | m1] [bs2 o2 | m2] Hfeq Hveq H1 H2; try reflexivity.
  unfold tz_intersects, tz_intersects_hc.
  destruct H1 as [Hm1 _], H2 as [Hm2 _].
  apply eq_true_iff_eq.
  rewrite (tz_intersects_hc_map_spec feq veq m1 m2 Hfeq Hveq Hm1 Hm2).
  rewrite (tz_intersects_hc_map_spec (fun _ _ => false) (fun _ _ => false) m1 m2
             (fun _ _ H => ltac:(discriminate)) (fun _ _ H => ltac:(discriminate)) Hm1 Hm2).
  reflexivity.
Qed.

Theorem tz_intersects_sound : forall z1 z2,
  wf_tzone z1 -> wf_tzone z2 ->
  (exists b p, gamma_tzone z1 b p /\ gamma_tzone z2 b p) ->
  tz_intersects z1 z2 = true.
Proof.
  intros [bs1 o1 | m1] [bs2 o2 | m2] H1 H2 (b & p & Hg1 & Hg2); simpl in *.
  - exact (bs_intersects_sound bs1 bs2 b Hg1 Hg2).
  - destruct H2 as [Hm2 _]. destruct (pt_find b m2) as [s2 |] eqn:E2; [| contradiction].
    destruct bs1 as [| l1]; simpl in *.
    + destruct m2; simpl in E2; [discriminate | reflexivity | reflexivity].
    + apply existsb_exists. exists (b, s2). split.
      * apply (pt_to_list_In_iff m2 Hm2). exact E2.
      * apply existsb_eqb_iff. exact Hg1.
  - destruct H1 as [Hm1 _]. destruct (pt_find b m1) as [s1 |] eqn:E1; [| contradiction].
    destruct bs2 as [| l2]; simpl in *.
    + destruct m1; simpl in E1; [discriminate | reflexivity | reflexivity].
    + apply existsb_exists. exists (b, s1). split.
      * apply (pt_to_list_In_iff m1 Hm1). exact E1.
      * apply existsb_eqb_iff. exact Hg2.
  - destruct H1 as [Hm1 Hf1], H2 as [Hm2 Hf2].
    destruct (pt_find b m1) as [s1 |] eqn:E1; [| contradiction].
    destruct (pt_find b m2) as [s2 |] eqn:E2; [| contradiction].
    apply (tz_intersects_hc_map_spec (fun _ _ => false) (fun _ _ => false) m1 m2
             (fun _ _ H => ltac:(discriminate)) (fun _ _ H => ltac:(discriminate)) Hm1 Hm2).
    exists b, s1, s2. repeat split; try assumption.
    unfold itv_intersects_op. destruct (itv_eqb s1 s2); [reflexivity |].
    apply itv_intersects_iff;
      [exact (proj1 (proj2 (Hf1 b s1 E1))) | exact (proj1 (proj2 (Hf2 b s2 E2))) | exists p; split; assumption].
Qed.

Theorem tz_filter_base_hc_eq : forall intern fb z,
  (forall x, intern x = x) ->
  wf_tzone z ->
  tz_filter_base_hc intern fb z = tz_filter_base fb z.
Proof.
  intros intern fb [[| l] o | m] Hintern Hwf; unfold tz_filter_base, tz_filter_base_hc;
    try reflexivity.
  f_equal. destruct Hwf as [Hm _].
  apply wf_ptree_canonical;
    [apply wf_pt_filter_hc; assumption
    | apply wf_pt_filter_hc; [intro; reflexivity | exact Hm] |].
  intro k. rewrite !pt_find_filter_hc by (assumption || (intro; reflexivity)). reflexivity.
Qed.

Theorem tz_filter_base_wf : forall fb z, wf_tzone z -> wf_tzone (tz_filter_base fb z).
Proof.
  intros fb [[| l] o | m] Hwf; simpl in *; [exact I | |].
  - apply wf_bs_fin_iff in Hwf as [S P]. apply wf_bs_fin_iff.
    split; [apply ls_filter_sorted; exact S |].
    intros b Hb. apply ls_filter_in in Hb; [apply P; exact (proj2 Hb) | exact S].
  - destruct Hwf as [Hm Hf].
    split; [apply wf_pt_filter_hc; [intro; reflexivity | exact Hm] |].
    intros b s H. rewrite pt_find_filter_hc in H by ((intro; reflexivity) || exact Hm).
    destruct (pt_find b m) as [s0 |] eqn:E; [| discriminate].
    destruct (fb b); [| discriminate]. inversion H; subst. exact (Hf b s E).
Qed.

Theorem tz_filter_base_sound : forall fb z b p,
  wf_tzone z -> fb b = true -> gamma_tzone z b p ->
  gamma_tzone (tz_filter_base fb z) b p.
Proof.
  intros fb [[| l] o | m] b p Hwf Hfb Hg; simpl in *; [exact Hg | |].
  - apply wf_bs_fin_iff in Hwf as [S _].
    apply ls_filter_in; [exact S | split; assumption].
  - destruct Hwf as [Hm _].
    rewrite pt_find_filter_hc by ((intro; reflexivity) || exact Hm).
    destruct (pt_find b m) as [s |] eqn:E; [| contradiction].
    rewrite Hfb. exact Hg.
Qed.

Theorem tz_filter_pset_hc_eq : forall intern ps z,
  (forall x, intern x = x) ->
  wf_pset ps -> wf_tzone z ->
  tz_filter_pset_hc intern ps z = tz_filter_base (fun b => ps_mem b ps) z.
Proof.
  intros intern ps [[| l] o | m] Hintern Hps Hwf;
    unfold tz_filter_pset_hc, tz_filter_base, tz_filter_base_hc; try reflexivity.
  f_equal. destruct Hwf as [Hm _].
  unfold pt_inter_with_shape_hc.
  assert (Hres :
    wf_ptree (pt_generic_merge_hc intern (fun _ _ => None)
                (fun _ => Empty) (fun _ => Empty) (fun _ _ b => Some b) ps m) /\
    forall k,
      pt_find k (pt_generic_merge_hc intern (fun _ _ => None)
                   (fun _ => Empty) (fun _ => Empty) (fun _ _ b => Some b) ps m) =
      merge_spec (fun _ _ => None) (fun _ _ => None) (fun _ _ b => Some b)
        k (pt_find k ps) (pt_find k m)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros x _. split; [exact wf_pt_empty | intro k; destruct (pt_find k x); reflexivity].
    - intros x _. split; [exact wf_pt_empty | intro k; destruct (pt_find k x); reflexivity]. }
  destruct Hres as [Hwa Hfa].
  apply wf_ptree_canonical; [exact Hwa | apply wf_pt_filter_hc; [intro; reflexivity | exact Hm] |].
  intro k. rewrite Hfa, pt_find_filter_hc by ((intro; reflexivity) || exact Hm).
  unfold merge_spec, ps_mem, pt_mem.
  destruct (pt_find k ps) as [[] |], (pt_find k m) as [s |]; reflexivity.
Qed.

Theorem tz_remove_pset_hc_eq : forall intern ps z,
  (forall x, intern x = x) ->
  wf_pset ps -> wf_tzone z ->
  tz_remove_pset_hc intern ps z = tz_filter_base (fun b => negb (ps_mem b ps)) z.
Proof.
  intros intern ps [[| l] o | m] Hintern Hps Hwf;
    unfold tz_remove_pset_hc, tz_filter_base, tz_filter_base_hc; try reflexivity.
  f_equal. destruct Hwf as [Hm _].
  unfold pt_diff_with_shape_hc.
  assert (Hres :
    wf_ptree (pt_generic_merge_hc intern (fun _ _ => None)
                (fun _ => Empty) (fun x => x) (fun _ _ _ => None) ps m) /\
    forall k,
      pt_find k (pt_generic_merge_hc intern (fun _ _ => None)
                   (fun _ => Empty) (fun x => x) (fun _ _ _ => None) ps m) =
      merge_spec (fun _ _ => None) (fun _ v => Some v) (fun _ _ _ => None)
        k (pt_find k ps) (pt_find k m)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros x _. split; [exact wf_pt_empty | intro k; destruct (pt_find k x); reflexivity].
    - intros x Hx. split; [exact Hx | intro k; destruct (pt_find k x); reflexivity]. }
  destruct Hres as [Hwa Hfa].
  apply wf_ptree_canonical; [exact Hwa | apply wf_pt_filter_hc; [intro; reflexivity | exact Hm] |].
  intro k. rewrite Hfa, pt_find_filter_hc by ((intro; reflexivity) || exact Hm).
  unfold merge_spec, ps_mem, pt_mem.
  destruct (pt_find k ps) as [[] |], (pt_find k m) as [s |]; reflexivity.
Qed.

Theorem tz_of_bases_hc_eq : forall intern env bases,
  (forall x, intern x = x) ->
  tz_of_bases_hc intern env bases = tz_of_bases env bases.
Proof.
  intros intern env bases Hintern. unfold tz_of_bases, tz_of_bases_hc.
  unfold z_of_bases, zone_to_tzone_hc. f_equal.
  pose proof (z_of_bases_wf env bases) as Hwf. unfold z_of_bases in Hwf.
  apply wf_zmap_iff in Hwf as [Hs Hf].
  assert (Hnd : NoDup (map fst (zob env bases))) by (apply sorted_keys_nodup_z; exact Hs).
  assert (Hl_p : forall b s, In (b, s) (zob env bases) -> 0 <= b /\ wf_itvs s /\ s <> IItvBot).
  { intros b s Hin. apply Hf. apply (am_find_In _ _ _ _ Hs). exact Hin. }
  destruct (zone_to_tzone_aux_spec intern (zob env bases) pt_empty Hintern wf_pt_empty Hnd
              (fun _ _ H => ltac:(discriminate)) Hl_p (fun _ _ => eq_refl)) as (Hwa & Hfa & _).
  destruct (zone_to_tzone_aux_spec (fun x => x) (zob env bases) pt_empty (fun _ => eq_refl) wf_pt_empty Hnd
              (fun _ _ H => ltac:(discriminate)) Hl_p (fun _ _ => eq_refl)) as (Hwb & Hfb & _).
  apply wf_ptree_canonical; [exact Hwa | exact Hwb |].
  intro k. rewrite Hfa, Hfb. reflexivity.
Qed.

Theorem tz_of_bases_wf : forall env bases, wf_tzone (tz_of_bases env bases).
Proof.
  intros env bases. unfold tz_of_bases, tz_of_bases_hc.
  apply zone_to_tzone_wf. apply z_of_bases_wf.
Qed.

Theorem tz_of_bases_iff : forall env bases b p,
  gamma_tzone (tz_of_bases env bases) b p <-> In b bases /\ 0 <= b /\ bit_in_base env b p.
Proof.
  intros env bases b p. unfold tz_of_bases, tz_of_bases_hc.
  rewrite zone_to_tzone_gamma by apply z_of_bases_wf.
  apply z_of_bases_iff.
Qed.

Theorem tz_of_bases_covering : forall env l b p sz,
  In b l -> 0 <= b ->
  size_from_validity (bi_validity (env b)) = Value sz ->
  0 <= p < sz ->
  gamma_tzone (tz_of_bases env l) b p.
Proof.
  intros env l b p sz Hin Hb Hsz Hp.
  unfold tz_of_bases, tz_of_bases_hc.
  rewrite zone_to_tzone_gamma by apply z_of_bases_wf.
  eapply z_of_bases_covering; eassumption.
Qed.
