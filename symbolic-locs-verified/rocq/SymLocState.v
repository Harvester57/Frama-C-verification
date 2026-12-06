(** * SymLocState: state and lattice operations of SymbolicLocs_core.

    Verified model of [Symbolic_locs.Memory] (Frama-C 34.0~beta):
    [empty] / [top], [find], [add_key], [remove_key], [remove_keys],
    zone invalidation [kill] ([fold_overwritten]), base invalidation
    ([gather_keys] over both reverse indexes), [join], [widen], [narrow],
    [is_included], and key pruning.  Every operation preserves [wf_state]
    and is sound for [gamma_state]. *)

From Stdlib Require Import ZArith List Bool Lia.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice.
From ModelVerified Require Import ModelTypes MemoryZone.
From SymbolicLocsVerified Require Import SymLocTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Top, lookup, removal, insertion                                *)
(** ========================================================================= *)

(** Missing keys are implicitly bound to top: the empty map is top. *)
Definition sl_top : sl_state := mk_sl_state [] [] [] [].

Definition sl_empty : sl_state := sl_top.

Definition sl_find (k : sym_expr) (s : sl_state) : option aval :=
  kfind k (sl_values s).

Theorem sl_top_wf : forall sc, wf_state sc sl_top.
Proof.
  intro sc. unfold wf_state, sl_top. simpl.
  split; [| split; [| split]]; intros; discriminate.
Qed.

Theorem sl_top_sound : forall st, gamma_state sl_top st.
Proof. intros st k v z H. simpl in H. discriminate. Qed.

Theorem sl_find_sound : forall s st k v,
  gamma_state s st -> wf_state 0 s \/ (exists z, kfind k (sl_zones s) = Some z) ->
  sl_find k s = Some v ->
  exists c, raw_eval st k = Some c /\ gamma_aval v c /\ nd st c.
Proof.
  intros s st k v Hg Hz Hf. unfold sl_find in Hf.
  assert (Hex : exists z, kfind k (sl_zones s) = Some z).
  { destruct Hz as [Hw | Hz]; [| exact Hz].
    destruct Hw as [W1 _]. destruct (W1 k v Hf) as (_ & _ & _ & Hz). exact Hz. }
  destruct Hex as [z Hzk]. exact (proj1 (Hg k v z Hf Hzk)).
Qed.

(** Inverse of [add_key] ([Memory.remove_key]). *)
Definition sl_remove_key (k : sym_expr) (s : sl_state) : sl_state :=
  mk_sl_state (kremove k (sl_values s)) (kremove k (sl_zones s))
    (bremove k (sl_deps s)) (bremove k (sl_syn s)).

Theorem sl_remove_key_wf : forall sc k0 s,
  wf_state sc s -> wf_state sc (sl_remove_key k0 s).
Proof.
  intros sc k0 s (W1 & W2 & W3 & W4). split; [| split; [| split]].
  - intros k v H. simpl in H. destruct (sym_expr_eq_dec k k0) as [He | Hne].
    + subst. rewrite kfind_remove_eq in H. discriminate.
    + rewrite kfind_remove_neq in H by exact Hne.
      destruct (W1 k v H) as (Ha & Hb & Hc & [z Hz]).
      split; [exact Ha |]. split; [exact Hb |]. split; [exact Hc |].
      exists z. simpl. rewrite kfind_remove_neq by exact Hne. exact Hz.
  - intros k z H. simpl in H. destruct (sym_expr_eq_dec k k0) as [He | Hne].
    + subst. rewrite kfind_remove_eq in H. discriminate.
    + rewrite kfind_remove_neq in H by exact Hne. exact (W2 k z H).
  - intros k v z b p Hv Hz Hg. simpl in *.
    destruct (sym_expr_eq_dec k k0) as [He | Hne].
    + subst. rewrite kfind_remove_eq in Hv. discriminate.
    + rewrite kfind_remove_neq in Hv by exact Hne.
      rewrite kfind_remove_neq in Hz by exact Hne.
      apply bfind_bremove. split; [exact (W3 k v z b p Hv Hz Hg) | exact Hne].
  - intros k v b Hv Hin. simpl in *.
    destruct (sym_expr_eq_dec k k0) as [He | Hne].
    + subst. rewrite kfind_remove_eq in Hv. discriminate.
    + rewrite kfind_remove_neq in Hv by exact Hne.
      apply bfind_bremove. split; [exact (W4 k v b Hv Hin) | exact Hne].
Qed.

Theorem sl_remove_key_sound : forall k0 s st,
  gamma_state s st -> gamma_state (sl_remove_key k0 s) st.
Proof.
  intros k0 s st Hg k v z Hv Hz. simpl in *.
  destruct (sym_expr_eq_dec k k0) as [He | Hne].
  - subst. rewrite kfind_remove_eq in Hv. discriminate.
  - rewrite kfind_remove_neq in Hv by exact Hne.
    rewrite kfind_remove_neq in Hz by exact Hne.
    exact (Hg k v z Hv Hz).
Qed.

Fixpoint sl_remove_keys (ks : list sym_expr) (s : sl_state) : sl_state :=
  match ks with
  | [] => s
  | k :: r => sl_remove_keys r (sl_remove_key k s)
  end.

Theorem sl_remove_keys_wf : forall sc ks s,
  wf_state sc s -> wf_state sc (sl_remove_keys ks s).
Proof.
  intros sc ks. induction ks as [| k r IH]; intros s Hw; simpl.
  - exact Hw.
  - apply IH. apply sl_remove_key_wf. exact Hw.
Qed.

Theorem sl_remove_keys_sound : forall ks s st,
  gamma_state s st -> gamma_state (sl_remove_keys ks s) st.
Proof.
  intros ks. induction ks as [| k r IH]; intros s st Hg; simpl.
  - exact Hg.
  - apply IH. apply sl_remove_key_sound. exact Hg.
Qed.

Lemma sl_remove_keys_values : forall ks s k,
  kfind k (sl_values (sl_remove_keys ks s)) =
  if kmem k ks then None else kfind k (sl_values s).
Proof.
  intros ks. induction ks as [| k0 r IH]; intros s k.
  - reflexivity.
  - cbn [sl_remove_keys]. rewrite IH.
    change (kmem k (k0 :: r)) with (sym_expr_eqb k k0 || kmem k r).
    destruct (kmem k r).
    + rewrite orb_true_r. reflexivity.
    + rewrite orb_false_r. destruct (sym_expr_eqb k k0) eqn:E0.
      * apply sym_expr_eqb_eq in E0. subst. simpl. apply kfind_remove_eq.
      * simpl. apply kfind_remove_neq. intro He. subst.
        rewrite sym_expr_eqb_refl in E0. discriminate.
Qed.

Lemma sl_remove_keys_zones : forall ks s k,
  kfind k (sl_zones (sl_remove_keys ks s)) =
  if kmem k ks then None else kfind k (sl_zones s).
Proof.
  intros ks. induction ks as [| k0 r IH]; intros s k.
  - reflexivity.
  - cbn [sl_remove_keys]. rewrite IH.
    change (kmem k (k0 :: r)) with (sym_expr_eqb k k0 || kmem k r).
    destruct (kmem k r).
    + rewrite orb_true_r. reflexivity.
    + rewrite orb_false_r. destruct (sym_expr_eqb k k0) eqn:E0.
      * apply sym_expr_eqb_eq in E0. subst. simpl. apply kfind_remove_eq.
      * simpl. apply kfind_remove_neq. intro He. subst.
        rewrite sym_expr_eqb_refl in E0. discriminate.
Qed.

(** [Memory.add_key]: bind [k] to value [v] with dependency zone [z], and
    register [k] in both reverse indexes.  Like Frama-C (which catches
    [Abstract_interp.Error_Top]), the state is unchanged when the bases of
    [v] or [z] cannot be enumerated.  Volatile keys are never stored. *)
Definition sl_add_key (k : sym_expr) (v : aval) (z : zone) (s : sl_state) : sl_state :=
  if expr_is_volatile k then s
  else
    match v, z with
    | CvalTypes.CVMap vm, ZMap zm =>
        mk_sl_state (kadd k v (sl_values s)) (kadd k z (sl_zones s))
          (badd_all (map fst zm) k (sl_deps s))
          (badd_all (key_vars k ++ map fst vm) k (sl_syn s))
    | _, _ => s
    end.

Theorem sl_add_key_wf : forall sc k0 v z s,
  wf_state sc s -> wf_aval sc v -> wf_zone z ->
  wf_state sc (sl_add_key k0 v z s).
Proof.
  intros sc k0 v z s Hw Hwv Hwz. unfold sl_add_key.
  destruct (expr_is_volatile k0) eqn:Ev; [exact Hw |].
  destruct v as [bs o | vm]; [exact Hw |].
  destruct z as [bs o | zm]; [exact Hw |].
  destruct Hw as (W1 & W2 & W3 & W4). split; [| split; [| split]].
  - intros k v' Hv. simpl in Hv. destruct (sym_expr_eq_dec k k0) as [He | Hne].
    + subst. rewrite kfind_add_eq in Hv. inversion Hv; subst.
      split; [exact Hwv |]. split; [reflexivity |]. split; [exact Ev |].
      exists (ZMap zm). simpl. apply kfind_add_eq.
    + rewrite kfind_add_neq in Hv by exact Hne.
      destruct (W1 k v' Hv) as (Ha & Hb & Hc & [z' Hz']).
      split; [exact Ha |]. split; [exact Hb |]. split; [exact Hc |].
      exists z'. simpl. rewrite kfind_add_neq by exact Hne. exact Hz'.
  - intros k z' Hz. simpl in Hz. destruct (sym_expr_eq_dec k k0) as [He | Hne].
    + subst. rewrite kfind_add_eq in Hz. inversion Hz; subst.
      split; [exact Hwz | reflexivity].
    + rewrite kfind_add_neq in Hz by exact Hne. exact (W2 k z' Hz).
  - intros k v' z' b p Hv Hz Hg. simpl in *.
    destruct (sym_expr_eq_dec k k0) as [He | Hne].
    + subst. rewrite kfind_add_eq in Hz. inversion Hz; subst z'.
      apply bfind_badd_all_same.
      exact (zone_base_list_sound (ZMap zm) b p Hwz eq_refl Hg).
    + rewrite kfind_add_neq in Hv by exact Hne.
      rewrite kfind_add_neq in Hz by exact Hne.
      apply bfind_badd_all_mono. exact (W3 k v' z' b p Hv Hz Hg).
  - intros k v' b Hv Hin. simpl in *.
    destruct (sym_expr_eq_dec k k0) as [He | Hne].
    + subst. rewrite kfind_add_eq in Hv. inversion Hv; subst v'.
      apply bfind_badd_all_same. exact Hin.
    + rewrite kfind_add_neq in Hv by exact Hne.
      apply bfind_badd_all_mono. exact (W4 k v' b Hv Hin).
Qed.

Theorem sl_add_key_sound : forall k0 v z s st,
  gamma_state s st -> key_valid st k0 v z ->
  gamma_state (sl_add_key k0 v z s) st.
Proof.
  intros k0 v z s st Hg Hk. unfold sl_add_key.
  destruct (expr_is_volatile k0); [exact Hg |].
  destruct v as [bs o | vm]; [exact Hg |].
  destruct z as [bs o | zm]; [exact Hg |].
  intros k v' z' Hv Hz. simpl in *.
  destruct (sym_expr_eq_dec k k0) as [He | Hne].
  - subst. rewrite kfind_add_eq in Hv. rewrite kfind_add_eq in Hz.
    inversion Hv; inversion Hz; subst. exact Hk.
  - rewrite kfind_add_neq in Hv by exact Hne.
    rewrite kfind_add_neq in Hz by exact Hne.
    exact (Hg k v' z' Hv Hz).
Qed.

(** ========================================================================= *)
(** Section 2: Invalidation by zone and by base                               *)
(** ========================================================================= *)

(** Keys possibly overwritten when [zw] is written
    ([Memory.fold_overwritten]): candidates come from [sl_deps] for the
    bases of [zw], and are kept when their zone intersects [zw]. *)
Definition sl_kill_candidates (zw : zone) (s : sl_state) : list sym_expr :=
  flat_map (fun b => bfind b (sl_deps s)) (zone_base_list zw).

Definition sl_overwritten (zw : zone) (s : sl_state) (k : sym_expr) : bool :=
  match kfind k (sl_zones s) with
  | Some z => z_intersects zw z
  | None => false
  end.

(** [Memory.kill]: remove every key overwritten by a write to [zw]; a zone
    whose bases cannot be enumerated yields top. *)
Definition sl_kill (zw : zone) (s : sl_state) : sl_state :=
  if is_zmap zw then
    sl_remove_keys (filter (sl_overwritten zw s) (sl_kill_candidates zw s)) s
  else sl_top.

Theorem sl_kill_wf : forall sc zw s, wf_state sc s -> wf_state sc (sl_kill zw s).
Proof.
  intros sc zw s Hw. unfold sl_kill. destruct (is_zmap zw).
  - apply sl_remove_keys_wf. exact Hw.
  - apply sl_top_wf.
Qed.

(** Soundness of zone invalidation for ANY concrete change confined to
    [zw] (assignment, partial or type-punned overwrite, havoc). *)
Theorem sl_kill_sound : forall sc zw s st st',
  wf_state sc s -> wf_zone zw ->
  gamma_state s st ->
  agree_outside zw st st' -> live_same st st' ->
  gamma_state (sl_kill zw s) st'.
Proof.
  intros sc zw s st st' (W1 & W2 & W3 & W4) Hwz Hg Ho Hl. unfold sl_kill.
  destruct (is_zmap zw) eqn:Ez; [| apply sl_top_sound].
  intros k v z Hv Hz.
  rewrite sl_remove_keys_values in Hv. rewrite sl_remove_keys_zones in Hz.
  destruct (kmem k (filter (sl_overwritten zw s) (sl_kill_candidates zw s))) eqn:Ek;
    [discriminate |].
  apply kmem_false in Ek.
  apply (key_valid_frame_zone st st' k v z zw);
    [exact (Hg k v z Hv Hz) | | exact Ho | exact Hl].
  intros b p Hzb Hwb. apply Ek. apply filter_In. split.
  - unfold sl_kill_candidates. apply in_flat_map. exists b. split.
    + exact (zone_base_list_sound zw b p Hwz Ez Hwb).
    + exact (W3 k v z b p Hv Hz Hzb).
  - unfold sl_overwritten. rewrite Hz.
    apply z_intersects_sound; [exact Hwz | exact (proj1 (W2 k z Hz)) |].
    exists b, p. split; assumption.
Qed.

(** Keys bound to a base of [D] in either reverse index
    ([Memory.gather_keys]). *)
Definition sl_gather_keys (D : list base_id) (s : sl_state) : list sym_expr :=
  flat_map (fun b => bfind b (sl_syn s) ++ bfind b (sl_deps s)) D.

Definition sl_gather_deps (D : list base_id) (s : sl_state) : list sym_expr :=
  flat_map (fun b => bfind b (sl_deps s)) D.

Definition sl_gather_syn (D : list base_id) (s : sl_state) : list sym_expr :=
  flat_map (fun b => bfind b (sl_syn s)) D.

(** Remove every key that depends on a base of [D], through its zone, its
    syntax, or the bases its value may point to. *)
Definition sl_remove_bases (D : list base_id) (s : sl_state) : sl_state :=
  sl_remove_keys (sl_gather_keys D s) s.

Theorem sl_remove_bases_wf : forall sc D s,
  wf_state sc s -> wf_state sc (sl_remove_bases D s).
Proof. intros sc D s Hw. apply sl_remove_keys_wf. exact Hw. Qed.

(** What is known of a key that survives [sl_remove_bases]. *)
Lemma sl_remove_bases_kept : forall sc D s k v z,
  wf_state sc s ->
  kfind k (sl_values (sl_remove_bases D s)) = Some v ->
  kfind k (sl_zones (sl_remove_bases D s)) = Some z ->
  kfind k (sl_values s) = Some v /\ kfind k (sl_zones s) = Some z /\
  (forall b p, In b D -> ~ gamma_zone z b p) /\
  (forall b, In b D -> ~ In b (key_vars k)) /\
  (forall b, In b D -> ~ In b (aval_base_list v)).
Proof.
  intros sc D s k v z (W1 & W2 & W3 & W4) Hv Hz. unfold sl_remove_bases in *.
  rewrite sl_remove_keys_values in Hv. rewrite sl_remove_keys_zones in Hz.
  destruct (kmem k (sl_gather_keys D s)) eqn:Ek; [discriminate |].
  apply kmem_false in Ek.
  split; [exact Hv |]. split; [exact Hz |]. split; [| split].
  - intros b p Hin Hzb. apply Ek. unfold sl_gather_keys. apply in_flat_map.
    exists b. split; [exact Hin |]. apply in_or_app. right.
    exact (W3 k v z b p Hv Hz Hzb).
  - intros b Hin Hkv. apply Ek. unfold sl_gather_keys. apply in_flat_map.
    exists b. split; [exact Hin |]. apply in_or_app. left.
    apply (W4 k v b Hv). apply in_or_app. left. exact Hkv.
  - intros b Hin Hbv. apply Ek. unfold sl_gather_keys. apply in_flat_map.
    exists b. split; [exact Hin |]. apply in_or_app. left.
    apply (W4 k v b Hv). apply in_or_app. right. exact Hbv.
Qed.

(** Soundness of base invalidation for ANY concrete change confined to the
    bases of [D]: cells, or liveness (scope exit, [free]). *)
Theorem sl_remove_bases_sound : forall sc D s st st',
  wf_state sc s ->
  gamma_state s st ->
  base_frame D st st' ->
  gamma_state (sl_remove_bases D s) st'.
Proof.
  intros sc D s st st' Hw Hg Hb k v z Hv Hz.
  destruct (sl_remove_bases_kept sc D s k v z Hw Hv Hz) as (Hv0 & Hz0 & Hzd & _ & Hvd).
  destruct Hw as (W1 & _).
  destruct (W1 k v Hv0) as (_ & Hc & _ & _).
  exact (key_valid_frame_bases st st' k v z D (Hg k v z Hv0 Hz0) Hc Hb Hzd Hvd).
Qed.

(** Removal through [sl_deps] only ([D.overwrite]): sound when liveness is
    unchanged. *)
Definition sl_remove_by_deps (D : list base_id) (s : sl_state) : sl_state :=
  sl_remove_keys (sl_gather_deps D s) s.

Theorem sl_remove_by_deps_wf : forall sc D s,
  wf_state sc s -> wf_state sc (sl_remove_by_deps D s).
Proof. intros sc D s Hw. apply sl_remove_keys_wf. exact Hw. Qed.

Theorem sl_remove_by_deps_sound : forall sc D s st st',
  wf_state sc s ->
  gamma_state s st ->
  base_frame D st st' -> live_same st st' ->
  gamma_state (sl_remove_by_deps D s) st'.
Proof.
  intros sc D s st st' (W1 & W2 & W3 & W4) Hg Hb Hl k v z Hv Hz.
  unfold sl_remove_by_deps in *.
  rewrite sl_remove_keys_values in Hv. rewrite sl_remove_keys_zones in Hz.
  destruct (kmem k (sl_gather_deps D s)) eqn:Ek; [discriminate |].
  apply kmem_false in Ek.
  destruct (Hg k v z Hv Hz) as [[c [He [Hgc Hn]]] Hf].
  assert (Ha : agree_on z st st').
  { intros b p Hzb. unfold cell.
    assert (Hnb : ~ In b D).
    { intro Hin. apply Ek. unfold sl_gather_deps. apply in_flat_map.
      exists b. split; [exact Hin | exact (W3 k v z b p Hv Hz Hzb)]. }
    destruct (Hb b Hnb) as [Hlb Hcell]. rewrite Hlb, Hcell. reflexivity. }
  split.
  - exists c. split; [rewrite (Hf st' Ha); exact He |].
    split; [exact Hgc | exact (nd_live_same st st' c Hl Hn)].
  - exact (footprint_transport z k st st' Hf Ha).
Qed.

(** Removal through [sl_syn] only ([Memory.remove_variables]). *)
Definition sl_remove_by_syn (D : list base_id) (s : sl_state) : sl_state :=
  sl_remove_keys (sl_gather_syn D s) s.

Theorem sl_remove_by_syn_wf : forall sc D s,
  wf_state sc s -> wf_state sc (sl_remove_by_syn D s).
Proof. intros sc D s Hw. apply sl_remove_keys_wf. exact Hw. Qed.

(** Key pruning: keep only the keys accepted by [keep]. *)
Definition sl_prune (keep : sym_expr -> bool) (s : sl_state) : sl_state :=
  sl_remove_keys (filter (fun k => negb (keep k)) (map fst (sl_values s))) s.

Theorem sl_prune_wf : forall sc keep s, wf_state sc s -> wf_state sc (sl_prune keep s).
Proof. intros sc keep s Hw. apply sl_remove_keys_wf. exact Hw. Qed.

Theorem sl_prune_sound : forall keep s st,
  gamma_state s st -> gamma_state (sl_prune keep s) st.
Proof. intros keep s st Hg. apply sl_remove_keys_sound. exact Hg. Qed.

Theorem sl_prune_keeps_only : forall keep s k v,
  kfind k (sl_values (sl_prune keep s)) = Some v -> keep k = true.
Proof.
  intros keep s k v H. unfold sl_prune in H. rewrite sl_remove_keys_values in H.
  destruct (kmem k (filter (fun k0 => negb (keep k0)) (map fst (sl_values s)))) eqn:Ek;
    [discriminate |].
  apply kmem_false in Ek. destruct (keep k) eqn:Ekeep; [reflexivity |].
  exfalso. apply Ek. apply filter_In. split.
  - apply in_map_iff. exists (k, v). split; [reflexivity | exact (kfind_In _ k v _ H)].
  - rewrite Ekeep. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: Lattice                                                        *)
(** ========================================================================= *)

(** Pointwise combination on the keys bound in both states; zones are
    joined and both reverse indexes are rebuilt.  A key whose combined
    value is not enumerable is dropped (implicitly top). *)
Fixpoint sl_combine_list (fv : aval -> aval -> aval) (s1 s2 : sl_state)
    (l : list (sym_expr * aval)) : sl_state :=
  match l with
  | [] => sl_top
  | e :: r =>
      let acc := sl_combine_list fv s1 s2 r in
      let k := fst e in
      match kfind k (sl_values s1), kfind k (sl_values s2),
            kfind k (sl_zones s1), kfind k (sl_zones s2) with
      | Some v1, Some v2, Some z1, Some z2 =>
          sl_add_key k (fv v1 v2) (z_join z1 z2) acc
      | _, _, _, _ => acc
      end
  end.

Definition sl_combine (fv : aval -> aval -> aval) (s1 s2 : sl_state) : sl_state :=
  sl_combine_list fv s1 s2 (sl_values s1).

Lemma sl_combine_list_wf : forall sc fv s1 s2 l,
  (forall v1 v2, wf_aval sc v1 -> wf_aval sc v2 -> wf_aval sc (fv v1 v2)) ->
  wf_state sc s1 -> wf_state sc s2 ->
  wf_state sc (sl_combine_list fv s1 s2 l).
Proof.
  intros sc fv s1 s2 l Hfv Hw1 Hw2. induction l as [| e r IH]; simpl.
  - apply sl_top_wf.
  - destruct (kfind (fst e) (sl_values s1)) as [v1 |] eqn:E1; [| exact IH].
    destruct (kfind (fst e) (sl_values s2)) as [v2 |] eqn:E2; [| exact IH].
    destruct (kfind (fst e) (sl_zones s1)) as [z1 |] eqn:E3; [| exact IH].
    destruct (kfind (fst e) (sl_zones s2)) as [z2 |] eqn:E4; [| exact IH].
    apply sl_add_key_wf; [exact IH | |].
    + apply Hfv.
      * exact (proj1 (proj1 Hw1 _ _ E1)).
      * exact (proj1 (proj1 Hw2 _ _ E2)).
    + apply z_join_wf.
      * exact (proj1 (proj1 (proj2 Hw1) _ _ E3)).
      * exact (proj1 (proj1 (proj2 Hw2) _ _ E4)).
Qed.

Lemma sl_combine_list_sound : forall sc fv s1 s2 l st,
  (forall v1 v2 c, wf_aval sc v1 -> wf_aval sc v2 ->
     gamma_aval v1 c \/ gamma_aval v2 c -> gamma_aval (fv v1 v2) c) ->
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st \/ gamma_state s2 st ->
  gamma_state (sl_combine_list fv s1 s2 l) st.
Proof.
  intros sc fv s1 s2 l st Hfv Hw1 Hw2 Hg. induction l as [| e r IH]; simpl.
  - apply sl_top_sound.
  - destruct (kfind (fst e) (sl_values s1)) as [v1 |] eqn:E1; [| exact IH].
    destruct (kfind (fst e) (sl_values s2)) as [v2 |] eqn:E2; [| exact IH].
    destruct (kfind (fst e) (sl_zones s1)) as [z1 |] eqn:E3; [| exact IH].
    destruct (kfind (fst e) (sl_zones s2)) as [z2 |] eqn:E4; [| exact IH].
    apply sl_add_key_sound; [exact IH |].
    pose proof (proj1 (proj1 Hw1 _ _ E1)) as Hwv1.
    pose proof (proj1 (proj1 Hw2 _ _ E2)) as Hwv2.
    pose proof (proj1 (proj1 (proj2 Hw1) _ _ E3)) as Hwz1.
    pose proof (proj1 (proj1 (proj2 Hw2) _ _ E4)) as Hwz2.
    destruct Hg as [Hg | Hg].
    + destruct (Hg _ _ _ E1 E3) as [[c [He [Hgc Hn]]] Hf]. split.
      * exists c. split; [exact He |]. split; [| exact Hn].
        apply Hfv; [exact Hwv1 | exact Hwv2 | left; exact Hgc].
      * apply (footprint_mono z1 (z_join z1 z2)); [| exact Hf].
        intros b p Hz. apply z_join_sound; [exact Hwz1 | exact Hwz2 | left; exact Hz].
    + destruct (Hg _ _ _ E2 E4) as [[c [He [Hgc Hn]]] Hf]. split.
      * exists c. split; [exact He |]. split; [| exact Hn].
        apply Hfv; [exact Hwv1 | exact Hwv2 | right; exact Hgc].
      * apply (footprint_mono z2 (z_join z1 z2)); [| exact Hf].
        intros b p Hz. apply z_join_sound; [exact Hwz1 | exact Hwz2 | right; exact Hz].
Qed.

(** [Memory.join]. *)
Definition sl_join (sc : Z) (s1 s2 : sl_state) : sl_state :=
  sl_combine (CvalLattice.cv_join sc) s1 s2.

Theorem sl_join_wf : forall sc s1 s2,
  wf_state sc s1 -> wf_state sc s2 -> wf_state sc (sl_join sc s1 s2).
Proof.
  intros sc s1 s2 H1 H2. unfold sl_join, sl_combine.
  apply sl_combine_list_wf; [| exact H1 | exact H2].
  intros v1 v2 Hv1 Hv2. apply CvalLattice.cv_join_wf; assumption.
Qed.

Theorem sl_join_sound_l : forall sc s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st -> gamma_state (sl_join sc s1 s2) st.
Proof.
  intros sc s1 s2 st H1 H2 Hg. unfold sl_join, sl_combine.
  apply (sl_combine_list_sound sc); [| exact H1 | exact H2 | left; exact Hg].
  intros v1 v2 c Hv1 Hv2 Hc. apply CvalLattice.cv_join_sound; assumption.
Qed.

Theorem sl_join_sound_r : forall sc s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s2 st -> gamma_state (sl_join sc s1 s2) st.
Proof.
  intros sc s1 s2 st H1 H2 Hg. unfold sl_join, sl_combine.
  apply (sl_combine_list_sound sc); [| exact H1 | exact H2 | right; exact Hg].
  intros v1 v2 c Hv1 Hv2 Hc. apply CvalLattice.cv_join_sound; assumption.
Qed.

(** [Memory.widen], with zones joined so that values and zones keep the
    same keys. *)
Definition sl_widen (sc : Z) (hints : list Z) (s1 s2 : sl_state) : sl_state :=
  sl_combine (CvalLattice.cv_widen sc hints) s1 s2.

Theorem sl_widen_wf : forall sc hints s1 s2,
  wf_state sc s1 -> wf_state sc s2 -> wf_state sc (sl_widen sc hints s1 s2).
Proof.
  intros sc hints s1 s2 H1 H2. unfold sl_widen, sl_combine.
  apply sl_combine_list_wf; [| exact H1 | exact H2].
  intros v1 v2 Hv1 Hv2. apply CvalLattice.cv_widen_wf; assumption.
Qed.

Theorem sl_widen_sound_l : forall sc hints s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st -> gamma_state (sl_widen sc hints s1 s2) st.
Proof.
  intros sc hints s1 s2 st H1 H2 Hg. unfold sl_widen, sl_combine.
  apply (sl_combine_list_sound sc); [| exact H1 | exact H2 | left; exact Hg].
  intros v1 v2 c Hv1 Hv2 Hc. apply CvalLattice.cv_widen_sound; assumption.
Qed.

Theorem sl_widen_sound_r : forall sc hints s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s2 st -> gamma_state (sl_widen sc hints s1 s2) st.
Proof.
  intros sc hints s1 s2 st H1 H2 Hg. unfold sl_widen, sl_combine.
  apply (sl_combine_list_sound sc); [| exact H1 | exact H2 | right; exact Hg].
  intros v1 v2 c Hv1 Hv2 Hc. apply CvalLattice.cv_widen_sound; assumption.
Qed.

(** [Memory.narrow] keeps its first argument. *)
Definition sl_narrow (s1 s2 : sl_state) : sl_state := s1.

Theorem sl_narrow_wf : forall sc s1 s2, wf_state sc s1 -> wf_state sc (sl_narrow s1 s2).
Proof. intros sc s1 s2 H. exact H. Qed.

Theorem sl_narrow_sound : forall s1 s2 st,
  gamma_state s1 st -> gamma_state s2 st -> gamma_state (sl_narrow s1 s2) st.
Proof. intros s1 s2 st H1 _. exact H1. Qed.

(** [Memory.is_included]: every key of [s2] is bound in [s1] to a smaller
    value with a smaller zone. *)
Definition sl_is_included (s1 s2 : sl_state) : bool :=
  forallb (fun e =>
    let k := fst e in
    match kfind k (sl_values s2), kfind k (sl_zones s2) with
    | Some v2, Some z2 =>
        match kfind k (sl_values s1), kfind k (sl_zones s1) with
        | Some v1, Some z1 => CvalLattice.cv_is_included v1 v2 && z_is_included z1 z2
        | _, _ => false
        end
    | _, _ => true
    end) (sl_values s2).

Theorem sl_is_included_sound : forall sc s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  sl_is_included s1 s2 = true ->
  gamma_state s1 st -> gamma_state s2 st.
Proof.
  intros sc s1 s2 st Hw1 Hw2 Hi Hg k v2 z2 Hv2 Hz2.
  unfold sl_is_included in Hi. rewrite forallb_forall in Hi.
  specialize (Hi (k, v2) (kfind_In _ k v2 _ Hv2)). simpl in Hi.
  rewrite Hv2, Hz2 in Hi.
  destruct (kfind k (sl_values s1)) as [v1 |] eqn:E1; [| discriminate].
  destruct (kfind k (sl_zones s1)) as [z1 |] eqn:E3; [| discriminate].
  apply andb_true_iff in Hi. destruct Hi as [Hiv Hiz].
  destruct (Hg k v1 z1 E1 E3) as [[c [He [Hgc Hn]]] Hf]. split.
  - exists c. split; [exact He |]. split; [| exact Hn].
    apply (CvalLattice.cv_is_included_sound sc v1 v2);
      [exact (proj1 (proj1 Hw1 _ _ E1)) | exact (proj1 (proj1 Hw2 _ _ Hv2)) | exact Hiv | exact Hgc].
  - apply (footprint_mono z1 z2); [| exact Hf].
    apply z_is_included_sound;
      [exact (proj1 (proj1 (proj2 Hw1) _ _ E3)) | exact (proj1 (proj1 (proj2 Hw2) _ _ Hz2)) | exact Hiz].
Qed.

Theorem sl_is_included_top : forall s, sl_is_included s sl_top = true.
Proof. intro s. reflexivity. Qed.

(** ========================================================================= *)
(** Section 4: Canonical form                                                 *)
(** ========================================================================= *)

Definition sl_sorted (s : sl_state) : Prop :=
  ksorted (sl_values s) /\ ksorted (sl_zones s).

Theorem sl_top_sorted : sl_sorted sl_top.
Proof. split; exact I. Qed.

Theorem sl_remove_key_sorted : forall k s, sl_sorted s -> sl_sorted (sl_remove_key k s).
Proof.
  intros k s [H1 H2]. split; simpl; apply kremove_sorted; assumption.
Qed.

Theorem sl_remove_keys_sorted : forall ks s, sl_sorted s -> sl_sorted (sl_remove_keys ks s).
Proof.
  intros ks. induction ks as [| k r IH]; intros s H; simpl.
  - exact H.
  - apply IH. apply sl_remove_key_sorted. exact H.
Qed.

Theorem sl_add_key_sorted : forall k v z s, sl_sorted s -> sl_sorted (sl_add_key k v z s).
Proof.
  intros k v z s [H1 H2]. unfold sl_add_key.
  destruct (expr_is_volatile k); [split; assumption |].
  destruct v as [bs o | vm]; [split; assumption |].
  destruct z as [bs o | zm]; [split; assumption |].
  split; simpl; apply kadd_sorted; assumption.
Qed.

Theorem sl_combine_sorted : forall fv s1 s2, sl_sorted (sl_combine fv s1 s2).
Proof.
  intros fv s1 s2. unfold sl_combine. induction (sl_values s1) as [| e r IH]; simpl.
  - exact sl_top_sorted.
  - destruct (kfind (fst e) (sl_values s1)); [| exact IH].
    destruct (kfind (fst e) (sl_values s2)); [| exact IH].
    destruct (kfind (fst e) (sl_zones s1)); [| exact IH].
    destruct (kfind (fst e) (sl_zones s2)); [| exact IH].
    apply sl_add_key_sorted. exact IH.
Qed.
