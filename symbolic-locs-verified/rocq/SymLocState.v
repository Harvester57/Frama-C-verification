(** * SymLocState: state and lattice operations of SymbolicLocs_core.

    Verified model of [Symbolic_locs.Memory] (Frama-C 34.0~beta) backed by
    canonical [HptmapVerified] Patricia trees with parametric weak hash-consing
    and O(1) subtree sharing hooks ([sl_hc_hooks]):
    [empty] / [top], [find], [add_key], [remove_key], [remove_keys],
    zone invalidation [kill] ([fold_overwritten]), base invalidation
    ([gather_keys] over both reverse indexes), [join], [widen], [narrow],
    [is_included], and key pruning.  Every operation preserves [wf_state]
    and is sound for [gamma_state]. *)

From Stdlib Require Import ZArith List Bool Lia.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice.
From ModelVerified Require Import ModelTypes MemoryZone.
From HptmapVerified Require Import HptTree HptTreeOps HptCombine HptPredicates.
From SymbolicLocsVerified Require Import SymLocTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Top, lookup, removal, insertion                                *)
(** ========================================================================= *)

(** Missing keys are implicitly bound to top: the empty Patricia map is top. *)
Definition sl_top : sl_state := mk_sl_state kempty kempty bempty bempty.

Definition sl_empty : sl_state := sl_top.

Definition sl_find (k : sym_expr) (s : sl_state) : option aval :=
  kfind k (sl_values s).

Theorem sl_top_wf : forall sc, wf_state sc sl_top.
Proof.
  intro sc. unfold wf_state, sl_top. simpl.
  split; [apply kempty_wf |].
  split; [apply kempty_wf |].
  split; [apply bempty_wf |].
  split; [apply bempty_wf |].
  split; [| split; [| split]];
    intros; unfold kfind, kempty in *; rewrite pt_find_empty in *; discriminate.
Qed.

Theorem sl_top_sound : forall st, gamma_state sl_top st.
Proof. intros st k v z H. simpl in H. unfold kfind, kempty in H. rewrite pt_find_empty in H. discriminate. Qed.

Theorem sl_find_sound : forall s st k v,
  gamma_state s st -> wf_state 0 s \/ (exists z, kfind k (sl_zones s) = Some z) ->
  sl_find k s = Some v ->
  exists c, raw_eval st k = Some c /\ gamma_aval v c /\ nd st c.
Proof.
  intros s st k v Hg Hz Hf. unfold sl_find in Hf.
  assert (Hex : exists z, kfind k (sl_zones s) = Some z).
  { destruct Hz as [Hw | Hz]; [| exact Hz].
    destruct Hw as (_ & _ & _ & _ & W1 & _).
    destruct (W1 k v Hf) as (_ & _ & _ & Hz). exact Hz. }
  destruct Hex as [z Hzk]. exact (proj1 (Hg k v z Hf Hzk)).
Qed.

(** Inverse of [add_key] ([Memory.remove_key]): removes [k] from [sl_values]
    and [sl_zones] in O(log N) and removes [k] from the indexed bases in
    [sl_deps] and [sl_syn] in O(|bases(k)| log N), preserving O(1) subtree
    sharing across all untouched keys and bases. *)
Definition sl_remove_key_hc (h : sl_hc_hooks) (k : sym_expr) (s : sl_state) : sl_state :=
  let ov := kfind k (sl_values s) in
  let oz := kfind k (sl_zones s) in
  match ov, oz with
  | None, None => s
  | _, _ =>
      let b_deps := match oz with Some z => zone_base_list z | None => [] end in
      let b_syn := match ov with Some v => key_vars k ++ aval_base_list v | None => [] end in
      mk_sl_state
        (kremove_hc (slhc_intern_val h) k (sl_values s))
        (kremove_hc (slhc_intern_zone h) k (sl_zones s))
        (bremove_bases_hc (slhc_intern_bmap h) b_deps k (sl_deps s))
        (bremove_bases_hc (slhc_intern_bmap h) b_syn k (sl_syn s))
  end.

Definition sl_remove_key (k : sym_expr) (s : sl_state) : sl_state :=
  sl_remove_key_hc sl_hc_default k s.

Lemma sl_remove_key_hc_values : forall h sc k0 s k,
  wf_sl_hc_hooks h -> wf_state sc s ->
  kfind k (sl_values (sl_remove_key_hc h k0 s)) =
  if sym_expr_eqb k k0 then None else kfind k (sl_values s).
Proof.
  intros h sc k0 s k (Hiv & _ & _ & Hiz & _ & _ & Hib & _ & _) (Hkv & Hkz & Hbd & Hbs & _).
  unfold sl_remove_key_hc.
  destruct (kfind k0 (sl_values s)) as [v0 |] eqn:Ev0;
  destruct (kfind k0 (sl_zones s)) as [z0 |] eqn:Ez0.
  - simpl. destruct (sym_expr_eqb k k0) eqn:Ee.
    + apply sym_expr_eqb_eq in Ee. subst k. apply kfind_remove_hc_eq; assumption.
    + apply kfind_remove_hc_neq; [exact Hiv | exact Hkv |].
      intro He. subst k. rewrite sym_expr_eqb_refl in Ee. discriminate.
  - simpl. destruct (sym_expr_eqb k k0) eqn:Ee.
    + apply sym_expr_eqb_eq in Ee. subst k. apply kfind_remove_hc_eq; assumption.
    + apply kfind_remove_hc_neq; [exact Hiv | exact Hkv |].
      intro He. subst k. rewrite sym_expr_eqb_refl in Ee. discriminate.
  - simpl. destruct (sym_expr_eqb k k0) eqn:Ee.
    + apply sym_expr_eqb_eq in Ee. subst k. apply kfind_remove_hc_eq; assumption.
    + apply kfind_remove_hc_neq; [exact Hiv | exact Hkv |].
      intro He. subst k. rewrite sym_expr_eqb_refl in Ee. discriminate.
  - destruct (sym_expr_eqb k k0) eqn:Ee; [apply sym_expr_eqb_eq in Ee; subst k; exact Ev0 | reflexivity].
Qed.

Lemma sl_remove_key_hc_zones : forall h sc k0 s k,
  wf_sl_hc_hooks h -> wf_state sc s ->
  kfind k (sl_zones (sl_remove_key_hc h k0 s)) =
  if sym_expr_eqb k k0 then None else kfind k (sl_zones s).
Proof.
  intros h sc k0 s k (Hiv & _ & _ & Hiz & _ & _ & Hib & _ & _) (Hkv & Hkz & Hbd & Hbs & _).
  unfold sl_remove_key_hc.
  destruct (kfind k0 (sl_values s)) as [v0 |] eqn:Ev0;
  destruct (kfind k0 (sl_zones s)) as [z0 |] eqn:Ez0.
  - simpl. destruct (sym_expr_eqb k k0) eqn:Ee.
    + apply sym_expr_eqb_eq in Ee. subst k. apply kfind_remove_hc_eq; assumption.
    + apply kfind_remove_hc_neq; [exact Hiz | exact Hkz |].
      intro He. subst k. rewrite sym_expr_eqb_refl in Ee. discriminate.
  - simpl. destruct (sym_expr_eqb k k0) eqn:Ee.
    + apply sym_expr_eqb_eq in Ee. subst k. apply kfind_remove_hc_eq; assumption.
    + apply kfind_remove_hc_neq; [exact Hiz | exact Hkz |].
      intro He. subst k. rewrite sym_expr_eqb_refl in Ee. discriminate.
  - simpl. destruct (sym_expr_eqb k k0) eqn:Ee.
    + apply sym_expr_eqb_eq in Ee. subst k. apply kfind_remove_hc_eq; assumption.
    + apply kfind_remove_hc_neq; [exact Hiz | exact Hkz |].
      intro He. subst k. rewrite sym_expr_eqb_refl in Ee. discriminate.
  - destruct (sym_expr_eqb k k0) eqn:Ee; [apply sym_expr_eqb_eq in Ee; subst k; exact Ez0 | reflexivity].
Qed.

Theorem sl_remove_key_hc_wf : forall h sc k0 s,
  wf_sl_hc_hooks h -> wf_state sc s -> wf_state sc (sl_remove_key_hc h k0 s).
Proof.
  intros h sc k0 s Hh Hw.
  pose proof Hh as Hh'.
  destruct Hh as (Hiv & Hfv & Hvv & Hiz & Hfz & Hvz & Hib & Hfb & Hvb).
  pose proof Hw as Hw'.
  destruct Hw as (Hkv & Hkz & Hbd & Hbs & W1 & W2 & W3 & W4).
  unfold sl_remove_key_hc.
  destruct (kfind k0 (sl_values s)) as [v0 |] eqn:Ev0;
  destruct (kfind k0 (sl_zones s)) as [z0 |] eqn:Ez0;
  try exact Hw';
  (split; [apply kremove_hc_wf; assumption |];
   split; [apply kremove_hc_wf; assumption |];
   split; [apply bremove_bases_hc_wf; assumption |];
   split; [apply bremove_bases_hc_wf; assumption |];
   split; [| split; [| split]];
   [ intros k v H; simpl in H;
     destruct (sym_expr_eq_dec k k0) as [He | Hne];
     [ subst; rewrite kfind_remove_hc_eq in H by assumption; discriminate
     | rewrite kfind_remove_hc_neq in H by assumption;
       destruct (W1 k v H) as (Ha & Hb & Hc & [z Hz]);
       split; [exact Ha |]; split; [exact Hb |]; split; [exact Hc |];
       exists z; simpl; rewrite kfind_remove_hc_neq by assumption; exact Hz ]
   | intros k z H; simpl in H;
     destruct (sym_expr_eq_dec k k0) as [He | Hne];
     [ subst; rewrite kfind_remove_hc_eq in H by assumption; discriminate
     | rewrite kfind_remove_hc_neq in H by assumption; exact (W2 k z H) ]
   | intros k v z b p Hv Hz Hg; simpl in Hv, Hz;
     destruct (sym_expr_eq_dec k k0) as [He | Hne];
     [ subst; rewrite kfind_remove_hc_eq in Hv by assumption; discriminate
     | rewrite kfind_remove_hc_neq in Hv by assumption;
       rewrite kfind_remove_hc_neq in Hz by assumption;
       cbn [sl_deps];
       apply (proj2 (bfind_bremove_bases_hc_neq _ _ _ _ _ _ Hib Hbd Hne));
       exact (W3 k v z b p Hv Hz Hg) ]
   | intros k v b Hv Hin; simpl in Hv;
     destruct (sym_expr_eq_dec k k0) as [He | Hne];
     [ subst; rewrite kfind_remove_hc_eq in Hv by assumption; discriminate
     | rewrite kfind_remove_hc_neq in Hv by assumption;
       cbn [sl_syn];
       apply (proj2 (bfind_bremove_bases_hc_neq _ _ _ _ _ _ Hib Hbs Hne));
       exact (W4 k v b Hv Hin) ] ]).
Qed.

Theorem sl_remove_key_wf : forall sc k0 s,
  wf_state sc s -> wf_state sc (sl_remove_key k0 s).
Proof.
  intros sc k0 s Hw. exact (sl_remove_key_hc_wf sl_hc_default sc k0 s sl_hc_default_wf Hw).
Qed.

Theorem sl_remove_key_hc_sound : forall h k0 s st,
  wf_sl_hc_hooks h -> wf_kmap (sl_values s) -> wf_kmap (sl_zones s) ->
  gamma_state s st -> gamma_state (sl_remove_key_hc h k0 s) st.
Proof.
  intros h k0 s st (Hiv & _ & _ & Hiz & _) Hkv Hkz Hg k v z Hv Hz.
  unfold sl_remove_key_hc in Hv, Hz.
  destruct (kfind k0 (sl_values s)) as [v0 |] eqn:Ev0;
  destruct (kfind k0 (sl_zones s)) as [z0 |] eqn:Ez0;
  try exact (Hg k v z Hv Hz);
  simpl in Hv, Hz;
  destruct (sym_expr_eq_dec k k0) as [He | Hne];
  try (subst; rewrite kfind_remove_hc_eq in Hv by assumption; discriminate);
  rewrite kfind_remove_hc_neq in Hv by assumption;
  rewrite kfind_remove_hc_neq in Hz by assumption;
  exact (Hg k v z Hv Hz).
Qed.

Theorem sl_remove_key_sound : forall k0 s st,
  wf_kmap (sl_values s) -> wf_kmap (sl_zones s) ->
  gamma_state s st -> gamma_state (sl_remove_key k0 s) st.
Proof.
  intros k0 s st Hkv Hkz Hg.
  exact (sl_remove_key_hc_sound sl_hc_default k0 s st sl_hc_default_wf Hkv Hkz Hg).
Qed.

Fixpoint sl_remove_keys_hc (h : sl_hc_hooks) (ks : list sym_expr) (s : sl_state) : sl_state :=
  match ks with
  | [] => s
  | k :: r => sl_remove_keys_hc h r (sl_remove_key_hc h k s)
  end.

Definition sl_remove_keys (ks : list sym_expr) (s : sl_state) : sl_state :=
  sl_remove_keys_hc sl_hc_default ks s.

Theorem sl_remove_keys_hc_wf : forall h sc ks s,
  wf_sl_hc_hooks h -> wf_state sc s -> wf_state sc (sl_remove_keys_hc h ks s).
Proof.
  intros h sc ks. induction ks as [| k r IH]; intros s Hh Hw; simpl.
  - exact Hw.
  - apply IH; [exact Hh | apply sl_remove_key_hc_wf; assumption].
Qed.

Theorem sl_remove_keys_wf : forall sc ks s,
  wf_state sc s -> wf_state sc (sl_remove_keys ks s).
Proof.
  intros sc ks s Hw. exact (sl_remove_keys_hc_wf sl_hc_default sc ks s sl_hc_default_wf Hw).
Qed.

Theorem sl_remove_keys_hc_sound : forall h sc ks s st,
  wf_sl_hc_hooks h -> wf_state sc s ->
  gamma_state s st -> gamma_state (sl_remove_keys_hc h ks s) st.
Proof.
  intros h sc ks. induction ks as [| k r IH]; intros s st Hh Hw Hg; simpl.
  - exact Hg.
  - apply (IH (sl_remove_key_hc h k s) st Hh (sl_remove_key_hc_wf h sc k s Hh Hw)).
    destruct Hw as (Hkv & Hkz & _).
    apply sl_remove_key_hc_sound; assumption.
Qed.

Theorem sl_remove_keys_sound : forall sc ks s st,
  wf_state sc s ->
  gamma_state s st -> gamma_state (sl_remove_keys ks s) st.
Proof.
  intros sc ks s st Hw Hg.
  exact (sl_remove_keys_hc_sound sl_hc_default sc ks s st sl_hc_default_wf Hw Hg).
Qed.

Lemma sl_remove_keys_hc_values : forall h sc ks s k,
  wf_sl_hc_hooks h -> wf_state sc s ->
  kfind k (sl_values (sl_remove_keys_hc h ks s)) =
  if kmem k ks then None else kfind k (sl_values s).
Proof.
  intros h sc ks. induction ks as [| k0 r IH]; intros s k Hh Hw.
  - reflexivity.
  - cbn [sl_remove_keys_hc].
    rewrite (IH _ k Hh (sl_remove_key_hc_wf h sc k0 s Hh Hw)).
    change (kmem k (k0 :: r)) with (sym_expr_eqb k k0 || kmem k r).
    destruct (kmem k r).
    + rewrite orb_true_r. reflexivity.
    + rewrite orb_false_r. apply (sl_remove_key_hc_values h sc k0 s k Hh Hw).
Qed.

Lemma sl_remove_keys_hc_zones : forall h sc ks s k,
  wf_sl_hc_hooks h -> wf_state sc s ->
  kfind k (sl_zones (sl_remove_keys_hc h ks s)) =
  if kmem k ks then None else kfind k (sl_zones s).
Proof.
  intros h sc ks. induction ks as [| k0 r IH]; intros s k Hh Hw.
  - reflexivity.
  - cbn [sl_remove_keys_hc].
    rewrite (IH _ k Hh (sl_remove_key_hc_wf h sc k0 s Hh Hw)).
    change (kmem k (k0 :: r)) with (sym_expr_eqb k k0 || kmem k r).
    destruct (kmem k r).
    + rewrite orb_true_r. reflexivity.
    + rewrite orb_false_r. apply (sl_remove_key_hc_zones h sc k0 s k Hh Hw).
Qed.

Lemma sl_remove_keys_values : forall sc ks s k,
  wf_state sc s ->
  kfind k (sl_values (sl_remove_keys ks s)) =
  if kmem k ks then None else kfind k (sl_values s).
Proof. intros sc ks s k Hw. exact (sl_remove_keys_hc_values sl_hc_default sc ks s k sl_hc_default_wf Hw). Qed.

Lemma sl_remove_keys_zones : forall sc ks s k,
  wf_state sc s ->
  kfind k (sl_zones (sl_remove_keys ks s)) =
  if kmem k ks then None else kfind k (sl_zones s).
Proof. intros sc ks s k Hw. exact (sl_remove_keys_hc_zones sl_hc_default sc ks s k sl_hc_default_wf Hw). Qed.

(** [Memory.add_key]: bind [k] to value [v] with dependency zone [z], and
    register [k] in both reverse indexes.  Like Frama-C (which catches
    [Abstract_interp.Error_Top]), the state is unchanged when the bases of
    [v] or [z] cannot be enumerated.  Volatile keys are never stored. *)
Definition sl_add_key_hc (h : sl_hc_hooks) (k : sym_expr) (v : aval) (z : zone)
    (s : sl_state) : sl_state :=
  if expr_is_volatile k then s
  else
    match v, z with
    | CvalTypes.CVMap vm, ZMap zm =>
        mk_sl_state
          (kadd_hc (slhc_intern_val h) k v (sl_values s))
          (kadd_hc (slhc_intern_zone h) k z (sl_zones s))
          (badd_all_hc (slhc_intern_bmap h) (map fst zm) k (sl_deps s))
          (badd_all_hc (slhc_intern_bmap h) (key_vars k ++ map fst vm) k (sl_syn s))
    | _, _ => s
    end.

Definition sl_add_key (k : sym_expr) (v : aval) (z : zone) (s : sl_state) : sl_state :=
  sl_add_key_hc sl_hc_default k v z s.

Theorem sl_add_key_hc_wf : forall h sc k0 v z s,
  wf_sl_hc_hooks h -> wf_state sc s -> wf_aval sc v -> wf_zone z ->
  wf_state sc (sl_add_key_hc h k0 v z s).
Proof.
  intros h sc k0 v z s (Hiv & _ & _ & Hiz & _ & _ & Hib & _ & _) Hw Hwv Hwz.
  unfold sl_add_key_hc.
  destruct (expr_is_volatile k0) eqn:Ev; [exact Hw |].
  destruct v as [bs o | vm]; [exact Hw |].
  destruct z as [bs o | zm]; [exact Hw |].
  destruct Hw as (Hkv & Hkz & Hbd & Hbs & W1 & W2 & W3 & W4).
  split; [apply kadd_hc_wf; assumption |].
  split; [apply kadd_hc_wf; assumption |].
  split; [apply badd_all_hc_wf; assumption |].
  split; [apply badd_all_hc_wf; assumption |].
  split; [| split; [| split]].
  - intros k v' Hv. simpl in Hv. destruct (sym_expr_eq_dec k k0) as [He | Hne].
    + subst. rewrite kfind_add_hc_eq in Hv by assumption. inversion Hv; subst.
      split; [exact Hwv |]. split; [reflexivity |]. split; [exact Ev |].
      exists (ZMap zm). simpl. apply kfind_add_hc_eq; assumption.
    + rewrite kfind_add_hc_neq in Hv by assumption.
      destruct (W1 k v' Hv) as (Ha & Hb & Hc & [z' Hz']).
      split; [exact Ha |]. split; [exact Hb |]. split; [exact Hc |].
      exists z'. simpl. rewrite kfind_add_hc_neq by assumption. exact Hz'.
  - intros k z' Hz. simpl in Hz. destruct (sym_expr_eq_dec k k0) as [He | Hne].
    + subst. rewrite kfind_add_hc_eq in Hz by assumption. inversion Hz; subst.
      split; [exact Hwz | reflexivity].
    + rewrite kfind_add_hc_neq in Hz by assumption. exact (W2 k z' Hz).
  - intros k v' z' b p Hv Hz Hg. simpl in *.
    destruct (sym_expr_eq_dec k k0) as [He | Hne].
    + subst. rewrite kfind_add_hc_eq in Hz by assumption. inversion Hz; subst z'.
      apply bfind_badd_all_hc_same; [exact Hib | exact Hbd |].
      exact (zone_base_list_sound (ZMap zm) b p Hwz eq_refl Hg).
    + rewrite kfind_add_hc_neq in Hv by assumption.
      rewrite kfind_add_hc_neq in Hz by assumption.
      apply bfind_badd_all_hc_mono; [exact Hib | exact Hbd | exact (W3 k v' z' b p Hv Hz Hg)].
  - intros k v' b Hv Hin. simpl in *.
    destruct (sym_expr_eq_dec k k0) as [He | Hne].
    + subst. rewrite kfind_add_hc_eq in Hv by assumption. inversion Hv; subst v'.
      apply bfind_badd_all_hc_same; [exact Hib | exact Hbs | exact Hin].
    + rewrite kfind_add_hc_neq in Hv by assumption.
      apply bfind_badd_all_hc_mono; [exact Hib | exact Hbs | exact (W4 k v' b Hv Hin)].
Qed.

Theorem sl_add_key_wf : forall sc k0 v z s,
  wf_state sc s -> wf_aval sc v -> wf_zone z ->
  wf_state sc (sl_add_key k0 v z s).
Proof.
  intros sc k0 v z s. exact (sl_add_key_hc_wf sl_hc_default sc k0 v z s sl_hc_default_wf).
Qed.

Theorem sl_add_key_hc_sound : forall h k0 v z s st,
  wf_sl_hc_hooks h -> wf_kmap (sl_values s) -> wf_kmap (sl_zones s) ->
  gamma_state s st -> key_valid st k0 v z ->
  gamma_state (sl_add_key_hc h k0 v z s) st.
Proof.
  intros h k0 v z s st (Hiv & _ & _ & Hiz & _) Hkv Hkz Hg Hk.
  unfold sl_add_key_hc.
  destruct (expr_is_volatile k0); [exact Hg |].
  destruct v as [bs o | vm]; [exact Hg |].
  destruct z as [bs o | zm]; [exact Hg |].
  intros k v' z' Hv Hz. simpl in *.
  destruct (sym_expr_eq_dec k k0) as [He | Hne].
  - subst. rewrite kfind_add_hc_eq in Hv by assumption.
    rewrite kfind_add_hc_eq in Hz by assumption.
    inversion Hv; inversion Hz; subst. exact Hk.
  - rewrite kfind_add_hc_neq in Hv by assumption.
    rewrite kfind_add_hc_neq in Hz by assumption.
    exact (Hg k v' z' Hv Hz).
Qed.

Theorem sl_add_key_sound : forall k0 v z s st,
  wf_kmap (sl_values s) -> wf_kmap (sl_zones s) ->
  gamma_state s st -> key_valid st k0 v z ->
  gamma_state (sl_add_key k0 v z s) st.
Proof.
  intros k0 v z s st Hkv Hkz Hg Hk.
  exact (sl_add_key_hc_sound sl_hc_default k0 v z s st sl_hc_default_wf Hkv Hkz Hg Hk).
Qed.

(** ========================================================================= *)
(** Section 2: Invalidation by zone and by base                               *)
(** ========================================================================= *)

Definition sl_kill_candidates (zw : zone) (s : sl_state) : list sym_expr :=
  flat_map (fun b => bfind b (sl_deps s)) (zone_base_list zw).

Definition sl_overwritten (zw : zone) (s : sl_state) (k : sym_expr) : bool :=
  match kfind k (sl_zones s) with
  | Some z => z_intersects zw z
  | None => false
  end.

Definition sl_kill_hc (h : sl_hc_hooks) (zw : zone) (s : sl_state) : sl_state :=
  if is_zmap zw then
    sl_remove_keys_hc h (filter (sl_overwritten zw s) (sl_kill_candidates zw s)) s
  else sl_top.

Definition sl_kill (zw : zone) (s : sl_state) : sl_state :=
  sl_kill_hc sl_hc_default zw s.

Theorem sl_kill_hc_wf : forall h sc zw s,
  wf_sl_hc_hooks h -> wf_state sc s -> wf_state sc (sl_kill_hc h zw s).
Proof.
  intros h sc zw s Hh Hw. unfold sl_kill_hc. destruct (is_zmap zw).
  - apply sl_remove_keys_hc_wf; assumption.
  - apply sl_top_wf.
Qed.

Theorem sl_kill_wf : forall sc zw s, wf_state sc s -> wf_state sc (sl_kill zw s).
Proof. intros sc zw s Hw. exact (sl_kill_hc_wf sl_hc_default sc zw s sl_hc_default_wf Hw). Qed.

Theorem sl_kill_hc_sound : forall h sc zw s st st',
  wf_sl_hc_hooks h -> wf_state sc s -> wf_zone zw ->
  gamma_state s st ->
  agree_outside zw st st' -> live_same st st' ->
  gamma_state (sl_kill_hc h zw s) st'.
Proof.
  intros h sc zw s st st' Hh Hw Hwz Hg Ho Hl.
  pose proof Hw as Hw'.
  destruct Hw as (Hkv & Hkz & Hbd & Hbs & W1 & W2 & W3 & W4).
  unfold sl_kill_hc.
  destruct (is_zmap zw) eqn:Ez; [| apply sl_top_sound].
  intros k v z Hv Hz.
  rewrite (sl_remove_keys_hc_values h sc _ s k Hh Hw') in Hv.
  rewrite (sl_remove_keys_hc_zones h sc _ s k Hh Hw') in Hz.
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

Theorem sl_kill_sound : forall sc zw s st st',
  wf_state sc s -> wf_zone zw ->
  gamma_state s st ->
  agree_outside zw st st' -> live_same st st' ->
  gamma_state (sl_kill zw s) st'.
Proof.
  intros sc zw s st st'. exact (sl_kill_hc_sound sl_hc_default sc zw s st st' sl_hc_default_wf).
Qed.

Definition sl_gather_keys (D : list base_id) (s : sl_state) : list sym_expr :=
  flat_map (fun b => bfind b (sl_syn s) ++ bfind b (sl_deps s)) D.

Definition sl_gather_deps (D : list base_id) (s : sl_state) : list sym_expr :=
  flat_map (fun b => bfind b (sl_deps s)) D.

Definition sl_gather_syn (D : list base_id) (s : sl_state) : list sym_expr :=
  flat_map (fun b => bfind b (sl_syn s)) D.

Definition sl_remove_bases_hc (h : sl_hc_hooks) (D : list base_id) (s : sl_state) : sl_state :=
  sl_remove_keys_hc h (sl_gather_keys D s) s.

Definition sl_remove_bases (D : list base_id) (s : sl_state) : sl_state :=
  sl_remove_bases_hc sl_hc_default D s.

Theorem sl_remove_bases_hc_wf : forall h sc D s,
  wf_sl_hc_hooks h -> wf_state sc s -> wf_state sc (sl_remove_bases_hc h D s).
Proof. intros h sc D s Hh Hw. apply sl_remove_keys_hc_wf; assumption. Qed.

Theorem sl_remove_bases_wf : forall sc D s,
  wf_state sc s -> wf_state sc (sl_remove_bases D s).
Proof. intros sc D s Hw. exact (sl_remove_bases_hc_wf sl_hc_default sc D s sl_hc_default_wf Hw). Qed.

Lemma sl_remove_bases_hc_kept : forall h sc D s k v z,
  wf_sl_hc_hooks h -> wf_state sc s ->
  kfind k (sl_values (sl_remove_bases_hc h D s)) = Some v ->
  kfind k (sl_zones (sl_remove_bases_hc h D s)) = Some z ->
  kfind k (sl_values s) = Some v /\ kfind k (sl_zones s) = Some z /\
  (forall b p, In b D -> ~ gamma_zone z b p) /\
  (forall b, In b D -> ~ In b (key_vars k)) /\
  (forall b, In b D -> ~ In b (aval_base_list v)).
Proof.
  intros h sc D s k v z Hh Hw Hv Hz.
  pose proof Hw as Hw'.
  destruct Hw as (Hkv & Hkz & Hbd & Hbs & W1 & W2 & W3 & W4).
  unfold sl_remove_bases_hc in *.
  rewrite (sl_remove_keys_hc_values h sc _ s k Hh Hw') in Hv.
  rewrite (sl_remove_keys_hc_zones h sc _ s k Hh Hw') in Hz.
  destruct (kmem k (sl_gather_keys D s)) eqn:Ek; [discriminate |].
  apply kmem_false in Ek.
  split; [exact Hv |]. split; [exact Hz |]. split; [| split].
  - intros b p Hin Hzb. apply Ek. unfold sl_gather_keys. apply in_flat_map.
    exists b. split; [exact Hin |]. apply in_or_app. right.
    exact (W3 k v z b p Hv Hz Hzb).
  - intros b Hin Hkv'. apply Ek. unfold sl_gather_keys. apply in_flat_map.
    exists b. split; [exact Hin |]. apply in_or_app. left.
    apply (W4 k v b Hv). apply in_or_app. left. exact Hkv'.
  - intros b Hin Hbv. apply Ek. unfold sl_gather_keys. apply in_flat_map.
    exists b. split; [exact Hin |]. apply in_or_app. left.
    apply (W4 k v b Hv). apply in_or_app. right. exact Hbv.
Qed.

Lemma sl_remove_bases_kept : forall sc D s k v z,
  wf_state sc s ->
  kfind k (sl_values (sl_remove_bases D s)) = Some v ->
  kfind k (sl_zones (sl_remove_bases D s)) = Some z ->
  kfind k (sl_values s) = Some v /\ kfind k (sl_zones s) = Some z /\
  (forall b p, In b D -> ~ gamma_zone z b p) /\
  (forall b, In b D -> ~ In b (key_vars k)) /\
  (forall b, In b D -> ~ In b (aval_base_list v)).
Proof.
  intros sc D s k v z. exact (sl_remove_bases_hc_kept sl_hc_default sc D s k v z sl_hc_default_wf).
Qed.

Theorem sl_remove_bases_hc_sound : forall h sc D s st st',
  wf_sl_hc_hooks h -> wf_state sc s ->
  gamma_state s st ->
  base_frame D st st' ->
  gamma_state (sl_remove_bases_hc h D s) st'.
Proof.
  intros h sc D s st st' Hh Hw Hg Hb k v z Hv Hz.
  destruct (sl_remove_bases_hc_kept h sc D s k v z Hh Hw Hv Hz) as (Hv0 & Hz0 & Hzd & _ & Hvd).
  destruct Hw as (_ & _ & _ & _ & W1 & _).
  destruct (W1 k v Hv0) as (_ & Hc & _ & _).
  exact (key_valid_frame_bases st st' k v z D (Hg k v z Hv0 Hz0) Hc Hb Hzd Hvd).
Qed.

Theorem sl_remove_bases_sound : forall sc D s st st',
  wf_state sc s ->
  gamma_state s st ->
  base_frame D st st' ->
  gamma_state (sl_remove_bases D s) st'.
Proof.
  intros sc D s st st'. exact (sl_remove_bases_hc_sound sl_hc_default sc D s st st' sl_hc_default_wf).
Qed.

Definition sl_remove_by_deps_hc (h : sl_hc_hooks) (D : list base_id) (s : sl_state) : sl_state :=
  sl_remove_keys_hc h (sl_gather_deps D s) s.

Definition sl_remove_by_deps (D : list base_id) (s : sl_state) : sl_state :=
  sl_remove_by_deps_hc sl_hc_default D s.

Theorem sl_remove_by_deps_hc_wf : forall h sc D s,
  wf_sl_hc_hooks h -> wf_state sc s -> wf_state sc (sl_remove_by_deps_hc h D s).
Proof. intros h sc D s Hh Hw. apply sl_remove_keys_hc_wf; assumption. Qed.

Theorem sl_remove_by_deps_wf : forall sc D s,
  wf_state sc s -> wf_state sc (sl_remove_by_deps D s).
Proof. intros sc D s Hw. exact (sl_remove_by_deps_hc_wf sl_hc_default sc D s sl_hc_default_wf Hw). Qed.

Theorem sl_remove_by_deps_hc_sound : forall h sc D s st st',
  wf_sl_hc_hooks h -> wf_state sc s ->
  gamma_state s st ->
  base_frame D st st' -> live_same st st' ->
  gamma_state (sl_remove_by_deps_hc h D s) st'.
Proof.
  intros h sc D s st st' Hh Hw Hg Hb Hl k v z Hv Hz.
  pose proof Hw as Hw'.
  destruct Hw as (Hkv & Hkz & Hbd & Hbs & W1 & W2 & W3 & W4).
  unfold sl_remove_by_deps_hc in *.
  rewrite (sl_remove_keys_hc_values h sc _ s k Hh Hw') in Hv.
  rewrite (sl_remove_keys_hc_zones h sc _ s k Hh Hw') in Hz.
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

Theorem sl_remove_by_deps_sound : forall sc D s st st',
  wf_state sc s ->
  gamma_state s st ->
  base_frame D st st' -> live_same st st' ->
  gamma_state (sl_remove_by_deps D s) st'.
Proof.
  intros sc D s st st'. exact (sl_remove_by_deps_hc_sound sl_hc_default sc D s st st' sl_hc_default_wf).
Qed.

Definition sl_remove_by_syn_hc (h : sl_hc_hooks) (D : list base_id) (s : sl_state) : sl_state :=
  sl_remove_keys_hc h (sl_gather_syn D s) s.

Definition sl_remove_by_syn (D : list base_id) (s : sl_state) : sl_state :=
  sl_remove_by_syn_hc sl_hc_default D s.

Theorem sl_remove_by_syn_wf : forall sc D s,
  wf_state sc s -> wf_state sc (sl_remove_by_syn D s).
Proof. intros sc D s Hw. apply sl_remove_keys_hc_wf; [exact sl_hc_default_wf | exact Hw]. Qed.

Definition sl_prune_hc (h : sl_hc_hooks) (keep : sym_expr -> bool) (s : sl_state) : sl_state :=
  sl_remove_keys_hc h (filter (fun k => negb (keep k)) (map fst (kto_list (sl_values s)))) s.

Definition sl_prune (keep : sym_expr -> bool) (s : sl_state) : sl_state :=
  sl_prune_hc sl_hc_default keep s.

Theorem sl_prune_hc_wf : forall h sc keep s,
  wf_sl_hc_hooks h -> wf_state sc s -> wf_state sc (sl_prune_hc h keep s).
Proof. intros h sc keep s Hh Hw. apply sl_remove_keys_hc_wf; assumption. Qed.

Theorem sl_prune_wf : forall sc keep s, wf_state sc s -> wf_state sc (sl_prune keep s).
Proof. intros sc keep s Hw. exact (sl_prune_hc_wf sl_hc_default sc keep s sl_hc_default_wf Hw). Qed.

Theorem sl_prune_hc_sound : forall h sc keep s st,
  wf_sl_hc_hooks h -> wf_state sc s ->
  gamma_state s st -> gamma_state (sl_prune_hc h keep s) st.
Proof. intros h sc keep s st Hh Hw Hg. apply (sl_remove_keys_hc_sound h sc); assumption. Qed.

Theorem sl_prune_sound : forall sc keep s st,
  wf_state sc s -> gamma_state s st -> gamma_state (sl_prune keep s) st.
Proof. intros sc keep s st Hw Hg. exact (sl_prune_hc_sound sl_hc_default sc keep s st sl_hc_default_wf Hw Hg). Qed.

Theorem sl_prune_keeps_only : forall sc keep s k v,
  wf_state sc s ->
  kfind k (sl_values (sl_prune keep s)) = Some v -> keep k = true.
Proof.
  intros sc keep s k v Hw H. unfold sl_prune, sl_prune_hc in H.
  rewrite (sl_remove_keys_hc_values sl_hc_default sc _ s k sl_hc_default_wf Hw) in H.
  destruct (kmem k (filter (fun k0 => negb (keep k0)) (map fst (kto_list (sl_values s))))) eqn:Ek;
    [discriminate |].
  apply kmem_false in Ek. destruct (keep k) eqn:Ekeep; [reflexivity |].
  exfalso. apply Ek. apply filter_In. split.
  - apply in_map_iff. exists (k, v). split; [reflexivity |].
    apply kfind_In; [exact (proj1 Hw) | exact H].
  - rewrite Ekeep. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: Lattice (O(1) subtree-sharing Patricia combinators)            *)
(** ========================================================================= *)

Definition aval_combine_opt (fv : aval -> aval -> aval) (_ : sym_expr) (v1 v2 : aval)
    : option aval :=
  match fv v1 v2 with
  | CvalTypes.CVMap m => Some (CvalTypes.CVMap m)
  | CvalTypes.CVTop _ _ => None
  end.

Definition zone_combine_opt (_ : sym_expr) (z1 z2 : zone) : option zone :=
  match z_join z1 z2 with
  | ZMap m => Some (ZMap m)
  | ZTop _ _ => None
  end.

(** Pointwise O(1)-subtree-sharing combination over all four Patricia trees:
    [sl_values] and [sl_zones] use [pt_inter_hc] (sharing identical subtrees
    in O(1)), while [sl_deps] and [sl_syn] use [pt_join_hc] with [klist_union]
    (sharing identical base subtrees in O(1)). *)
Definition sl_combine_hc (h : sl_hc_hooks) (fv : aval -> aval -> aval)
    (s1 s2 : sl_state) : sl_state :=
  mk_sl_state
    (pt_inter_hc (slhc_intern_val h) (slhc_fast_eq_val h) (slhc_val_eq_val h)
       (fun _ => bkt_inter_opt aval_eqb (aval_combine_opt fv))
       (sl_values s1) (sl_values s2))
    (pt_inter_hc (slhc_intern_zone h) (slhc_fast_eq_zone h) (slhc_val_eq_zone h)
       (fun _ => bkt_inter_opt zone_eqb zone_combine_opt)
       (sl_zones s1) (sl_zones s2))
    (pt_join_hc (slhc_intern_bmap h) (slhc_fast_eq_bmap h) (slhc_val_eq_bmap h)
       (fun _ => klist_union)
       (sl_deps s1) (sl_deps s2))
    (pt_join_hc (slhc_intern_bmap h) (slhc_fast_eq_bmap h) (slhc_val_eq_bmap h)
       (fun _ => klist_union)
       (sl_syn s1) (sl_syn s2)).

Definition sl_combine (fv : aval -> aval -> aval) (s1 s2 : sl_state) : sl_state :=
  sl_combine_hc sl_hc_default fv s1 s2.

Lemma kmap_inter_hc_spec : forall A (intern : kmap A -> kmap A)
    (fast_eq : kmap A -> kmap A -> bool)
    (val_eq : list (sym_expr * A) -> list (sym_expr * A) -> bool)
    (eqA : A -> A -> bool) (comb : sym_expr -> A -> A -> option A),
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall b1 b2, val_eq b1 b2 = true -> b1 = b2) ->
  (forall x y, eqA x y = true <-> x = y) ->
  forall m1 m2, wf_kmap m1 -> wf_kmap m2 ->
    let res := pt_inter_hc intern fast_eq val_eq (fun _ => bkt_inter_opt eqA comb) m1 m2 in
    wf_kmap res /\
    forall k v, kfind k res = Some v ->
      exists v1 v2, kfind k m1 = Some v1 /\ kfind k m2 = Some v2 /\
        ((v1 = v2 /\ v = v1) \/ comb k v1 v2 = Some v).
Proof.
  intros A intern fast_eq val_eq eqA comb Hint Hfeq Hveq HeqA m1 m2 [Hpt1 Hb1] [Hpt2 Hb2].
  destruct (pt_inter_hc_spec intern fast_eq val_eq (fun _ => bkt_inter_opt eqA comb)
              Hint Hfeq Hveq (fun _ b => bkt_inter_opt_idem A eqA comb HeqA b)
              m1 m2 Hpt1 Hpt2) as [Hpt' Hfind'].
  split.
  - split; [exact Hpt' |].
    intros h b Hf. rewrite Hfind' in Hf.
    destruct (pt_find h m1) as [b1 |] eqn:E1; [| discriminate].
    destruct (pt_find h m2) as [b2 |] eqn:E2; [| discriminate].
    destruct (Hb1 _ _ E1) as [Hne1 [Hs1 Hh1]].
    destruct (Hb2 _ _ E2) as [Hne2 [Hs2 Hh2]].
    unfold bkt_inter_opt in Hf.
    destruct (bkt_eqb eqA b1 b2).
    + inversion Hf; subst b. auto.
    + destruct (bkt_inter_raw comb b1 b2) as [| e r] eqn:Eraw; [discriminate |].
      inversion Hf; subst b. split; [discriminate |].
      split; [rewrite <- Eraw; apply bkt_inter_raw_sorted; assumption |].
      intros k a Hin. rewrite <- Eraw in Hin.
      apply (bkt_inter_raw_In A comb b1 b2 k a Hs1 Hs2) in Hin as [v1 [v2 [Hf1 _]]].
      exact (Hh1 k v1 (bkt_find_In _ _ _ _ Hf1)).
  - intros k v Hf. unfold kfind in *. rewrite Hfind' in Hf.
    destruct (pt_find (sym_expr_hash k) m1) as [b1 |] eqn:E1; [| discriminate].
    destruct (pt_find (sym_expr_hash k) m2) as [b2 |] eqn:E2; [| discriminate].
    destruct (Hb1 _ _ E1) as [_ [Hs1 _]].
    destruct (Hb2 _ _ E2) as [_ [Hs2 _]].
    unfold bkt_inter_opt in Hf.
    destruct (bkt_eqb eqA b1 b2) eqn:Eeq.
    + apply (bkt_eqb_eq A eqA HeqA) in Eeq. subst b2.
      exists v, v. auto.
    + destruct (bkt_inter_raw comb b1 b2) as [| e r] eqn:Eraw; [discriminate |].
      apply bkt_find_In in Hf. rewrite <- Eraw in Hf.
      apply (bkt_inter_raw_In A comb b1 b2 k v Hs1 Hs2) in Hf as [v1 [v2 [Hf1 [Hf2 Hc]]]].
      exists v1, v2. auto.
Qed.

Lemma kmap_inter_hc_some : forall A (intern : kmap A -> kmap A)
    (fast_eq : kmap A -> kmap A -> bool)
    (val_eq : list (sym_expr * A) -> list (sym_expr * A) -> bool)
    (eqA : A -> A -> bool) (comb : sym_expr -> A -> A -> option A),
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall b1 b2, val_eq b1 b2 = true -> b1 = b2) ->
  (forall x y, eqA x y = true <-> x = y) ->
  forall m1 m2, wf_kmap m1 -> wf_kmap m2 ->
  forall k v1 v2, kfind k m1 = Some v1 -> kfind k m2 = Some v2 ->
  (exists vc, comb k v1 v2 = Some vc) ->
  exists v, kfind k (pt_inter_hc intern fast_eq val_eq (fun _ => bkt_inter_opt eqA comb) m1 m2) = Some v.
Proof.
  intros A intern fast_eq val_eq eqA comb Hint Hfeq Hveq HeqA m1 m2 [Hpt1 Hb1] [Hpt2 Hb2]
    k v1 v2 Hf1 Hf2 [vc Hc].
  destruct (pt_inter_hc_spec intern fast_eq val_eq (fun _ => bkt_inter_opt eqA comb)
              Hint Hfeq Hveq (fun _ b => bkt_inter_opt_idem A eqA comb HeqA b)
              m1 m2 Hpt1 Hpt2) as [_ Hfind'].
  unfold kfind in *. rewrite Hfind'.
  destruct (pt_find (sym_expr_hash k) m1) as [b1 |] eqn:E1; [| discriminate].
  destruct (pt_find (sym_expr_hash k) m2) as [b2 |] eqn:E2; [| discriminate].
  destruct (Hb1 _ _ E1) as [_ [Hs1 _]].
  destruct (Hb2 _ _ E2) as [_ [Hs2 _]].
  unfold bkt_inter_opt.
  destruct (bkt_eqb eqA b1 b2) eqn:Eeq; [exists v1; exact Hf1 |].
  assert (Hin : In (k, vc) (bkt_inter_raw comb b1 b2)).
  { apply (bkt_inter_raw_In A comb b1 b2 k vc Hs1 Hs2). exists v1, v2. auto. }
  destruct (bkt_inter_raw comb b1 b2) as [| e r] eqn:Eraw; [contradiction |].
  exists vc. apply bkt_In_find; [rewrite <- Eraw; apply bkt_inter_raw_sorted; assumption | exact Hin].
Qed.

Lemma bmap_join_hc_spec : forall intern fast_eq val_eq m1 m2,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_eq v1 v2 = true -> v1 = v2) ->
  wf_bmap m1 -> wf_bmap m2 ->
  let res := pt_join_hc intern fast_eq val_eq (fun _ => klist_union) m1 m2 in
  wf_bmap res /\
  forall b k, In k (bfind b res) <-> In k (bfind b m1) \/ In k (bfind b m2).
Proof.
  intros intern fast_eq val_eq m1 m2 Hint Hfeq Hveq [Hpt1 Hb1] [Hpt2 Hb2].
  destruct (pt_join_hc_spec intern fast_eq val_eq (fun _ => klist_union)
              Hint Hfeq Hveq (fun _ => klist_union_idem) m1 m2 Hpt1 Hpt2) as [Hpt' Hfind'].
  split.
  - split; [exact Hpt' |].
    intros b l Hf. rewrite Hfind' in Hf.
    destruct (pt_find b m1) as [l1 |] eqn:E1; destruct (pt_find b m2) as [l2 |] eqn:E2;
      try discriminate.
    + inversion Hf; subst l.
      destruct (Hb1 _ _ E1) as [Hne1 Hs1]. destruct (Hb2 _ _ E2) as [Hne2 Hs2].
      split; [apply klist_union_nonempty; assumption | apply klist_union_sorted; assumption].
    + inversion Hf; subst l. exact (Hb1 _ _ E1).
    + inversion Hf; subst l. exact (Hb2 _ _ E2).
  - intros b k. unfold bfind. rewrite Hfind'.
    destruct (pt_find b m1) as [l1 |]; destruct (pt_find b m2) as [l2 |]; simpl;
      try tauto.
    apply klist_union_In.
Qed.

Lemma cv_join_bases_subset : forall sc v1 v2 b,
  is_cvmap v1 = true -> is_cvmap v2 = true ->
  In b (aval_base_list (CvalLattice.cv_join sc v1 v2)) ->
  In b (aval_base_list v1) \/ In b (aval_base_list v2).
Proof.
  intros sc [| m1] [| m2] b H1 H2 Hin; try discriminate.
  destruct m1 as [| e1 r1]; [simpl in *; right; exact Hin |].
  destruct m2 as [| e2 r2]; [simpl in *; left; exact Hin |].
  unfold CvalLattice.cv_join in Hin.
  destruct (CvalLattice.cv_map_merge_opt (CvalLattice.cv_lat_iv_join sc) (e1 :: r1) (e2 :: r2))
    as [rm |] eqn:Em; [| simpl in Hin; contradiction].
  cbn [aval_base_list] in *. exact (proj1 (CvalLattice.cv_map_merge_opt_keys _ _ _ _ b Em) Hin).
Qed.

Lemma cv_widen_bases_subset : forall sc hints v1 v2 b,
  is_cvmap v1 = true -> is_cvmap v2 = true ->
  In b (aval_base_list (CvalLattice.cv_widen sc hints v1 v2)) ->
  In b (aval_base_list v1) \/ In b (aval_base_list v2).
Proof.
  intros sc hints [| m1] [| m2] b H1 H2 Hin; try discriminate.
  destruct m1 as [| e1 r1]; [simpl in *; right; exact Hin |].
  destruct m2 as [| e2 r2]; [simpl in *; left; exact Hin |].
  unfold CvalLattice.cv_widen in Hin.
  destruct (CvalLattice.cv_map_merge_opt (CvalLattice.iv_widen sc hints) (e1 :: r1) (e2 :: r2))
    as [rm |] eqn:Em; [| simpl in Hin; contradiction].
  cbn [aval_base_list] in *. exact (proj1 (CvalLattice.cv_map_merge_opt_keys _ _ _ _ b Em) Hin).
Qed.

Lemma sl_combine_hc_wf : forall h sc fv s1 s2,
  wf_sl_hc_hooks h ->
  (forall v1 v2, wf_aval sc v1 -> wf_aval sc v2 -> wf_aval sc (fv v1 v2)) ->
  (forall v1 v2 b, is_cvmap v1 = true -> is_cvmap v2 = true ->
     In b (aval_base_list (fv v1 v2)) ->
     In b (aval_base_list v1) \/ In b (aval_base_list v2)) ->
  wf_state sc s1 -> wf_state sc s2 ->
  wf_state sc (sl_combine_hc h fv s1 s2).
Proof.
  intros h sc fv s1 s2 (Hiv & Hfv & Hvv & Hiz & Hfz & Hvz & Hib & Hfb & Hvb)
    Hfv_wf Hfv_bases
    (Hkv1 & Hkz1 & Hbd1 & Hbs1 & W11 & W21 & W31 & W41)
    (Hkv2 & Hkz2 & Hbd2 & Hbs2 & W12 & W22 & W32 & W42).
  destruct (kmap_inter_hc_spec aval (slhc_intern_val h) (slhc_fast_eq_val h) (slhc_val_eq_val h)
              aval_eqb (aval_combine_opt fv) Hiv Hfv Hvv aval_eqb_eq
              (sl_values s1) (sl_values s2) Hkv1 Hkv2) as [Hkv' Hvfind].
  destruct (kmap_inter_hc_spec zone (slhc_intern_zone h) (slhc_fast_eq_zone h) (slhc_val_eq_zone h)
              zone_eqb zone_combine_opt Hiz Hfz Hvz zone_eqb_eq
              (sl_zones s1) (sl_zones s2) Hkz1 Hkz2) as [Hkz' Hzfind].
  destruct (bmap_join_hc_spec (slhc_intern_bmap h) (slhc_fast_eq_bmap h) (slhc_val_eq_bmap h)
              (sl_deps s1) (sl_deps s2) Hib Hfb Hvb Hbd1 Hbd2) as [Hbd' Hdfind].
  destruct (bmap_join_hc_spec (slhc_intern_bmap h) (slhc_fast_eq_bmap h) (slhc_val_eq_bmap h)
              (sl_syn s1) (sl_syn s2) Hib Hfb Hvb Hbs1 Hbs2) as [Hbs' Hsfind].
  split; [exact Hkv' |]. split; [exact Hkz' |].
  split; [exact Hbd' |]. split; [exact Hbs' |].
  split; [| split; [| split]].
  - intros k v Hv. simpl in Hv.
    destruct (Hvfind k v Hv) as [v1 [v2 [Ev1 [Ev2 Hvc]]]].
    destruct (W11 k v1 Ev1) as (Hwv1 & Hcm1 & Hnv1 & [z1 Ez1]).
    destruct (W12 k v2 Ev2) as (Hwv2 & Hcm2 & Hnv2 & [z2 Ez2]).
    destruct (W21 k z1 Ez1) as [Hwz1 Hzm1].
    destruct (W22 k z2 Ez2) as [Hwz2 Hzm2].
    assert (Hzex : exists z, kfind k (sl_zones (sl_combine_hc h fv s1 s2)) = Some z).
    { apply (kmap_inter_hc_some zone (slhc_intern_zone h) (slhc_fast_eq_zone h) (slhc_val_eq_zone h)
               zone_eqb zone_combine_opt Hiz Hfz Hvz zone_eqb_eq
               (sl_zones s1) (sl_zones s2) Hkz1 Hkz2 k z1 z2 Ez1 Ez2).
      destruct z1 as [| m1]; [discriminate |].
      destruct z2 as [| m2]; [discriminate |].
      exists (ZMap (z_join_map m1 m2)). reflexivity. }
    destruct Hvc as [[-> ->] | Hcomb].
    + repeat split; assumption.
    + unfold aval_combine_opt in Hcomb.
      destruct (fv v1 v2) as [| rm] eqn:Ef; [discriminate |].
      inversion Hcomb; subst v.
      split; [rewrite <- Ef; apply Hfv_wf; assumption |].
      split; [reflexivity |].
      split; [exact Hnv1 | exact Hzex].
  - intros k z Hz. simpl in Hz.
    destruct (Hzfind k z Hz) as [z1 [z2 [Ez1 [Ez2 Hzc]]]].
    destruct (W21 k z1 Ez1) as [Hwz1 Hzm1].
    destruct (W22 k z2 Ez2) as [Hwz2 Hzm2].
    destruct Hzc as [[-> ->] | Hcomb].
    + split; assumption.
    + unfold zone_combine_opt in Hcomb.
      destruct (z_join z1 z2) as [| rm] eqn:Ej; [discriminate |].
      inversion Hcomb; subst z.
      split; [rewrite <- Ej; apply z_join_wf; assumption | reflexivity].
  - intros k v z b p Hv Hz Hg. simpl in *.
    destruct (Hvfind k v Hv) as [v1 [v2 [Ev1 [Ev2 _]]]].
    destruct (Hzfind k z Hz) as [z1 [z2 [Ez1 [Ez2 Hzc]]]].
    destruct (W21 k z1 Ez1) as [Hwz1 Hzm1].
    destruct (W22 k z2 Ez2) as [Hwz2 Hzm2].
    apply Hdfind.
    destruct Hzc as [[Hz12 ->] | Hcomb].
    + left. exact (W31 k v1 z1 b p Ev1 Ez1 Hg).
    + unfold zone_combine_opt in Hcomb.
      destruct z1 as [| m1]; [discriminate |].
      destruct z2 as [| m2]; [discriminate |].
      simpl in Hcomb. inversion Hcomb; subst z.
      apply z_join_map_iff in Hg as [Hg1 | Hg2]; try assumption.
      * left. exact (W31 k v1 (ZMap m1) b p Ev1 Ez1 Hg1).
      * right. exact (W32 k v2 (ZMap m2) b p Ev2 Ez2 Hg2).
  - intros k v b Hv Hin. simpl in *.
    destruct (Hvfind k v Hv) as [v1 [v2 [Ev1 [Ev2 Hvc]]]].
    destruct (W11 k v1 Ev1) as (_ & Hcm1 & _).
    destruct (W12 k v2 Ev2) as (_ & Hcm2 & _).
    apply Hsfind.
    apply in_app_iff in Hin as [Hkv | Hbv].
    + left. apply (W41 k v1 b Ev1). apply in_or_app. left. exact Hkv.
    + destruct Hvc as [[Hv12 ->] | Hcomb].
      * left. apply (W41 k v1 b Ev1). apply in_or_app. right. exact Hbv.
      * unfold aval_combine_opt in Hcomb.
        destruct (fv v1 v2) as [| rm] eqn:Ef; [discriminate |].
        inversion Hcomb; subst v. rewrite <- Ef in Hbv.
        destruct (Hfv_bases v1 v2 b Hcm1 Hcm2 Hbv) as [Hb1 | Hb2].
        -- left. apply (W41 k v1 b Ev1). apply in_or_app. right. exact Hb1.
        -- right. apply (W42 k v2 b Ev2). apply in_or_app. right. exact Hb2.
Qed.

Lemma sl_combine_hc_sound : forall h sc fv s1 s2 st,
  wf_sl_hc_hooks h ->
  (forall v1 v2 c, wf_aval sc v1 -> wf_aval sc v2 ->
     gamma_aval v1 c \/ gamma_aval v2 c -> gamma_aval (fv v1 v2) c) ->
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st \/ gamma_state s2 st ->
  gamma_state (sl_combine_hc h fv s1 s2) st.
Proof.
  intros h sc fv s1 s2 st (Hiv & Hfv & Hvv & Hiz & Hfz & Hvz & Hib & Hfb & Hvb)
    Hfv_snd
    (Hkv1 & Hkz1 & Hbd1 & Hbs1 & W11 & W21 & W31 & W41)
    (Hkv2 & Hkz2 & Hbd2 & Hbs2 & W12 & W22 & W32 & W42) Hg.
  destruct (kmap_inter_hc_spec aval (slhc_intern_val h) (slhc_fast_eq_val h) (slhc_val_eq_val h)
              aval_eqb (aval_combine_opt fv) Hiv Hfv Hvv aval_eqb_eq
              (sl_values s1) (sl_values s2) Hkv1 Hkv2) as [_ Hvfind].
  destruct (kmap_inter_hc_spec zone (slhc_intern_zone h) (slhc_fast_eq_zone h) (slhc_val_eq_zone h)
              zone_eqb zone_combine_opt Hiz Hfz Hvz zone_eqb_eq
              (sl_zones s1) (sl_zones s2) Hkz1 Hkz2) as [_ Hzfind].
  intros k v z Hv Hz. simpl in Hv, Hz.
  destruct (Hvfind k v Hv) as [v1 [v2 [Ev1 [Ev2 Hvc]]]].
  destruct (Hzfind k z Hz) as [z1 [z2 [Ez1 [Ez2 Hzc]]]].
  pose proof (proj1 (W11 k v1 Ev1)) as Hwv1.
  pose proof (proj1 (W12 k v2 Ev2)) as Hwv2.
  pose proof (proj1 (W21 k z1 Ez1)) as Hwz1.
  pose proof (proj1 (W22 k z2 Ez2)) as Hwz2.
  assert (Hgc_step : forall c, gamma_aval v1 c \/ gamma_aval v2 c -> gamma_aval v c).
  { intros c Hc. destruct Hvc as [[-> ->] | Hcomb].
    - destruct Hc; assumption.
    - unfold aval_combine_opt in Hcomb.
      destruct (fv v1 v2) as [| rm] eqn:Ef; [discriminate |].
      inversion Hcomb; subst v. rewrite <- Ef. apply Hfv_snd; assumption. }
  assert (Hz_step : forall b p, gamma_zone z1 b p \/ gamma_zone z2 b p -> gamma_zone z b p).
  { intros b p Hzp. destruct Hzc as [[-> ->] | Hcomb].
    - destruct Hzp; assumption.
    - unfold zone_combine_opt in Hcomb.
      destruct (z_join z1 z2) as [| rm] eqn:Ej; [discriminate |].
      inversion Hcomb; subst z. rewrite <- Ej. apply z_join_sound; assumption. }
  destruct Hg as [Hg | Hg].
  - destruct (Hg k v1 z1 Ev1 Ez1) as [[c [He [Hgc Hn]]] Hf]. split.
    + exists c. split; [exact He |]. split; [apply Hgc_step; left; exact Hgc | exact Hn].
    + apply (footprint_mono z1 z); [intros b p Hbp; apply Hz_step; left; exact Hbp | exact Hf].
  - destruct (Hg k v2 z2 Ev2 Ez2) as [[c [He [Hgc Hn]]] Hf]. split.
    + exists c. split; [exact He |]. split; [apply Hgc_step; right; exact Hgc | exact Hn].
    + apply (footprint_mono z2 z); [intros b p Hbp; apply Hz_step; right; exact Hbp | exact Hf].
Qed.

(** [Memory.join]. *)
Definition sl_join_hc (h : sl_hc_hooks) (sc : Z) (s1 s2 : sl_state) : sl_state :=
  sl_combine_hc h (CvalLattice.cv_join sc) s1 s2.

Definition sl_join (sc : Z) (s1 s2 : sl_state) : sl_state :=
  sl_join_hc sl_hc_default sc s1 s2.

Theorem sl_join_hc_wf : forall h sc s1 s2,
  wf_sl_hc_hooks h -> wf_state sc s1 -> wf_state sc s2 -> wf_state sc (sl_join_hc h sc s1 s2).
Proof.
  intros h sc s1 s2 Hh H1 H2. unfold sl_join_hc.
  apply sl_combine_hc_wf; try assumption.
  - intros v1 v2 Hv1 Hv2. apply CvalLattice.cv_join_wf; assumption.
  - apply cv_join_bases_subset.
Qed.

Theorem sl_join_wf : forall sc s1 s2,
  wf_state sc s1 -> wf_state sc s2 -> wf_state sc (sl_join sc s1 s2).
Proof. intros sc s1 s2. exact (sl_join_hc_wf sl_hc_default sc s1 s2 sl_hc_default_wf). Qed.

Theorem sl_join_hc_sound_l : forall h sc s1 s2 st,
  wf_sl_hc_hooks h -> wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st -> gamma_state (sl_join_hc h sc s1 s2) st.
Proof.
  intros h sc s1 s2 st Hh H1 H2 Hg. unfold sl_join_hc.
  apply (sl_combine_hc_sound h sc); [exact Hh | | exact H1 | exact H2 | left; exact Hg].
  intros v1 v2 c Hv1 Hv2 Hc. apply CvalLattice.cv_join_sound; assumption.
Qed.

Theorem sl_join_sound_l : forall sc s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st -> gamma_state (sl_join sc s1 s2) st.
Proof. intros sc s1 s2 st. exact (sl_join_hc_sound_l sl_hc_default sc s1 s2 st sl_hc_default_wf). Qed.

Theorem sl_join_hc_sound_r : forall h sc s1 s2 st,
  wf_sl_hc_hooks h -> wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s2 st -> gamma_state (sl_join_hc h sc s1 s2) st.
Proof.
  intros h sc s1 s2 st Hh H1 H2 Hg. unfold sl_join_hc.
  apply (sl_combine_hc_sound h sc); [exact Hh | | exact H1 | exact H2 | right; exact Hg].
  intros v1 v2 c Hv1 Hv2 Hc. apply CvalLattice.cv_join_sound; assumption.
Qed.

Theorem sl_join_sound_r : forall sc s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s2 st -> gamma_state (sl_join sc s1 s2) st.
Proof. intros sc s1 s2 st. exact (sl_join_hc_sound_r sl_hc_default sc s1 s2 st sl_hc_default_wf). Qed.

(** [Memory.widen], with zones joined so that values and zones keep the
    same keys. *)
Definition sl_widen_hc (h : sl_hc_hooks) (sc : Z) (hints : list Z)
    (s1 s2 : sl_state) : sl_state :=
  sl_combine_hc h (CvalLattice.cv_widen sc hints) s1 s2.

Definition sl_widen (sc : Z) (hints : list Z) (s1 s2 : sl_state) : sl_state :=
  sl_widen_hc sl_hc_default sc hints s1 s2.

Theorem sl_widen_hc_wf : forall h sc hints s1 s2,
  wf_sl_hc_hooks h -> wf_state sc s1 -> wf_state sc s2 ->
  wf_state sc (sl_widen_hc h sc hints s1 s2).
Proof.
  intros h sc hints s1 s2 Hh H1 H2. unfold sl_widen_hc.
  apply sl_combine_hc_wf; try assumption.
  - intros v1 v2 Hv1 Hv2. apply CvalLattice.cv_widen_wf; assumption.
  - apply cv_widen_bases_subset.
Qed.

Theorem sl_widen_wf : forall sc hints s1 s2,
  wf_state sc s1 -> wf_state sc s2 -> wf_state sc (sl_widen sc hints s1 s2).
Proof. intros sc hints s1 s2. exact (sl_widen_hc_wf sl_hc_default sc hints s1 s2 sl_hc_default_wf). Qed.

Theorem sl_widen_hc_sound_l : forall h sc hints s1 s2 st,
  wf_sl_hc_hooks h -> wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st -> gamma_state (sl_widen_hc h sc hints s1 s2) st.
Proof.
  intros h sc hints s1 s2 st Hh H1 H2 Hg. unfold sl_widen_hc.
  apply (sl_combine_hc_sound h sc); [exact Hh | | exact H1 | exact H2 | left; exact Hg].
  intros v1 v2 c Hv1 Hv2 Hc. apply CvalLattice.cv_widen_sound; assumption.
Qed.

Theorem sl_widen_sound_l : forall sc hints s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st -> gamma_state (sl_widen sc hints s1 s2) st.
Proof. intros sc hints s1 s2 st. exact (sl_widen_hc_sound_l sl_hc_default sc hints s1 s2 st sl_hc_default_wf). Qed.

Theorem sl_widen_hc_sound_r : forall h sc hints s1 s2 st,
  wf_sl_hc_hooks h -> wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s2 st -> gamma_state (sl_widen_hc h sc hints s1 s2) st.
Proof.
  intros h sc hints s1 s2 st Hh H1 H2 Hg. unfold sl_widen_hc.
  apply (sl_combine_hc_sound h sc); [exact Hh | | exact H1 | exact H2 | right; exact Hg].
  intros v1 v2 c Hv1 Hv2 Hc. apply CvalLattice.cv_widen_sound; assumption.
Qed.

Theorem sl_widen_sound_r : forall sc hints s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s2 st -> gamma_state (sl_widen sc hints s1 s2) st.
Proof. intros sc hints s1 s2 st. exact (sl_widen_hc_sound_r sl_hc_default sc hints s1 s2 st sl_hc_default_wf). Qed.

(** [Memory.narrow] keeps its first argument. *)
Definition sl_narrow (s1 s2 : sl_state) : sl_state := s1.

Theorem sl_narrow_wf : forall sc s1 s2, wf_state sc s1 -> wf_state sc (sl_narrow s1 s2).
Proof. intros sc s1 s2 H. exact H. Qed.

Theorem sl_narrow_sound : forall s1 s2 st,
  gamma_state s1 st -> gamma_state s2 st -> gamma_state (sl_narrow s1 s2) st.
Proof. intros s1 s2 st H1 _. exact H1. Qed.

(** [Memory.is_included]: O(1)-subtree-sharing Patricia inclusion check over
    [sl_values] and [sl_zones] (every key of [s2] is bound in [s1] to a
    smaller value with a smaller zone). *)
Definition sl_is_included_hc (h : sl_hc_hooks) (s1 s2 : sl_state) : bool :=
  pt_is_included (slhc_fast_eq_val h) (slhc_val_eq_val h)
    (bkt_included aval_eqb CvalLattice.cv_is_included)
    (sl_values s2) (sl_values s1) &&
  pt_is_included (slhc_fast_eq_zone h) (slhc_val_eq_zone h)
    (bkt_included zone_eqb z_is_included)
    (sl_zones s2) (sl_zones s1).

Definition sl_is_included (s1 s2 : sl_state) : bool :=
  sl_is_included_hc sl_hc_default s1 s2.

Theorem sl_is_included_hc_sound : forall h sc s1 s2 st,
  wf_sl_hc_hooks h -> wf_state sc s1 -> wf_state sc s2 ->
  sl_is_included_hc h s1 s2 = true ->
  gamma_state s1 st -> gamma_state s2 st.
Proof.
  intros h sc s1 s2 st (_ & Hfv & Hvv & _ & Hfz & Hvz & _ & _ & _)
    (Hkv1 & Hkz1 & _ & _ & W11 & W21 & _ & _)
    (Hkv2 & Hkz2 & _ & _ & W12 & W22 & _ & _)
    Hi Hg k v2 z2 Hv2 Hz2.
  unfold sl_is_included_hc in Hi. apply andb_true_iff in Hi as [Hiv Hiz].
  rewrite (pt_is_included_iff _ _ _ Hfv Hvv
             (bkt_included_refl aval aval_eqb CvalLattice.cv_is_included aval_eqb_eq)
             _ _ (proj1 Hkv2) (proj1 Hkv1)) in Hiv.
  rewrite (pt_is_included_iff _ _ _ Hfz Hvz
             (bkt_included_refl zone zone_eqb z_is_included zone_eqb_eq)
             _ _ (proj1 Hkz2) (proj1 Hkz1)) in Hiz.
  unfold kfind in Hv2, Hz2.
  destruct (pt_find (sym_expr_hash k) (sl_values s2)) as [bv2 |] eqn:Ev2; [| discriminate].
  destruct (pt_find (sym_expr_hash k) (sl_zones s2)) as [bz2 |] eqn:Ez2; [| discriminate].
  destruct (Hiv (sym_expr_hash k) bv2 Ev2) as [bv1 [Ev1 Hbv]].
  destruct (Hiz (sym_expr_hash k) bz2 Ez2) as [bz1 [Ez1 Hbz]].
  destruct (bkt_included_spec aval aval_eqb CvalLattice.cv_is_included aval_eqb_eq
              bv2 bv1 (proj1 (proj2 (proj2 Hkv2 _ _ Ev2))) (proj1 (proj2 (proj2 Hkv1 _ _ Ev1)))
              Hbv k v2 Hv2) as [v1 [Hv1 Hvle]].
  destruct (bkt_included_spec zone zone_eqb z_is_included zone_eqb_eq
              bz2 bz1 (proj1 (proj2 (proj2 Hkz2 _ _ Ez2))) (proj1 (proj2 (proj2 Hkz1 _ _ Ez1)))
              Hbz k z2 Hz2) as [z1 [Hz1 Hzle]].
  assert (Ek1 : kfind k (sl_values s1) = Some v1) by (unfold kfind; rewrite Ev1; exact Hv1).
  assert (Ezk1 : kfind k (sl_zones s1) = Some z1) by (unfold kfind; rewrite Ez1; exact Hz1).
  assert (Ek2 : kfind k (sl_values s2) = Some v2) by (unfold kfind; rewrite Ev2; exact Hv2).
  assert (Ezk2 : kfind k (sl_zones s2) = Some z2) by (unfold kfind; rewrite Ez2; exact Hz2).
  destruct (Hg k v1 z1 Ek1 Ezk1) as [[c [He [Hgc Hn]]] Hf]. split.
  - exists c. split; [exact He |]. split; [| exact Hn].
    destruct Hvle as [-> | Hle]; [exact Hgc |].
    apply (CvalLattice.cv_is_included_sound sc v1 v2);
      [exact (proj1 (W11 k v1 Ek1)) | exact (proj1 (W12 k v2 Ek2)) | exact Hle | exact Hgc].
  - destruct Hzle as [-> | Hle]; [exact Hf |].
    apply (footprint_mono z1 z2); [| exact Hf].
    apply z_is_included_sound;
      [exact (proj1 (W21 k z1 Ezk1)) | exact (proj1 (W22 k z2 Ezk2)) | exact Hle].
Qed.

Theorem sl_is_included_sound : forall sc s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  sl_is_included s1 s2 = true ->
  gamma_state s1 st -> gamma_state s2 st.
Proof.
  intros sc s1 s2 st. exact (sl_is_included_hc_sound sl_hc_default sc s1 s2 st sl_hc_default_wf).
Qed.

Theorem sl_is_included_top : forall s, sl_is_included s sl_top = true.
Proof. intro s. unfold sl_is_included, sl_is_included_hc, sl_top; simpl.
       destruct (sl_values s), (sl_zones s); reflexivity. Qed.

(** ========================================================================= *)
(** Section 4: Canonical form                                                 *)
(** ========================================================================= *)

Definition sl_sorted (s : sl_state) : Prop :=
  ksorted (sl_values s) /\ ksorted (sl_zones s).

Theorem sl_top_sorted : sl_sorted sl_top.
Proof. split; apply kempty_wf. Qed.

Theorem sl_remove_key_sorted : forall k s, sl_sorted s -> sl_sorted (sl_remove_key k s).
Proof.
  intros k s [H1 H2]. unfold sl_remove_key, sl_remove_key_hc.
  destruct (kfind k (sl_values s)); destruct (kfind k (sl_zones s));
    try (split; assumption);
    split; simpl; apply kremove_hc_wf; try assumption; intro; reflexivity.
Qed.

Theorem sl_remove_keys_sorted : forall ks s, sl_sorted s -> sl_sorted (sl_remove_keys ks s).
Proof.
  intros ks. induction ks as [| k r IH]; intros s H; simpl.
  - exact H.
  - apply IH. apply sl_remove_key_sorted. exact H.
Qed.

Theorem sl_add_key_sorted : forall k v z s, sl_sorted s -> sl_sorted (sl_add_key k v z s).
Proof.
  intros k v z s [H1 H2]. unfold sl_add_key, sl_add_key_hc.
  destruct (expr_is_volatile k); [split; assumption |].
  destruct v as [bs o | vm]; [split; assumption |].
  destruct z as [bs o | zm]; [split; assumption |].
  split; simpl; apply kadd_hc_wf; try assumption; intro; reflexivity.
Qed.

Theorem sl_combine_sorted : forall fv s1 s2,
  sl_sorted s1 -> sl_sorted s2 -> sl_sorted (sl_combine fv s1 s2).
Proof.
  intros fv s1 s2 [H1v H1z] [H2v H2z]. unfold sl_combine, sl_combine_hc.
  split; simpl.
  - exact (proj1 (kmap_inter_hc_spec aval (fun t => t) (fun _ _ => false) (fun _ _ => false)
                    aval_eqb (aval_combine_opt fv) (fun _ => eq_refl)
                    (fun _ _ H => ltac:(discriminate)) (fun _ _ H => ltac:(discriminate))
                    aval_eqb_eq (sl_values s1) (sl_values s2) H1v H2v)).
  - exact (proj1 (kmap_inter_hc_spec zone (fun t => t) (fun _ _ => false) (fun _ _ => false)
                    zone_eqb zone_combine_opt (fun _ => eq_refl)
                    (fun _ _ H => ltac:(discriminate)) (fun _ _ H => ltac:(discriminate))
                    zone_eqb_eq (sl_zones s1) (sl_zones s2) H1z H2z)).
Qed.
