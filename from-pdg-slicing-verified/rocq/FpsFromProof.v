From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From FromPdgSlicingVerified Require Import FpsBase FpsFrom.
Import ListNotations.
Open Scope Z_scope.

Definition fm_dep_zone (is_vol : loc -> bool) (m : fm_assoc) (x : loc) : zone :=
  if is_vol x then z_add x (dou_zone_for x (assoc_find m x))
  else dou_zone_for x (assoc_find m x).

Definition fm_sound_rel
    (is_vol : loc -> bool) (s1 s2 env1 env2 : store)
    (fm : from_mem) (t1 t2 : store) : Prop :=
  match fm with
  | FM_Bottom => False
  | FM_Top => True
  | FM_Map m =>
      forall x,
        (is_vol x = false ->
         assoc_find m x = Unassigned ->
         t1 x = s1 x /\ t2 x = s2 x) /\
        (agree_on (fm_dep_zone is_vol m x) s1 s2 ->
         agree_on (fm_dep_zone is_vol m x) env1 env2 ->
         t1 x = t2 x)
  end.

Lemma fm_dep_zone_vol_contains_self : forall is_vol m x,
  is_vol x = true -> z_mem x (fm_dep_zone is_vol m x) = true.
Proof.
  intros is_vol m x Hv. unfold fm_dep_zone. rewrite Hv, z_mem_add, Z.eqb_refl. reflexivity.
Qed.

Lemma fm_dep_zone_contains_dou : forall is_vol m x y,
  z_mem y (dou_zone_for x (assoc_find m x)) = true ->
  z_mem y (fm_dep_zone is_vol m x) = true.
Proof.
  intros is_vol m x y Hy. unfold fm_dep_zone. destruct (is_vol x).
  - rewrite z_mem_add, Hy, orb_true_r. reflexivity.
  - exact Hy.
Qed.

Lemma fm_sound_rel_empty : forall is_vol s1 s2 env1 env2,
  fm_sound_rel is_vol s1 s2 env1 env2 fm_empty s1 s2.
Proof.
  intros is_vol s1 s2 env1 env2 x. split.
  - intros _ _. split; reflexivity.
  - intros Hs _. apply Hs. apply fm_dep_zone_contains_dou.
    unfold dou_zone_for, dou_deps_for, deps_to_zone, deps_direct. simpl.
    rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma fm_sound_rel_join_l : forall is_vol s1 s2 env1 env2 fm1 fm2 t1 t2,
  fm_sound_rel is_vol s1 s2 env1 env2 fm1 t1 t2 ->
  fm_sound_rel is_vol s1 s2 env1 env2 (fm_join fm1 fm2) t1 t2.
Proof.
  intros is_vol s1 s2 env1 env2 [| | m1] [| | m2] t1 t2 Hrel;
  try (simpl in *; contradiction); try (simpl; exact I); try (simpl; exact Hrel).
  simpl (fm_join _ _). intro x. destruct (Hrel x) as [Hun Hag]. split.
  - intros Hv Hj. rewrite assoc_find_join in Hj.
    destruct (assoc_find m1 x) eqn:H1 in Hj; destruct (assoc_find m2 x) eqn:H2 in Hj;
    simpl in Hj; try discriminate.
    apply Hun; assumption.
  - intros Hs Henv. apply Hag; intros y Hy; [apply Hs | apply Henv];
    unfold fm_dep_zone in *; rewrite assoc_find_join;
    destruct (is_vol x); try (rewrite z_mem_add, orb_true_iff in *; destruct Hy as [Hy | Hy];
      [left; exact Hy | right; rewrite dou_zone_for_join, Hy; reflexivity]);
    rewrite dou_zone_for_join, Hy; reflexivity.
Qed.

Lemma fm_sound_rel_join_r : forall is_vol s1 s2 env1 env2 fm1 fm2 t1 t2,
  fm_sound_rel is_vol s1 s2 env1 env2 fm2 t1 t2 ->
  fm_sound_rel is_vol s1 s2 env1 env2 (fm_join fm1 fm2) t1 t2.
Proof.
  intros is_vol s1 s2 env1 env2 [| | m1] [| | m2] t1 t2 Hrel;
  try (simpl in *; contradiction); try (simpl; exact I); try (simpl; exact Hrel).
  simpl (fm_join _ _). intro x. destruct (Hrel x) as [Hun Hag]. split.
  - intros Hv Hj. rewrite assoc_find_join in Hj.
    destruct (assoc_find m1 x) eqn:H1 in Hj; destruct (assoc_find m2 x) eqn:H2 in Hj;
    simpl in Hj; try discriminate.
    apply Hun; assumption.
  - intros Hs Henv. apply Hag; intros y Hy; [apply Hs | apply Henv];
    unfold fm_dep_zone in *; rewrite assoc_find_join;
    destruct (is_vol x); try (rewrite z_mem_add, orb_true_iff in *; destruct Hy as [Hy | Hy];
      [left; exact Hy | right; rewrite dou_zone_for_join, Hy, orb_true_r; reflexivity]);
    rewrite dou_zone_for_join, Hy, orb_true_r; reflexivity.
Qed.

Lemma fm_sound_rel_mono : forall is_vol s1 s2 env1 env2 fm1 fm2 t1 t2,
  fm_le_sound fm1 fm2 = true ->
  fm_sound_rel is_vol s1 s2 env1 env2 fm1 t1 t2 ->
  fm_sound_rel is_vol s1 s2 env1 env2 fm2 t1 t2.
Proof.
  intros is_vol s1 s2 env1 env2 [| | m1] [| | m2] t1 t2 Hle Hrel;
  try (simpl in *; contradiction); try (simpl; exact I); try (simpl in Hle; discriminate).
  intro x.
  pose proof (fm_le_sound_pointwise m1 m2 x Hle) as Hdx.
  destruct (Hrel x) as [Hun Hag]. split.
  - intros Hv H2. rewrite H2 in Hdx.
    destruct (assoc_find m1 x) eqn:H1 in Hdx; simpl in Hdx; try discriminate.
    apply Hun; assumption.
  - intros Hs Henv. apply Hag; intros y Hy; [apply Hs | apply Henv];
    unfold fm_dep_zone in *; destruct (is_vol x);
    try (rewrite z_mem_add, orb_true_iff in *; destruct Hy as [Hy | Hy];
      [left; exact Hy | right; eapply dou_le_zone; eassumption]);
    eapply dou_le_zone; eassumption.
Qed.

Lemma fm_find_zone_assoc_agree_s :
  forall is_vol s1 s2 env1 env2 m t1 t2 z,
    fm_sound_rel is_vol s1 s2 env1 env2 (FM_Map m) t1 t2 ->
    agree_on (deps_to_zone (fm_find_zone_assoc is_vol m z)) s1 s2 ->
    agree_on (deps_to_zone (fm_find_zone_assoc is_vol m z)) env1 env2 ->
    (forall x, z_mem x z = true -> is_vol x = false -> t1 x = t2 x) /\
    agree_vol_on is_vol z env1 env2.
Proof.
  intros is_vol s1 s2 env1 env2 m t1 t2 z Hrel.
  induction z as [| x tl IH]; simpl; intros Hs Henv.
  - split; intros y Hy _; discriminate.
  - assert (Hs_x : agree_on (deps_to_zone (if is_vol x then deps_direct (z_singleton x)
                                           else dou_deps_for x (assoc_find m x))) s1 s2).
    { intros y Hy. apply Hs. rewrite z_mem_deps_to_zone_join, Hy. reflexivity. }
    assert (Henv_x : agree_on (deps_to_zone (if is_vol x then deps_direct (z_singleton x)
                                             else dou_deps_for x (assoc_find m x))) env1 env2).
    { intros y Hy. apply Henv. rewrite z_mem_deps_to_zone_join, Hy. reflexivity. }
    assert (Hs_tl : agree_on (deps_to_zone (fm_find_zone_assoc is_vol m tl)) s1 s2).
    { intros y Hy. apply Hs. rewrite z_mem_deps_to_zone_join, Hy, orb_true_r. reflexivity. }
    assert (Henv_tl : agree_on (deps_to_zone (fm_find_zone_assoc is_vol m tl)) env1 env2).
    { intros y Hy. apply Henv. rewrite z_mem_deps_to_zone_join, Hy, orb_true_r. reflexivity. }
    destruct (IH Hs_tl Henv_tl) as [IHt IHenv].
    split.
    + intros y Hy Hv. simpl in Hy. rewrite orb_true_iff in Hy. destruct Hy as [Hy | Hy].
      * apply Z.eqb_eq in Hy. subst y. destruct (Hrel x) as [_ Hx].
        unfold fm_dep_zone in Hx. rewrite Hv in Hx, Hs_x, Henv_x.
        apply Hx; assumption.
      * apply IHt; assumption.
    + intros y Hy Hv. simpl in Hy. rewrite orb_true_iff in Hy. destruct Hy as [Hy | Hy].
      * apply Z.eqb_eq in Hy. subst y. rewrite Hv in Henv_x.
        apply Henv_x. unfold deps_to_zone, deps_direct. simpl.
        rewrite Z.eqb_refl. reflexivity.
      * apply IHenv; assumption.
Qed.

Lemma eval_expr_noninterference_split :
  forall is_vol env1 env2 s1 s2 e,
    expr_pts_sound is_vol env1 s1 e ->
    (forall x, z_mem x (expr_all_deps e) = true -> is_vol x = false -> s1 x = s2 x) ->
    agree_vol_on is_vol (expr_all_deps e) env1 env2 ->
    eval_expr is_vol env1 s1 e = eval_expr is_vol env2 s2 e.
Proof.
  intros is_vol env1 env2 s1 s2 e.
  induction e as [n | x | addr IH pts | op e1 IH1 e2 IH2]; intros Hpts Hs Henv; simpl in *.
  - reflexivity.
  - unfold read_loc. destruct (is_vol x) eqn:Hv.
    + apply Henv; [| exact Hv].
      unfold expr_all_deps. simpl. rewrite Z.eqb_refl. reflexivity.
    + apply Hs; [| exact Hv].
      unfold expr_all_deps. simpl. rewrite Z.eqb_refl. reflexivity.
  - destruct Hpts as [Hpts_addr Hmem].
    assert (Haddr_eq : eval_expr is_vol env1 s1 addr = eval_expr is_vol env2 s2 addr).
    { apply IH; [exact Hpts_addr | | ].
      - intros y Hy Hv. apply Hs; [| exact Hv].
        unfold expr_all_deps in *. simpl. rewrite z_mem_union, Hy, orb_true_r. reflexivity.
      - intros y Hy Hv. apply Henv; [| exact Hv].
        unfold expr_all_deps in *. simpl. rewrite z_mem_union, Hy, orb_true_r. reflexivity. }
    rewrite <- Haddr_eq. unfold read_loc.
    destruct (is_vol (eval_expr is_vol env1 s1 addr)) eqn:Hv.
    + apply Henv; [| exact Hv]. unfold expr_all_deps. simpl. rewrite z_mem_union, Hmem. reflexivity.
    + apply Hs; [| exact Hv]. unfold expr_all_deps. simpl. rewrite z_mem_union, Hmem. reflexivity.
  - destruct Hpts as [Hp1 Hp2].
    assert (Hsub1 : z_subset (expr_all_deps e1) (expr_all_deps (EBinop op e1 e2)) = true).
    { unfold expr_all_deps. simpl. rewrite z_subset_spec. intros x Hx.
      rewrite z_mem_union, orb_true_iff in *. destruct Hx as [Hx | Hx].
      - left. rewrite z_mem_union, Hx. reflexivity.
      - right. rewrite z_mem_union, Hx. reflexivity. }
    assert (Hsub2 : z_subset (expr_all_deps e2) (expr_all_deps (EBinop op e1 e2)) = true).
    { unfold expr_all_deps. simpl. rewrite z_subset_spec. intros x Hx.
      rewrite z_mem_union, orb_true_iff in *. destruct Hx as [Hx | Hx].
      - left. rewrite z_mem_union, Hx, orb_true_r. reflexivity.
      - right. rewrite z_mem_union, Hx, orb_true_r. reflexivity. }
    rewrite (IH1 Hp1).
    + rewrite (IH2 Hp2); [reflexivity | | ];
      intros y Hy Hv; [apply Hs | apply Henv]; try exact Hv;
      rewrite z_subset_spec in Hsub2; apply Hsub2, Hy.
    + intros y Hy Hv. apply Hs; [| exact Hv]. rewrite z_subset_spec in Hsub1. apply Hsub1, Hy.
    + intros y Hy Hv. apply Henv; [| exact Hv]. rewrite z_subset_spec in Hsub1. apply Hsub1, Hy.
Qed.

Lemma fm_eval_expr_sound_s :
  forall is_vol s1 s2 env1 env2 m t1 t2 e de,
    fm_sound_rel is_vol s1 s2 env1 env2 (FM_Map m) t1 t2 ->
    expr_pts_sound is_vol env1 t1 e ->
    fm_eval_expr_deps is_vol (FM_Map m) e = Some de ->
    agree_on (deps_to_zone de) s1 s2 ->
    agree_on (deps_to_zone de) env1 env2 ->
    eval_expr is_vol env1 t1 e = eval_expr is_vol env2 t2 e.
Proof.
  intros is_vol s1 s2 env1 env2 m t1 t2 e de Hrel Hpts Heval Hs Henv.
  unfold fm_eval_expr_deps, fm_substitute in Heval.
  destruct (deps_is_bot (mkDeps (expr_direct_deps e) (expr_addr_deps e))) eqn:Hbot.
  - injection Heval as Hde. subst de.
    unfold deps_is_bot in Hbot. simpl in Hbot.
    destruct (expr_direct_deps e) eqn:Hd; [| discriminate].
    destruct (expr_addr_deps e) eqn:Ha; [| discriminate].
    apply eval_expr_noninterference_split; [exact Hpts | | ];
    intros y Hy _; unfold expr_all_deps in Hy; rewrite Hd, Ha in Hy; discriminate.
  - injection Heval as Hde. subst de.
    assert (Hmem_union : forall k,
      z_mem k (deps_to_zone (fm_find_zone_assoc is_vol m (expr_direct_deps e))) = true \/
      z_mem k (deps_to_zone (fm_find_zone_assoc is_vol m (expr_addr_deps e))) = true ->
      z_mem k (deps_to_zone (mkDeps (d_data (fm_find_zone_assoc is_vol m (expr_direct_deps e)))
               (z_union (d_indirect (fm_find_zone_assoc is_vol m (expr_direct_deps e)))
                        (deps_to_zone (fm_find_zone_assoc is_vol m (expr_addr_deps e)))))) = true).
    { intros k Hk. unfold deps_to_zone in *. simpl in *.
      repeat rewrite z_mem_union in *.
      destruct Hk as [Hk | Hk]; rewrite orb_true_iff in *; destruct Hk as [Hk | Hk];
      try (left; exact Hk); right; rewrite orb_true_iff.
      - left. exact Hk.
      - right. rewrite orb_true_iff. left. exact Hk.
      - right. rewrite orb_true_iff. right. exact Hk. }
    destruct (fm_find_zone_assoc_agree_s is_vol s1 s2 env1 env2 m t1 t2 (expr_direct_deps e) Hrel) as [Hdt Hde_v].
    + intros k Hk. apply Hs, Hmem_union. left. exact Hk.
    + intros k Hk. apply Henv, Hmem_union. left. exact Hk.
    + destruct (fm_find_zone_assoc_agree_s is_vol s1 s2 env1 env2 m t1 t2 (expr_addr_deps e) Hrel) as [Hat Hae_v].
      * intros k Hk. apply Hs, Hmem_union. right. exact Hk.
      * intros k Hk. apply Henv, Hmem_union. right. exact Hk.
      * apply eval_expr_noninterference_split; [exact Hpts | | ];
        intros y Hy Hv; unfold expr_all_deps in Hy; rewrite z_mem_union, orb_true_iff in Hy;
        destruct Hy; try (apply Hdt; assumption); try (apply Hat; assumption);
        try (apply Hde_v; assumption); try (apply Hae_v; assumption).
Qed.

Lemma fm_sound_rel_write_exact :
  forall is_vol s1 s2 env1 env2 m t1 t2 x v1 v2 d,
    fm_sound_rel is_vol s1 s2 env1 env2 (FM_Map m) t1 t2 ->
    (agree_on (deps_to_zone d) s1 s2 -> agree_on (deps_to_zone d) env1 env2 -> v1 = v2) ->
    fm_sound_rel is_vol s1 s2 env1 env2 (fm_bind is_vol true (FM_Map m) [x] d)
                 (store_upd t1 x v1) (store_upd t2 x v2).
Proof.
  intros is_vol s1 s2 env1 env2 m t1 t2 x v1 v2 d Hrel Hv y.
  simpl. destruct (Z.eqb y x) eqn:Hyx.
  - apply Z.eqb_eq in Hyx. subst y.
    unfold assoc_bind_one.
    destruct (is_vol x) eqn:Hvx; simpl; rewrite assoc_find_set_eq.
    + split; [intro; discriminate |].
      intros Hs Henv. rewrite !store_upd_eq. apply Hv; intros k Hk;
      [apply Hs | apply Henv]; unfold fm_dep_zone; rewrite Hvx, assoc_find_set_eq, z_mem_add;
      rewrite dou_zone_for_join; unfold dou_zone_for, dou_deps_for;
      rewrite z_mem_deps_to_zone_join, Hk, !orb_true_r; reflexivity.
    + split; [intros _ Hc; discriminate |].
      intros Hs Henv. rewrite !store_upd_eq. apply Hv; intros k Hk;
      [apply Hs | apply Henv]; unfold fm_dep_zone; rewrite Hvx, assoc_find_set_eq; exact Hk.
  - apply Z.eqb_neq in Hyx.
    rewrite assoc_bind_one_unchanged_other; [| exact Hyx].
    rewrite !store_upd_neq; [| exact Hyx | exact Hyx].
    destruct (Hrel y) as [Hun Hag]. split.
    + exact Hun.
    + unfold fm_dep_zone in *. rewrite assoc_bind_one_unchanged_other; [| exact Hyx]. exact Hag.
Qed.

Lemma fm_sound_rel_write_store :
  forall is_vol s1 s2 env1 env2 m t1 t2 a1 a2 v1 v2 targets d,
    fm_sound_rel is_vol s1 s2 env1 env2 (FM_Map m) t1 t2 ->
    z_mem a1 targets = true ->
    z_mem a2 targets = true ->
    (agree_on (deps_to_zone d) s1 s2 -> agree_on (deps_to_zone d) env1 env2 -> a1 = a2 /\ v1 = v2) ->
    fm_sound_rel is_vol s1 s2 env1 env2 (fm_bind is_vol true (FM_Map m) targets d)
                 (store_upd t1 a1 v1) (store_upd t2 a2 v2).
Proof.
  intros is_vol s1 s2 env1 env2 m t1 t2 a1 a2 v1 v2 targets d Hrel Ha1 Ha2 Hav.
  destruct targets as [| z0 [| z1 zrest]].
  - discriminate.
  - simpl in Ha1, Ha2. rewrite orb_false_r, Z.eqb_eq in Ha1, Ha2. subst a1 a2.
    apply fm_sound_rel_write_exact; [exact Hrel |].
    intros Hs Henv. destruct (Hav Hs Henv) as [_ Heq]. exact Heq.
  - unfold fm_bind. simpl (true && _). intro y.
    destruct (z_mem y (z0 :: z1 :: zrest)) eqn:Hy.
    + destruct (assoc_bind_zone_contains is_vol false m (z0 :: z1 :: zrest) d y Hy)
        as [d' [Hcase [Hd_sub Hweak]]].
      split.
      * intros _ Hc. destruct Hcase as [Hc' | Hc']; rewrite Hc in Hc'; discriminate.
      * intros Hs Henv.
        assert (Hda_s : agree_on (deps_to_zone d) s1 s2).
        { intros k Hk. apply Hs. apply fm_dep_zone_contains_dou.
          destruct Hcase as [Hc | Hc]; rewrite Hc; unfold dou_zone_for, dou_deps_for; simpl.
          - apply Hd_sub, Hk.
          - rewrite z_mem_deps_to_zone_join, (Hd_sub k Hk). reflexivity. }
        assert (Hda_e : agree_on (deps_to_zone d) env1 env2).
        { intros k Hk. apply Henv. apply fm_dep_zone_contains_dou.
          destruct Hcase as [Hc | Hc]; rewrite Hc; unfold dou_zone_for, dou_deps_for; simpl.
          - apply Hd_sub, Hk.
          - rewrite z_mem_deps_to_zone_join, (Hd_sub k Hk). reflexivity. }
        destruct (Hav Hda_s Hda_e) as [Ha_eq Hv_eq]. subst a2.
        destruct (Z.eqb y a1) eqn:Hya.
        -- apply Z.eqb_eq in Hya. subst y. rewrite !store_upd_eq. exact Hv_eq.
        -- apply Z.eqb_neq in Hya. rewrite !store_upd_neq; [| exact Hya | exact Hya].
           destruct (Hrel y) as [_ Hy_ag]. apply Hy_ag; intros k Hk;
           [apply Hs | apply Henv]; unfold fm_dep_zone in *; destruct (is_vol y).
           ++ rewrite z_mem_add, orb_true_iff in *. destruct Hk as [Hk | Hk]; [left; exact Hk | right; apply Hweak; auto].
           ++ apply Hweak; auto.
           ++ rewrite z_mem_add, orb_true_iff in *. destruct Hk as [Hk | Hk]; [left; exact Hk | right; apply Hweak; auto].
           ++ apply Hweak; auto.
    + assert (Hne1 : y <> a1). { intro Heq. subst. rewrite Ha1 in Hy. discriminate. }
      assert (Hne2 : y <> a2). { intro Heq. subst. rewrite Ha2 in Hy. discriminate. }
      rewrite !store_upd_neq by assumption.
      destruct (Hrel y) as [Hun Hag].
      assert (Hsame : assoc_find (assoc_bind_zone is_vol false m (z0 :: z1 :: zrest) d) y = assoc_find m y).
      { apply assoc_bind_zone_outside. exact Hy. }
      split.
      * rewrite Hsame. exact Hun.
      * unfold fm_dep_zone in *. rewrite Hsame. exact Hag.
Qed.

Lemma fm_sound_rel_zero_range :
  forall is_vol s1 s2 env1 env2 ctrl m t1 t2 base len,
    fm_sound_rel is_vol s1 s2 env1 env2 (FM_Map m) t1 t2 ->
    fm_sound_rel is_vol s1 s2 env1 env2
      (FM_Map (assoc_zero_range is_vol ctrl m base len))
      (store_zero_range t1 base len) (store_zero_range t2 base len).
Proof.
  intros is_vol s1 s2 env1 env2 ctrl m t1 t2 base len.
  revert m t1 t2 base. induction len as [| n IH]; intros m t1 t2 base Hrel; simpl.
  - exact Hrel.
  - apply IH.
    pose proof (fm_sound_rel_write_exact is_vol s1 s2 env1 env2 m t1 t2 base 0 0
                  (deps_indirect ctrl) Hrel (fun _ _ => eq_refl)) as Hstep.
    exact Hstep.
Qed.

Lemma fm_sound_rel_array_inits :
  forall is_vol s1 s2 env1 env2 ctrl base inits fm t1 t2,
    fm_sound_rel is_vol s1 s2 env1 env2 fm t1 t2 ->
    (forall s idx e, In (idx, e) inits -> expr_pts_sound is_vol env1 s e) ->
    fm_sound_rel is_vol s1 s2 env1 env2
      (fm_fold_array_inits is_vol ctrl base inits fm)
      (exec_array_inits is_vol env1 base inits t1)
      (exec_array_inits is_vol env2 base inits t2).
Proof.
  intros is_vol s1 s2 env1 env2 ctrl base inits.
  induction inits as [| [idx e] tl IH]; intros fm t1 t2 Hrel Hpts; simpl.
  - exact Hrel.
  - destruct fm as [| | m]; [contradiction |
      destruct (fm_eval_expr_deps is_vol FM_Top e);
      [apply IH; [exact I | intros s idx' e' Hin; apply (Hpts s idx' e'); right; exact Hin] | exact I] | ].
    destruct (fm_eval_expr_deps is_vol (FM_Map m) e) as [de |] eqn:Heval; [| exact I].
    apply IH.
    + apply fm_sound_rel_write_exact; [exact Hrel |].
      intros Hs Henv. eapply fm_eval_expr_sound_s; [exact Hrel | | exact Heval | | ].
      * apply Hpts with (idx := idx). left. reflexivity.
      * intros k Hk. apply Hs. rewrite z_mem_deps_to_zone_add_ind, Hk. reflexivity.
      * intros k Hk. apply Henv. rewrite z_mem_deps_to_zone_add_ind, Hk. reflexivity.
    + intros s idx' e' Hin. apply Hpts with (idx := idx'). right. exact Hin.
Qed.

Lemma fm_sound_rel_asm_outs :
  forall is_vol s1 s2 env1 env2 ctrl outs delta m t1 t2,
    fm_sound_rel is_vol s1 s2 env1 env2 (FM_Map m) t1 t2 ->
    fm_sound_rel is_vol s1 s2 env1 env2
      (FM_Map (assoc_bind_zone is_vol false m outs (deps_indirect ctrl)))
      (exec_asm_outs outs delta t1) (exec_asm_outs outs delta t2).
Proof.
  intros is_vol s1 s2 env1 env2 ctrl outs delta.
  induction outs as [| y tl IH]; intros m t1 t2 Hrel; simpl.
  - exact Hrel.
  - apply IH. intro x.
    destruct (Z.eqb x y) eqn:Hxy.
    + apply Z.eqb_eq in Hxy. subst x.
      unfold assoc_bind_one. simpl. rewrite assoc_find_set_eq, !store_upd_eq.
      split.
      * intros _ Hc. destruct (assoc_find m y); simpl in Hc; discriminate.
      * intros Hs Henv. f_equal. destruct (Hrel y) as [_ Hy].
        apply Hy; intros k Hk; [apply Hs | apply Henv];
        unfold fm_dep_zone in *; rewrite assoc_find_set_eq;
        destruct (is_vol y);
        try (rewrite z_mem_add, orb_true_iff in *; destruct Hk as [Hk | Hk];
          [left; exact Hk | right; rewrite dou_zone_for_join, Hk; reflexivity]);
        rewrite dou_zone_for_join, Hk; reflexivity.
    + apply Z.eqb_neq in Hxy.
      rewrite assoc_bind_one_unchanged_other; [| exact Hxy].
      rewrite !store_upd_neq; [| exact Hxy | exact Hxy].
      destruct (Hrel x) as [Hun Hag]. split; [exact Hun |].
      unfold fm_dep_zone in *. rewrite assoc_bind_one_unchanged_other; [| exact Hxy]. exact Hag.
Qed.

(** Single-branch preservation and non-bottom lemmas. *)
Lemma wloop_iter_not_bottom : forall is_vol ctrl c step_body n m,
  (forall c' m0, step_body c' (FM_Map m0) <> FM_Bottom) ->
  wloop_iter is_vol ctrl c step_body n (FM_Map m) <> FM_Bottom.
Proof.
  intros is_vol ctrl c step_body n.
  induction n as [| n' IH]; intros m Hstep; simpl; [discriminate |].
  destruct (fm_eval_expr_deps is_vol (FM_Map m) c) as [dc |]; [| discriminate].
  destruct (step_body (z_union ctrl (deps_to_zone dc)) (FM_Map m)) as [| | m1] eqn:Hs.
  - exfalso. eapply Hstep. exact Hs.
  - simpl. destruct n'; discriminate.
  - simpl (fm_join _ _). destruct (fm_le_sound _ (FM_Map m)); [discriminate | apply IH; exact Hstep].
Qed.

Lemma from_stmt_clean_not_bottom : forall fuel is_vol ctrl st m,
  from_stmt_clean fuel is_vol ctrl st (FM_Map m) <> FM_Bottom.
Proof.
  intros fuel is_vol ctrl st. revert ctrl.
  induction st as [| x e | addr e targets | base len inits | s1 IH1 s2 IH2 | c s1 IH1 s2 IH2 | c body IHb | outs delta];
  intros ctrl m.
  - simpl. discriminate.
  - simpl. destruct (fm_eval_expr_deps is_vol (FM_Map m) e); discriminate.
  - simpl. destruct (fm_eval_expr_deps is_vol (FM_Map m) addr), (fm_eval_expr_deps is_vol (FM_Map m) e); discriminate.
  - simpl. generalize (assoc_zero_range is_vol ctrl m base len).
    induction inits as [| [idx e] tl IHl]; intro m0; simpl; [discriminate |].
    destruct (fm_eval_expr_deps is_vol (FM_Map m0) e); [apply IHl | discriminate].
  - simpl. destruct (from_stmt_clean fuel is_vol ctrl s1 (FM_Map m)) as [| | m1] eqn:H1.
    + exfalso. eapply IH1. exact H1.
    + destruct s2; discriminate.
    + apply IH2.
  - simpl. destruct (fm_eval_expr_deps is_vol (FM_Map m) c) as [dc |]; [| discriminate].
    destruct (from_stmt_clean fuel is_vol (z_union ctrl (deps_to_zone dc)) s1 (FM_Map m)) eqn:H1;
    [exfalso; eapply IH1; exact H1 | | ];
    destruct (from_stmt_clean fuel is_vol (z_union ctrl (deps_to_zone dc)) s2 (FM_Map m)) eqn:H2;
    try (exfalso; eapply IH2; exact H2); discriminate.
  - change (from_stmt_clean fuel is_vol ctrl (SWhile c body) (FM_Map m)) with
      (wloop_iter is_vol ctrl c (fun c' cur => from_stmt_clean fuel is_vol c' body cur) (S fuel) (FM_Map m)).
    apply wloop_iter_not_bottom. intros c' m0. apply IHb.
  - simpl. discriminate.
Qed.

Lemma wloop_inv : forall fuel is_vol ctrl c body n cur m_fix,
  wloop_iter is_vol ctrl c (fun c' cur0 => from_stmt_clean fuel is_vol c' body cur0) n cur = FM_Map m_fix ->
  fm_le_sound cur (FM_Map m_fix) = true /\
  exists dc,
    fm_eval_expr_deps is_vol (FM_Map m_fix) c = Some dc /\
    fm_le_sound (from_stmt_clean fuel is_vol (z_union ctrl (deps_to_zone dc)) body (FM_Map m_fix))
                (FM_Map m_fix) = true.
Proof.
  intros fuel is_vol ctrl c body n.
  induction n as [| n' IH]; intros cur m_fix Hres; simpl in Hres.
  - discriminate.
  - destruct cur as [| | m]; try discriminate.
    destruct (fm_eval_expr_deps is_vol (FM_Map m) c) as [dc |] eqn:Hc; [| discriminate].
    destruct (fm_le_sound (fm_join (FM_Map m)
               (from_stmt_clean fuel is_vol (z_union ctrl (deps_to_zone dc)) body (FM_Map m)))
               (FM_Map m)) eqn:Hle.
    + injection Hres as <-. split; [apply fm_le_sound_refl |].
      exists dc. split; [exact Hc |].
      eapply fm_le_sound_trans; [apply fm_le_sound_join_r | exact Hle].
    + destruct (IH _ _ Hres) as [Hle_next Hpost].
      split; [| exact Hpost].
      eapply fm_le_sound_trans; [apply fm_le_sound_join_l | exact Hle_next].
Qed.

(** Note: [from_stmt_clean] takes an analysis budget [afuel] independent of
    execution [efuel]! Let us prove single-side preservation and full two-side
    relational non-interference by induction on execution fuel [efuel]. *)
Lemma assoc_zero_range_single_ne : forall is_vol ctrl m base len t x,
  (store_zero_range t base len x = t x /\
   assoc_find (assoc_zero_range is_vol ctrl m base len) x = assoc_find m x) \/
  (assoc_find (assoc_zero_range is_vol ctrl m base len) x <> Unassigned /\
   forall k, z_mem k ctrl = true ->
   z_mem k (dou_zone_for x (assoc_find (assoc_zero_range is_vol ctrl m base len) x)) = true).
Proof.
  intros is_vol ctrl m base len. revert m base.
  induction len as [| n IH]; intros m base t x; simpl.
  - left. split; reflexivity.
  - destruct (IH (assoc_bind_one is_vol true m base (deps_indirect ctrl)) (base + 1)
                 (store_upd t base 0) x) as [[Ht Hf] | Hctrl].
    + rewrite Ht, Hf. destruct (Z.eqb x base) eqn:Hxb.
      * apply Z.eqb_eq in Hxb. subst x. right. unfold assoc_bind_one.
        destruct (true && negb (is_vol base)); rewrite assoc_find_set_eq; split.
        -- discriminate.
        -- intros k Hk. unfold dou_zone_for, dou_deps_for, deps_to_zone, deps_indirect. simpl. exact Hk.
        -- destruct (assoc_find m base); discriminate.
        -- intros k Hk. rewrite dou_zone_for_join. unfold dou_zone_for, dou_deps_for.
           rewrite z_mem_deps_to_zone_join. unfold deps_to_zone, deps_indirect. simpl.
           rewrite Hk, !orb_true_r. reflexivity.
      * apply Z.eqb_neq in Hxb. rewrite store_upd_neq; [| exact Hxb].
        rewrite assoc_bind_one_unchanged_other; [| exact Hxb].
        left. split; reflexivity.
    + right. exact Hctrl.
Qed.

Lemma fm_fold_array_inits_single_ne : forall is_vol env ctrl base inits m m' t x,
  fm_fold_array_inits is_vol ctrl base inits (FM_Map m) = FM_Map m' ->
  (exec_array_inits is_vol env base inits t x = t x /\
   assoc_find m' x = assoc_find m x) \/
  (assoc_find m' x <> Unassigned /\
   forall k, z_mem k ctrl = true -> z_mem k (dou_zone_for x (assoc_find m' x)) = true).
Proof.
  intros is_vol env ctrl base inits.
  induction inits as [| [idx e] tl IH]; intros m m' t x Hfm; simpl in *.
  - injection Hfm as <-. left. split; reflexivity.
  - destruct (fm_eval_expr_deps is_vol (FM_Map m) e) as [de |] eqn:He; [| discriminate].
    destruct (IH (assoc_bind_one is_vol true m (base + Z.of_nat idx) (deps_add_indirect de ctrl))
                 m' (store_upd t (base + Z.of_nat idx) (eval_expr is_vol env t e)) x Hfm)
      as [[Ht Hf] | Hctrl].
    + rewrite Ht, Hf. destruct (Z.eqb x (base + Z.of_nat idx)) eqn:Hx.
      * apply Z.eqb_eq in Hx. subst x. right. unfold assoc_bind_one.
        destruct (true && negb (is_vol (base + Z.of_nat idx))); rewrite assoc_find_set_eq; split.
        -- discriminate.
        -- intros k Hk. unfold dou_zone_for, dou_deps_for.
           rewrite z_mem_deps_to_zone_add_ind, Hk, orb_true_r. reflexivity.
        -- destruct (assoc_find m _); discriminate.
        -- intros k Hk. rewrite dou_zone_for_join. unfold dou_zone_for, dou_deps_for.
           rewrite z_mem_deps_to_zone_join, z_mem_deps_to_zone_add_ind, Hk, !orb_true_r. reflexivity.
      * apply Z.eqb_neq in Hx. rewrite store_upd_neq; [| exact Hx].
        rewrite assoc_bind_one_unchanged_other; [| exact Hx].
        left. split; reflexivity.
    + right. exact Hctrl.
Qed.

Lemma dou_le_non_unassigned : forall u1 u2,
  u1 <> Unassigned -> dou_le u1 u2 = true -> u2 <> Unassigned.
Proof.
  intros [| d1 | d1] [| d2 | d2] Hne Hle; simpl in *; try contradiction; try discriminate.
Qed.

Lemma dou_le_join_lub : forall u1 u2,
  dou_le u2 u1 = true -> dou_le (dou_join u1 u2) u1 = true.
Proof.
  intros [| [a1 b1] | [a1 b1]] [| [a2 b2] | [a2 b2]] Hle; simpl in *; try discriminate; try reflexivity;
  unfold deps_sub in *; simpl in *; repeat rewrite andb_true_iff in *; try destruct Hle;
  split; try apply z_subset_refl; apply z_subset_union_lub; try apply z_subset_refl; assumption.
Qed.

Lemma from_stmt_single_side_ne :
  forall efuel afuel is_vol env ctrl st m m' t t',
    stmt_pts_ok is_vol env st ->
    exec_stmt efuel is_vol env t st = Some t' ->
    from_stmt_clean afuel is_vol ctrl st (FM_Map m) = FM_Map m' ->
    forall x,
      (t' x = t x /\ dou_le (assoc_find m x) (assoc_find m' x) = true) \/
      (assoc_find m' x <> Unassigned /\
       forall k, z_mem k ctrl = true -> z_mem k (dou_zone_for x (assoc_find m' x)) = true).
Proof.
  induction efuel as [| efuel' IH]; intros afuel is_vol env ctrl st m m' t t' Hpts Hexec Hfm x.
  - discriminate.
  - destruct st as [| y e | addr e targets | base len inits | s1 s2 | c s1 s2 | c body | outs delta]; simpl in *.
    + injection Hexec as <-. injection Hfm as <-. left. split; [reflexivity | apply dou_le_refl].
    + injection Hexec as <-.
      destruct (fm_eval_expr_deps is_vol (FM_Map m) e) as [de |]; [| discriminate].
      injection Hfm as <-.
      destruct (Z.eqb x y) eqn:Hxy.
      * apply Z.eqb_eq in Hxy. subst x. right. unfold assoc_bind_one.
        destruct (true && negb (is_vol y)); rewrite assoc_find_set_eq; split.
        -- discriminate.
        -- intros k Hk. unfold dou_zone_for, dou_deps_for.
           rewrite z_mem_deps_to_zone_add_ind, Hk, orb_true_r. reflexivity.
        -- destruct (assoc_find m y); discriminate.
        -- intros k Hk. rewrite dou_zone_for_join. unfold dou_zone_for, dou_deps_for.
           rewrite z_mem_deps_to_zone_join, z_mem_deps_to_zone_add_ind, Hk, !orb_true_r. reflexivity.
      * apply Z.eqb_neq in Hxy. rewrite store_upd_neq; [| exact Hxy].
        rewrite assoc_bind_one_unchanged_other; [| exact Hxy].
        left. split; [reflexivity | apply dou_le_refl].
    + injection Hexec as <-.
      destruct (fm_eval_expr_deps is_vol (FM_Map m) addr) as [da |]; [| discriminate].
      destruct (fm_eval_expr_deps is_vol (FM_Map m) e) as [de |]; [| discriminate].
      injection Hfm as <-.
      destruct (z_mem x targets) eqn:Hxt.
      * right.
        destruct (assoc_bind_zone_contains is_vol (match targets with [_] => true | _ => false end)
                    m targets (deps_add_indirect de (z_union ctrl (deps_to_zone da))) x Hxt)
          as [d' [Hcase [Hsub _]]].
        split.
        -- destruct Hcase as [Hc | Hc]; rewrite Hc; discriminate.
        -- intros k Hk.
           assert (Hkin : z_mem k (deps_to_zone d') = true).
           { apply Hsub. rewrite z_mem_deps_to_zone_add_ind, z_mem_union, Hk, orb_true_r. reflexivity. }
           destruct Hcase as [Hc | Hc]; rewrite Hc; unfold dou_zone_for, dou_deps_for; simpl.
           ++ exact Hkin.
           ++ rewrite z_mem_deps_to_zone_join, Hkin. reflexivity.
      * destruct (Hpts t) as [_ [_ Hmem]].
        assert (Hne : x <> eval_expr is_vol env t addr).
        { intro Heq. subst. rewrite Hmem in Hxt. discriminate. }
        rewrite store_upd_neq; [| exact Hne].
        rewrite assoc_bind_zone_outside; [| exact Hxt].
        left. split; [reflexivity | apply dou_le_refl].
    + injection Hexec as <-.
      destruct (fm_fold_array_inits_single_ne is_vol env ctrl base inits
                  (assoc_zero_range is_vol ctrl m base len) m' (store_zero_range t base len) x Hfm)
        as [[Ht Hf] | Hctrl].
      * rewrite Ht.
        destruct (assoc_zero_range_single_ne is_vol ctrl m base len t x) as [[Ht0 Hf0] | [Hne0 Hctrl0]].
        -- left. rewrite Ht0, Hf, Hf0. split; [reflexivity | apply dou_le_refl].
        -- right. rewrite Hf. split; [exact Hne0 | exact Hctrl0].
      * right. exact Hctrl.
    + destruct Hpts as [Hp1 Hp2].
      destruct (exec_stmt efuel' is_vol env t s1) as [t1 |] eqn:He1; [| discriminate].
      destruct (from_stmt_clean afuel is_vol ctrl s1 (FM_Map m)) as [| | m1] eqn:Hfm1;
      [exfalso; eapply from_stmt_clean_not_bottom; exact Hfm1 | destruct s2; discriminate | ].
      destruct (IH afuel is_vol env ctrl s1 m m1 t t1 Hp1 He1 Hfm1 x) as [[Ht1 Hle1] | [Hne1 Hctrl1]];
      destruct (IH afuel is_vol env ctrl s2 m1 m' t1 t' Hp2 Hexec Hfm x) as [[Ht2 Hle2] | [Hne2 Hctrl2]].
      * left. split; [congruence | eapply dou_le_trans; eassumption].
      * right. split; assumption.
      * right. split.
        -- eapply dou_le_non_unassigned; eassumption.
        -- intros k Hk. eapply dou_le_zone; [exact Hle2 | apply Hctrl1, Hk].
      * right. split; assumption.
    + destruct Hpts as [_ [Hp1 Hp2]].
      destruct (fm_eval_expr_deps is_vol (FM_Map m) c) as [dc |]; [| discriminate].
      destruct (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) s1 (FM_Map m)) as [| | m1] eqn:Hf1;
      [exfalso; eapply from_stmt_clean_not_bottom; exact Hf1 |
       destruct (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) s2 (FM_Map m)) eqn:Hf2;
       [exfalso; eapply from_stmt_clean_not_bottom; exact Hf2 | discriminate | discriminate] | ].
      destruct (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) s2 (FM_Map m)) as [| | m2] eqn:Hf2;
      [exfalso; eapply from_stmt_clean_not_bottom; exact Hf2 | discriminate | ].
      simpl in Hfm. injection Hfm as <-. rewrite assoc_find_join.
      destruct (Z.eqb (eval_expr is_vol env t c) 0).
      * destruct (IH afuel is_vol env (z_union ctrl (deps_to_zone dc)) s2 m m2 t t' Hp2 Hexec Hf2 x) as [[Ht Hle] | [Hne Hc]].
        -- left. split; [exact Ht | eapply dou_le_trans; [exact Hle | apply dou_le_join_r]].
        -- right. split.
           ++ destruct (assoc_find m1 x), (assoc_find m2 x); simpl; try contradiction; discriminate.
           ++ intros k Hk. rewrite dou_zone_for_join, orb_true_iff. right.
              apply Hc. rewrite z_mem_union, Hk. reflexivity.
      * destruct (IH afuel is_vol env (z_union ctrl (deps_to_zone dc)) s1 m m1 t t' Hp1 Hexec Hf1 x) as [[Ht Hle] | [Hne Hc]].
        -- left. split; [exact Ht | eapply dou_le_trans; [exact Hle | apply dou_le_join_l]].
        -- right. split.
           ++ destruct (assoc_find m1 x), (assoc_find m2 x); simpl; try contradiction; discriminate.
           ++ intros k Hk. rewrite dou_zone_for_join, orb_true_iff. left.
              apply Hc. rewrite z_mem_union, Hk. reflexivity.
    + destruct Hpts as [Hpc Hpb].
      assert (Hfm_w : wloop_iter is_vol ctrl c (fun c' cur => from_stmt_clean afuel is_vol c' body cur)
                        (S afuel) (FM_Map m) = FM_Map m') by exact Hfm.
      destruct (wloop_inv afuel is_vol ctrl c body (S afuel) (FM_Map m) m' Hfm_w)
        as [Hle_init [dc [Hdc Hle_body]]].
      destruct (Z.eqb (eval_expr is_vol env t c) 0) eqn:Hcond.
      * injection Hexec as <-. left. split; [reflexivity | apply fm_le_sound_pointwise; exact Hle_init].
      * destruct (exec_stmt efuel' is_vol env t body) as [t1 |] eqn:Heb; [| discriminate].
        destruct (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) body (FM_Map m')) as [| | m_step] eqn:Hstep;
        [exfalso; eapply from_stmt_clean_not_bottom; exact Hstep | simpl in Hle_body; discriminate | ].
        assert (Hfix_self : from_stmt_clean afuel is_vol ctrl (SWhile c body) (FM_Map m') = FM_Map m').
        { change (from_stmt_clean afuel is_vol ctrl (SWhile c body) (FM_Map m')) with
            (wloop_iter is_vol ctrl c (fun c' cur => from_stmt_clean afuel is_vol c' body cur) (S afuel) (FM_Map m')).
          cbn [wloop_iter]. rewrite Hdc, Hstep.
          assert (Hjoin_le : fm_le_sound (fm_join (FM_Map m') (FM_Map m_step)) (FM_Map m') = true).
          { simpl (fm_join _ _). simpl (fm_le_sound _ _).
            rewrite forallb_forall. intros y _. rewrite assoc_find_join.
            apply dou_le_join_lub. apply fm_le_sound_pointwise. exact Hle_body. }
          rewrite Hjoin_le. reflexivity. }
        destruct (IH afuel is_vol env (z_union ctrl (deps_to_zone dc)) body m' m_step t t1 Hpb Heb Hstep x)
          as [[Ht1 _] | [Hne1 Hctrl1]];
        destruct (IH afuel is_vol env ctrl (SWhile c body) m' m' t1 t' (conj Hpc Hpb) Hexec Hfix_self x)
          as [[Ht2 _] | [Hne2 Hctrl2]].
        -- left. split; [congruence | apply fm_le_sound_pointwise; exact Hle_init].
        -- right. split; assumption.
        -- right. split.
           ++ eapply dou_le_non_unassigned; [exact Hne1 | apply fm_le_sound_pointwise; exact Hle_body].
           ++ intros k Hk. eapply dou_le_zone; [apply fm_le_sound_pointwise; exact Hle_body |].
              apply Hctrl1. rewrite z_mem_union, Hk. reflexivity.
        -- right. split; assumption.
    + injection Hexec as <-. injection Hfm as <-.
      destruct (z_mem x outs) eqn:Hxo.
      * right.
        destruct (assoc_bind_zone_contains is_vol false m outs (deps_indirect ctrl) x Hxo)
          as [d' [Hcase [Hsub _]]].
        split.
        -- destruct Hcase as [Hc | Hc]; rewrite Hc; discriminate.
        -- intros k Hk.
           assert (Hkin : z_mem k (deps_to_zone d') = true).
           { apply Hsub. unfold deps_to_zone, deps_indirect. simpl. exact Hk. }
           destruct Hcase as [Hc | Hc]; rewrite Hc; unfold dou_zone_for, dou_deps_for; simpl.
           ++ exact Hkin.
           ++ rewrite z_mem_deps_to_zone_join, Hkin. reflexivity.
      * rewrite exec_asm_outs_outside; [| exact Hxo].
        rewrite assoc_bind_zone_outside; [| exact Hxo].
        left. split; [reflexivity | apply dou_le_refl].
Qed.

(** Helper for single-side loop execution when [c] disagrees between two runs. *)
Lemma while_single_side_dc :
  forall efuel afuel is_vol env ctrl c body m_fix dc t t',
    stmt_pts_ok is_vol env (SWhile c body) ->
    exec_stmt efuel is_vol env t (SWhile c body) = Some t' ->
    fm_eval_expr_deps is_vol (FM_Map m_fix) c = Some dc ->
    fm_le_sound (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) body (FM_Map m_fix))
                (FM_Map m_fix) = true ->
    forall x,
      t' x = t x \/
      (assoc_find m_fix x <> Unassigned /\
       forall k, z_mem k (deps_to_zone dc) = true ->
                 z_mem k (dou_zone_for x (assoc_find m_fix x)) = true).
Proof.
  induction efuel as [| efuel' IH];
  intros afuel is_vol env ctrl c body m_fix dc t t' Hpts Hexec Hdc Hle_body x.
  - discriminate.
  - simpl in Hexec. destruct (Z.eqb (eval_expr is_vol env t c) 0) eqn:Hcond.
    + injection Hexec as <-. left. reflexivity.
    + destruct (exec_stmt efuel' is_vol env t body) as [t1 |] eqn:Heb; [| discriminate].
      destruct Hpts as [Hpc Hpb].
      destruct (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) body (FM_Map m_fix))
        as [| | m_step] eqn:Hstep;
      [exfalso; eapply from_stmt_clean_not_bottom; exact Hstep | simpl in Hle_body; discriminate | ].
      destruct (from_stmt_single_side_ne efuel' afuel is_vol env (z_union ctrl (deps_to_zone dc))
                  body m_fix m_step t t1 Hpb Heb Hstep x) as [[Ht1 _] | [Hne1 Hc1]].
      * destruct (IH afuel is_vol env ctrl c body m_fix dc t1 t' (conj Hpc Hpb) Hexec Hdc ltac:(rewrite Hstep; exact Hle_body) x)
          as [Ht2 | Hc2].
        -- left. congruence.
        -- right. exact Hc2.
      * right. split.
        -- eapply dou_le_non_unassigned; [exact Hne1 | apply fm_le_sound_pointwise; exact Hle_body].
        -- intros k Hk. eapply dou_le_zone; [apply fm_le_sound_pointwise; exact Hle_body |].
           apply Hc1. rewrite z_mem_union, Hk, orb_true_r. reflexivity.
Qed.

Theorem from_sound_gen :
  forall efuel afuel is_vol s1 s2 env1 env2 ctrl st fm t1 t2 t1' t2',
    stmt_pts_ok is_vol env1 st ->
    stmt_pts_ok is_vol env2 st ->
    fm_sound_rel is_vol s1 s2 env1 env2 fm t1 t2 ->
    exec_stmt efuel is_vol env1 t1 st = Some t1' ->
    exec_stmt efuel is_vol env2 t2 st = Some t2' ->
    fm_sound_rel is_vol s1 s2 env1 env2 (from_stmt_clean afuel is_vol ctrl st fm) t1' t2'.
Proof.
  induction efuel as [| efuel' IH];
  intros afuel is_vol s1 s2 env1 env2 ctrl st fm t1 t2 t1' t2' Hp1 Hp2 Hrel He1 He2.
  - discriminate.
  - destruct fm as [| | m]; [contradiction | destruct st; exact I | ].
    destruct st as [| x e | addr e targets | base len inits | s1_st s2_st | c s1_st s2_st | c body | outs delta];
    cbn [exec_stmt from_stmt_clean stmt_pts_ok] in *.
    + injection He1 as <-. injection He2 as <-. exact Hrel.
    + injection He1 as <-. injection He2 as <-.
      destruct (fm_eval_expr_deps is_vol (FM_Map m) e) as [de |] eqn:He; [| exact I].
      apply fm_sound_rel_write_exact; [exact Hrel |].
      intros Hs Henv. eapply fm_eval_expr_sound_s; [exact Hrel | apply Hp1 | exact He | | ];
      intros k Hk; [apply Hs | apply Henv]; rewrite z_mem_deps_to_zone_add_ind, Hk; reflexivity.
    + injection He1 as <-. injection He2 as <-.
      destruct (fm_eval_expr_deps is_vol (FM_Map m) addr) as [da |] eqn:Ha; [| exact I].
      destruct (fm_eval_expr_deps is_vol (FM_Map m) e) as [de |] eqn:He; [| exact I].
      destruct (Hp1 t1) as [Hpa1 [Hpe1 Hmem1]].
      destruct (Hp2 t2) as [_ [_ Hmem2]].
      apply fm_sound_rel_write_store; [exact Hrel | exact Hmem1 | exact Hmem2 |].
      intros Hs Henv. split.
      * eapply fm_eval_expr_sound_s; [exact Hrel | exact Hpa1 | exact Ha | | ];
        intros k Hk; [apply Hs | apply Henv];
        rewrite z_mem_deps_to_zone_add_ind, z_mem_union, Hk, orb_true_r, orb_true_r; reflexivity.
      * eapply fm_eval_expr_sound_s; [exact Hrel | exact Hpe1 | exact He | | ];
        intros k Hk; [apply Hs | apply Henv];
        rewrite z_mem_deps_to_zone_add_ind, Hk; reflexivity.
    + injection He1 as <-. injection He2 as <-.
      apply fm_sound_rel_array_inits; [| exact Hp1].
      apply fm_sound_rel_zero_range. exact Hrel.
    + destruct Hp1 as [Hp1a Hp1b]. destruct Hp2 as [Hp2a Hp2b].
      destruct (exec_stmt efuel' is_vol env1 t1 s1_st) as [u1 |] eqn:Hu1; [| discriminate].
      destruct (exec_stmt efuel' is_vol env2 t2 s1_st) as [u2 |] eqn:Hu2; [| discriminate].
      eapply IH; [exact Hp1b | exact Hp2b | | exact He1 | exact He2].
      eapply IH; [exact Hp1a | exact Hp2a | exact Hrel | exact Hu1 | exact Hu2].
    + destruct Hp1 as [Hpc1 [Hp1a Hp1b]]. destruct Hp2 as [_ [Hp2a Hp2b]].
      destruct (fm_eval_expr_deps is_vol (FM_Map m) c) as [dc |] eqn:Hc; [| exact I].
      destruct (Z.eqb (eval_expr is_vol env1 t1 c) 0) eqn:Hc1;
      destruct (Z.eqb (eval_expr is_vol env2 t2 c) 0) eqn:Hc2.
      * apply fm_sound_rel_join_r.
        eapply IH; [exact Hp1b | exact Hp2b | exact Hrel | exact He1 | exact He2].
      * destruct (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) s1_st (FM_Map m)) as [| | m1] eqn:Hf1;
        [exfalso; eapply from_stmt_clean_not_bottom; exact Hf1 |
         destruct (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) s2_st (FM_Map m)) eqn:Hf2;
         [exfalso; eapply from_stmt_clean_not_bottom; exact Hf2 | exact I | exact I] | ].
        destruct (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) s2_st (FM_Map m)) as [| | m2] eqn:Hf2;
        [exfalso; eapply from_stmt_clean_not_bottom; exact Hf2 | exact I | ].
        simpl (fm_join _ _). intro x.
        destruct (from_stmt_single_side_ne efuel' afuel is_vol env1 (z_union ctrl (deps_to_zone dc)) s2_st m m2 t1 t1' Hp1b He1 Hf2 x)
          as [[Ht1 Hle1] | [Hne1 Hctrl1]];
        destruct (from_stmt_single_side_ne efuel' afuel is_vol env2 (z_union ctrl (deps_to_zone dc)) s1_st m m1 t2 t2' Hp2a He2 Hf1 x)
          as [[Ht2 Hle2] | [Hne2 Hctrl2]].
        -- split.
           ++ intros Hv Hj. rewrite assoc_find_join in Hj.
              destruct (assoc_find m1 x) eqn:H1 in Hj; destruct (assoc_find m2 x) eqn:H2 in Hj; simpl in Hj; try discriminate.
              rewrite H2 in Hle1. destruct (assoc_find m x) eqn:Hm in Hle1; simpl in Hle1; try discriminate.
              rewrite Ht1, Ht2. apply Hrel; assumption.
           ++ intros Hs Henv. rewrite Ht1, Ht2. destruct (Hrel x) as [_ Hx].
              apply Hx; intros k Hk; [apply Hs | apply Henv];
              unfold fm_dep_zone in *; rewrite assoc_find_join; destruct (is_vol x);
              try (rewrite z_mem_add, orb_true_iff in *; destruct Hk as [Hk | Hk];
                [left; exact Hk | right; rewrite dou_zone_for_join, orb_true_iff; right; eapply dou_le_zone; eassumption]);
              rewrite dou_zone_for_join, orb_true_iff; right; eapply dou_le_zone; eassumption.
        -- split.
           ++ intros _ Hj. rewrite assoc_find_join in Hj.
              destruct (assoc_find m1 x) eqn:H1 in Hj, Hne2; destruct (assoc_find m2 x) eqn:H2 in Hj; simpl in Hj; try contradiction; discriminate.
           ++ intros Hs Henv. exfalso.
              assert (Hceq : eval_expr is_vol env1 t1 c = eval_expr is_vol env2 t2 c).
              { eapply fm_eval_expr_sound_s; [exact Hrel | apply Hpc1 | exact Hc | | ];
                intros k Hk; [apply Hs | apply Henv]; apply fm_dep_zone_contains_dou;
                rewrite assoc_find_join, dou_zone_for_join, orb_true_iff; left;
                apply Hctrl2; rewrite z_mem_union, Hk, orb_true_r; reflexivity. }
              rewrite Hceq, Hc2 in Hc1. discriminate.
        -- split.
           ++ intros _ Hj. rewrite assoc_find_join in Hj.
              destruct (assoc_find m1 x) eqn:H1 in Hj; destruct (assoc_find m2 x) eqn:H2 in Hj, Hne1; simpl in Hj; try contradiction; discriminate.
           ++ intros Hs Henv. exfalso.
              assert (Hceq : eval_expr is_vol env1 t1 c = eval_expr is_vol env2 t2 c).
              { eapply fm_eval_expr_sound_s; [exact Hrel | apply Hpc1 | exact Hc | | ];
                intros k Hk; [apply Hs | apply Henv]; apply fm_dep_zone_contains_dou;
                rewrite assoc_find_join, dou_zone_for_join, orb_true_iff; right;
                apply Hctrl1; rewrite z_mem_union, Hk, orb_true_r; reflexivity. }
              rewrite Hceq, Hc2 in Hc1. discriminate.
        -- split.
           ++ intros _ Hj. rewrite assoc_find_join in Hj.
              destruct (assoc_find m1 x) eqn:H1 in Hj, Hne2; destruct (assoc_find m2 x) eqn:H2 in Hj; simpl in Hj; try contradiction; discriminate.
           ++ intros Hs Henv. exfalso.
              assert (Hceq : eval_expr is_vol env1 t1 c = eval_expr is_vol env2 t2 c).
              { eapply fm_eval_expr_sound_s; [exact Hrel | apply Hpc1 | exact Hc | | ];
                intros k Hk; [apply Hs | apply Henv]; apply fm_dep_zone_contains_dou;
                rewrite assoc_find_join, dou_zone_for_join, orb_true_iff; left;
                apply Hctrl2; rewrite z_mem_union, Hk, orb_true_r; reflexivity. }
              rewrite Hceq, Hc2 in Hc1. discriminate.
      * destruct (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) s1_st (FM_Map m)) as [| | m1] eqn:Hf1;
        [exfalso; eapply from_stmt_clean_not_bottom; exact Hf1 |
         destruct (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) s2_st (FM_Map m)) eqn:Hf2;
         [exfalso; eapply from_stmt_clean_not_bottom; exact Hf2 | exact I | exact I] | ].
        destruct (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) s2_st (FM_Map m)) as [| | m2] eqn:Hf2;
        [exfalso; eapply from_stmt_clean_not_bottom; exact Hf2 | exact I | ].
        simpl (fm_join _ _). intro x.
        destruct (from_stmt_single_side_ne efuel' afuel is_vol env1 (z_union ctrl (deps_to_zone dc)) s1_st m m1 t1 t1' Hp1a He1 Hf1 x)
          as [[Ht1 Hle1] | [Hne1 Hctrl1]];
        destruct (from_stmt_single_side_ne efuel' afuel is_vol env2 (z_union ctrl (deps_to_zone dc)) s2_st m m2 t2 t2' Hp2b He2 Hf2 x)
          as [[Ht2 Hle2] | [Hne2 Hctrl2]].
        -- split.
           ++ intros Hv Hj. rewrite assoc_find_join in Hj.
              destruct (assoc_find m1 x) eqn:H1 in Hj; destruct (assoc_find m2 x) eqn:H2 in Hj; simpl in Hj; try discriminate.
              rewrite H1 in Hle1. destruct (assoc_find m x) eqn:Hm in Hle1; simpl in Hle1; try discriminate.
              rewrite Ht1, Ht2. apply Hrel; assumption.
           ++ intros Hs Henv. rewrite Ht1, Ht2. destruct (Hrel x) as [_ Hx].
              apply Hx; intros k Hk; [apply Hs | apply Henv];
              unfold fm_dep_zone in *; rewrite assoc_find_join; destruct (is_vol x);
              try (rewrite z_mem_add, orb_true_iff in *; destruct Hk as [Hk | Hk];
                [left; exact Hk | right; rewrite dou_zone_for_join, orb_true_iff; left; eapply dou_le_zone; eassumption]);
              rewrite dou_zone_for_join, orb_true_iff; left; eapply dou_le_zone; eassumption.
        -- split.
           ++ intros _ Hj. rewrite assoc_find_join in Hj.
              destruct (assoc_find m1 x) eqn:H1 in Hj; destruct (assoc_find m2 x) eqn:H2 in Hj, Hne2; simpl in Hj; try contradiction; discriminate.
           ++ intros Hs Henv. exfalso.
              assert (Hceq : eval_expr is_vol env1 t1 c = eval_expr is_vol env2 t2 c).
              { eapply fm_eval_expr_sound_s; [exact Hrel | apply Hpc1 | exact Hc | | ];
                intros k Hk; [apply Hs | apply Henv]; apply fm_dep_zone_contains_dou;
                rewrite assoc_find_join, dou_zone_for_join, orb_true_iff; right;
                apply Hctrl2; rewrite z_mem_union, Hk, orb_true_r; reflexivity. }
              rewrite Hceq, Hc2 in Hc1. discriminate.
        -- split.
           ++ intros _ Hj. rewrite assoc_find_join in Hj.
              destruct (assoc_find m1 x) eqn:H1 in Hj, Hne1; destruct (assoc_find m2 x) eqn:H2 in Hj; simpl in Hj; try contradiction; discriminate.
           ++ intros Hs Henv. exfalso.
              assert (Hceq : eval_expr is_vol env1 t1 c = eval_expr is_vol env2 t2 c).
              { eapply fm_eval_expr_sound_s; [exact Hrel | apply Hpc1 | exact Hc | | ];
                intros k Hk; [apply Hs | apply Henv]; apply fm_dep_zone_contains_dou;
                rewrite assoc_find_join, dou_zone_for_join, orb_true_iff; left;
                apply Hctrl1; rewrite z_mem_union, Hk, orb_true_r; reflexivity. }
              rewrite Hceq, Hc2 in Hc1. discriminate.
        -- split.
           ++ intros _ Hj. rewrite assoc_find_join in Hj.
              destruct (assoc_find m1 x) eqn:H1 in Hj, Hne1; destruct (assoc_find m2 x) eqn:H2 in Hj; simpl in Hj; try contradiction; discriminate.
           ++ intros Hs Henv. exfalso.
              assert (Hceq : eval_expr is_vol env1 t1 c = eval_expr is_vol env2 t2 c).
              { eapply fm_eval_expr_sound_s; [exact Hrel | apply Hpc1 | exact Hc | | ];
                intros k Hk; [apply Hs | apply Henv]; apply fm_dep_zone_contains_dou;
                rewrite assoc_find_join, dou_zone_for_join, orb_true_iff; left;
                apply Hctrl1; rewrite z_mem_union, Hk, orb_true_r; reflexivity. }
              rewrite Hceq, Hc2 in Hc1. discriminate.
      * apply fm_sound_rel_join_l.
        eapply IH; [exact Hp1a | exact Hp2a | exact Hrel | exact He1 | exact He2].
    + (* SWhile fixpoint *)
      remember (wloop_iter is_vol ctrl c (fun c' cur => from_stmt_clean afuel is_vol c' body cur)
                  (S afuel) (FM_Map m)) as res eqn:Hres.
      destruct res as [| | m_fix].
      * exfalso. eapply (wloop_iter_not_bottom is_vol ctrl c (fun c' cur => from_stmt_clean afuel is_vol c' body cur) (S afuel) m).
        -- intros c' m0. apply from_stmt_clean_not_bottom.
        -- symmetry. exact Hres.
      * exact I.
      * symmetry in Hres.
        destruct (wloop_inv afuel is_vol ctrl c body (S afuel) (FM_Map m) m_fix Hres)
          as [Hle_init [dc [Hdc Hle_body]]].
        pose proof (fm_sound_rel_mono is_vol s1 s2 env1 env2 (FM_Map m) (FM_Map m_fix) t1 t2 Hle_init Hrel)
          as Hrel_fix.
        destruct Hp1 as [Hpc1 Hpb1]. destruct Hp2 as [Hpc2 Hpb2].
        destruct (Z.eqb (eval_expr is_vol env1 t1 c) 0) eqn:Hc1;
        destruct (Z.eqb (eval_expr is_vol env2 t2 c) 0) eqn:Hc2.
        -- injection He1 as <-. injection He2 as <-. exact Hrel_fix.
        -- (* t1 exited, t2 looped! *)
           injection He1 as <-.
           destruct (exec_stmt efuel' is_vol env2 t2 body) as [u2 |] eqn:Hu2; [| discriminate].
           assert (He2_full : exec_stmt (S efuel') is_vol env2 t2 (SWhile c body) = Some t2').
           { simpl. rewrite Hc2, Hu2. exact He2. }
           intro x.
           destruct (while_single_side_dc (S efuel') afuel is_vol env2 ctrl c body m_fix dc t2 t2'
                       (conj Hpc2 Hpb2) He2_full Hdc Hle_body x) as [Ht2 | [Hne2 Hc_x]].
           ++ rewrite Ht2. apply Hrel_fix.
           ++ split.
              ** intros _ Hc. contradiction.
              ** intros Hs Henv. exfalso.
                 assert (Hceq : eval_expr is_vol env1 t1 c = eval_expr is_vol env2 t2 c).
                 { eapply fm_eval_expr_sound_s; [exact Hrel_fix | apply Hpc1 | exact Hdc | | ];
                   intros k Hk; [apply Hs | apply Henv]; apply fm_dep_zone_contains_dou; apply Hc_x, Hk. }
                 rewrite Hceq, Hc2 in Hc1. discriminate.
        -- (* t1 looped, t2 exited! *)
           injection He2 as <-.
           destruct (exec_stmt efuel' is_vol env1 t1 body) as [u1 |] eqn:Hu1; [| discriminate].
           assert (He1_full : exec_stmt (S efuel') is_vol env1 t1 (SWhile c body) = Some t1').
           { simpl. rewrite Hc1, Hu1. exact He1. }
           intro x.
           destruct (while_single_side_dc (S efuel') afuel is_vol env1 ctrl c body m_fix dc t1 t1'
                       (conj Hpc1 Hpb1) He1_full Hdc Hle_body x) as [Ht1 | [Hne1 Hc_x]].
           ++ rewrite Ht1. apply Hrel_fix.
           ++ split.
              ** intros _ Hc. contradiction.
              ** intros Hs Henv. exfalso.
                 assert (Hceq : eval_expr is_vol env1 t1 c = eval_expr is_vol env2 t2 c).
                 { eapply fm_eval_expr_sound_s; [exact Hrel_fix | apply Hpc1 | exact Hdc | | ];
                   intros k Hk; [apply Hs | apply Henv]; apply fm_dep_zone_contains_dou; apply Hc_x, Hk. }
                 rewrite Hceq, Hc2 in Hc1. discriminate.
        -- (* Both looped! Step body, then recurse on remaining [SWhile]! *)
           destruct (exec_stmt efuel' is_vol env1 t1 body) as [u1 |] eqn:Hu1; [| discriminate].
           destruct (exec_stmt efuel' is_vol env2 t2 body) as [u2 |] eqn:Hu2; [| discriminate].
           assert (Hrel_u : fm_sound_rel is_vol s1 s2 env1 env2 (FM_Map m_fix) u1 u2).
           { eapply fm_sound_rel_mono; [exact Hle_body |].
             eapply IH; [exact Hpb1 | exact Hpb2 | exact Hrel_fix | exact Hu1 | exact Hu2]. }
           destruct (from_stmt_clean afuel is_vol (z_union ctrl (deps_to_zone dc)) body (FM_Map m_fix)) as [| | m_step] eqn:Hs;
           [exfalso; eapply from_stmt_clean_not_bottom; exact Hs | simpl in Hle_body; discriminate | ].
           assert (Hfix_self : from_stmt_clean afuel is_vol ctrl (SWhile c body) (FM_Map m_fix) = FM_Map m_fix).
           { change (from_stmt_clean afuel is_vol ctrl (SWhile c body) (FM_Map m_fix)) with
               (wloop_iter is_vol ctrl c (fun c' cur => from_stmt_clean afuel is_vol c' body cur) (S afuel) (FM_Map m_fix)).
             cbn [wloop_iter]. rewrite Hdc, Hs.
             assert (Hjl : fm_le_sound (fm_join (FM_Map m_fix) (FM_Map m_step)) (FM_Map m_fix) = true).
             { simpl (fm_join _ _). simpl (fm_le_sound _ _).
               rewrite forallb_forall. intros y _. rewrite assoc_find_join.
               apply dou_le_join_lub. apply fm_le_sound_pointwise. exact Hle_body. }
             rewrite Hjl. reflexivity. }
           rewrite <- Hfix_self.
           eapply IH; [exact (conj Hpc1 Hpb1) | exact (conj Hpc2 Hpb2) | exact Hrel_u | exact He1 | exact He2].
    + injection He1 as <-. injection He2 as <-.
      apply fm_sound_rel_asm_outs. exact Hrel.
Qed.

(** Top-level non-interference theorem for [From]. *)
Theorem from_sound :
  forall efuel afuel is_vol s1 s2 env1 env2 st t1' t2' m,
    stmt_pts_ok is_vol env1 st ->
    stmt_pts_ok is_vol env2 st ->
    exec_stmt efuel is_vol env1 s1 st = Some t1' ->
    exec_stmt efuel is_vol env2 s2 st = Some t2' ->
    from_stmt_clean afuel is_vol z_empty st fm_empty = FM_Map m ->
    forall out,
      agree_on (fm_dep_zone is_vol m out) s1 s2 ->
      agree_on (fm_dep_zone is_vol m out) env1 env2 ->
      t1' out = t2' out.
Proof.
  intros efuel afuel is_vol s1 s2 env1 env2 st t1' t2' m Hp1 Hp2 He1 He2 Hfm out Hs Henv.
  pose proof (from_sound_gen efuel afuel is_vol s1 s2 env1 env2 z_empty st fm_empty s1 s2 t1' t2'
                Hp1 Hp2 (fm_sound_rel_empty is_vol s1 s2 env1 env2) He1 He2) as Hres.
  rewrite Hfm in Hres.
  destruct (Hres out) as [_ Hout].
  apply Hout; assumption.
Qed.
