From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import
  BitVal TrOffset VOrUninit OffsetmapSpec OffsetmapLattice.
Import ListNotations.
Open Scope Z_scope.

(** Write operations on canonical Offsetmaps:
    om_add, om_update, om_update_under (FIXED on TrOverlap), and
    om_update_imprecise_everywhere.
    Fixes both Frama-C 34.0~beta bugs:
    - bug_update_under_overlap (offsetmap.ml:1795, 1878-1889): never topifies on TrOverlap.
    - bug_update_itv_isotropic (offsetmap.ml:1666, 1683): topifies whenever a weak write
      overlaps a non-isotropic slice with mismatched period or alignment. *)

(** ========================================================================= *)
(** 1. Splicing helpers: om_take_before, om_drop_through, om_append_coalesce  *)
(** ========================================================================= *)

Fixpoint om_take_before (cut : Z) (m : offsetmap) : offsetmap :=
  match m with
  | [] => []
  | s :: tl =>
      if cut <=? sl_lo s then []
      else if sl_hi s <? cut then s :: om_take_before cut tl
      else [slice_restrict s (sl_lo s) (cut - 1)]
  end.

Fixpoint om_drop_through (cut : Z) (m : offsetmap) : offsetmap :=
  match m with
  | [] => []
  | s :: tl =>
      if sl_hi s <=? cut then om_drop_through cut tl
      else if cut <? sl_lo s then s :: tl
      else slice_restrict s (cut + 1) (sl_hi s) :: tl
  end.

Fixpoint om_append_coalesce (l1 l2 : offsetmap) : offsetmap :=
  match l1 with
  | [] => l2
  | s :: tl => cons_coalesce s (om_append_coalesce tl l2)
  end.

Lemma om_append_coalesce_wf : forall start l1 l2,
  raw_wf_from start l1 ->
  (match l1 with
   | [] => wf_slices_from start l2
   | _ :: _ => wf_slices_from (om_last_hi l1 + 1) l2
   end) ->
  wf_slices_from start (om_append_coalesce l1 l2) /\
  (l1 <> [] \/ l2 <> [] ->
     om_last_hi (om_append_coalesce l1 l2) =
     match l2 with [] => om_last_hi l1 | _ :: _ => om_last_hi l2 end).
Proof.
  intros start l1 l2. revert start.
  induction l1 as [| s tl IH]; intros start Hw1 Hw2; simpl in *.
  - split; [exact Hw2 |].
    intros [Hc | Hne]; [congruence |].
    destruct l2; [congruence | reflexivity].
  - destruct Hw1 as (Hws & Hlo & Hrt).
    assert (Hw2' : match tl with
                   | [] => wf_slices_from (sl_hi s + 1) l2
                   | _ :: _ => wf_slices_from (om_last_hi tl + 1) l2
                   end).
    { destruct tl; exact Hw2. }
    destruct (IH (sl_hi s + 1) Hrt Hw2') as [Hwrec Hhirec].
    split.
    + rewrite <- Hlo. apply cons_coalesce_wf; assumption.
    + intros _.
      rewrite cons_coalesce_last_hi by exact Hwrec.
      destruct tl as [| s2 tl'].
      * simpl. destruct l2; reflexivity.
      * assert (Hrec_ne : om_append_coalesce (s2 :: tl') l2 <> []).
        { simpl. unfold cons_coalesce.
          destruct (om_append_coalesce tl' l2); [discriminate |].
          destruct ((sl_hi s2 + 1 =? sl_lo s0) && slices_can_coalesce s2 s0); discriminate. }
        destruct (om_append_coalesce (s2 :: tl') l2) eqn:Erec; [congruence |].
        apply Hhirec. left; discriminate.
Qed.

Lemma om_append_coalesce_gamma_iff : forall le start l1 l2 M,
  raw_wf_from start l1 ->
  (match l1 with
   | [] => wf_slices_from start l2
   | _ :: _ => wf_slices_from (om_last_hi l1 + 1) l2
   end) ->
  (gamma_offsetmap le (om_append_coalesce l1 l2) M <->
   gamma_offsetmap le l1 M /\ gamma_offsetmap le l2 M).
Proof.
  intros le start l1 l2 M. revert start.
  induction l1 as [| s tl IH]; intros start Hw1 Hw2; simpl in *.
  - split; [intro H; split; [constructor | exact H] | intros [_ H]; exact H].
  - destruct Hw1 as (Hws & Hlo & Hrt).
    assert (Hw2' : match tl with
                   | [] => wf_slices_from (sl_hi s + 1) l2
                   | _ :: _ => wf_slices_from (om_last_hi tl + 1) l2
                   end) by (destruct tl; exact Hw2).
    destruct (om_append_coalesce_wf (sl_hi s + 1) tl l2 Hrt Hw2') as [Hwrec _].
    rewrite cons_coalesce_gamma_iff by assumption.
    rewrite (IH (sl_hi s + 1) Hrt Hw2').
    split.
    + intros [Hgs [Hgtl Hgl2]]. split; [constructor; assumption | exact Hgl2].
    + intros [Hg1 Hgl2]. inversion Hg1; subst. repeat split; assumption.
Qed.

Lemma om_take_before_wf : forall start cut m,
  raw_wf_from start m ->
  start <= cut ->
  (m <> [] -> cut <= om_last_hi m + 1) ->
  raw_wf_from start (om_take_before cut m) /\
  (start < cut -> m <> [] -> om_take_before cut m <> [] /\ om_last_hi (om_take_before cut m) = cut - 1) /\
  (start = cut -> om_take_before cut m = []).
Proof.
  intros start cut m. revert start.
  induction m as [| s tl IH]; intros start Hw Hsc Hcm; simpl.
  - split; [exact I | split; [intros _ H; exfalso; exact (H eq_refl) | intros _; reflexivity]].
  - destruct Hw as (Hws & Hlo & Hrt).
    destruct (cut <=? sl_lo s) eqn:Hle.
    + apply Z.leb_le in Hle.
      split; [exact I | split; [intros Hlt _; lia | intros _; reflexivity]].
    + apply Z.leb_gt in Hle.
      destruct (sl_hi s <? cut) eqn:Hlt.
      * apply Z.ltb_lt in Hlt.
        assert (Htl_cm : tl <> [] -> cut <= om_last_hi tl + 1).
        { intro Hne. destruct tl as [| s2 tl']; [congruence |].
          apply Hcm; discriminate. }
        destruct (IH (sl_hi s + 1) Hrt (ltac:(lia)) Htl_cm) as (Hwr & Hpos & Heq0).
        split; [split; [exact Hws | split; [exact Hlo | exact Hwr]] |].
        split; [| intro; lia].
        intros _ _. split; [discriminate |].
        destruct (Z.eq_dec (sl_hi s + 1) cut) as [Hcut | Hcut_gt].
        -- rewrite (Heq0 Hcut). simpl. lia.
        -- destruct tl as [| s2 tl'].
           ++ specialize (Hcm (ltac:(discriminate))). simpl in Hcm. lia.
           ++ destruct (Hpos (ltac:(lia)) (ltac:(discriminate))) as [Hne_r Hhi_r].
              destruct (om_take_before cut (s2 :: tl')) as [| s0 l] eqn:Erec; [congruence |].
              change (om_last_hi (s0 :: l) = cut - 1). exact Hhi_r.
      * apply Z.ltb_ge in Hlt.
        assert (Hws' : wf_slice (slice_restrict s (sl_lo s) (cut - 1)))
          by (apply slice_restrict_wf; [exact Hws | lia]).
        split; [split; [exact Hws' | split; [rewrite slice_restrict_lo; exact Hlo | exact I]] |].
        split; [intros _ _; split; [discriminate | simpl; rewrite slice_restrict_hi; reflexivity] | intro; lia].
Qed.

Lemma om_take_before_gamma : forall le start cut m M1 M2,
  raw_wf_from start m ->
  (forall p, p < cut -> M1 p = M2 p) ->
  gamma_offsetmap le m M1 ->
  gamma_offsetmap le (om_take_before cut m) M2.
Proof.
  intros le start cut m M1 M2. revert start.
  induction m as [| s tl IH]; intros start Hw Hext Hg; simpl; [constructor |].
  destruct Hw as (Hws & Hlo & Hrt).
  inversion Hg as [| ? ? Hgs Hgtl]; subst.
  destruct (cut <=? sl_lo s) eqn:Hle; [constructor |].
  apply Z.leb_gt in Hle.
  destruct (sl_hi s <? cut) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    constructor.
    + eapply gamma_slice_ext; [intros p Hp; apply Hext; lia | exact Hgs].
    + apply IH with (sl_hi s + 1); assumption.
  - apply Z.ltb_ge in Hlt.
    constructor; [| constructor].
    eapply gamma_slice_ext; [intros p Hp; rewrite slice_restrict_hi in Hp; apply Hext; lia |].
    apply gamma_slice_restrict; [exact Hws | lia | lia | lia | exact Hgs].
Qed.

Lemma om_drop_through_wf : forall start cut m,
  wf_slices_from start m ->
  start - 1 <= cut ->
  (m <> [] -> cut <= om_last_hi m) ->
  wf_slices_from (cut + 1) (om_drop_through cut m) /\
  (m <> [] -> cut < om_last_hi m -> om_drop_through cut m <> [] /\ om_last_hi (om_drop_through cut m) = om_last_hi m) /\
  (m <> [] -> cut = om_last_hi m -> om_drop_through cut m = []).
Proof.
  intros start cut m. revert start.
  induction m as [| s tl IH]; intros start Hw Hsc Hcm; simpl.
  - split; [exact I | split; [intros Hnil _; exfalso; exact (Hnil eq_refl) | intros Hnil _; exfalso; exact (Hnil eq_refl)]].
  - destruct Hw as (Hws & Hlo & Hnext & Hrt).
    destruct (sl_hi s <=? cut) eqn:Hle.
    + apply Z.leb_le in Hle.
      destruct tl as [| s2 tl'].
      * simpl in *. split; [exact I | split; [intros _ Hlt; lia | intros _ _; reflexivity]].
      * assert (Hcm' : s2 :: tl' <> [] -> cut <= om_last_hi (s2 :: tl')) by (intros _; apply Hcm; discriminate).
        destruct (IH (sl_hi s + 1) Hrt (ltac:(lia)) Hcm') as (Hwr & Hlt_r & Heq_r).
        split; [exact Hwr | split; [intros _ Hlt; exact (Hlt_r (ltac:(discriminate)) Hlt) | intros _ Heq; exact (Heq_r (ltac:(discriminate)) Heq)]].
    + apply Z.leb_gt in Hle.
      destruct (cut <? sl_lo s) eqn:Hlt.
      * apply Z.ltb_lt in Hlt.
        assert (Hcut_eq : cut + 1 = sl_lo s) by lia.
        rewrite Hcut_eq.
        split; [split; [exact Hws | split; [reflexivity | split; [exact Hnext | exact Hrt]]] |].
        split; [intros _ _; split; [discriminate | reflexivity] |].
        intros _ Heq. exfalso.
        destruct Hws; destruct tl as [| s2 tl']; [simpl in Heq; lia |].
        pose proof (wf_slices_from_nonneg_hi (sl_hi s + 1) (s2 :: tl') Hrt (ltac:(discriminate))).
        change (cut = om_last_hi (s2 :: tl')) in Heq. lia.
      * apply Z.ltb_ge in Hlt.
        assert (Hws' : wf_slice (slice_restrict s (cut + 1) (sl_hi s)))
          by (apply slice_restrict_wf; [exact Hws | lia]).
        split.
        -- split; [exact Hws' | split; [apply slice_restrict_lo | split]].
           ++ destruct tl as [| s2 tl']; [exact I |].
              replace (slices_can_coalesce (slice_restrict s (cut + 1) (sl_hi s)) s2)
                 with (slices_can_coalesce s s2); [exact Hnext |].
              unfold slices_can_coalesce.
              rewrite slice_restrict_val, slice_restrict_modu, slice_restrict_abs_rem by exact Hws.
              reflexivity.
           ++ rewrite slice_restrict_hi; exact Hrt.
        -- split.
           ++ intros _ _. split; [discriminate |].
              destruct tl; [simpl; rewrite slice_restrict_hi; reflexivity | reflexivity].
           ++ intros _ Heq. exfalso.
              destruct tl as [| s2 tl']; [simpl in Heq; lia |].
              pose proof (wf_slices_from_nonneg_hi (sl_hi s + 1) (s2 :: tl') Hrt (ltac:(discriminate))).
              change (cut = om_last_hi (s2 :: tl')) in Heq. lia.
Qed.

Lemma om_drop_through_gamma : forall le start cut m M1 M2,
  wf_slices_from start m ->
  (forall p, cut < p -> M1 p = M2 p) ->
  gamma_offsetmap le m M1 ->
  gamma_offsetmap le (om_drop_through cut m) M2.
Proof.
  intros le start cut m M1 M2. revert start.
  induction m as [| s tl IH]; intros start Hw Hext Hg; simpl; [constructor |].
  destruct Hw as (Hws & Hlo & _ & Hrt).
  inversion Hg as [| ? ? Hgs Hgtl]; subst.
  destruct (sl_hi s <=? cut) eqn:Hle.
  - apply IH with (sl_hi s + 1); assumption.
  - apply Z.leb_gt in Hle.
    destruct (cut <? sl_lo s) eqn:Hlt.
    + apply Z.ltb_lt in Hlt.
      assert (Hext_tl : forall st l, wf_slices_from st l -> cut < st -> gamma_offsetmap le l M1 -> gamma_offsetmap le l M2).
      { intros st l. revert st. induction l as [| a b IHb]; intros st Hwl Hst Hgl; [constructor |].
        destruct Hwl as (Hwa & Hloa & _ & Hrb).
        inversion Hgl as [| ? ? Hga Hgb]; subst.
        constructor; [eapply gamma_slice_ext; [intros p Hp; apply Hext; lia | exact Hga]
                     | apply IHb with (sl_hi a + 1); [exact Hrb | destruct Hwa; lia | exact Hgb]]. }
      constructor; [eapply gamma_slice_ext; [intros p Hp; apply Hext; lia | exact Hgs]
                   | apply Hext_tl with (sl_hi s + 1); [exact Hrt | destruct Hws; lia | exact Hgtl]].
    + apply Z.ltb_ge in Hlt.
      assert (Hext_tl : forall st l, wf_slices_from st l -> cut < st -> gamma_offsetmap le l M1 -> gamma_offsetmap le l M2).
      { intros st l. revert st. induction l as [| a b IHb]; intros st Hwl Hst Hgl; [constructor |].
        destruct Hwl as (Hwa & Hloa & _ & Hrb).
        inversion Hgl as [| ? ? Hga Hgb]; subst.
        constructor; [eapply gamma_slice_ext; [intros p Hp; apply Hext; lia | exact Hga]
                     | apply IHb with (sl_hi a + 1); [exact Hrb | destruct Hwa; lia | exact Hgb]]. }
      constructor.
      * eapply gamma_slice_ext; [intros p Hp; rewrite slice_restrict_lo in Hp; apply Hext; lia |].
        apply gamma_slice_restrict; [exact Hws | lia | lia | lia | exact Hgs].
      * apply Hext_tl with (sl_hi s + 1); [exact Hrt | lia | exact Hgtl].
Qed.

(** ========================================================================= *)
(** 2. Core range write: om_add (exact = true strong, exact = false weak)     *)
(** ========================================================================= *)

(** Weak update of a single slice [s] completely inside [lo .. hi] with periodic
    write [(lo, rem, modu, v)].
    FIXES bug_update_itv_isotropic (offsetmap.ml:1666, 1683):
    never skips topification when a non-isotropic slice overlaps a write of
    mismatched period or alignment! *)

Definition slice_weak_update (lo rem modu : Z) (v : v_or_uninit) (s : slice) : slice :=
  if vou_is_isotropic (sl_val s) && vou_is_isotropic v then
    mk_slice (sl_lo s) (sl_hi s) 0 1 (vou_join (sl_val s) v)
  else if (0 <? modu) && Z.eqb (sl_modu s) modu && Z.eqb (abs_rem s) ((lo + rem) mod modu) then
    mk_norm_slice (sl_lo s) (sl_hi s) (sl_rem s) (sl_modu s) (vou_join (sl_val s) v)
  else
    mk_slice (sl_lo s) (sl_hi s) 0 1 (vou_join (vou_topify (sl_val s)) (vou_topify v)).

Fixpoint om_add_weak_aux (lo hi rem modu : Z) (v : v_or_uninit) (m : offsetmap) : offsetmap :=
  match m with
  | [] => []
  | s :: tl =>
      let tl' := om_add_weak_aux lo hi rem modu v tl in
      if (sl_hi s <? lo) || (hi <? sl_lo s) then
        cons_coalesce s tl'
      else
        let a := Z.max (sl_lo s) lo in
        let b := Z.min (sl_hi s) hi in
        let mid := slice_weak_update lo rem modu v (slice_restrict s a b) in
        let after_mid :=
          if b <? sl_hi s then cons_coalesce (slice_restrict s (b + 1) (sl_hi s)) tl'
          else tl' in
        let with_mid := cons_coalesce mid after_mid in
        if sl_lo s <? a then cons_coalesce (slice_restrict s (sl_lo s) (a - 1)) with_mid
        else with_mid
  end.

Definition om_add (exact : bool) (lo hi rem modu : Z) (v : v_or_uninit) (m : offsetmap) : offsetmap :=
  let sz := om_size m in
  if (hi <? lo) || (sz <=? 0) then m
  else
    let lo_c := Z.max 0 lo in
    let hi_c := Z.min (sz - 1) hi in
    if hi_c <? lo_c then m
    else if exact then
      let rem_c := if modu <=? 0 then 0 else (lo + rem - lo_c) mod modu in
      let s_new := mk_norm_slice lo_c hi_c rem_c modu v in
      om_append_coalesce (om_take_before lo_c m)
        (cons_coalesce s_new (om_drop_through hi_c m))
    else
      om_add_weak_aux lo hi rem modu v m.

(** Well-formedness and size preservation for om_add. *)

Lemma slice_weak_update_wf : forall lo rem modu v s,
  wf_slice s -> wf_vou v ->
  wf_slice (slice_weak_update lo rem modu v s) /\
  sl_lo (slice_weak_update lo rem modu v s) = sl_lo s /\
  sl_hi (slice_weak_update lo rem modu v s) = sl_hi s.
Proof.
  intros lo rem modu v s Hws Hwv.
  destruct Hws as (Hlh & Hm & Hr & Hwvs & Hisos).
  unfold slice_weak_update.
  destruct (vou_is_isotropic (sl_val s) && vou_is_isotropic v).
  - split; [| simpl; split; reflexivity].
    unfold wf_slice; simpl.
    split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; assumption | intros _; split; reflexivity]]]].
  - destruct ((0 <? modu) && (sl_modu s =? modu) && (abs_rem s =? (lo + rem) mod modu)).
    + split; [apply mk_norm_slice_wf; [exact Hlh | apply vou_join_wf; assumption] |].
      rewrite mk_norm_slice_lo, mk_norm_slice_hi; split; reflexivity.
    + split; [| simpl; split; reflexivity].
      unfold wf_slice; simpl.
      split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; apply vou_topify_wf; assumption | intros _; split; reflexivity]]]].
Qed.

Lemma om_add_weak_aux_wf : forall lo hi rem modu v start m,
  lo <= hi -> wf_vou v -> raw_wf_from start m ->
  wf_slices_from start (om_add_weak_aux lo hi rem modu v m) /\
  (om_add_weak_aux lo hi rem modu v m = [] <-> m = []) /\
  om_last_hi (om_add_weak_aux lo hi rem modu v m) = om_last_hi m.
Proof.
  intros lo hi rem modu v start m Hlh_op Hwv. revert start.
  induction m as [| s tl IH]; intros start Hw; simpl; [repeat split; try exact I; tauto |].
  destruct Hw as (Hws & Hlo & Hrt).
  destruct (IH (sl_hi s + 1) Hrt) as (Hwtl & Hnetl & Hhitl).
  assert (Hcc_ne : forall x l, cons_coalesce x l <> []).
  { intros x [| a b]; unfold cons_coalesce; [discriminate |].
    destruct ((sl_hi x + 1 =? sl_lo a) && slices_can_coalesce x a); discriminate. }
  destruct ((sl_hi s <? lo) || (hi <? sl_lo s)) eqn:Hdisj.
  - split; [rewrite <- Hlo; apply cons_coalesce_wf; assumption |].
    split; [split; [intro H; exfalso; exact (Hcc_ne _ _ H) | discriminate] |].
    rewrite cons_coalesce_last_hi by exact Hwtl.
    destruct (om_add_weak_aux lo hi rem modu v tl) as [| a b] eqn:Erec.
    + assert (tl = []) by (apply Hnetl; reflexivity). subst tl. reflexivity.
    + rewrite Hhitl. destruct tl; [exfalso; assert (a :: b = []) by (apply Hnetl; reflexivity); discriminate | reflexivity].
  - apply orb_false_iff in Hdisj; destruct Hdisj as [Hd1 Hd2].
    apply Z.ltb_ge in Hd1; apply Z.ltb_ge in Hd2.
    set (a := Z.max (sl_lo s) lo).
    set (b := Z.min (sl_hi s) hi).
    assert (Hab : sl_lo s <= a /\ a <= b /\ b <= sl_hi s) by (unfold a, b; destruct Hws; lia).
    assert (Hw_ab : wf_slice (slice_restrict s a b)) by (apply slice_restrict_wf; [exact Hws | lia]).
    destruct (slice_weak_update_wf lo rem modu v (slice_restrict s a b) Hw_ab Hwv) as (Hw_mid & Hlo_mid & Hhi_mid).
    rewrite slice_restrict_lo in Hlo_mid. rewrite slice_restrict_hi in Hhi_mid.
    set (mid := slice_weak_update lo rem modu v (slice_restrict s a b)) in *.
    set (after_mid := if b <? sl_hi s then cons_coalesce (slice_restrict s (b + 1) (sl_hi s)) (om_add_weak_aux lo hi rem modu v tl)
                      else om_add_weak_aux lo hi rem modu v tl).
    assert (Hw_after : wf_slices_from (b + 1) after_mid /\
                       (b < sl_hi s \/ tl <> [] -> after_mid <> [] /\ om_last_hi after_mid = om_last_hi (s :: tl)) /\
                       (b = sl_hi s /\ tl = [] -> after_mid = [])).
    { unfold after_mid. destruct (b <? sl_hi s) eqn:Ebs.
      - apply Z.ltb_lt in Ebs.
        assert (Hws_suf : wf_slice (slice_restrict s (b + 1) (sl_hi s))) by (apply slice_restrict_wf; [exact Hws | lia]).
        split; [replace (b + 1) with (sl_lo (slice_restrict s (b + 1) (sl_hi s))) at 1 by apply slice_restrict_lo;
                apply cons_coalesce_wf; [exact Hws_suf | rewrite slice_restrict_hi; exact Hwtl] |].
        split; [| intros [? _]; lia].
        intros _. split; [apply Hcc_ne |].
        rewrite cons_coalesce_last_hi by (rewrite slice_restrict_hi; exact Hwtl).
        destruct (om_add_weak_aux lo hi rem modu v tl) as [| c d] eqn:Erec.
        + assert (tl = []) by (apply Hnetl; reflexivity). subst tl. simpl. apply slice_restrict_hi.
        + rewrite Hhitl. destruct tl; [exfalso; assert (c :: d = []) by (apply Hnetl; reflexivity); discriminate | reflexivity].
      - apply Z.ltb_ge in Ebs.
        assert (Hbeq : b = sl_hi s) by lia. rewrite Hbeq.
        split; [exact Hwtl |].
        split.
        + intros [Hlt | Hne]; [lia |].
          destruct (om_add_weak_aux lo hi rem modu v tl) as [| c d] eqn:Erec.
          * exfalso. apply Hne. apply Hnetl; reflexivity.
          * split; [discriminate |]. rewrite Hhitl. destruct tl; [congruence | reflexivity].
        + intros [_ Hnil]. apply Hnetl; exact Hnil. }
    destruct Hw_after as (Hwf_a & Hne_a & Hnil_a).
    set (with_mid := cons_coalesce mid after_mid).
    assert (Hw_with : wf_slices_from a with_mid /\ with_mid <> [] /\ om_last_hi with_mid = om_last_hi (s :: tl)).
    { unfold with_mid.
      split; [rewrite <- Hlo_mid; apply cons_coalesce_wf; [exact Hw_mid | rewrite Hhi_mid; exact Hwf_a] |].
      split; [apply Hcc_ne |].
      rewrite cons_coalesce_last_hi by (rewrite Hhi_mid; exact Hwf_a).
      destruct (Z.eq_dec b (sl_hi s)) as [Hb_eq | Hb_lt].
      - destruct tl as [| s2 tl'].
        + rewrite (Hnil_a (conj Hb_eq eq_refl)). simpl. lia.
        + assert (Hs2 : s2 :: tl' <> []) by discriminate.
          destruct (Hne_a (or_intror Hs2)) as [Hne_am Hhi_am].
          clearbody after_mid. destruct after_mid; [exfalso; exact (Hne_am eq_refl) | exact Hhi_am].
      - assert (Hblt : b < sl_hi s) by lia.
        destruct (Hne_a (or_introl Hblt)) as [Hne_am Hhi_am].
        clearbody after_mid. destruct after_mid; [exfalso; exact (Hne_am eq_refl) | exact Hhi_am]. }
    destruct Hw_with as (Hwf_w & Hne_w & Hhi_w).
    destruct (sl_lo s <? a) eqn:Ela.
    + apply Z.ltb_lt in Ela.
      assert (Hws_pre : wf_slice (slice_restrict s (sl_lo s) (a - 1))) by (apply slice_restrict_wf; [exact Hws | lia]).
      split; [rewrite <- Hlo; replace (sl_lo s) with (sl_lo (slice_restrict s (sl_lo s) (a - 1))) at 1 by apply slice_restrict_lo;
              apply cons_coalesce_wf; [exact Hws_pre | rewrite slice_restrict_hi; replace (a - 1 + 1) with a by lia; exact Hwf_w] |].
      split; [split; [intro H; exfalso; exact (Hcc_ne _ _ H) | discriminate] |].
      rewrite cons_coalesce_last_hi by (rewrite slice_restrict_hi; replace (a - 1 + 1) with a by lia; exact Hwf_w).
      clearbody with_mid. destruct with_mid; [congruence | exact Hhi_w].
    + apply Z.ltb_ge in Ela.
      assert (Haeq : a = sl_lo s) by lia. rewrite Haeq in Hwf_w.
      split; [rewrite <- Hlo; exact Hwf_w |].
      split; [split; [intro H; exfalso; exact (Hne_w H) | discriminate] | exact Hhi_w].
Qed.

Theorem om_add_wf : forall exact lo hi rem modu v m,
  wf_offsetmap m -> wf_vou v ->
  wf_offsetmap (om_add exact lo hi rem modu v m).
Proof.
  intros exact lo hi rem modu v m Hwf Hwv.
  unfold om_add.
  destruct ((hi <? lo) || (om_size m <=? 0)) eqn:Ebad; [exact Hwf |].
  apply orb_false_iff in Ebad; destruct Ebad as [Hhl Hsz].
  apply Z.ltb_ge in Hhl; apply Z.leb_gt in Hsz.
  set (lo_c := Z.max 0 lo).
  set (hi_c := Z.min (om_size m - 1) hi).
  destruct (hi_c <? lo_c) eqn:Ecl; [exact Hwf |].
  apply Z.ltb_ge in Ecl.
  destruct exact.
  - assert (Hne : m <> []) by (intro Hnil; subst m; unfold om_size in Hsz; simpl in Hsz; lia).
    destruct (om_take_before_wf 0 lo_c m (wf_slices_from_raw 0 m Hwf) (ltac:(unfold lo_c; lia))
                (ltac:(intros _; unfold om_size in *; lia))) as (Hw_pre & Hpos_pre & Heq0_pre).
    destruct (om_drop_through_wf 0 hi_c m Hwf (ltac:(unfold hi_c, lo_c; lia))
                (ltac:(intros _; unfold hi_c, om_size; lia))) as (Hw_suf & _).
    set (s_new := mk_norm_slice lo_c hi_c (if modu <=? 0 then 0 else (lo + rem - lo_c) mod modu) modu v).
    assert (Hws_new : wf_slice s_new) by (apply mk_norm_slice_wf; [exact Ecl | exact Hwv]).
    assert (Hlo_new : sl_lo s_new = lo_c) by apply mk_norm_slice_lo.
    assert (Hhi_new : sl_hi s_new = hi_c) by apply mk_norm_slice_hi.
    assert (Hw_tail : wf_slices_from lo_c (cons_coalesce s_new (om_drop_through hi_c m))).
    { rewrite <- Hlo_new. apply cons_coalesce_wf; [exact Hws_new | rewrite Hhi_new; exact Hw_suf]. }
    assert (Hw_match : match om_take_before lo_c m with
                       | [] => wf_slices_from 0 (cons_coalesce s_new (om_drop_through hi_c m))
                       | _ :: _ => wf_slices_from (om_last_hi (om_take_before lo_c m) + 1) (cons_coalesce s_new (om_drop_through hi_c m))
                       end).
    { destruct (Z.eq_dec 0 lo_c) as [H0 | Hpos].
      - rewrite (Heq0_pre H0), <- H0 in *. exact Hw_tail.
      - destruct (Hpos_pre (ltac:(unfold lo_c in *; lia)) Hne) as [Hne_p Hhi_p].
        destruct (om_take_before lo_c m) as [| s l]; [congruence |].
        replace (om_last_hi (s :: l) + 1) with lo_c by lia. exact Hw_tail. }
    exact (proj1 (om_append_coalesce_wf 0 (om_take_before lo_c m) (cons_coalesce s_new (om_drop_through hi_c m)) Hw_pre Hw_match)).
  - exact (proj1 (om_add_weak_aux_wf lo hi rem modu v 0 m Hhl Hwv (wf_slices_from_raw 0 m Hwf))).
Qed.

Theorem om_add_size : forall exact lo hi rem modu v m,
  wf_offsetmap m -> wf_vou v ->
  om_size (om_add exact lo hi rem modu v m) = om_size m.
Proof.
  intros exact lo hi rem modu v m Hwf Hwv.
  unfold om_add.
  destruct ((hi <? lo) || (om_size m <=? 0)) eqn:Ebad; [reflexivity |].
  apply orb_false_iff in Ebad; destruct Ebad as [Hhl Hsz].
  apply Z.ltb_ge in Hhl; apply Z.leb_gt in Hsz.
  set (lo_c := Z.max 0 lo).
  set (hi_c := Z.min (om_size m - 1) hi).
  destruct (hi_c <? lo_c) eqn:Ecl; [reflexivity |].
  apply Z.ltb_ge in Ecl.
  destruct exact.
  - assert (Hne : m <> []) by (intro Hnil; subst m; unfold om_size in Hsz; simpl in Hsz; lia).
    destruct (om_take_before_wf 0 lo_c m (wf_slices_from_raw 0 m Hwf) (ltac:(unfold lo_c; lia))
                (ltac:(intros _; unfold om_size in *; lia))) as (Hw_pre & Hpos_pre & Heq0_pre).
    destruct (om_drop_through_wf 0 hi_c m Hwf (ltac:(unfold hi_c, lo_c; lia))
                (ltac:(intros _; unfold hi_c, om_size; lia))) as (Hw_suf & Hlt_suf & Heq_suf).
    set (s_new := mk_norm_slice lo_c hi_c (if modu <=? 0 then 0 else (lo + rem - lo_c) mod modu) modu v).
    assert (Hws_new : wf_slice s_new) by (apply mk_norm_slice_wf; [exact Ecl | exact Hwv]).
    assert (Hlo_new : sl_lo s_new = lo_c) by apply mk_norm_slice_lo.
    assert (Hhi_new : sl_hi s_new = hi_c) by apply mk_norm_slice_hi.
    assert (Hw_tail : wf_slices_from lo_c (cons_coalesce s_new (om_drop_through hi_c m))).
    { rewrite <- Hlo_new. apply cons_coalesce_wf; [exact Hws_new | rewrite Hhi_new; exact Hw_suf]. }
    assert (Htail_ne : cons_coalesce s_new (om_drop_through hi_c m) <> []).
    { unfold cons_coalesce. destruct (om_drop_through hi_c m); [discriminate |].
      destruct ((sl_hi s_new + 1 =? sl_lo s) && slices_can_coalesce s_new s); discriminate. }
    assert (Htail_hi : om_last_hi (cons_coalesce s_new (om_drop_through hi_c m)) = om_last_hi m).
    { rewrite cons_coalesce_last_hi by (rewrite Hhi_new; exact Hw_suf).
      destruct (Z.eq_dec hi_c (om_last_hi m)) as [Heq | Hlt].
      - rewrite (Heq_suf Hne Heq). lia.
      - destruct (Hlt_suf Hne (ltac:(unfold hi_c, om_size in *; lia))) as [Hne_s Hhi_s].
        destruct (om_drop_through hi_c m); [congruence | exact Hhi_s]. }
    assert (Hw_match : match om_take_before lo_c m with
                       | [] => wf_slices_from 0 (cons_coalesce s_new (om_drop_through hi_c m))
                       | _ :: _ => wf_slices_from (om_last_hi (om_take_before lo_c m) + 1) (cons_coalesce s_new (om_drop_through hi_c m))
                       end).
    { destruct (Z.eq_dec 0 lo_c) as [H0 | Hpos].
      - rewrite (Heq0_pre H0), <- H0 in *. exact Hw_tail.
      - destruct (Hpos_pre (ltac:(unfold lo_c in *; lia)) Hne) as [Hne_p Hhi_p].
        destruct (om_take_before lo_c m) as [| s l]; [congruence |].
        replace (om_last_hi (s :: l) + 1) with lo_c by lia. exact Hw_tail. }
    pose proof (proj2 (om_append_coalesce_wf 0 (om_take_before lo_c m) (cons_coalesce s_new (om_drop_through hi_c m)) Hw_pre Hw_match) (or_intror Htail_ne)) as Hlast.
    unfold om_size.
    destruct (cons_coalesce s_new (om_drop_through hi_c m)) eqn:Etail; [congruence | lia].
  - unfold om_size.
    pose proof (proj2 (proj2 (om_add_weak_aux_wf lo hi rem modu v 0 m Hhl Hwv (wf_slices_from_raw 0 m Hwf)))) as Hhi.
    lia.
Qed.

(** Soundness of om_add (exact = true, strong write). *)

Theorem om_add_exact_write_sound : forall le o size v m M cw,
  wf_offsetmap m -> wf_vou v ->
  0 < size -> 0 <= o -> o + size <= om_size m ->
  gamma_offsetmap le m M ->
  gamma_v le size v cw ->
  gamma_offsetmap le (om_add true o (o + size - 1) 0 size v m) (mem_write_slice M o size cw).
Proof.
  intros le o size v m M cw Hwf Hwv Hsz Ho Hbound Hg Hcw.
  assert (Hne : m <> []) by (intro Hnil; subst m; unfold om_size in Hbound; simpl in Hbound; lia).
  unfold om_add.
  replace ((o + size - 1 <? o) || (om_size m <=? 0)) with false
    by (symmetry; apply orb_false_iff; split; [apply Z.ltb_ge | apply Z.leb_gt]; lia).
  replace (Z.max 0 o) with o by lia.
  replace (Z.min (om_size m - 1) (o + size - 1)) with (o + size - 1) by lia.
  replace (o + size - 1 <? o) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (size <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hsz).
  replace ((o + 0 - o) mod size) with 0 by (symmetry; replace (o + 0 - o) with 0 by lia; apply Z.mod_0_l; lia).
  set (s_new := mk_norm_slice o (o + size - 1) 0 size v).
  assert (Hws_new : wf_slice s_new) by (apply mk_norm_slice_wf; [lia | exact Hwv]).
  assert (Hlo_new : sl_lo s_new = o) by apply mk_norm_slice_lo.
  assert (Hhi_new : sl_hi s_new = o + size - 1) by apply mk_norm_slice_hi.
  destruct (om_take_before_wf 0 o m (wf_slices_from_raw 0 m Hwf) (ltac:(lia))
              (ltac:(intros _; unfold om_size in *; lia))) as (Hw_pre & Hpos_pre & Heq0_pre).
  destruct (om_drop_through_wf 0 (o + size - 1) m Hwf (ltac:(lia))
              (ltac:(intros _; unfold om_size in *; lia))) as (Hw_suf & _).
  assert (Hw_tail : wf_slices_from o (cons_coalesce s_new (om_drop_through (o + size - 1) m))).
  { rewrite <- Hlo_new at 1. apply cons_coalesce_wf; [exact Hws_new | rewrite Hhi_new; exact Hw_suf]. }
  assert (Hw_match : match om_take_before o m with
                     | [] => wf_slices_from 0 (cons_coalesce s_new (om_drop_through (o + size - 1) m))
                     | _ :: _ => wf_slices_from (om_last_hi (om_take_before o m) + 1) (cons_coalesce s_new (om_drop_through (o + size - 1) m))
                     end).
  { destruct (Z.eq_dec 0 o) as [H0 | Hpos].
    - rewrite (Heq0_pre H0), <- H0 in *. exact Hw_tail.
    - destruct (Hpos_pre (ltac:(lia)) Hne) as [Hne_p Hhi_p].
      destruct (om_take_before o m) as [| s l]; [congruence |].
      replace (om_last_hi (s :: l) + 1) with o by lia. exact Hw_tail. }
  apply (om_append_coalesce_gamma_iff le 0 _ _ _ Hw_pre Hw_match).
  split.
  - apply om_take_before_gamma with 0 M; [apply wf_slices_from_raw; exact Hwf | | exact Hg].
    intros p Hp. symmetry. apply mem_write_outside. left; exact Hp.
  - apply cons_coalesce_gamma_iff; [exact Hws_new | rewrite Hhi_new; exact Hw_suf |].
    split.
    + (* gamma_slice le s_new (mem_write_slice M o size cw) *)
      unfold s_new, mk_norm_slice.
      destruct (vou_is_isotropic v) eqn:Eiso.
      * apply gamma_slice_isotropic_iff.
        -- unfold wf_slice; simpl.
           split; [lia | split; [lia | split; [lia | split; [exact Hwv | intros _; split; reflexivity]]]].
        -- exact Eiso.
        -- simpl. intros p Hp.
           unfold mem_write_slice.
           replace ((o <=? p) && (p <? o + size)) with true
             by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
           eapply gamma_v_implies_bits; [exact Hcw | lia].
      * replace (size <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hsz).
        rewrite Z.mod_0_l by lia.
        intros w0 Hwmod Hwle Hwlt. unfold abs_rem in Hwmod; simpl in *.
        rewrite Z.add_0_r in Hwmod.
        assert (Hdiff : (w0 - o) mod size = 0).
        { rewrite Zminus_mod, Hwmod. replace (o mod size - o mod size) with 0 by lia. apply Z.mod_0_l; lia. }
        pose proof (Z.div_mod (w0 - o) size (ltac:(lia))) as Hdm.
        rewrite Hdiff, Z.add_0_r in Hdm.
        set (q := (w0 - o) / size) in *.
        assert (Hq0 : q = 0).
        { destruct (Z_le_gt_dec 1 q) as [Hge1 | Hlt1].
          - pose proof (proj1 (Z.mul_le_mono_pos_l 1 q size Hsz) Hge1). lia.
          - destruct (Z_le_gt_dec q (-1)) as [Hle1 | Hgt1].
            + pose proof (proj1 (Z.mul_le_mono_pos_l q (-1) size Hsz) Hle1). lia.
            + lia. }
        assert (Hw0_eq : w0 = o) by (rewrite Hq0, Z.mul_0_r in Hdm; lia).
        clear Hdm Hq0 q. subst w0.
        exists cw. split; [exact Hcw |].
        intros p Hpr. unfold mem_write_slice.
        replace ((o <=? p) && (p <? o + size)) with true
          by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        reflexivity.
    + apply om_drop_through_gamma with 0 M; [exact Hwf | | exact Hg].
      intros p Hp. symmetry. apply mem_write_outside. right; lia.
Qed.

(** Soundness of om_add (exact = false, weak write):
    1. Preserves original memory M (unchanged).
    2. Covers aligned periodic writes of width modu aligned at (lo + rem) mod modu.
    3. Covers arbitrary sub-range writes when v is isotropic (including topified writes). *)

Lemma slice_weak_update_unchanged : forall le lo rem modu v s M,
  wf_slice s -> wf_vou v ->
  gamma_slice le s M ->
  gamma_slice le (slice_weak_update lo rem modu v s) M.
Proof.
  intros le lo rem modu v s M Hws Hwv Hg.
  destruct Hws as (Hlh & Hm & Hr & Hwvs & Hisos).
  assert (Hws' : wf_slice s) by (split; [exact Hlh | split; [exact Hm | split; [exact Hr | split; [exact Hwvs | exact Hisos]]]]).
  unfold slice_weak_update.
  destruct (vou_is_isotropic (sl_val s) && vou_is_isotropic v) eqn:Eii.
  - apply andb_true_iff in Eii; destruct Eii as [Hi1 Hi2].
    apply gamma_slice_isotropic_iff.
    + unfold wf_slice; simpl.
      split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; assumption | intros _; split; reflexivity]]]].
    + simpl. apply vou_join_isotropic; assumption.
    + simpl. intros p Hp.
      apply vou_is_included_sound_bit with (sl_val s);
        [exact Hwvs | apply vou_join_wf; assumption | exact Hi1 | apply vou_join_incl_l; assumption |].
      eapply gamma_slice_implies_bit; [exact Hws' | exact Hg | exact Hp].
  - destruct ((0 <? modu) && (sl_modu s =? modu) && (abs_rem s =? (lo + rem) mod modu)).
    + apply gamma_slice_val_incl; [exact Hws' | apply vou_join_wf; assumption | apply vou_join_incl_l; assumption | exact Hg].
    + apply gamma_slice_isotropic_iff.
      * unfold wf_slice; simpl.
        split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; apply vou_topify_wf; assumption | intros _; split; reflexivity]]]].
      * simpl. apply vou_join_isotropic; apply vou_topify_isotropic.
      * simpl. intros p Hp.
        apply vou_is_included_sound_bit with (vou_topify (sl_val s));
          [apply vou_topify_wf; exact Hwvs | apply vou_join_wf; apply vou_topify_wf; assumption
          | apply vou_topify_isotropic | apply vou_join_incl_l; apply vou_topify_wf; assumption |].
        pose proof (gamma_slice_implies_bit le s M p Hws' Hg Hp) as Hb.
        destruct (sl_val s) as [? [| | ? ? ? ? |]]; simpl in *; exact Hb.
Qed.

Lemma slice_weak_update_aligned_write : forall le lo hi rem modu v s M o cw,
  wf_slice s -> wf_vou v ->
  0 < modu -> lo <= o -> o + modu - 1 <= hi -> o mod modu = (lo + rem) mod modu ->
  lo <= sl_lo s -> sl_hi s <= hi ->
  gamma_slice le s M ->
  gamma_v le modu v cw ->
  gamma_slice le (slice_weak_update lo rem modu v s) (mem_write_slice M o modu cw).
Proof.
  intros le lo hi rem modu v s M o cw Hws Hwv Hmodu Hlo_o Ho_hi Ho_mod Hs_lo Hs_hi Hg Hcw.
  destruct Hws as (Hlh & Hm & Hr & Hwvs & Hisos).
  assert (Hws' : wf_slice s) by (split; [exact Hlh | split; [exact Hm | split; [exact Hr | split; [exact Hwvs | exact Hisos]]]]).
  unfold slice_weak_update.
  destruct (vou_is_isotropic (sl_val s) && vou_is_isotropic v) eqn:Eii.
  - apply andb_true_iff in Eii; destruct Eii as [Hi1 Hi2].
    apply gamma_slice_isotropic_iff.
    + unfold wf_slice; simpl.
      split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; assumption | intros _; split; reflexivity]]]].
    + simpl. apply vou_join_isotropic; assumption.
    + simpl. intros p Hp. unfold mem_write_slice.
      destruct ((o <=? p) && (p <? o + modu)) eqn:Hin.
      * apply andb_true_iff in Hin; destruct Hin as [H1 H2].
        apply Z.leb_le in H1; apply Z.ltb_lt in H2.
        apply vou_is_included_sound_bit with v;
          [exact Hwv | apply vou_join_wf; assumption | exact Hi2 | apply vou_join_incl_r; assumption |].
        eapply gamma_v_implies_bits; [exact Hcw | lia].
      * apply vou_is_included_sound_bit with (sl_val s);
          [exact Hwvs | apply vou_join_wf; assumption | exact Hi1 | apply vou_join_incl_l; assumption |].
        eapply gamma_slice_implies_bit; [exact Hws' | exact Hg | exact Hp].
  - destruct ((0 <? modu) && (sl_modu s =? modu) && (abs_rem s =? (lo + rem) mod modu)) eqn:Eal.
    + rewrite !andb_true_iff, !Z.eqb_eq in Eal. destruct Eal as [[_ Hmeq] Hareq].
      assert (Hwin_sound : forall w0, w0 mod sl_modu s = abs_rem s -> w0 <= sl_hi s -> sl_lo s < w0 + sl_modu s ->
        exists cw', gamma_v le (sl_modu s) (vou_join (sl_val s) v) cw' /\
          forall p, Z.max (sl_lo s) w0 <= p <= Z.min (sl_hi s) (w0 + sl_modu s - 1) ->
            mem_write_slice M o modu cw p = cw' (p - w0)).
      { intros w0 Hwmod Hwle Hwlt.
        destruct (Z.eq_dec w0 o) as [-> | Hneq].
        - exists cw. split.
          + rewrite Hmeq. apply vou_join_sound_r; assumption.
          + intros p Hpr. unfold mem_write_slice.
            replace ((o <=? p) && (p <? o + modu)) with true
              by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
            reflexivity.
        - assert (Hdiff : (w0 - o) mod modu = 0).
          { rewrite Zminus_mod, Ho_mod. rewrite Hmeq in Hwmod. rewrite Hwmod, Hareq.
            replace ((lo + rem) mod modu - (lo + rem) mod modu) with 0 by lia. apply Z.mod_0_l; lia. }
          pose proof (Z.div_mod (w0 - o) modu (ltac:(lia))) as Hdm.
          rewrite Hdiff, Z.add_0_r in Hdm.
          set (q := (w0 - o) / modu) in *.
          assert (Hdisj_w : w0 + modu <= o \/ o + modu <= w0).
          { destruct (Z_le_gt_dec 1 q) as [Hge1 | Hlt1].
            - right. pose proof (proj1 (Z.mul_le_mono_pos_l 1 q modu Hmodu) Hge1). lia.
            - destruct (Z_le_gt_dec q (-1)) as [Hle1 | Hgt1].
              + left. pose proof (proj1 (Z.mul_le_mono_pos_l q (-1) modu Hmodu) Hle1). lia.
              + assert (Hq0 : q = 0) by lia. rewrite Hq0, Z.mul_0_r in Hdm. lia. }
          destruct (Hg w0 Hwmod Hwle Hwlt) as [cw_old [Hcw_old Hp]].
          exists cw_old. split; [apply vou_join_sound_l; assumption |].
          intros p Hpr. rewrite mem_write_outside by lia. apply Hp; exact Hpr. }
      unfold mk_norm_slice.
      destruct (vou_is_isotropic (vou_join (sl_val s) v)) eqn:Ej.
      * apply gamma_slice_isotropic_iff.
        -- unfold wf_slice; simpl.
           split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; assumption | intros _; split; reflexivity]]]].
        -- exact Ej.
        -- simpl. intros p Hp.
           set (w0 := round_down_mod p (abs_rem s) (sl_modu s)).
           assert (Har : 0 <= abs_rem s < sl_modu s) by (apply abs_rem_bounds; exact Hm).
           assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hm).
           assert (Hw0_gt : p - sl_modu s < w0) by (apply round_down_mod_gt; exact Hm).
           assert (Hw0_mod : w0 mod sl_modu s = abs_rem s) by (apply round_down_mod_mod; assumption).
           destruct (Hwin_sound w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw' [Hcw' Hpeq]].
           rewrite Hpeq by lia. eapply gamma_v_implies_bits; [exact Hcw' | lia].
      * replace (sl_modu s <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm).
        rewrite Z.mod_small by exact Hr.
        intros w0 Hwmod Hwle Hwlt. unfold abs_rem in Hwmod; simpl in *.
        apply Hwin_sound; assumption.
    + apply gamma_slice_isotropic_iff.
      * unfold wf_slice; simpl.
        split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; apply vou_topify_wf; assumption | intros _; split; reflexivity]]]].
      * simpl. apply vou_join_isotropic; apply vou_topify_isotropic.
      * simpl. intros p Hp. unfold mem_write_slice.
        destruct ((o <=? p) && (p <? o + modu)) eqn:Hin.
        -- apply andb_true_iff in Hin; destruct Hin as [H1 H2].
           apply Z.leb_le in H1; apply Z.ltb_lt in H2.
           apply vou_is_included_sound_bit with (vou_topify v);
             [apply vou_topify_wf; exact Hwv | apply vou_join_wf; apply vou_topify_wf; assumption
             | apply vou_topify_isotropic | apply vou_join_incl_r; apply vou_topify_wf; assumption |].
           pose proof (gamma_v_implies_bits le modu v cw (p - o) Hcw (ltac:(lia))) as Hb.
           destruct v as [? [| | ? ? ? ? |]]; simpl in *; exact Hb.
        -- apply vou_is_included_sound_bit with (vou_topify (sl_val s));
             [apply vou_topify_wf; exact Hwvs | apply vou_join_wf; apply vou_topify_wf; assumption
             | apply vou_topify_isotropic | apply vou_join_incl_l; apply vou_topify_wf; assumption |].
           pose proof (gamma_slice_implies_bit le s M p Hws' Hg Hp) as Hb.
           destruct (sl_val s) as [? [| | ? ? ? ? |]]; simpl in *; exact Hb.
Qed.

Lemma slice_weak_update_isotropic_any_write : forall le lo hi v s M o w cw,
  wf_slice s -> wf_vou v ->
  vou_is_isotropic v = true ->
  0 < w -> lo <= o -> o + w - 1 <= hi ->
  lo <= sl_lo s -> sl_hi s <= hi ->
  gamma_slice le s M ->
  gamma_v le w v cw ->
  gamma_slice le (slice_weak_update lo 0 1 v s) (mem_write_slice M o w cw).
Proof.
  intros le lo hi v s M o w cw Hws Hwv Hisov Hw Hlo_o Ho_hi Hs_lo Hs_hi Hg Hcw.
  destruct Hws as (Hlh & Hm & Hr & Hwvs & Hisos).
  assert (Hws' : wf_slice s) by (split; [exact Hlh | split; [exact Hm | split; [exact Hr | split; [exact Hwvs | exact Hisos]]]]).
  unfold slice_weak_update.
  rewrite Hisov, andb_true_r.
  destruct (vou_is_isotropic (sl_val s)) eqn:Eis.
  - apply gamma_slice_isotropic_iff.
    + unfold wf_slice; simpl.
      split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; assumption | intros _; split; reflexivity]]]].
    + simpl. apply vou_join_isotropic; assumption.
    + simpl. intros p Hp. unfold mem_write_slice.
      destruct ((o <=? p) && (p <? o + w)) eqn:Hin.
      * apply andb_true_iff in Hin; destruct Hin as [H1 H2].
        apply Z.leb_le in H1; apply Z.ltb_lt in H2.
        apply vou_is_included_sound_bit with v;
          [exact Hwv | apply vou_join_wf; assumption | exact Hisov | apply vou_join_incl_r; assumption |].
        eapply gamma_v_implies_bits; [exact Hcw | lia].
      * apply vou_is_included_sound_bit with (sl_val s);
          [exact Hwvs | apply vou_join_wf; assumption | exact Eis | apply vou_join_incl_l; assumption |].
        eapply gamma_slice_implies_bit; [exact Hws' | exact Hg | exact Hp].
  - destruct ((0 <? 1) && (sl_modu s =? 1) && (abs_rem s =? (lo + 0) mod 1)) eqn:Em1.
    + rewrite !andb_true_iff, !Z.eqb_eq in Em1. destruct Em1 as [[_ Hm1] _].
      assert (Hwin1 : forall w0, w0 mod sl_modu s = abs_rem s -> w0 <= sl_hi s -> sl_lo s < w0 + sl_modu s ->
        exists cw', gamma_v le (sl_modu s) (vou_join (sl_val s) v) cw' /\
          forall p, Z.max (sl_lo s) w0 <= p <= Z.min (sl_hi s) (w0 + sl_modu s - 1) ->
            mem_write_slice M o w cw p = cw' (p - w0)).
      { intros w0 Hwmod Hwle Hwlt.
        assert (Hpt : sl_lo s <= w0 <= sl_hi s) by lia.
        destruct ((o <=? w0) && (w0 <? o + w)) eqn:Hin.
        - apply andb_true_iff in Hin; destruct Hin as [H1 H2].
          apply Z.leb_le in H1; apply Z.ltb_lt in H2.
          exists (fun _ => cw (w0 - o)). split.
          + apply vou_join_sound_r; try assumption.
            rewrite gamma_v_isotropic_iff by exact Hisov.
            intros k _. eapply gamma_v_implies_bits; [exact Hcw | lia].
          + intros p Hpr. assert (p = w0) by lia; subst p.
            unfold mem_write_slice.
            replace ((o <=? w0) && (w0 <? o + w)) with true
              by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
            reflexivity.
        - destruct (Hg w0 Hwmod Hwle Hwlt) as [cw_old [Hcw_old Hp]].
          exists cw_old. split; [apply vou_join_sound_l; assumption |].
          intros p Hpr. assert (p = w0) by lia; subst p.
          unfold mem_write_slice. rewrite Hin. apply Hp; lia. }
      unfold mk_norm_slice.
      destruct (vou_is_isotropic (vou_join (sl_val s) v)) eqn:Ej.
      * apply gamma_slice_isotropic_iff.
        -- unfold wf_slice; simpl.
           split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; assumption | intros _; split; reflexivity]]]].
        -- exact Ej.
        -- simpl. intros p Hp.
           assert (Hpmod : p mod sl_modu s = abs_rem s) by (unfold abs_rem; rewrite Hm1, !Z.mod_1_r; reflexivity).
           destruct (Hwin1 p Hpmod (ltac:(lia)) (ltac:(lia))) as [cw' [Hcw' Hpeq]].
           rewrite Hpeq by lia. eapply gamma_v_implies_bits; [exact Hcw' | lia].
      * replace (sl_modu s <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm).
        rewrite Z.mod_small by exact Hr.
        intros w0 Hwmod Hwle Hwlt. unfold abs_rem in Hwmod; simpl in *.
        apply Hwin1; assumption.
    + apply gamma_slice_isotropic_iff.
      * unfold wf_slice; simpl.
        split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; apply vou_topify_wf; assumption | intros _; split; reflexivity]]]].
      * simpl. apply vou_join_isotropic; apply vou_topify_isotropic.
      * simpl. intros p Hp. unfold mem_write_slice.
        destruct ((o <=? p) && (p <? o + w)) eqn:Hin.
        -- apply andb_true_iff in Hin; destruct Hin as [H1 H2].
           apply Z.leb_le in H1; apply Z.ltb_lt in H2.
           apply vou_is_included_sound_bit with (vou_topify v);
             [apply vou_topify_wf; exact Hwv | apply vou_join_wf; apply vou_topify_wf; assumption
             | apply vou_topify_isotropic | apply vou_join_incl_r; apply vou_topify_wf; assumption |].
           pose proof (gamma_v_implies_bits le w v cw (p - o) Hcw (ltac:(lia))) as Hb.
           destruct v as [? [| | ? ? ? ? |]]; simpl in *; exact Hb.
        -- apply vou_is_included_sound_bit with (vou_topify (sl_val s));
             [apply vou_topify_wf; exact Hwvs | apply vou_join_wf; apply vou_topify_wf; assumption
             | apply vou_topify_isotropic | apply vou_join_incl_l; apply vou_topify_wf; assumption |].
           pose proof (gamma_slice_implies_bit le s M p Hws' Hg Hp) as Hb.
           destruct (sl_val s) as [? [| | ? ? ? ? |]]; simpl in *; exact Hb.
Qed.

Lemma om_add_weak_aux_sound_gen : forall le lo hi rem modu v M M' start m,
  lo <= hi -> wf_vou v -> raw_wf_from start m ->
  (forall p, (p < lo \/ hi < p) -> M p = M' p) ->
  (forall s, wf_slice s -> lo <= sl_lo s -> sl_hi s <= hi ->
     gamma_slice le s M -> gamma_slice le (slice_weak_update lo rem modu v s) M') ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le (om_add_weak_aux lo hi rem modu v m) M'.
Proof.
  intros le lo hi rem modu v M M' start m Hlh_op Hwv. revert start.
  induction m as [| s tl IH]; intros start Hw Hout Hmid Hg; simpl; [constructor |].
  destruct Hw as (Hws & Hlo & Hrt).
  inversion Hg as [| ? ? Hgs Hgtl]; subst.
  destruct (om_add_weak_aux_wf lo hi rem modu v (sl_hi s + 1) tl Hlh_op Hwv Hrt) as (Hwtl & _).
  destruct ((sl_hi s <? lo) || (hi <? sl_lo s)) eqn:Hdisj.
  - apply orb_true_iff in Hdisj.
    apply cons_coalesce_gamma_iff; [exact Hws | exact Hwtl |].
    split; [| apply IH with (sl_hi s + 1); assumption].
    eapply gamma_slice_ext; [| exact Hgs].
    intros p Hp. apply Hout.
    destruct Hdisj as [H1 | H2]; [apply Z.ltb_lt in H1; left; lia | apply Z.ltb_lt in H2; right; lia].
  - apply orb_false_iff in Hdisj; destruct Hdisj as [Hd1 Hd2].
    apply Z.ltb_ge in Hd1; apply Z.ltb_ge in Hd2.
    set (a := Z.max (sl_lo s) lo).
    set (b := Z.min (sl_hi s) hi).
    assert (Hab : sl_lo s <= a /\ a <= b /\ b <= sl_hi s) by (unfold a, b; destruct Hws; lia).
    assert (Hw_ab : wf_slice (slice_restrict s a b)) by (apply slice_restrict_wf; [exact Hws | lia]).
    destruct (slice_weak_update_wf lo rem modu v (slice_restrict s a b) Hw_ab Hwv) as (Hw_mid & Hlo_mid & Hhi_mid).
    rewrite slice_restrict_lo in Hlo_mid. rewrite slice_restrict_hi in Hhi_mid.
    set (mid := slice_weak_update lo rem modu v (slice_restrict s a b)) in *.
    set (after_mid := if b <? sl_hi s then cons_coalesce (slice_restrict s (b + 1) (sl_hi s)) (om_add_weak_aux lo hi rem modu v tl)
                      else om_add_weak_aux lo hi rem modu v tl).
    assert (Hgtl' : gamma_offsetmap le (om_add_weak_aux lo hi rem modu v tl) M')
      by (apply IH with (sl_hi s + 1); assumption).
    assert (Hw_after : wf_slices_from (b + 1) after_mid /\ gamma_offsetmap le after_mid M').
    { unfold after_mid. destruct (b <? sl_hi s) eqn:Ebs.
      - apply Z.ltb_lt in Ebs.
        assert (Hws_suf : wf_slice (slice_restrict s (b + 1) (sl_hi s))) by (apply slice_restrict_wf; [exact Hws | lia]).
        split.
        + replace (b + 1) with (sl_lo (slice_restrict s (b + 1) (sl_hi s))) at 1 by apply slice_restrict_lo.
          apply cons_coalesce_wf; [exact Hws_suf | rewrite slice_restrict_hi; exact Hwtl].
        + apply cons_coalesce_gamma_iff; [exact Hws_suf | rewrite slice_restrict_hi; exact Hwtl |].
          split; [| exact Hgtl'].
          eapply gamma_slice_ext; [intros p Hp; rewrite slice_restrict_lo in Hp; apply Hout; right; unfold b in *; lia |].
          apply gamma_slice_restrict; [exact Hws | lia | lia | lia | exact Hgs].
      - apply Z.ltb_ge in Ebs. assert (Hbeq : b = sl_hi s) by lia. rewrite Hbeq.
        split; assumption. }
    destruct Hw_after as [Hwf_a Hg_a].
    assert (Hg_mid : gamma_slice le mid M').
    { apply Hmid; [exact Hw_ab | rewrite slice_restrict_lo; unfold a; lia | rewrite slice_restrict_hi; unfold b; lia |].
      apply gamma_slice_restrict; [exact Hws | lia | lia | lia | exact Hgs]. }
    set (with_mid := cons_coalesce mid after_mid).
    assert (Hw_with : wf_slices_from a with_mid /\ gamma_offsetmap le with_mid M').
    { unfold with_mid. split.
      - rewrite <- Hlo_mid. apply cons_coalesce_wf; [exact Hw_mid | rewrite Hhi_mid; exact Hwf_a].
      - apply cons_coalesce_gamma_iff; [exact Hw_mid | rewrite Hhi_mid; exact Hwf_a | split; assumption]. }
    destruct Hw_with as [Hwf_w Hg_w].
    destruct (sl_lo s <? a) eqn:Ela.
    + apply Z.ltb_lt in Ela.
      assert (Hws_pre : wf_slice (slice_restrict s (sl_lo s) (a - 1))) by (apply slice_restrict_wf; [exact Hws | lia]).
      apply cons_coalesce_gamma_iff; [exact Hws_pre | rewrite slice_restrict_hi; replace (a - 1 + 1) with a by lia; exact Hwf_w |].
      split; [| exact Hg_w].
      eapply gamma_slice_ext; [intros p Hp; rewrite slice_restrict_hi in Hp; apply Hout; left; unfold a in *; lia |].
      apply gamma_slice_restrict; [exact Hws | lia | lia | lia | exact Hgs].
    + exact Hg_w.
Qed.

Theorem om_add_weak_unchanged : forall le lo hi rem modu v m M,
  wf_offsetmap m -> wf_vou v ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le (om_add false lo hi rem modu v m) M.
Proof.
  intros le lo hi rem modu v m M Hwf Hwv Hg.
  unfold om_add.
  destruct ((hi <? lo) || (om_size m <=? 0)) eqn:Ebad; [exact Hg |].
  apply orb_false_iff in Ebad; destruct Ebad as [Hhl _]; apply Z.ltb_ge in Hhl.
  destruct (Z.min (om_size m - 1) hi <? Z.max 0 lo); [exact Hg |].
  apply om_add_weak_aux_sound_gen with M 0; try assumption;
    [apply wf_slices_from_raw; exact Hwf | intros p _; reflexivity |].
  intros s Hws _ _ Hgs. apply slice_weak_update_unchanged; assumption.
Qed.

Theorem om_add_weak_aligned_write_sound : forall le lo hi rem modu v m M o cw,
  wf_offsetmap m -> wf_vou v ->
  0 < modu -> lo <= o -> o + modu - 1 <= hi -> o mod modu = (lo + rem) mod modu ->
  0 <= o -> o + modu <= om_size m ->
  gamma_offsetmap le m M ->
  gamma_v le modu v cw ->
  gamma_offsetmap le (om_add false lo hi rem modu v m) (mem_write_slice M o modu cw).
Proof.
  intros le lo hi rem modu v m M o cw Hwf Hwv Hm Hlo_o Ho_hi Ho_mod Ho Hbound Hg Hcw.
  unfold om_add.
  replace ((hi <? lo) || (om_size m <=? 0)) with false
    by (symmetry; apply orb_false_iff; split; [apply Z.ltb_ge | apply Z.leb_gt]; lia).
  replace (Z.min (om_size m - 1) hi <? Z.max 0 lo) with false
    by (symmetry; apply Z.ltb_ge; lia).
  apply om_add_weak_aux_sound_gen with M 0; try assumption; try lia;
    [apply wf_slices_from_raw; exact Hwf | |].
  - intros p Hp. symmetry. apply mem_write_outside. lia.
  - intros s Hws Hslo Hshi Hgs.
    apply slice_weak_update_aligned_write with hi; assumption.
Qed.

Theorem om_add_weak_isotropic_write_sound : forall le lo hi v m M o w cw,
  wf_offsetmap m -> wf_vou v ->
  vou_is_isotropic v = true ->
  0 < w -> lo <= o -> o + w - 1 <= hi ->
  0 <= o -> o + w <= om_size m ->
  gamma_offsetmap le m M ->
  gamma_v le w v cw ->
  gamma_offsetmap le (om_add false lo hi 0 1 v m) (mem_write_slice M o w cw).
Proof.
  intros le lo hi v m M o w cw Hwf Hwv Hisov Hw Hlo_o Ho_hi Ho Hbound Hg Hcw.
  unfold om_add.
  replace ((hi <? lo) || (om_size m <=? 0)) with false
    by (symmetry; apply orb_false_iff; split; [apply Z.ltb_ge | apply Z.leb_gt]; lia).
  replace (Z.min (om_size m - 1) hi <? Z.max 0 lo) with false
    by (symmetry; apply Z.ltb_ge; lia).
  apply om_add_weak_aux_sound_gen with M 0; try assumption; try lia;
    [apply wf_slices_from_raw; exact Hwf | |].
  - intros p Hp. symmetry. apply mem_write_outside. lia.
  - intros s Hws Hslo Hshi Hgs.
    apply slice_weak_update_isotropic_any_write with hi; assumption.
Qed.

(** ========================================================================= *)
(** 3. Full offsetmap updates: om_update, om_update_under,                    *)
(**    om_update_imprecise_everywhere                                         *)
(** ========================================================================= *)

Fixpoint om_add_weak_set (size : Z) (v : v_or_uninit) (l : list Z) (m : offsetmap) : offsetmap :=
  match l with
  | [] => m
  | o :: tl => om_add_weak_set size v tl (om_add false o (o + size - 1) 0 size v m)
  end.

Fixpoint om_add_weak_interval_loop
  (fuel : nat) (cur modu size : Z) (v : v_or_uninit) (m : offsetmap) : offsetmap :=
  match fuel with
  | O => m
  | S fuel' =>
      om_add_weak_interval_loop fuel' (cur + modu) modu size v
        (om_add false cur (cur + size - 1) 0 size v m)
  end.

Definition om_update (le exact : bool) (validity : base_validity)
  (offsets : ival_in) (size : Z) (v : v_or_uninit) (plevel : Z) (m : offsetmap)
  : or_bottom offsetmap :=
  let eff_exact := exact && negb (is_weak_validity validity) in
  match trim_by_validity offsets size validity with
  | TrInvalid => Bottom
  | TrSet [o] => Value (om_add eff_exact o (o + size - 1) 0 size v m)
  | TrSet l => Value (om_add_weak_set size v l m)
  | TrInterval lo hi modu =>
      let n_steps := (hi - lo) / modu + 1 in
      let cap := Z.min (Z.max 0 plevel) 1000 in
      if (0 <? n_steps) && (n_steps <=? cap) then
        Value (om_add_weak_interval_loop (Z.to_nat n_steps) lo modu size v m)
      else if Z.eqb (modu mod size) 0 then
        Value (om_add false lo (hi + size - 1) 0 size v m)
      else
        Value (om_add false lo (hi + size - 1) 0 1 (vou_topify v) m)
  | TrOverlap lo hi =>
      Value (om_add false lo hi 0 1 (vou_topify v) m)
  end.

(** Under-approximating update: FIXED on TrOverlap (bug_update_under_overlap)!
    Returns [Value m] unchanged whenever Tr_offset over-approximates (TrOverlap)
    or exceeds plevel, NEVER topifying or overwriting with [--..--]. *)

Definition om_update_under (le exact : bool) (validity : base_validity)
  (offsets : ival_in) (size : Z) (v : v_or_uninit) (plevel : Z) (m : offsetmap)
  : or_bottom offsetmap :=
  let eff_exact := exact && negb (is_weak_validity validity) in
  match trim_by_validity offsets size validity with
  | TrInvalid => Bottom
  | TrOverlap _ _ => Value m
  | TrSet [o] => Value (om_add eff_exact o (o + size - 1) 0 size v m)
  | TrSet l => Value (om_add_weak_set size v l m)
  | TrInterval lo hi modu =>
      let n_steps := (hi - lo) / modu + 1 in
      let cap := Z.min (Z.max 0 plevel) 1000 in
      if (0 <? n_steps) && (n_steps <=? cap) then
        Value (om_add_weak_interval_loop (Z.to_nat n_steps) lo modu size v m)
      else
        Value m
  end.

Definition om_update_imprecise_everywhere (validity : base_validity)
  (v : v_or_uninit) (m : offsetmap) : or_bottom offsetmap :=
  match validity with
  | VInvalid => Bottom
  | VEmpty => Value m
  | _ =>
      match validity_bounds validity with
      | None => Bottom
      | Some (vmin, vmax) => Value (om_add false vmin vmax 0 1 (vou_topify v) m)
      end
  end.

(** WF, size, and soundness theorems for om_update, om_update_under, om_update_imprecise_everywhere. *)

Lemma om_add_weak_set_wf_size : forall size v l m,
  wf_offsetmap m -> wf_vou v ->
  wf_offsetmap (om_add_weak_set size v l m) /\
  om_size (om_add_weak_set size v l m) = om_size m.
Proof.
  intros size v l.
  induction l as [| o tl IH]; intros m Hwf Hwv; simpl; [split; [exact Hwf | reflexivity] |].
  destruct (IH (om_add false o (o + size - 1) 0 size v m) (om_add_wf _ _ _ _ _ _ _ Hwf Hwv) Hwv) as [Hw Hsz].
  split; [exact Hw | rewrite Hsz; apply om_add_size; assumption].
Qed.

Lemma om_add_weak_interval_loop_wf_size : forall fuel cur modu size v m,
  wf_offsetmap m -> wf_vou v ->
  wf_offsetmap (om_add_weak_interval_loop fuel cur modu size v m) /\
  om_size (om_add_weak_interval_loop fuel cur modu size v m) = om_size m.
Proof.
  induction fuel as [| fuel' IH]; intros cur modu size v m Hwf Hwv; simpl; [split; [exact Hwf | reflexivity] |].
  destruct (IH (cur + modu) modu size v (om_add false cur (cur + size - 1) 0 size v m)
              (om_add_wf _ _ _ _ _ _ _ Hwf Hwv) Hwv) as [Hw Hsz].
  split; [exact Hw | rewrite Hsz; apply om_add_size; assumption].
Qed.

Lemma om_add_weak_set_unchanged : forall le size v l m M,
  wf_offsetmap m -> wf_vou v ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le (om_add_weak_set size v l m) M.
Proof.
  intros le size v l.
  induction l as [| o tl IH]; intros m M Hwf Hwv Hg; simpl; [exact Hg |].
  apply IH; [apply om_add_wf; assumption | exact Hwv | apply om_add_weak_unchanged; assumption].
Qed.

Lemma om_add_weak_set_hits : forall le size v l m M o cw,
  wf_offsetmap m -> wf_vou v ->
  0 < size -> In o l -> 0 <= o -> o + size <= om_size m ->
  gamma_offsetmap le m M ->
  gamma_v le size v cw ->
  gamma_offsetmap le (om_add_weak_set size v l m) (mem_write_slice M o size cw).
Proof.
  intros le size v l.
  induction l as [| o1 tl IH]; intros m M o cw Hwf Hwv Hsz Hin Ho Hbound Hg Hcw; [simpl in Hin; contradiction |].
  simpl. destruct Hin as [<- | Hin].
  - apply om_add_weak_set_unchanged; [apply om_add_wf; assumption | exact Hwv |].
    apply om_add_weak_aligned_write_sound; try assumption; try lia.
    rewrite Z.add_0_r; reflexivity.
  - apply IH; [apply om_add_wf; assumption | exact Hwv | exact Hsz | exact Hin | exact Ho
              | rewrite om_add_size by assumption; exact Hbound
              | apply om_add_weak_unchanged; assumption | exact Hcw].
Qed.

Lemma om_add_weak_interval_loop_unchanged : forall fuel le cur modu size v m M,
  wf_offsetmap m -> wf_vou v ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le (om_add_weak_interval_loop fuel cur modu size v m) M.
Proof.
  induction fuel as [| fuel' IH]; intros le cur modu size v m M Hwf Hwv Hg; simpl; [exact Hg |].
  apply IH; [apply om_add_wf; assumption | exact Hwv | apply om_add_weak_unchanged; assumption].
Qed.

Lemma om_add_weak_interval_loop_hits : forall fuel le cur modu size v m M k cw,
  wf_offsetmap m -> wf_vou v ->
  0 < size -> (k < fuel)%nat ->
  0 <= cur + Z.of_nat k * modu ->
  cur + Z.of_nat k * modu + size <= om_size m ->
  gamma_offsetmap le m M ->
  gamma_v le size v cw ->
  gamma_offsetmap le (om_add_weak_interval_loop fuel cur modu size v m)
    (mem_write_slice M (cur + Z.of_nat k * modu) size cw).
Proof.
  induction fuel as [| fuel' IH]; intros le cur modu size v m M k cw Hwf Hwv Hsz Hk Ho Hbound Hg Hcw; [lia |].
  simpl. destruct k as [| k'].
  - replace (cur + Z.of_nat 0 * modu) with cur in * by lia.
    apply om_add_weak_interval_loop_unchanged; [apply om_add_wf; assumption | exact Hwv |].
    apply om_add_weak_aligned_write_sound; try assumption; try lia.
    rewrite Z.add_0_r; reflexivity.
  - replace (cur + Z.of_nat (S k') * modu) with ((cur + modu) + Z.of_nat k' * modu) in * by (rewrite Nat2Z.inj_succ; lia).
    apply IH; [apply om_add_wf; assumption | exact Hwv | exact Hsz | lia | exact Ho
              | rewrite om_add_size by assumption; exact Hbound
              | apply om_add_weak_unchanged; assumption | exact Hcw].
Qed.

Theorem om_update_wf : forall le exact validity offsets size v plevel m m',
  wf_offsetmap m -> wf_vou v ->
  om_update le exact validity offsets size v plevel m = Value m' ->
  wf_offsetmap m' /\ om_size m' = om_size m.
Proof.
  intros le exact validity offsets size v plevel m m' Hwf Hwv Heq.
  unfold om_update in Heq.
  destruct (trim_by_validity offsets size validity) as [| [| o [| o2 tl]] | lo hi modu | lo hi]; try discriminate.
  - inversion Heq; subst; split; [exact Hwf | reflexivity].
  - inversion Heq; subst; split; [apply om_add_wf | apply om_add_size]; assumption.
  - inversion Heq; subst; exact (om_add_weak_set_wf_size size v (o :: o2 :: tl) m Hwf Hwv).
  - destruct ((0 <? (hi - lo) / modu + 1) && ((hi - lo) / modu + 1 <=? Z.min (Z.max 0 plevel) 1000)).
    + inversion Heq; subst; apply om_add_weak_interval_loop_wf_size; assumption.
    + destruct (modu mod size =? 0).
      * inversion Heq; subst; split; [apply om_add_wf | apply om_add_size]; assumption.
      * inversion Heq; subst; split; [apply om_add_wf | apply om_add_size]; try assumption; apply vou_topify_wf; exact Hwv.
  - inversion Heq; subst; split; [apply om_add_wf | apply om_add_size]; try assumption; apply vou_topify_wf; exact Hwv.
Qed.

Theorem om_update_sound : forall le exact validity offsets size v plevel m M o cw,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_vou v ->
  gamma_offsetmap le m M ->
  gamma_ival_in offsets o ->
  valid_access validity o size ->
  0 <= o -> o + size <= om_size m ->
  gamma_v le size v cw ->
  exists m',
    om_update le exact validity offsets size v plevel m = Value m' /\
    gamma_offsetmap le m' (mem_write_slice M o size cw).
Proof.
  intros le exact validity offsets size v plevel m M o cw Hwf Hwiv Hwval Hwv Hg Hgo Hva Ho Hbound Hcw.
  pose proof (trim_by_validity_wf offsets size validity Hwiv) as Hwtr.
  pose proof (trim_by_validity_sound offsets size validity o Hwiv Hgo Hva) as Hcov.
  destruct Hva as [Hsz _].
  unfold om_update.
  destruct (trim_by_validity offsets size validity) as [| l | lo hi modu | lo hi]; simpl in *.
  - contradiction.
  - destruct l as [| o1 [| o2 tl]]; [contradiction | |].
    + destruct Hcov as [<- | []].
      eexists; split; [reflexivity |].
      destruct (exact && negb (is_weak_validity validity)).
      * apply om_add_exact_write_sound; assumption.
      * apply om_add_weak_aligned_write_sound; try assumption; try lia.
        rewrite Z.add_0_r; reflexivity.
    + eexists; split; [reflexivity |].
      exact (om_add_weak_set_hits le size v (o1 :: o2 :: tl) m M o cw Hwf Hwv Hsz Hcov Ho Hbound Hg Hcw).
  - destruct Hwtr as (_ & Hsm & Hlh & Hmod_hi & _).
    destruct Hcov as [Hlohi Hmod_o].
    set (n_steps := (hi - lo) / modu + 1).
    destruct ((0 <? n_steps) && (n_steps <=? Z.min (Z.max 0 plevel) 1000)) eqn:Esmall.
    + eexists; split; [reflexivity |].
      assert (Hq_nn : 0 <= (o - lo) / modu) by (apply Z.div_pos; lia).
      assert (Hq_lt : (o - lo) / modu < n_steps).
      { unfold n_steps. assert ((o - lo) / modu <= (hi - lo) / modu) by (apply Z.div_le_mono; lia). lia. }
      assert (Ho_eq : o = lo + Z.of_nat (Z.to_nat ((o - lo) / modu)) * modu).
      { rewrite Z2Nat.id by exact Hq_nn.
        pose proof (Z.div_mod (o - lo) modu (ltac:(lia))) as Hdm.
        rewrite Hmod_o in Hdm. lia. }
      rewrite Ho_eq in Ho, Hbound |- *.
      apply om_add_weak_interval_loop_hits; try assumption.
      apply Z2Nat.inj_lt; lia.
    + destruct (modu mod size =? 0) eqn:Hdiv.
      * apply Z.eqb_eq in Hdiv.
        eexists; split; [reflexivity |].
        apply om_add_weak_aligned_write_sound; try assumption; try lia.
        rewrite Z.add_0_r.
        pose proof (Z.div_mod (o - lo) modu (ltac:(lia))) as Hdm1.
        rewrite Hmod_o, Z.add_0_r in Hdm1.
        pose proof (Z.div_mod modu size (ltac:(lia))) as Hdm2.
        rewrite Hdiv, Z.add_0_r in Hdm2.
        assert (Ho_id : o - lo = (modu / size) * ((o - lo) / modu) * size)
          by (rewrite Hdm1 at 1; rewrite Hdm2 at 1; ring).
        replace o with (lo + ((modu / size) * ((o - lo) / modu)) * size) by lia.
        rewrite Z.mod_add by lia. reflexivity.
      * eexists; split; [reflexivity |].
        apply om_add_weak_isotropic_write_sound;
          [exact Hwf | apply vou_topify_wf; exact Hwv | apply vou_topify_isotropic
          | exact Hsz | lia | lia | exact Ho | exact Hbound | exact Hg | apply vou_topify_sound; exact Hcw].
  - eexists; split; [reflexivity |].
    apply om_add_weak_isotropic_write_sound;
      [exact Hwf | apply vou_topify_wf; exact Hwv | apply vou_topify_isotropic
      | exact Hsz | lia | lia | exact Ho | exact Hbound | exact Hg | apply vou_topify_sound; exact Hcw].
Qed.

Theorem om_update_weak_unchanged : forall le exact validity offsets size v plevel m m' M,
  wf_offsetmap m -> wf_vou v ->
  (exact = false \/ is_weak_validity validity = true) ->
  om_update le exact validity offsets size v plevel m = Value m' ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le m' M.
Proof.
  intros le exact validity offsets size v plevel m m' M Hwf Hwv Hweak Heq Hg.
  assert (Heff : exact && negb (is_weak_validity validity) = false)
    by (destruct Hweak as [-> | ->]; [reflexivity | rewrite andb_false_r; reflexivity]).
  unfold om_update in Heq. rewrite Heff in Heq.
  destruct (trim_by_validity offsets size validity) as [| [| o [| o2 tl]] | lo hi modu | lo hi]; try discriminate.
  - inversion Heq; subst; exact Hg.
  - inversion Heq; subst; apply om_add_weak_unchanged; assumption.
  - inversion Heq; subst; exact (om_add_weak_set_unchanged le size v (o :: o2 :: tl) m M Hwf Hwv Hg).
  - destruct ((0 <? (hi - lo) / modu + 1) && ((hi - lo) / modu + 1 <=? Z.min (Z.max 0 plevel) 1000)).
    + inversion Heq; subst; apply om_add_weak_interval_loop_unchanged; assumption.
    + destruct (modu mod size =? 0); inversion Heq; subst; apply om_add_weak_unchanged;
        try assumption; apply vou_topify_wf; exact Hwv.
  - inversion Heq; subst; apply om_add_weak_unchanged; [exact Hwf | apply vou_topify_wf; exact Hwv | exact Hg].
Qed.

Theorem om_update_under_wf : forall le exact validity offsets size v plevel m m',
  wf_offsetmap m -> wf_vou v ->
  om_update_under le exact validity offsets size v plevel m = Value m' ->
  wf_offsetmap m' /\ om_size m' = om_size m.
Proof.
  intros le exact validity offsets size v plevel m m' Hwf Hwv Heq.
  unfold om_update_under in Heq.
  destruct (trim_by_validity offsets size validity) as [| [| o [| o2 tl]] | lo hi modu | lo hi]; try discriminate.
  - inversion Heq; subst; split; [exact Hwf | reflexivity].
  - inversion Heq; subst; split; [apply om_add_wf | apply om_add_size]; assumption.
  - inversion Heq; subst; exact (om_add_weak_set_wf_size size v (o :: o2 :: tl) m Hwf Hwv).
  - destruct ((0 <? (hi - lo) / modu + 1) && ((hi - lo) / modu + 1 <=? Z.min (Z.max 0 plevel) 1000)).
    + inversion Heq; subst; apply om_add_weak_interval_loop_wf_size; assumption.
    + inversion Heq; subst; split; [exact Hwf | reflexivity].
  - inversion Heq; subst; split; [exact Hwf | reflexivity].
Qed.

Theorem om_update_under_overlap_unchanged : forall le exact validity offsets size v plevel m lo hi,
  trim_by_validity offsets size validity = TrOverlap lo hi ->
  om_update_under le exact validity offsets size v plevel m = Value m.
Proof.
  intros le exact validity offsets size v plevel m lo hi Htr.
  unfold om_update_under. rewrite Htr. reflexivity.
Qed.

Theorem om_update_under_sound_exact : forall le validity offsets size v plevel m M o cw,
  wf_offsetmap m -> wf_vou v ->
  is_weak_validity validity = false ->
  trim_by_validity offsets size validity = TrSet [o] ->
  0 < size -> 0 <= o -> o + size <= om_size m ->
  gamma_offsetmap le m M ->
  gamma_v le size v cw ->
  exists m',
    om_update_under le true validity offsets size v plevel m = Value m' /\
    gamma_offsetmap le m' (mem_write_slice M o size cw).
Proof.
  intros le validity offsets size v plevel m M o cw Hwf Hwv Hnw Htr Hsz Ho Hbound Hg Hcw.
  unfold om_update_under. rewrite Hnw, Htr; simpl.
  eexists; split; [reflexivity |].
  apply om_add_exact_write_sound; assumption.
Qed.

Theorem om_update_imprecise_everywhere_wf : forall validity v m m',
  wf_offsetmap m -> wf_vou v ->
  om_update_imprecise_everywhere validity v m = Value m' ->
  wf_offsetmap m' /\ om_size m' = om_size m.
Proof.
  intros validity v m m' Hwf Hwv Heq.
  unfold om_update_imprecise_everywhere in Heq.
  destruct validity; try discriminate.
  - inversion Heq; subst; split; [exact Hwf | reflexivity].
  - destruct (validity_bounds (VKnown lo hi)) as [[vmin vmax] |]; try discriminate;
      inversion Heq; subst; split; [apply om_add_wf | apply om_add_size]; try assumption; apply vou_topify_wf; exact Hwv.
  - destruct (validity_bounds (VUnknown lo known_hi max_hi)) as [[vmin vmax] |]; try discriminate;
      inversion Heq; subst; split; [apply om_add_wf | apply om_add_size]; try assumption; apply vou_topify_wf; exact Hwv.
  - destruct (validity_bounds (VVariable weak min_alloc max_alloc)) as [[vmin vmax] |]; try discriminate;
      inversion Heq; subst; split; [apply om_add_wf | apply om_add_size]; try assumption; apply vou_topify_wf; exact Hwv.
Qed.

Theorem om_update_imprecise_everywhere_sound : forall le validity v m M o w cw,
  wf_offsetmap m -> wf_vou v ->
  valid_access validity o w ->
  0 <= o -> o + w <= om_size m ->
  gamma_offsetmap le m M ->
  gamma_v le w v cw ->
  exists m',
    om_update_imprecise_everywhere validity v m = Value m' /\
    gamma_offsetmap le m' M /\
    gamma_offsetmap le m' (mem_write_slice M o w cw).
Proof.
  intros le validity v m M o w cw Hwf Hwv [Hw Hvb] Ho Hbound Hg Hcw.
  destruct (validity_bounds validity) as [[vmin vmax] |] eqn:Evb; [| contradiction].
  destruct Hvb as [Hlo Hhi].
  unfold om_update_imprecise_everywhere.
  destruct validity; try (simpl in Evb; discriminate); rewrite Evb;
    eexists; (split; [reflexivity | split;
      [apply om_add_weak_unchanged; [exact Hwf | apply vou_topify_wf; exact Hwv | exact Hg]
      | apply om_add_weak_isotropic_write_sound;
          [exact Hwf | apply vou_topify_wf; exact Hwv | apply vou_topify_isotropic
          | exact Hw | exact Hlo | exact Hhi | exact Ho | exact Hbound | exact Hg
          | apply vou_topify_sound; exact Hcw]]]).
Qed.
