From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import
  BitVal TrOffset VOrUninit OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite.
Import ListNotations.
Open Scope Z_scope.

(** Slice extraction and pasting operations:
    om_copy_slice and om_paste_slice.
    Fixes Frama-C 34.0~beta bug_paste_slice_bottom (offsetmap.ml:2022-2023):
    - Returns Bottom cleanly on offsets = IBot instead of raising Error_Bottom.
    - Returns Bottom consistently on validity = VInvalid even when size = 0. *)

(** ========================================================================= *)
(** 1. Slice extraction: om_copy_slice                                        *)
(** ========================================================================= *)

Fixpoint om_copy_slice_aux (start stop : Z) (m : offsetmap) : offsetmap :=
  match m with
  | [] => []
  | s :: tl =>
      if sl_hi s <? start then
        om_copy_slice_aux start stop tl
      else if stop <? sl_lo s then
        []
      else
        let a := Z.max start (sl_lo s) in
        let b := Z.min stop (sl_hi s) in
        let s' := slice_shift (- start) (slice_restrict s a b) in
        if stop <=? sl_hi s then [s']
        else cons_coalesce s' (om_copy_slice_aux start stop tl)
  end.

Definition om_copy_slice (start stop : Z) (m : offsetmap) : or_bottom offsetmap :=
  if stop <? start then Value []
  else if (start <? 0) || (om_size m <=? stop) then Bottom
  else Value (om_copy_slice_aux start stop m).

Lemma om_copy_slice_aux_wf_sound : forall le start stop M cur m,
  raw_wf_from cur m ->
  cur <= stop -> start <= stop ->
  m <> [] -> stop <= om_last_hi m ->
  gamma_offsetmap le m M ->
  wf_slices_from (Z.max start cur - start) (om_copy_slice_aux start stop m) /\
  om_copy_slice_aux start stop m <> [] /\
  om_last_hi (om_copy_slice_aux start stop m) = stop - start /\
  gamma_offsetmap le (om_copy_slice_aux start stop m) (fun p => M (p + start)).
Proof.
  intros le start stop M cur m. revert cur.
  induction m as [| s tl IH]; intros cur Hw Hcs Hss Hne Hlast Hg; [congruence |].
  simpl. destruct Hw as (Hws & Hlo & Hrt).
  inversion Hg as [| ? ? Hgs Hgtl]; subst.
  destruct (sl_hi s <? start) eqn:Hlt_st.
  - apply Z.ltb_lt in Hlt_st.
    destruct tl as [| s2 tl']; [simpl in Hlast; lia |].
    replace (Z.max start (sl_lo s) - start) with (Z.max start (sl_hi s + 1) - start) by (destruct Hws; lia).
    apply (IH (sl_hi s + 1)); try assumption; try lia; discriminate.
  - apply Z.ltb_ge in Hlt_st.
    replace (stop <? sl_lo s) with false by (symmetry; apply Z.ltb_ge; lia).
    set (a := Z.max start (sl_lo s)).
    set (b := Z.min stop (sl_hi s)).
    assert (Hab : sl_lo s <= a /\ a <= b /\ b <= sl_hi s) by (unfold a, b; destruct Hws; lia).
    set (s_res := slice_restrict s a b).
    assert (Hws_res : wf_slice s_res) by (apply slice_restrict_wf; [exact Hws | lia]).
    set (s' := slice_shift (- start) s_res).
    assert (Hws' : wf_slice s') by (apply slice_shift_wf; exact Hws_res).
    assert (Hlo' : sl_lo s' = a - start) by (unfold s', s_res, slice_shift; simpl; rewrite slice_restrict_lo; lia).
    assert (Hhi' : sl_hi s' = b - start) by (unfold s', s_res, slice_shift; simpl; rewrite slice_restrict_hi; lia).
    assert (Hgs' : gamma_slice le s' (fun p => M (p + start))).
    { apply gamma_slice_shift_iff; [exact Hws_res |].
      apply gamma_slice_ext with (M1 := M); [intros p _; f_equal; lia |].
      apply gamma_slice_restrict; [exact Hws | lia | lia | lia | exact Hgs]. }
    destruct (stop <=? sl_hi s) eqn:Edone.
    + apply Z.leb_le in Edone.
      assert (Hbeq : b = stop) by (unfold b; lia).
      split; [unfold wf_slices_from; split; [exact Hws' | split; [exact Hlo' | split; exact I]] |].
      split; [discriminate |].
      split; [change (om_last_hi [s']) with (sl_hi s'); rewrite Hhi', Hbeq; reflexivity |].
      constructor; [exact Hgs' | constructor].
    + apply Z.leb_gt in Edone.
      destruct tl as [| s2 tl']; [simpl in Hlast; lia |].
      destruct (IH (sl_hi s + 1) Hrt (ltac:(lia)) Hss (ltac:(discriminate)) Hlast Hgtl)
        as (Hwrec & Hnerec & Hhirec & Hgrec).
      assert (Hnext_st : Z.max start (sl_hi s + 1) - start = sl_hi s' + 1)
        by (rewrite Hhi'; unfold b; lia).
      rewrite Hnext_st in Hwrec.
      split; [rewrite <- Hlo'; apply cons_coalesce_wf; assumption |].
      split.
      * unfold cons_coalesce. destruct (om_copy_slice_aux start stop (s2 :: tl')); [congruence |].
        destruct ((sl_hi s' + 1 =? sl_lo s0) && slices_can_coalesce s' s0); discriminate.
      * split.
        -- rewrite cons_coalesce_last_hi by exact Hwrec.
           destruct (om_copy_slice_aux start stop (s2 :: tl')); [congruence | exact Hhirec].
        -- apply cons_coalesce_gamma_iff; [exact Hws' | exact Hwrec | split; assumption].
Qed.

Theorem om_copy_slice_wf : forall start stop m m',
  wf_offsetmap m ->
  om_copy_slice start stop m = Value m' ->
  wf_offsetmap m' /\
  om_size m' = (if stop <? start then 0 else stop - start + 1).
Proof.
  intros start stop m m' Hwf Heq.
  unfold om_copy_slice in Heq.
  destruct (stop <? start) eqn:Hlt.
  - inversion Heq; subst. split; [exact I | unfold om_size; simpl; reflexivity].
  - apply Z.ltb_ge in Hlt.
    destruct ((start <? 0) || (om_size m <=? stop)) eqn:Hbad; [discriminate |].
    apply orb_false_iff in Hbad; destruct Hbad as [Hs Hsz].
    apply Z.ltb_ge in Hs; apply Z.leb_gt in Hsz.
    inversion Heq; subst m'.
    assert (Hne : m <> []) by (intro Hnil; subst m; unfold om_size in Hsz; simpl in Hsz; lia).
    (* Reuse om_copy_slice_aux_wf_sound? Wait: we don't have a memory M here; prove wf directly
       or instantiate M := fun _ => CB_bit false? No, m might have VBot! So prove wf directly in 15 lines. *)
    assert (Haux : forall cur l, raw_wf_from cur l -> cur <= stop -> l <> [] -> stop <= om_last_hi l ->
      wf_slices_from (Z.max start cur - start) (om_copy_slice_aux start stop l) /\
      om_copy_slice_aux start stop l <> [] /\
      om_last_hi (om_copy_slice_aux start stop l) = stop - start).
    { intros cur l. revert cur.
      induction l as [| s tl IH]; intros cur Hw Hcs Hnel Hlast; [congruence |].
      simpl. destruct Hw as (Hws & Hlo & Hrt). subst cur.
      destruct (sl_hi s <? start) eqn:Hlt_st.
      - apply Z.ltb_lt in Hlt_st.
        destruct tl as [| s2 tl']; [simpl in Hlast; lia |].
        replace (Z.max start (sl_lo s) - start) with (Z.max start (sl_hi s + 1) - start) by (destruct Hws; lia).
        apply (IH (sl_hi s + 1)); try assumption; try lia; discriminate.
      - apply Z.ltb_ge in Hlt_st.
        replace (stop <? sl_lo s) with false by (symmetry; apply Z.ltb_ge; lia).
        set (a := Z.max start (sl_lo s)).
        set (b := Z.min stop (sl_hi s)).
        assert (Hab : sl_lo s <= a /\ a <= b /\ b <= sl_hi s) by (unfold a, b; destruct Hws; lia).
        set (s' := slice_shift (- start) (slice_restrict s a b)).
        assert (Hws' : wf_slice s') by (apply slice_shift_wf; apply slice_restrict_wf; [exact Hws | lia]).
        assert (Hlo' : sl_lo s' = a - start) by (unfold s', slice_shift; simpl; rewrite slice_restrict_lo; lia).
        assert (Hhi' : sl_hi s' = b - start) by (unfold s', slice_shift; simpl; rewrite slice_restrict_hi; lia).
        destruct (stop <=? sl_hi s) eqn:Edone.
        + apply Z.leb_le in Edone.
          split; [unfold wf_slices_from; split; [exact Hws' | split; [exact Hlo' | split; exact I]] |].
          split; [discriminate | change (om_last_hi [s']) with (sl_hi s'); rewrite Hhi'; unfold b; lia].
        + apply Z.leb_gt in Edone.
          destruct tl as [| s2 tl']; [simpl in Hlast; lia |].
          destruct (IH (sl_hi s + 1) Hrt (ltac:(lia)) (ltac:(discriminate)) Hlast) as (Hwrec & Hnerec & Hhirec).
          replace (Z.max start (sl_hi s + 1) - start) with (sl_hi s' + 1) in Hwrec by (rewrite Hhi'; unfold b; lia).
          split; [rewrite <- Hlo'; apply cons_coalesce_wf; assumption |].
          split.
          * unfold cons_coalesce. destruct (om_copy_slice_aux start stop (s2 :: tl')); [congruence |].
            destruct ((sl_hi s' + 1 =? sl_lo s0) && slices_can_coalesce s' s0); discriminate.
          * rewrite cons_coalesce_last_hi by exact Hwrec.
            destruct (om_copy_slice_aux start stop (s2 :: tl')); [congruence | exact Hhirec]. }
    destruct (Haux 0 m (wf_slices_from_raw 0 m Hwf) (ltac:(lia)) Hne (ltac:(unfold om_size in Hsz; lia)))
      as (Hwm' & _ & Hhim').
    replace (Z.max start 0 - start) with 0 in Hwm' by lia.
    split; [exact Hwm' | unfold om_size; lia].
Qed.

Theorem om_copy_slice_sound : forall le start stop m M,
  wf_offsetmap m ->
  0 <= start -> start <= stop -> stop < om_size m ->
  gamma_offsetmap le m M ->
  exists m',
    om_copy_slice start stop m = Value m' /\
    gamma_offsetmap le m' (fun p => M (p + start)).
Proof.
  intros le start stop m M Hwf Hs Hss Hsz Hg.
  assert (Hne : m <> []) by (intro Hnil; subst m; unfold om_size in Hsz; simpl in Hsz; lia).
  unfold om_copy_slice.
  replace (stop <? start) with false by (symmetry; apply Z.ltb_ge; exact Hss).
  replace ((start <? 0) || (om_size m <=? stop)) with false
    by (symmetry; apply orb_false_iff; split; [apply Z.ltb_ge | apply Z.leb_gt]; lia).
  eexists; split; [reflexivity |].
  exact (proj2 (proj2 (proj2 (om_copy_slice_aux_wf_sound le start stop M 0 m
                                (wf_slices_from_raw 0 m Hwf) (ltac:(lia)) Hss Hne
                                (ltac:(unfold om_size in Hsz; lia)) Hg)))).
Qed.

(** ========================================================================= *)
(** 2. Slice pasting: om_paste_slice (FIXED on IBot and VInvalid/size=0)      *)
(** ========================================================================= *)

Definition om_paste_exact_at (o size : Z) (src dst : offsetmap) : offsetmap :=
  if (size <=? 0) || (o <? 0) || (om_size dst <? o + size) || negb (Z.eqb (om_size src) size) then
    dst
  else
    om_append_coalesce (om_take_before o dst)
      (om_append_coalesce (map (slice_shift o) src) (om_drop_through (o + size - 1) dst)).

Definition om_paste_weak_at (o size : Z) (src dst : offsetmap) : offsetmap :=
  om_join dst (om_paste_exact_at o size src dst).

Fixpoint om_paste_weak_set (size : Z) (src dst : offsetmap) (l : list Z) (acc : offsetmap) : offsetmap :=
  match l with
  | [] => acc
  | o :: tl => om_paste_weak_set size src dst tl (om_join acc (om_paste_exact_at o size src dst))
  end.

Fixpoint om_paste_interval_loop
  (fuel : nat) (cur modu size : Z) (src dst acc : offsetmap) : offsetmap :=
  match fuel with
  | O => acc
  | S fuel' =>
      om_paste_interval_loop fuel' (cur + modu) modu size src dst
        (om_join acc (om_paste_exact_at cur size src dst))
  end.

Definition om_paste_slice (validity : base_validity) (exact : bool)
  (src : offsetmap) (size : Z) (offsets : ival_in) (dst : offsetmap)
  : or_bottom offsetmap :=
  match validity with
  | VInvalid => Bottom
  | _ =>
      if ival_in_is_bottom offsets then Bottom
      else if size <? 0 then Bottom
      else if Z.eqb size 0 then Value dst
      else
        let eff_exact := exact && negb (is_weak_validity validity) in
        match trim_by_validity offsets size validity with
        | TrInvalid => Bottom
        | TrSet [o] =>
            Value (if eff_exact then om_paste_exact_at o size src dst
                   else om_paste_weak_at o size src dst)
        | TrSet l =>
            Value (om_paste_weak_set size src dst l dst)
        | TrInterval lo hi modu =>
            let n_steps := (hi - lo) / modu + 1 in
            if (0 <? n_steps) && (n_steps <=? 256) then
              Value (om_paste_interval_loop (Z.to_nat n_steps) lo modu size src dst dst)
            else
              let v_imp := om_find_imprecise_everywhere src in
              Value (om_add false lo (hi + size - 1) 0 1 v_imp dst)
        | TrOverlap lo hi =>
            let v_imp := om_find_imprecise_everywhere src in
            Value (om_add false lo hi 0 1 v_imp dst)
        end
  end.

(** Bug-fix theorems for Frama-C 34.0~beta bug_paste_slice_bottom & VInvalid/size=0. *)

Theorem om_paste_slice_bottom : forall validity exact src size dst,
  om_paste_slice validity exact src size IBot dst = Bottom.
Proof.
  intros [] exact src size dst; reflexivity.
Qed.

Theorem om_paste_slice_invalid : forall exact src size offsets dst,
  om_paste_slice VInvalid exact src size offsets dst = Bottom.
Proof.
  intros; reflexivity.
Qed.

(** Helpers for map (slice_shift o) src. *)

Lemma map_slice_shift_raw_wf : forall o start src,
  raw_wf_from start src ->
  raw_wf_from (start + o) (map (slice_shift o) src) /\
  (map (slice_shift o) src = [] <-> src = []) /\
  (src <> [] -> om_last_hi (map (slice_shift o) src) = om_last_hi src + o).
Proof.
  intros o start src. revert start.
  induction src as [| s tl IH]; intros start Hw; simpl.
  - repeat split; try exact I; try tauto; intro H; congruence.
  - destruct Hw as (Hws & Hlo & Hrt).
    destruct (IH (sl_hi s + 1) Hrt) as (Hwrec & Hnerec & Hhirec).
    split.
    + split; [apply slice_shift_wf; exact Hws |].
      split; [unfold slice_shift; simpl; lia |].
      unfold slice_shift; simpl. replace (sl_hi s + o + 1) with (sl_hi s + 1 + o) by lia. exact Hwrec.
    + split; [split; discriminate |].
      intros _. destruct tl as [| s2 tl']; [simpl; reflexivity |].
      change (om_last_hi (map (slice_shift o) (s2 :: tl')) = om_last_hi (s2 :: tl') + o).
      apply Hhirec; discriminate.
Qed.

Lemma map_slice_shift_gamma : forall le o src M_src M_dst,
  Forall wf_slice src ->
  (forall p, 0 <= p -> p <= om_last_hi src -> M_dst (p + o) = M_src p) ->
  (forall s, In s src -> 0 <= sl_lo s /\ sl_hi s <= om_last_hi src) ->
  gamma_offsetmap le src M_src ->
  gamma_offsetmap le (map (slice_shift o) src) M_dst.
Proof.
  intros le o src M_src M_dst Hfa Hext Hrng Hg.
  unfold gamma_offsetmap in *.
  rewrite Forall_forall in *.
  intros s' Hin'.
  apply in_map_iff in Hin'; destruct Hin' as [s [<- Hin]].
  specialize (Hfa s Hin).
  specialize (Hg s Hin).
  destruct (Hrng s Hin) as [Hlo Hhi].
  apply gamma_slice_shift_iff; [exact Hfa |].
  eapply gamma_slice_ext; [intros p Hp; symmetry; apply Hext; lia | exact Hg].
Qed.

Lemma om_paste_exact_at_wf_size : forall o size src dst,
  wf_offsetmap src -> wf_offsetmap dst ->
  wf_offsetmap (om_paste_exact_at o size src dst) /\
  om_size (om_paste_exact_at o size src dst) = om_size dst.
Proof.
  intros o size src dst Hws Hwd.
  unfold om_paste_exact_at.
  destruct ((size <=? 0) || (o <? 0) || (om_size dst <? o + size) || negb (om_size src =? size)) eqn:Ebad;
    [split; [exact Hwd | reflexivity] |].
  rewrite !orb_false_iff, negb_false_iff, Z.eqb_eq in Ebad.
  destruct Ebad as [[[Hsz Ho] Hbound] Hsrc_sz].
  apply Z.leb_gt in Hsz; apply Z.ltb_ge in Ho; apply Z.ltb_ge in Hbound.
  assert (Hsrc_ne : src <> []) by (intro Hnil; subst src; unfold om_size in Hsrc_sz; simpl in Hsrc_sz; lia).
  assert (Hdst_ne : dst <> []) by (intro Hnil; subst dst; unfold om_size in Hbound; simpl in Hbound; lia).
  destruct (map_slice_shift_raw_wf o 0 src (wf_slices_from_raw 0 src Hws)) as (Hw_sh & Hne_sh & Hhi_sh).
  rewrite Z.add_0_l in Hw_sh.
  assert (Hsh_ne : map (slice_shift o) src <> []) by (intro H; apply Hsrc_ne; apply Hne_sh; exact H).
  assert (Hsh_hi : om_last_hi (map (slice_shift o) src) = o + size - 1)
    by (rewrite (Hhi_sh Hsrc_ne); unfold om_size in Hsrc_sz; lia).
  destruct (om_take_before_wf 0 o dst (wf_slices_from_raw 0 dst Hwd) Ho (ltac:(intros _; unfold om_size in Hbound; lia)))
    as (Hw_pre & Hpos_pre & Heq0_pre).
  destruct (om_drop_through_wf 0 (o + size - 1) dst Hwd (ltac:(lia)) (ltac:(intros _; unfold om_size in Hbound; lia)))
    as (Hw_suf & Hlt_suf & Heq_suf).
  assert (Hw_suf_match : match map (slice_shift o) src with
                         | [] => wf_slices_from o (om_drop_through (o + size - 1) dst)
                         | _ :: _ => wf_slices_from (om_last_hi (map (slice_shift o) src) + 1) (om_drop_through (o + size - 1) dst)
                         end).
  { destruct (map (slice_shift o) src) as [| s l] eqn:Esh; [congruence |].
    replace (om_last_hi (s :: l) + 1) with (o + size - 1 + 1) by lia. exact Hw_suf. }
  destruct (om_append_coalesce_wf o (map (slice_shift o) src) (om_drop_through (o + size - 1) dst) Hw_sh Hw_suf_match)
    as (Hw_mid & Hhi_mid).
  assert (Hmid_ne : om_append_coalesce (map (slice_shift o) src) (om_drop_through (o + size - 1) dst) <> []).
  { destruct (map (slice_shift o) src) as [| a b] eqn:Esh; [congruence |].
    simpl. unfold cons_coalesce.
    destruct (om_append_coalesce b (om_drop_through (o + size - 1) dst)); [discriminate |].
    destruct ((sl_hi a + 1 =? sl_lo s) && slices_can_coalesce a s); discriminate. }
  assert (Hmid_hi : om_last_hi (om_append_coalesce (map (slice_shift o) src) (om_drop_through (o + size - 1) dst)) = om_last_hi dst).
  { rewrite (Hhi_mid (or_introl Hsh_ne)).
    destruct (Z.eq_dec (o + size - 1) (om_last_hi dst)) as [Heq | Hlt].
    - rewrite (Heq_suf Hdst_ne Heq). lia.
    - destruct (Hlt_suf Hdst_ne (ltac:(unfold om_size in Hbound; lia))) as [Hne_s Hhi_s].
      destruct (om_drop_through (o + size - 1) dst); [congruence | exact Hhi_s]. }
  assert (Hw_all_match : match om_take_before o dst with
                         | [] => wf_slices_from 0 (om_append_coalesce (map (slice_shift o) src) (om_drop_through (o + size - 1) dst))
                         | _ :: _ => wf_slices_from (om_last_hi (om_take_before o dst) + 1) (om_append_coalesce (map (slice_shift o) src) (om_drop_through (o + size - 1) dst))
                         end).
  { destruct (Z.eq_dec 0 o) as [H0 | Hpos].
    - rewrite (Heq0_pre H0), <- H0 in *. exact Hw_mid.
    - destruct (Hpos_pre (ltac:(lia)) Hdst_ne) as [Hne_p Hhi_p].
      destruct (om_take_before o dst) as [| s l]; [congruence |].
      replace (om_last_hi (s :: l) + 1) with o by lia. exact Hw_mid. }
  destruct (om_append_coalesce_wf 0 (om_take_before o dst) _ Hw_pre Hw_all_match) as (Hw_res & Hhi_res).
  split; [exact Hw_res |].
  unfold om_size.
  rewrite (Hhi_res (or_intror Hmid_ne)).
  destruct (om_append_coalesce (map (slice_shift o) src) (om_drop_through (o + size - 1) dst)); [congruence | lia].
Qed.

Lemma om_paste_exact_at_sound : forall le o size src dst M_src M_dst,
  wf_offsetmap src -> wf_offsetmap dst ->
  0 < size -> 0 <= o -> o + size <= om_size dst -> om_size src = size ->
  gamma_offsetmap le src M_src -> gamma_offsetmap le dst M_dst ->
  gamma_offsetmap le (om_paste_exact_at o size src dst)
    (mem_write_slice M_dst o size (mem_read_slice M_src 0)).
Proof.
  intros le o size src dst M_src M_dst Hws Hwd Hsz Ho Hbound Hsrc_sz Hgs Hgd.
  assert (Hsrc_ne : src <> []) by (intro Hnil; subst src; unfold om_size in Hsrc_sz; simpl in Hsrc_sz; lia).
  assert (Hdst_ne : dst <> []) by (intro Hnil; subst dst; unfold om_size in Hbound; simpl in Hbound; lia).
  unfold om_paste_exact_at.
  replace ((size <=? 0) || (o <? 0) || (om_size dst <? o + size) || negb (om_size src =? size)) with false.
  2:{ symmetry. rewrite !orb_false_iff, negb_false_iff, Z.eqb_eq.
      repeat split; [apply Z.leb_gt; exact Hsz | apply Z.ltb_ge; exact Ho | apply Z.ltb_ge; exact Hbound | exact Hsrc_sz]. }
  destruct (map_slice_shift_raw_wf o 0 src (wf_slices_from_raw 0 src Hws)) as (Hw_sh & Hne_sh & Hhi_sh).
  rewrite Z.add_0_l in Hw_sh.
  assert (Hsh_ne : map (slice_shift o) src <> []) by (intro H; apply Hsrc_ne; apply Hne_sh; exact H).
  assert (Hsh_hi : om_last_hi (map (slice_shift o) src) = o + size - 1)
    by (rewrite (Hhi_sh Hsrc_ne); unfold om_size in Hsrc_sz; lia).
  destruct (om_take_before_wf 0 o dst (wf_slices_from_raw 0 dst Hwd) Ho (ltac:(intros _; unfold om_size in Hbound; lia)))
    as (Hw_pre & Hpos_pre & Heq0_pre).
  destruct (om_drop_through_wf 0 (o + size - 1) dst Hwd (ltac:(lia)) (ltac:(intros _; unfold om_size in Hbound; lia)))
    as (Hw_suf & _).
  assert (Hw_suf_match : match map (slice_shift o) src with
                         | [] => wf_slices_from o (om_drop_through (o + size - 1) dst)
                         | _ :: _ => wf_slices_from (om_last_hi (map (slice_shift o) src) + 1) (om_drop_through (o + size - 1) dst)
                         end).
  { destruct (map (slice_shift o) src) as [| s l] eqn:Esh; [congruence |].
    replace (om_last_hi (s :: l) + 1) with (o + size - 1 + 1) by lia. exact Hw_suf. }
  destruct (om_append_coalesce_wf o (map (slice_shift o) src) (om_drop_through (o + size - 1) dst) Hw_sh Hw_suf_match)
    as (Hw_mid & _).
  assert (Hw_all_match : match om_take_before o dst with
                         | [] => wf_slices_from 0 (om_append_coalesce (map (slice_shift o) src) (om_drop_through (o + size - 1) dst))
                         | _ :: _ => wf_slices_from (om_last_hi (om_take_before o dst) + 1) (om_append_coalesce (map (slice_shift o) src) (om_drop_through (o + size - 1) dst))
                         end).
  { destruct (Z.eq_dec 0 o) as [H0 | Hpos].
    - rewrite (Heq0_pre H0), <- H0 in *. exact Hw_mid.
    - destruct (Hpos_pre (ltac:(lia)) Hdst_ne) as [Hne_p Hhi_p].
      destruct (om_take_before o dst) as [| s l]; [congruence |].
      replace (om_last_hi (s :: l) + 1) with o by lia. exact Hw_mid. }
  apply (om_append_coalesce_gamma_iff le 0 _ _ _ Hw_pre Hw_all_match).
  split.
  - apply om_take_before_gamma with 0 M_dst; [apply wf_slices_from_raw; exact Hwd | | exact Hgd].
    intros p Hp. symmetry. apply mem_write_outside. left; exact Hp.
  - apply (om_append_coalesce_gamma_iff le o _ _ _ Hw_sh Hw_suf_match).
    split.
    + apply map_slice_shift_gamma with M_src; try assumption.
      * rewrite Forall_forall. intros s Hin. exact (wf_offsetmap_in_wf src s Hws Hin).
      * intros p Hp1 Hp2. unfold mem_write_slice, mem_read_slice.
        replace ((o <=? p + o) && (p + o <? o + size)) with true
          by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; unfold om_size in Hsrc_sz; lia).
        f_equal. lia.
      * intros s Hin.
        destruct (wf_slices_from_in_bounds 0 src s Hws Hin) as (_ & Hlo & Hhi). split; assumption.
    + apply om_drop_through_gamma with 0 M_dst; [exact Hwd | | exact Hgd].
      intros p Hp. symmetry. apply mem_write_outside. right; lia.
Qed.

Lemma om_paste_weak_set_wf_size : forall size src dst l acc,
  wf_offsetmap src -> wf_offsetmap dst -> wf_offsetmap acc ->
  om_size acc = om_size dst ->
  wf_offsetmap (om_paste_weak_set size src dst l acc) /\
  om_size (om_paste_weak_set size src dst l acc) = om_size dst.
Proof.
  intros size src dst l.
  induction l as [| o tl IH]; intros acc Hws Hwd Hwa Hsza; simpl; [split; assumption |].
  destruct (om_paste_exact_at_wf_size o size src dst Hws Hwd) as [Hwp Hszp].
  apply IH; try assumption.
  - apply om_join_wf; [exact Hwa | exact Hwp | lia].
  - rewrite om_join_size by (try exact Hwa; try exact Hwp; lia). exact Hsza.
Qed.

Lemma om_paste_interval_loop_wf_size : forall fuel cur modu size src dst acc,
  wf_offsetmap src -> wf_offsetmap dst -> wf_offsetmap acc ->
  om_size acc = om_size dst ->
  wf_offsetmap (om_paste_interval_loop fuel cur modu size src dst acc) /\
  om_size (om_paste_interval_loop fuel cur modu size src dst acc) = om_size dst.
Proof.
  induction fuel as [| fuel' IH]; intros cur modu size src dst acc Hws Hwd Hwa Hsza; simpl; [split; assumption |].
  destruct (om_paste_exact_at_wf_size cur size src dst Hws Hwd) as [Hwp Hszp].
  apply IH; try assumption.
  - apply om_join_wf; [exact Hwa | exact Hwp | lia].
  - rewrite om_join_size by (try exact Hwa; try exact Hwp; lia). exact Hsza.
Qed.

Theorem om_paste_slice_wf : forall validity exact src size offsets dst m',
  wf_offsetmap src -> wf_offsetmap dst ->
  om_paste_slice validity exact src size offsets dst = Value m' ->
  wf_offsetmap m' /\ om_size m' = om_size dst.
Proof.
  intros validity exact src size offsets dst m' Hws Hwd Heq.
  assert (Hcore : forall (eff : bool) (tr : tr_offset),
    (match tr with
     | TrInvalid => Bottom
     | TrSet [o] => Value (if eff then om_paste_exact_at o size src dst else om_paste_weak_at o size src dst)
     | TrSet l => Value (om_paste_weak_set size src dst l dst)
     | TrInterval lo0 hi0 modu0 =>
         let n_steps := (hi0 - lo0) / modu0 + 1 in
         if (0 <? n_steps) && (n_steps <=? 256) then
           Value (om_paste_interval_loop (Z.to_nat n_steps) lo0 modu0 size src dst dst)
         else
           Value (om_add false lo0 (hi0 + size - 1) 0 1 (om_find_imprecise_everywhere src) dst)
     | TrOverlap lo0 hi0 =>
         Value (om_add false lo0 hi0 0 1 (om_find_imprecise_everywhere src) dst)
     end) = Value m' ->
    wf_offsetmap m' /\ om_size m' = om_size dst).
  { intros eff [| [| o [| o2 tl]] | lo0 hi0 modu0 | lo0 hi0] Htr; try discriminate.
    - inversion Htr; subst; split; [exact Hwd | reflexivity].
    - inversion Htr; subst. destruct eff.
      + apply om_paste_exact_at_wf_size; assumption.
      + unfold om_paste_weak_at.
        destruct (om_paste_exact_at_wf_size o size src dst Hws Hwd) as [Hwp Hszp].
        split; [apply om_join_wf; [exact Hwd | exact Hwp | lia] | rewrite om_join_size; [reflexivity | exact Hwd | exact Hwp | lia]].
    - inversion Htr; subst. exact (om_paste_weak_set_wf_size size src dst (o :: o2 :: tl) dst Hws Hwd Hwd eq_refl).
    - cbv zeta in Htr. destruct ((0 <? (hi0 - lo0) / modu0 + 1) && ((hi0 - lo0) / modu0 + 1 <=? 256)); inversion Htr; subst.
      + apply om_paste_interval_loop_wf_size; try assumption; reflexivity.
      + split; [apply om_add_wf | apply om_add_size]; try exact Hwd; apply om_find_imprecise_everywhere_wf; exact Hws.
    - inversion Htr; subst; split; [apply om_add_wf | apply om_add_size]; try exact Hwd; apply om_find_imprecise_everywhere_wf; exact Hws. }
  unfold om_paste_slice in Heq.
  destruct validity; try discriminate;
    destruct (ival_in_is_bottom offsets); try discriminate;
    destruct (size <? 0); try discriminate;
    destruct (size =? 0); try (inversion Heq; subst; split; [exact Hwd | reflexivity]);
    eapply Hcore; exact Heq.
Qed.

Lemma om_paste_weak_set_mono : forall le size src dst l acc M,
  wf_offsetmap src -> wf_offsetmap dst -> wf_offsetmap acc ->
  om_size acc = om_size dst ->
  gamma_offsetmap le acc M ->
  gamma_offsetmap le (om_paste_weak_set size src dst l acc) M.
Proof.
  intros le size src dst l.
  induction l as [| o tl IH]; intros acc M Hws Hwd Hwa Hsza Hga; simpl; [exact Hga |].
  destruct (om_paste_exact_at_wf_size o size src dst Hws Hwd) as [Hwp Hszp].
  apply IH; try assumption.
  - apply om_join_wf; [exact Hwa | exact Hwp | lia].
  - rewrite om_join_size by (try exact Hwa; try exact Hwp; lia). exact Hsza.
  - apply om_join_sound_l; [exact Hwa | exact Hwp | lia | exact Hga].
Qed.

Lemma om_paste_weak_set_hits : forall le size src dst l acc M_src M_dst o,
  wf_offsetmap src -> wf_offsetmap dst -> wf_offsetmap acc ->
  om_size acc = om_size dst -> om_size src = size ->
  0 < size -> In o l -> 0 <= o -> o + size <= om_size dst ->
  gamma_offsetmap le src M_src -> gamma_offsetmap le dst M_dst ->
  gamma_offsetmap le (om_paste_weak_set size src dst l acc)
    (mem_write_slice M_dst o size (mem_read_slice M_src 0)).
Proof.
  intros le size src dst l.
  induction l as [| o1 tl IH]; intros acc M_src M_dst o Hws Hwd Hwa Hsza Hszs Hsz Hin Ho Hbound Hgs Hgd;
    [simpl in Hin; contradiction |].
  simpl. destruct (om_paste_exact_at_wf_size o1 size src dst Hws Hwd) as [Hwp Hszp].
  destruct Hin as [<- | Hin].
  - apply om_paste_weak_set_mono; try assumption.
    + apply om_join_wf; [exact Hwa | exact Hwp | lia].
    + rewrite om_join_size by (try exact Hwa; try exact Hwp; lia). exact Hsza.
    + apply om_join_sound_r; [exact Hwa | exact Hwp | lia |].
      apply om_paste_exact_at_sound; assumption.
  - apply IH; try assumption.
    + apply om_join_wf; [exact Hwa | exact Hwp | lia].
    + rewrite om_join_size by (try exact Hwa; try exact Hwp; lia). exact Hsza.
Qed.

Lemma om_paste_interval_loop_mono : forall fuel le cur modu size src dst acc M,
  wf_offsetmap src -> wf_offsetmap dst -> wf_offsetmap acc ->
  om_size acc = om_size dst ->
  gamma_offsetmap le acc M ->
  gamma_offsetmap le (om_paste_interval_loop fuel cur modu size src dst acc) M.
Proof.
  induction fuel as [| fuel' IH]; intros le cur modu size src dst acc M Hws Hwd Hwa Hsza Hga; simpl; [exact Hga |].
  destruct (om_paste_exact_at_wf_size cur size src dst Hws Hwd) as [Hwp Hszp].
  apply IH; try assumption.
  - apply om_join_wf; [exact Hwa | exact Hwp | lia].
  - rewrite om_join_size by (try exact Hwa; try exact Hwp; lia). exact Hsza.
  - apply om_join_sound_l; [exact Hwa | exact Hwp | lia | exact Hga].
Qed.

Lemma om_paste_interval_loop_hits : forall fuel le cur modu size src dst acc M_src M_dst k,
  wf_offsetmap src -> wf_offsetmap dst -> wf_offsetmap acc ->
  om_size acc = om_size dst -> om_size src = size ->
  0 < size -> (k < fuel)%nat ->
  0 <= cur + Z.of_nat k * modu ->
  cur + Z.of_nat k * modu + size <= om_size dst ->
  gamma_offsetmap le src M_src -> gamma_offsetmap le dst M_dst ->
  gamma_offsetmap le (om_paste_interval_loop fuel cur modu size src dst acc)
    (mem_write_slice M_dst (cur + Z.of_nat k * modu) size (mem_read_slice M_src 0)).
Proof.
  induction fuel as [| fuel' IH]; intros le cur modu size src dst acc M_src M_dst k
    Hws Hwd Hwa Hsza Hszs Hsz Hk Ho Hbound Hgs Hgd; [lia |].
  simpl. destruct (om_paste_exact_at_wf_size cur size src dst Hws Hwd) as [Hwp Hszp].
  destruct k as [| k'].
  - replace (cur + Z.of_nat 0 * modu) with cur in * by lia.
    apply om_paste_interval_loop_mono; try assumption.
    + apply om_join_wf; [exact Hwa | exact Hwp | lia].
    + rewrite om_join_size by (try exact Hwa; try exact Hwp; lia). exact Hsza.
    + apply om_join_sound_r; [exact Hwa | exact Hwp | lia |].
      apply om_paste_exact_at_sound; assumption.
  - replace (cur + Z.of_nat (S k') * modu) with ((cur + modu) + Z.of_nat k' * modu) in * by (rewrite Nat2Z.inj_succ; lia).
    apply IH; try assumption; try lia.
    + apply om_join_wf; [exact Hwa | exact Hwp | lia].
    + rewrite om_join_size by (try exact Hwa; try exact Hwp; lia). exact Hsza.
Qed.

Theorem om_paste_slice_sound : forall le validity exact src size offsets dst M_src M_dst o,
  wf_offsetmap src -> wf_offsetmap dst -> wf_ival_in offsets -> wf_validity validity ->
  om_size src = size ->
  gamma_offsetmap le src M_src -> gamma_offsetmap le dst M_dst ->
  gamma_ival_in offsets o ->
  valid_access validity o size ->
  0 <= o -> o + size <= om_size dst ->
  exists m',
    om_paste_slice validity exact src size offsets dst = Value m' /\
    gamma_offsetmap le m' (mem_write_slice M_dst o size (mem_read_slice M_src 0)).
Proof.
  intros le validity exact src size offsets dst M_src M_dst o
    Hws Hwd Hwiv Hwval Hszs Hgs Hgd Hgo Hva Ho Hbound.
  pose proof (trim_by_validity_wf offsets size validity Hwiv) as Hwtr.
  pose proof (trim_by_validity_sound offsets size validity o Hwiv Hgo Hva) as Hcov.
  destruct Hva as [Hsz Hvb].
  assert (Hnot_bot : ival_in_is_bottom offsets = false)
    by (destruct offsets; [simpl in Hgo; contradiction | reflexivity]).
  assert (Hnot_inv : match validity with VInvalid => False | _ => True end)
    by (destruct validity; simpl in Hvb; exact Hvb || exact I).
  assert (Hcore :
    exists m',
      (match trim_by_validity offsets size validity with
       | TrInvalid => Bottom
       | TrSet [o0] =>
           Value (if exact && negb (is_weak_validity validity)
                  then om_paste_exact_at o0 size src dst
                  else om_paste_weak_at o0 size src dst)
       | TrSet l => Value (om_paste_weak_set size src dst l dst)
       | TrInterval lo hi modu =>
           let n_steps := (hi - lo) / modu + 1 in
           if (0 <? n_steps) && (n_steps <=? 256) then
             Value (om_paste_interval_loop (Z.to_nat n_steps) lo modu size src dst dst)
           else
             Value (om_add false lo (hi + size - 1) 0 1 (om_find_imprecise_everywhere src) dst)
       | TrOverlap lo hi =>
           Value (om_add false lo hi 0 1 (om_find_imprecise_everywhere src) dst)
       end) = Value m' /\
      gamma_offsetmap le m' (mem_write_slice M_dst o size (mem_read_slice M_src 0))).
  { destruct (trim_by_validity offsets size validity) as [| l | lo hi modu | lo hi]; simpl in *.
    - contradiction.
    - destruct l as [| o1 [| o2 tl]]; [contradiction | |].
      + destruct Hcov as [<- | []].
        eexists; split; [reflexivity |].
        destruct (exact && negb (is_weak_validity validity)).
        * apply om_paste_exact_at_sound; assumption.
        * unfold om_paste_weak_at.
          destruct (om_paste_exact_at_wf_size o1 size src dst Hws Hwd) as [Hwp Hszp].
          apply om_join_sound_r; [exact Hwd | exact Hwp | lia | apply om_paste_exact_at_sound; assumption].
      + eexists; split; [reflexivity |].
        exact (om_paste_weak_set_hits le size src dst (o1 :: o2 :: tl) dst M_src M_dst o
                 Hws Hwd Hwd eq_refl Hszs Hsz Hcov Ho Hbound Hgs Hgd).
    - destruct Hwtr as (_ & Hsm & Hlh & Hmod_hi & _).
      destruct Hcov as [Hlohi Hmod_o].
      set (n_steps := (hi - lo) / modu + 1).
      destruct ((0 <? n_steps) && (n_steps <=? 256)) eqn:Esmall.
      + eexists; split; [reflexivity |].
        assert (Hq_nn : 0 <= (o - lo) / modu) by (apply Z.div_pos; lia).
        assert (Hq_lt : (o - lo) / modu < n_steps).
        { unfold n_steps. assert ((o - lo) / modu <= (hi - lo) / modu) by (apply Z.div_le_mono; lia). lia. }
        assert (Ho_eq : o = lo + Z.of_nat (Z.to_nat ((o - lo) / modu)) * modu).
        { rewrite Z2Nat.id by exact Hq_nn.
          pose proof (Z.div_mod (o - lo) modu (ltac:(lia))) as Hdm.
          rewrite Hmod_o in Hdm. lia. }
        rewrite Ho_eq in Ho, Hbound |- *.
        apply om_paste_interval_loop_hits; try assumption; try reflexivity.
        apply Z2Nat.inj_lt; lia.
      + eexists; split; [reflexivity |].
        apply om_add_weak_isotropic_write_sound;
          [exact Hwd | apply om_find_imprecise_everywhere_wf; exact Hws
          | apply om_find_imprecise_everywhere_isotropic | exact Hsz | lia | lia | exact Ho | exact Hbound | exact Hgd |].
        apply om_find_imprecise_everywhere_sound; try assumption; lia.
    - eexists; split; [reflexivity |].
      apply om_add_weak_isotropic_write_sound;
        [exact Hwd | apply om_find_imprecise_everywhere_wf; exact Hws
        | apply om_find_imprecise_everywhere_isotropic | exact Hsz | lia | lia | exact Ho | exact Hbound | exact Hgd |].
      apply om_find_imprecise_everywhere_sound; try assumption; lia. }
  unfold om_paste_slice.
  destruct validity; [contradiction | | | |];
    rewrite Hnot_bot;
    replace (size <? 0) with false by (symmetry; apply Z.ltb_ge; lia);
    replace (size =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
    exact Hcore.
Qed.
