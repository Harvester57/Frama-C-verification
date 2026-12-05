From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import
  BitVal IntIntervals TrOffset VOrUninit OffsetmapSpec OffsetmapLattice.
Import ListNotations.
Open Scope Z_scope.

(** Read operations on canonical Offsetmaps:
    om_find_imprecise_everywhere, om_find_imprecise, om_find_single, and om_find.
    Supports both little-endian (le = true) and big-endian (le = false),
    conflate_bottom true/false, aligned, unaligned/cross-slice, and periodic reads. *)

(** ========================================================================= *)
(** 1. Imprecise reads: om_find_imprecise_everywhere, om_find_imprecise       *)
(** ========================================================================= *)

Fixpoint om_find_imprecise_everywhere (m : offsetmap) : v_or_uninit :=
  match m with
  | [] => vou_bottom
  | s :: tl => vou_join (vou_topify (sl_val s)) (om_find_imprecise_everywhere tl)
  end.

Fixpoint om_find_imprecise_aux (iv : int_intervals) (m : offsetmap) : v_or_uninit :=
  match m with
  | [] => vou_bottom
  | s :: tl =>
      if itv_intersects iv (itv_inject_bounds (sl_lo s) (sl_hi s)) then
        vou_join (vou_topify (sl_val s)) (om_find_imprecise_aux iv tl)
      else
        om_find_imprecise_aux iv tl
  end.

Definition om_find_imprecise (iv : int_intervals) (m : offsetmap) : v_or_uninit :=
  match iv with
  | IItvBot => vou_bottom
  | IItvTop => om_find_imprecise_everywhere m
  | IItvList _ => om_find_imprecise_aux iv m
  end.

Lemma vou_is_isotropic_bottom : vou_is_isotropic vou_bottom = true.
Proof. reflexivity. Qed.

Lemma gamma_bit_topify : forall v b,
  gamma_bit v b -> gamma_bit (vou_topify v) b.
Proof.
  intros [f [| | lo hi r m |]] b Hb; simpl in *; exact Hb.
Qed.

Lemma om_find_imprecise_everywhere_wf_fa : forall l,
  Forall wf_slice l -> wf_vou (om_find_imprecise_everywhere l).
Proof.
  induction l as [| s tl IH]; intro Hfa; simpl; [exact I |].
  inversion Hfa as [| ? ? Hws Htl]; subst.
  apply vou_join_wf; [apply vou_topify_wf; exact (proj1 (proj2 (proj2 (proj2 Hws)))) | apply IH; exact Htl].
Qed.

Theorem om_find_imprecise_everywhere_wf : forall m,
  wf_offsetmap m -> wf_vou (om_find_imprecise_everywhere m).
Proof.
  intros m Hwf. apply om_find_imprecise_everywhere_wf_fa.
  rewrite Forall_forall. intros s Hin. eapply wf_offsetmap_in_wf; eassumption.
Qed.

Theorem om_find_imprecise_everywhere_isotropic : forall m,
  vou_is_isotropic (om_find_imprecise_everywhere m) = true.
Proof.
  induction m as [| s tl IH]; simpl; [reflexivity |].
  apply vou_join_isotropic; [apply vou_topify_isotropic | exact IH].
Qed.

Lemma om_find_imprecise_everywhere_in_bit : forall m s b,
  Forall wf_slice m ->
  In s m ->
  gamma_bit (sl_val s) b ->
  gamma_bit (om_find_imprecise_everywhere m) b.
Proof.
  induction m as [| s1 tl IH]; intros s b Hfa Hin Hb; [simpl in Hin; contradiction |].
  inversion Hfa as [| ? ? Hws1 Htl]; subst.
  simpl.
  assert (Hwv1 : wf_vou (vou_topify (sl_val s1)))
    by (apply vou_topify_wf; exact (proj1 (proj2 (proj2 (proj2 Hws1))))).
  assert (Hwtl : wf_vou (om_find_imprecise_everywhere tl))
    by (apply om_find_imprecise_everywhere_wf_fa; exact Htl).
  destruct Hin as [<- | Hin].
  - apply vou_is_included_sound_bit with (vou_topify (sl_val s1));
      [exact Hwv1 | apply vou_join_wf; assumption | apply vou_topify_isotropic
      | apply vou_join_incl_l; assumption | apply gamma_bit_topify; exact Hb].
  - apply vou_is_included_sound_bit with (om_find_imprecise_everywhere tl);
      [exact Hwtl | apply vou_join_wf; assumption | apply om_find_imprecise_everywhere_isotropic
      | apply vou_join_incl_r; assumption | apply IH with s; assumption].
Qed.

Theorem om_find_imprecise_everywhere_sound : forall le m M a w,
  wf_offsetmap m ->
  0 < w -> 0 <= a -> a + w <= om_size m ->
  gamma_offsetmap le m M ->
  gamma_v le w (om_find_imprecise_everywhere m) (mem_read_slice M a).
Proof.
  intros le m M a w Hwf Hw Ha Haw Hg.
  rewrite gamma_v_isotropic_iff by apply om_find_imprecise_everywhere_isotropic.
  intros k Hk. unfold mem_read_slice.
  destruct (gamma_offsetmap_find_bit le m M (a + k) Hwf (ltac:(lia)) Hg) as (s & Hin & Hws & Hpr & Hgs).
  apply om_find_imprecise_everywhere_in_bit with s.
  - rewrite Forall_forall. intros s' Hin'. eapply wf_offsetmap_in_wf; eassumption.
  - exact Hin.
  - eapply gamma_slice_implies_bit; eassumption.
Qed.

Lemma om_find_imprecise_aux_wf : forall iv m,
  Forall wf_slice m -> wf_vou (om_find_imprecise_aux iv m).
Proof.
  intros iv m. induction m as [| s tl IH]; intro Hfa; simpl; [exact I |].
  inversion Hfa as [| ? ? Hws Htl]; subst.
  destruct (itv_intersects iv (itv_inject_bounds (sl_lo s) (sl_hi s))).
  - apply vou_join_wf; [apply vou_topify_wf; exact (proj1 (proj2 (proj2 (proj2 Hws)))) | apply IH; exact Htl].
  - apply IH; exact Htl.
Qed.

Lemma om_find_imprecise_aux_isotropic : forall iv m,
  vou_is_isotropic (om_find_imprecise_aux iv m) = true.
Proof.
  intros iv. induction m as [| s tl IH]; simpl; [reflexivity |].
  destruct (itv_intersects iv (itv_inject_bounds (sl_lo s) (sl_hi s))).
  - apply vou_join_isotropic; [apply vou_topify_isotropic | exact IH].
  - exact IH.
Qed.

Theorem om_find_imprecise_wf : forall iv m,
  wf_offsetmap m -> wf_vou (om_find_imprecise iv m).
Proof.
  intros [| | l] m Hwf; simpl;
    [exact I | apply om_find_imprecise_everywhere_wf; exact Hwf |].
  apply om_find_imprecise_aux_wf.
  rewrite Forall_forall. intros s Hin. eapply wf_offsetmap_in_wf; eassumption.
Qed.

Theorem om_find_imprecise_isotropic : forall iv m,
  vou_is_isotropic (om_find_imprecise iv m) = true.
Proof.
  intros [| | l] m; simpl;
    [reflexivity | apply om_find_imprecise_everywhere_isotropic | apply om_find_imprecise_aux_isotropic].
Qed.

Lemma om_find_imprecise_aux_in_bit : forall iv m s p b,
  wf_itvs iv ->
  Forall wf_slice m ->
  In s m ->
  sl_lo s <= p <= sl_hi s ->
  gamma_itvs iv p ->
  gamma_bit (sl_val s) b ->
  gamma_bit (om_find_imprecise_aux iv m) b.
Proof.
  intros iv m. induction m as [| s1 tl IH]; intros s p b Hwiv Hfa Hin Hpr Hp Hb; [simpl in Hin; contradiction |].
  inversion Hfa as [| ? ? Hws1 Htl]; subst.
  simpl.
  assert (Hwv1 : wf_vou (vou_topify (sl_val s1)))
    by (apply vou_topify_wf; exact (proj1 (proj2 (proj2 (proj2 Hws1))))).
  assert (Hwtl : wf_vou (om_find_imprecise_aux iv tl)) by (apply om_find_imprecise_aux_wf; exact Htl).
  destruct Hin as [<- | Hin].
  - assert (Hint : itv_intersects iv (itv_inject_bounds (sl_lo s1) (sl_hi s1)) = true).
    { apply itv_intersects_iff; [exact Hwiv | apply itv_inject_bounds_wf |].
      exists p. split; [exact Hp | apply itv_inject_bounds_iff; exact Hpr]. }
    rewrite Hint.
    apply vou_is_included_sound_bit with (vou_topify (sl_val s1));
      [exact Hwv1 | apply vou_join_wf; assumption | apply vou_topify_isotropic
      | apply vou_join_incl_l; assumption | apply gamma_bit_topify; exact Hb].
  - destruct (itv_intersects iv (itv_inject_bounds (sl_lo s1) (sl_hi s1))).
    + apply vou_is_included_sound_bit with (om_find_imprecise_aux iv tl);
        [exact Hwtl | apply vou_join_wf; assumption | apply om_find_imprecise_aux_isotropic
        | apply vou_join_incl_r; assumption | apply IH with s p; assumption].
    + apply IH with s p; assumption.
Qed.

Theorem om_find_imprecise_sound : forall le iv m M a w,
  wf_itvs iv -> wf_offsetmap m ->
  0 < w -> 0 <= a -> a + w <= om_size m ->
  (forall p, a <= p < a + w -> gamma_itvs iv p) ->
  gamma_offsetmap le m M ->
  gamma_v le w (om_find_imprecise iv m) (mem_read_slice M a).
Proof.
  intros le iv m M a w Hwiv Hwf Hw Ha Haw Hcov Hg.
  destruct iv as [| | l].
  - exfalso. apply (Hcov a (ltac:(lia))).
  - apply om_find_imprecise_everywhere_sound; assumption.
  - simpl. rewrite gamma_v_isotropic_iff by apply om_find_imprecise_aux_isotropic.
    intros k Hk. unfold mem_read_slice.
    destruct (gamma_offsetmap_find_bit le m M (a + k) Hwf (ltac:(lia)) Hg) as (s & Hin & Hws & Hpr & Hgs).
    apply om_find_imprecise_aux_in_bit with s (a + k); try assumption.
    + rewrite Forall_forall. intros s' Hin'. eapply wf_offsetmap_in_wf; eassumption.
    + apply Hcov; lia.
    + eapply gamma_slice_implies_bit; eassumption.
Qed.

(** ========================================================================= *)
(** 2. Single-offset bit-precise read: om_find_single                         *)
(** ========================================================================= *)

(** Stitch periodic windows of slice [s] over sub-range [cur .. stop] (cur <= stop)
    into accumulator [acc] for destination read [offset .. offset + size - 1]. *)

Fixpoint read_slice_windows
  (fuel : nat) (le conflate_bottom : bool) (offset size : Z)
  (s : slice) (cur stop : Z) (acc : v_or_uninit) : v_or_uninit :=
  if stop <? cur then acc
  else if vou_is_isotropic (sl_val s) then
    vou_merge_distinct_bits conflate_bottom acc (sl_val s)
  else
    match fuel with
    | O =>
        vou_merge_distinct_bits conflate_bottom acc (vou_topify (sl_val s))
    | S fuel' =>
        let m_s := sl_modu s in
        let w0 := round_down_mod cur (abs_rem s) m_s in
        let chunk_hi := Z.min stop (w0 + m_s - 1) in
        let e := vou_extract_bits le (cur - w0) (chunk_hi - w0) m_s (sl_val s) in
        let sh := place_shift le (cur - offset) (chunk_hi - offset) size in
        let placed := vou_shift_bits sh e in
        let acc' := vou_merge_distinct_bits conflate_bottom acc placed in
        if stop <=? chunk_hi then acc'
        else read_slice_windows fuel' le conflate_bottom offset size s (chunk_hi + 1) stop acc'
    end.

(** Walk slices in [m] intersecting [offset .. offset + size - 1]. *)

Fixpoint read_slices_stitch
  (fuel : nat) (le conflate_bottom : bool) (offset size : Z)
  (m : offsetmap) (acc : v_or_uninit) : v_or_uninit :=
  match m with
  | [] => acc
  | s :: tl =>
      let stop := offset + size - 1 in
      if sl_hi s <? offset then
        read_slices_stitch fuel le conflate_bottom offset size tl acc
      else if stop <? sl_lo s then
        acc
      else
        let a := Z.max offset (sl_lo s) in
        let b := Z.min stop (sl_hi s) in
        let acc' := read_slice_windows fuel le conflate_bottom offset size s a b acc in
        if stop <=? sl_hi s then acc'
        else read_slices_stitch fuel le conflate_bottom offset size tl acc'
  end.

(** Fast path: check if a single slice covers [offset .. offset + size - 1]
    inside a single periodic window (preserving exact signed/unsigned VInt). *)

Fixpoint find_single_fast (le : bool) (offset size : Z) (m : offsetmap) : option v_or_uninit :=
  match m with
  | [] => None
  | s :: tl =>
      let stop := offset + size - 1 in
      if sl_hi s <? offset then find_single_fast le offset size tl
      else if (sl_lo s <=? offset) && (stop <=? sl_hi s) then
        if vou_is_isotropic (sl_val s) then Some (sl_val s)
        else
          let m_s := sl_modu s in
          let w0 := round_down_mod offset (abs_rem s) m_s in
          if stop <? w0 + m_s then
            if Z.eqb offset w0 && Z.eqb size m_s then Some (sl_val s)
            else Some (vou_extract_bits le (offset - w0) (stop - w0) m_s (sl_val s))
          else None
      else None
  end.

Definition om_find_single (le conflate_bottom : bool) (offset size : Z) (m : offsetmap) : v_or_uninit :=
  if (size <=? 0) || (offset <? 0) || (om_size m <? offset + size) then vou_bottom
  else
    match find_single_fast le offset size m with
    | Some v => v
    | None => read_slices_stitch 256%nat le conflate_bottom offset size m vou_merge_neutral_element
    end.

(** Well-formedness of om_find_single. *)

Lemma read_slice_windows_wf : forall fuel le cb offset size s cur stop acc,
  wf_slice s -> wf_vou acc ->
  wf_vou (read_slice_windows fuel le cb offset size s cur stop acc).
Proof.
  induction fuel as [| fuel' IH]; intros le cb offset size s cur stop acc Hws Hwa; simpl.
  - destruct (stop <? cur); [exact Hwa |].
    destruct (vou_is_isotropic (sl_val s)).
    + apply vou_merge_distinct_bits_wf; [exact Hwa | exact (proj1 (proj2 (proj2 (proj2 Hws))))].
    + apply vou_merge_distinct_bits_wf; [exact Hwa | apply vou_topify_wf; exact (proj1 (proj2 (proj2 (proj2 Hws))))].
  - destruct (stop <? cur); [exact Hwa |].
    destruct (vou_is_isotropic (sl_val s)).
    + apply vou_merge_distinct_bits_wf; [exact Hwa | exact (proj1 (proj2 (proj2 (proj2 Hws))))].
    + set (acc' := vou_merge_distinct_bits cb acc
                     (vou_shift_bits (place_shift le (cur - offset)
                        (Z.min stop (round_down_mod cur (abs_rem s) (sl_modu s) + sl_modu s - 1) - offset) size)
                        (vou_extract_bits le (cur - round_down_mod cur (abs_rem s) (sl_modu s))
                           (Z.min stop (round_down_mod cur (abs_rem s) (sl_modu s) + sl_modu s - 1) -
                            round_down_mod cur (abs_rem s) (sl_modu s))
                           (sl_modu s) (sl_val s)))).
      assert (Hwa' : wf_vou acc').
      { unfold acc'. apply vou_merge_distinct_bits_wf; [exact Hwa |].
        apply vou_shift_bits_wf; apply vou_extract_bits_wf; exact (proj1 (proj2 (proj2 (proj2 Hws)))). }
      destruct (stop <=? Z.min stop (round_down_mod cur (abs_rem s) (sl_modu s) + sl_modu s - 1));
        [exact Hwa' | apply IH; assumption].
Qed.

Lemma read_slices_stitch_wf : forall fuel le cb offset size m acc,
  Forall wf_slice m -> wf_vou acc ->
  wf_vou (read_slices_stitch fuel le cb offset size m acc).
Proof.
  intros fuel le cb offset size m.
  induction m as [| s tl IH]; intros acc Hfa Hwa; simpl; [exact Hwa |].
  inversion Hfa as [| ? ? Hws Htl]; subst.
  destruct (sl_hi s <? offset); [apply IH; assumption |].
  destruct (offset + size - 1 <? sl_lo s); [exact Hwa |].
  set (acc' := read_slice_windows fuel le cb offset size s
                 (Z.max offset (sl_lo s)) (Z.min (offset + size - 1) (sl_hi s)) acc).
  assert (Hwa' : wf_vou acc') by (apply read_slice_windows_wf; assumption).
  destruct (offset + size - 1 <=? sl_hi s); [exact Hwa' | apply IH; assumption].
Qed.

Lemma find_single_fast_wf : forall le offset size m v,
  Forall wf_slice m ->
  find_single_fast le offset size m = Some v ->
  wf_vou v.
Proof.
  intros le offset size m.
  induction m as [| s tl IH]; intros v Hfa Heq; simpl in Heq; [discriminate |].
  inversion Hfa as [| ? ? Hws Htl]; subst.
  destruct (sl_hi s <? offset); [apply IH; assumption |].
  destruct ((sl_lo s <=? offset) && (offset + size - 1 <=? sl_hi s)); [| discriminate].
  destruct (vou_is_isotropic (sl_val s));
    [inversion Heq; subst; exact (proj1 (proj2 (proj2 (proj2 Hws)))) |].
  destruct (offset + size - 1 <? round_down_mod offset (abs_rem s) (sl_modu s) + sl_modu s); [| discriminate].
  destruct ((offset =? round_down_mod offset (abs_rem s) (sl_modu s)) && (size =? sl_modu s)).
  - inversion Heq; subst; exact (proj1 (proj2 (proj2 (proj2 Hws)))).
  - inversion Heq; subst; apply vou_extract_bits_wf; exact (proj1 (proj2 (proj2 (proj2 Hws)))).
Qed.

Theorem om_find_single_wf : forall le cb offset size m,
  wf_offsetmap m -> wf_vou (om_find_single le cb offset size m).
Proof.
  intros le cb offset size m Hwf.
  assert (Hfa : Forall wf_slice m) by (rewrite Forall_forall; intros s Hin; eapply wf_offsetmap_in_wf; eassumption).
  unfold om_find_single.
  destruct ((size <=? 0) || (offset <? 0) || (om_size m <? offset + size)); [exact I |].
  destruct (find_single_fast le offset size m) as [v|] eqn:Efast.
  - eapply find_single_fast_wf; eassumption.
  - apply read_slices_stitch_wf; [exact Hfa | exact I].
Qed.

(** Soundness of find_single_fast. *)

Lemma find_single_fast_sound : forall le offset size m M v,
  wf_offsetmap m -> 0 < size ->
  gamma_offsetmap le m M ->
  find_single_fast le offset size m = Some v ->
  gamma_v le size v (mem_read_slice M offset).
Proof.
  intros le offset size m M v Hwf Hsz Hg Heq.
  assert (Haux : forall l, Forall wf_slice l -> gamma_offsetmap le l M ->
    find_single_fast le offset size l = Some v ->
    gamma_v le size v (mem_read_slice M offset)).
  { induction l as [| s tl IH]; intros Hfa Hgl Ef; simpl in Ef; [discriminate |].
    inversion Hfa as [| ? ? Hws Htl]; subst.
    inversion Hgl as [| ? ? Hgs Hgtl]; subst.
    destruct (sl_hi s <? offset); [apply IH; assumption |].
    destruct ((sl_lo s <=? offset) && (offset + size - 1 <=? sl_hi s)) eqn:Hin; [| discriminate].
    apply andb_true_iff in Hin; destruct Hin as [Hlo Hhi].
    apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
    destruct (vou_is_isotropic (sl_val s)) eqn:Eiso.
    - inversion Ef; subst v.
      rewrite gamma_v_isotropic_iff by exact Eiso.
      intros k Hk. unfold mem_read_slice.
      eapply gamma_slice_implies_bit; [exact Hws | exact Hgs | lia].
    - set (w0 := round_down_mod offset (abs_rem s) (sl_modu s)) in *.
      destruct (offset + size - 1 <? w0 + sl_modu s) eqn:Hwin; [| discriminate].
      apply Z.ltb_lt in Hwin.
      destruct Hws as (Hlh & Hm & Hr & Hwv & _).
      assert (Har : 0 <= abs_rem s < sl_modu s) by (apply abs_rem_bounds; exact Hm).
      assert (Hw0_le : w0 <= offset) by (apply round_down_mod_le; exact Hm).
      assert (Hw0_gt : offset - sl_modu s < w0) by (apply round_down_mod_gt; exact Hm).
      assert (Hw0_mod : w0 mod sl_modu s = abs_rem s) by (apply round_down_mod_mod; assumption).
      destruct (Hgs w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Hp]].
      destruct ((offset =? w0) && (size =? sl_modu s)) eqn:Eexact.
      + apply andb_true_iff in Eexact; destruct Eexact as [Eo Esz].
        apply Z.eqb_eq in Eo; apply Z.eqb_eq in Esz.
        inversion Ef; subst v. rewrite Esz.
        eapply gamma_v_eq_on; [| exact Hcw].
        intros k Hk. unfold mem_read_slice. symmetry.
        replace k with ((offset + k) - w0) at 2 by lia. apply Hp; lia.
      + inversion Ef; subst v.
        apply gamma_v_eq_on with (cw1 := cword_slice cw (offset - w0)).
        * intros k Hk. unfold cword_slice, mem_read_slice. symmetry.
          replace (offset - w0 + k) with ((offset + k) - w0) by lia. apply Hp; lia.
        * replace size with ((offset + size - 1 - w0) - (offset - w0) + 1) at 1 by lia.
          apply vou_extract_bits_sound; try assumption; lia. }
  apply Haux with m; [| exact Hg | exact Heq].
  rewrite Forall_forall. intros s Hin. eapply wf_offsetmap_in_wf; eassumption.
Qed.

(** Masked prefix predicates for stitching soundness proofs. *)

Definition prefix_mask (len : Z) : Z -> bool :=
  fun k => (0 <=? k) && (k <? len).

Definition prefix_cword (M : mem) (offset len : Z) : cword :=
  fun k => if prefix_mask len k then M (offset + k) else CB_bit false.

Definition chunk_mask (a b : Z) : Z -> bool :=
  fun k => (a <=? k) && (k <=? b).

Lemma prefix_mask_disjoint_chunk : forall size len b k,
  0 <= len -> len <= b -> b < size ->
  0 <= k < size ->
  prefix_mask len k = true -> chunk_mask len b k = false.
Proof.
  intros size len b k Hlen Hlb Hb Hk Hp.
  unfold prefix_mask, chunk_mask in *.
  apply andb_true_iff in Hp; destruct Hp as [H0 Hlt].
  apply Z.leb_le in H0; apply Z.ltb_lt in Hlt.
  replace (len <=? k) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.

Lemma prefix_mask_or_chunk : forall size len b k,
  0 <= len -> len <= b -> b < size ->
  0 <= k < size ->
  prefix_mask len k || chunk_mask len b k = prefix_mask (b + 1) k.
Proof.
  intros size len b k Hlen Hlb Hb Hk.
  unfold prefix_mask, chunk_mask.
  replace (0 <=? k) with true by (symmetry; apply Z.leb_le; lia).
  simpl andb.
  destruct (k <? len) eqn:E1; destruct (len <=? k) eqn:E2; destruct (k <=? b) eqn:E3;
    destruct (k <? b + 1) eqn:E4; simpl; try reflexivity;
    try apply Z.ltb_lt in E1; try apply Z.ltb_ge in E1;
    try apply Z.leb_le in E2; try apply Z.leb_gt in E2;
    try apply Z.leb_le in E3; try apply Z.leb_gt in E3;
    try apply Z.ltb_lt in E4; try apply Z.ltb_ge in E4; lia.
Qed.

Lemma prefix_cword_merge_chunk : forall M offset size len b k,
  0 <= len -> len <= b -> b < size ->
  0 <= k < size ->
  cword_merge (prefix_cword M offset len)
              (cword_place len b (mem_read_slice M (offset + len))) k =
  prefix_cword M offset (b + 1) k.
Proof.
  intros M offset size len b k Hlen Hlb Hb Hk.
  unfold cword_merge, prefix_cword, cword_place, prefix_mask, mem_read_slice.
  replace (0 <=? k) with true by (symmetry; apply Z.leb_le; lia).
  simpl andb.
  destruct (k <? len) eqn:E1.
  - apply Z.ltb_lt in E1.
    replace (len <=? k) with false by (symmetry; apply Z.leb_gt; lia).
    replace (k <? b + 1) with true by (symmetry; apply Z.ltb_lt; lia).
    simpl. apply cbit_merge_false_r.
  - apply Z.ltb_ge in E1.
    replace (len <=? k) with true by (symmetry; apply Z.leb_le; lia).
    simpl andb.
    destruct (k <=? b) eqn:E2.
    + apply Z.leb_le in E2.
      replace (k <? b + 1) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite cbit_merge_false_l. f_equal. lia.
    + apply Z.leb_gt in E2.
      replace (k <? b + 1) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
Qed.

Lemma gamma_v_masked_ext : forall le w (P1 P2 : Z -> bool) v cw1 cw2,
  (forall k, 0 <= k < w -> P1 k = P2 k) ->
  cword_eq_on w cw1 cw2 ->
  gamma_v_masked le w P1 v cw1 ->
  gamma_v_masked le w P2 v cw2.
Proof.
  intros le w P1 P2 [f [| | lo hi r m |]] cw1 cw2 Hp Hcw H; simpl in *.
  - split; intros k Hk Hp2; rewrite <- Hcw by exact Hk;
      [apply (proj1 H); [exact Hk | rewrite Hp by exact Hk; exact Hp2]
      | apply (proj2 H); [exact Hk | rewrite Hp by exact Hk; exact Hp2]].
  - split; intros k Hk Hp2; rewrite <- Hcw by exact Hk;
      [apply (proj1 H); [exact Hk | rewrite Hp by exact Hk; exact Hp2]
      | apply (proj2 H); [exact Hk | rewrite Hp by exact Hk; exact Hp2]].
  - destruct H as (n & Hn & Hrng & Hout & Hin).
    exists n. split; [exact Hn | split; [exact Hrng | split]].
    + intros k Hk Hp2. rewrite <- Hcw by exact Hk. apply Hout; [exact Hk | rewrite Hp by exact Hk; exact Hp2].
    + intros k Hk Hp2. rewrite <- Hcw by exact Hk. apply Hin; [exact Hk | rewrite Hp by exact Hk; exact Hp2].
  - split; intros k Hk Hp2; rewrite <- Hcw by exact Hk;
      [apply (proj1 H); [exact Hk | rewrite Hp by exact Hk; exact Hp2]
      | apply (proj2 H); [exact Hk | rewrite Hp by exact Hk; exact Hp2]].
Qed.

Lemma gamma_v_masked_conflated_ext : forall le w (P1 P2 : Z -> bool) v cw1 cw2,
  (forall k, 0 <= k < w -> P1 k = P2 k) ->
  cword_eq_on w cw1 cw2 ->
  gamma_v_masked_conflated le w P1 v cw1 ->
  gamma_v_masked_conflated le w P2 v cw2.
Proof.
  intros le w P1 P2 v cw1 cw2 Hp Hcw [Hout H].
  assert (Hu : cword_has_uninit w cw1 <-> cword_has_uninit w cw2).
  { split; intros [k [Hk Hc]]; exists k; split; try exact Hk;
      [rewrite <- Hcw by exact Hk | rewrite Hcw by exact Hk]; exact Hc. }
  assert (He : cword_has_esc w cw1 <-> cword_has_esc w cw2).
  { split; intros [k [Hk Hc]]; exists k; split; try exact Hk;
      [rewrite <- Hcw by exact Hk | rewrite Hcw by exact Hk]; exact Hc. }
  split.
  - intros k Hk Hp2. rewrite <- Hcw by exact Hk. apply Hout; [exact Hk | rewrite Hp by exact Hk; exact Hp2].
  - destruct H as [(Hu1 & Hi & Hesc) | [(He1 & Hesc & Hiu) | Hm]].
    + left. repeat split; [apply Hu; exact Hu1 | exact Hi | intro; apply Hesc; apply He; assumption].
    + right; left. repeat split; [apply He; exact He1 | exact Hesc | intro; apply Hiu; apply Hu; assumption].
    + right; right. eapply gamma_v_masked_ext; eassumption.
Qed.

(** Unified stitching invariant parameterized by conflate_bottom (cb : bool). *)

Definition gamma_stitch (cb le : bool) (size : Z) (P : Z -> bool) (v : v_or_uninit) (cw : cword) : Prop :=
  if cb then gamma_v_masked_conflated le size P v cw
  else gamma_v_masked le size P v cw.

Lemma gamma_stitch_step : forall cb le size M offset cur chunk_hi acc v_chunk,
  wf_vou acc -> wf_vou v_chunk ->
  0 < size -> offset <= cur -> cur <= chunk_hi -> chunk_hi < offset + size ->
  (cur = offset -> vou_val acc <> VBot) ->
  (match vou_val v_chunk with
   | VInt lo hi _ _ =>
       exists lo_z hi_z, lo = Some lo_z /\ hi = Some hi_z /\ 0 <= lo_z /\ hi_z < 2 ^ (chunk_hi - cur + 1)
   | _ => True
   end) ->
  gamma_stitch cb le size (prefix_mask (cur - offset)) acc (prefix_cword M offset (cur - offset)) ->
  gamma_v le (chunk_hi - cur + 1) v_chunk (mem_read_slice M cur) ->
  gamma_stitch cb le size (prefix_mask (chunk_hi + 1 - offset))
    (vou_merge_distinct_bits cb acc (vou_shift_bits (place_shift le (cur - offset) (chunk_hi - offset) size) v_chunk))
    (prefix_cword M offset (chunk_hi + 1 - offset)).
Proof.
  intros cb le size M offset cur chunk_hi acc v_chunk Hwa Hwv Hsz Hlo Hcc Hhi Hne_acc Hrng Hacc Hvc.
  set (a := cur - offset).
  set (b := chunk_hi - offset).
  assert (Hab : 0 <= a /\ a <= b /\ b < size) by (unfold a, b; lia).
  assert (Hplaced : gamma_v_masked le size (chunk_mask a b)
            (vou_shift_bits (place_shift le a b size) v_chunk)
            (cword_place a b (mem_read_slice M cur))).
  { replace (chunk_hi - cur + 1) with (b - a + 1) in Hrng, Hvc by (unfold a, b; lia).
    apply gamma_v_masked_place; try assumption; lia. }
  assert (Hdisj : forall k, 0 <= k < size -> prefix_mask a k = true -> chunk_mask a b k = false)
    by (intros k Hk; apply prefix_mask_disjoint_chunk with size; lia).
  assert (Hor : forall k, 0 <= k < size -> prefix_mask a k || chunk_mask a b k = prefix_mask (b + 1) k)
    by (intros k Hk; apply prefix_mask_or_chunk with size; lia).
  assert (Hcw : cword_eq_on size
                  (cword_merge (prefix_cword M offset a) (cword_place a b (mem_read_slice M cur)))
                  (prefix_cword M offset (b + 1))).
  { intros k Hk. replace cur with (offset + a) by (unfold a; lia).
    apply prefix_cword_merge_chunk with size; lia. }
  assert (Hne1 : vou_val acc = VBot -> exists k, 0 <= k < size /\ prefix_mask a k = true).
  { intro Hvbot.
    destruct (Z.eq_dec cur offset) as [Heq | Hneq]; [exfalso; apply (Hne_acc Heq Hvbot) |].
    exists 0. unfold prefix_mask, a. split; [lia |].
    apply andb_true_iff; split; [apply Z.leb_le; lia | apply Z.ltb_lt; lia]. }
  assert (Hne2 : exists k, 0 <= k < size /\ chunk_mask a b k = true).
  { exists a. unfold chunk_mask. split; [lia |].
    apply andb_true_iff; split; apply Z.leb_le; lia. }
  replace (chunk_hi + 1 - offset) with (b + 1) by (unfold b; lia).
  destruct cb; unfold gamma_stitch in *.
  - eapply gamma_v_masked_conflated_ext; [exact Hor | exact Hcw |].
    apply vou_merge_distinct_bits_true_sound;
      [exact Hwa | apply vou_shift_bits_wf; exact Hwv | lia | exact Hdisj | exact Hne1
      | intros _; exact Hne2 | exact Hacc | apply gamma_v_masked_to_conflated; exact Hplaced].
  - eapply gamma_v_masked_ext; [exact Hor | exact Hcw |].
    apply vou_merge_distinct_bits_false_sound;
      [exact Hwa | apply vou_shift_bits_wf; exact Hwv | lia | exact Hdisj
      | intro Hb; apply Hne1; apply vou_is_bottom_spec in Hb; exact (proj2 (proj2 Hb))
      | intros _; exact Hne2 | exact Hacc | exact Hplaced].
Qed.

Lemma vou_shift_bits_isotropic : forall sh v,
  0 <= sh -> vou_is_isotropic v = true -> vou_shift_bits sh v = v.
Proof.
  intros sh [f [| | lo hi r m |]] Hsh Hiso; simpl in *; try discriminate;
    unfold vou_shift_bits; replace (sh <? 0) with false by (symmetry; apply Z.ltb_ge; exact Hsh);
    destruct (sh =? 0); reflexivity.
Qed.

Lemma read_slice_windows_sound : forall fuel le cb offset size s cur stop acc M,
  wf_slice s -> wf_vou acc ->
  0 < size -> offset <= cur -> cur <= stop -> stop < offset + size ->
  sl_lo s <= cur -> stop <= sl_hi s ->
  (cur = offset -> vou_val acc <> VBot) ->
  gamma_slice le s M ->
  gamma_stitch cb le size (prefix_mask (cur - offset)) acc (prefix_cword M offset (cur - offset)) ->
  gamma_stitch cb le size (prefix_mask (stop + 1 - offset))
    (read_slice_windows fuel le cb offset size s cur stop acc)
    (prefix_cword M offset (stop + 1 - offset)).
Proof.
  induction fuel as [| fuel' IH]; intros le cb offset size s cur stop acc M
    Hws Hwa Hsz Hlo Hcs Hhi Hslo Hshi Hne_acc Hgs Hacc; simpl.
  - replace (stop <? cur) with false by (symmetry; apply Z.ltb_ge; exact Hcs).
    destruct (vou_is_isotropic (sl_val s)) eqn:Eiso.
    + assert (Hsh0 : 0 <= place_shift le (cur - offset) (stop - offset) size)
        by (destruct le; unfold place_shift; lia).
      rewrite <- (vou_shift_bits_isotropic _ (sl_val s) Hsh0 Eiso).
      apply gamma_stitch_step; try assumption;
        [exact (proj1 (proj2 (proj2 (proj2 Hws)))) | |].
      * destruct (sl_val s) as [? [| | ? ? ? ? |]]; simpl in *; try discriminate; exact I.
      * rewrite gamma_v_isotropic_iff by exact Eiso.
        intros k Hk. unfold mem_read_slice.
        eapply gamma_slice_implies_bit; [exact Hws | exact Hgs | lia].
    + assert (Hsh0 : 0 <= place_shift le (cur - offset) (stop - offset) size)
        by (destruct le; unfold place_shift; lia).
      rewrite <- (vou_shift_bits_isotropic _ (vou_topify (sl_val s)) Hsh0 (vou_topify_isotropic _)).
      apply gamma_stitch_step; try assumption;
        [apply vou_topify_wf; exact (proj1 (proj2 (proj2 (proj2 Hws)))) | |].
      * destruct (sl_val s) as [? [| | ? ? ? ? |]]; simpl; exact I.
      * rewrite gamma_v_isotropic_iff by apply vou_topify_isotropic.
        intros k Hk. unfold mem_read_slice.
        apply gamma_bit_topify. eapply gamma_slice_implies_bit; [exact Hws | exact Hgs | lia].
  - replace (stop <? cur) with false by (symmetry; apply Z.ltb_ge; exact Hcs).
    destruct (vou_is_isotropic (sl_val s)) eqn:Eiso.
    + assert (Hsh0 : 0 <= place_shift le (cur - offset) (stop - offset) size)
        by (destruct le; unfold place_shift; lia).
      rewrite <- (vou_shift_bits_isotropic _ (sl_val s) Hsh0 Eiso).
      apply gamma_stitch_step; try assumption;
        [exact (proj1 (proj2 (proj2 (proj2 Hws)))) | |].
      * destruct (sl_val s) as [? [| | ? ? ? ? |]]; simpl in *; try discriminate; exact I.
      * rewrite gamma_v_isotropic_iff by exact Eiso.
        intros k Hk. unfold mem_read_slice.
        eapply gamma_slice_implies_bit; [exact Hws | exact Hgs | lia].
    + set (m_s := sl_modu s).
      set (w0 := round_down_mod cur (abs_rem s) m_s).
      set (chunk_hi := Z.min stop (w0 + m_s - 1)).
      set (e := vou_extract_bits le (cur - w0) (chunk_hi - w0) m_s (sl_val s)).
      set (placed := vou_shift_bits (place_shift le (cur - offset) (chunk_hi - offset) size) e).
      set (acc' := vou_merge_distinct_bits cb acc placed).
      pose proof Hws as Hws_keep.
      destruct Hws as (Hlh & Hm & Hr & Hwv & _).
      fold m_s in Hm, Hr.
      assert (Har : 0 <= abs_rem s < m_s) by (apply abs_rem_bounds; exact Hm).
      assert (Hw0_le : w0 <= cur) by (apply round_down_mod_le; exact Hm).
      assert (Hw0_gt : cur - m_s < w0) by (apply round_down_mod_gt; exact Hm).
      assert (Hw0_mod : w0 mod m_s = abs_rem s) by (apply round_down_mod_mod; assumption).
      assert (Hch_rng : cur <= chunk_hi /\ chunk_hi <= stop /\ chunk_hi < w0 + m_s) by (unfold chunk_hi; lia).
      assert (Hge : gamma_v le (chunk_hi - cur + 1) e (mem_read_slice M cur)).
      { destruct (Hgs w0 Hw0_mod (ltac:(lia)) (ltac:(lia))) as [cw [Hcw Hp]].
        apply gamma_v_eq_on with (cw1 := cword_slice cw (cur - w0)).
        - intros k Hk. unfold cword_slice, mem_read_slice. symmetry.
          replace (cur - w0 + k) with ((cur + k) - w0) by lia. apply Hp; lia.
        - replace (chunk_hi - cur + 1) with ((chunk_hi - w0) - (cur - w0) + 1) by lia.
          apply vou_extract_bits_sound; try assumption; lia. }
      assert (Hbr : match vou_val e with
                    | VInt lo hi _ _ =>
                        exists lo_z hi_z, lo = Some lo_z /\ hi = Some hi_z /\ 0 <= lo_z /\ hi_z < 2 ^ (chunk_hi - cur + 1)
                    | _ => True
                    end).
      { destruct (vou_val e) eqn:Ee; try exact I.
        replace (chunk_hi - cur + 1) with ((chunk_hi - w0) - (cur - w0) + 1) by lia.
        eapply vou_extract_bits_bounds; [exact Hwv | | | | exact Ee]; lia. }
      assert (Hacc' : gamma_stitch cb le size (prefix_mask (chunk_hi + 1 - offset))
                        acc' (prefix_cword M offset (chunk_hi + 1 - offset))).
      { apply gamma_stitch_step; try assumption; try lia.
        apply vou_extract_bits_wf; exact Hwv. }
      destruct (stop <=? chunk_hi) eqn:Edone.
      * apply Z.leb_le in Edone.
        replace (stop + 1 - offset) with (chunk_hi + 1 - offset) by lia. exact Hacc'.
      * apply Z.leb_gt in Edone.
        apply IH; try assumption; try lia.
        unfold acc', placed. apply vou_merge_distinct_bits_wf; [exact Hwa | apply vou_shift_bits_wf; apply vou_extract_bits_wf; exact Hwv].
Qed.

Lemma read_slices_stitch_sound_clean : forall fuel le cb offset size M start m acc,
  raw_wf_from start m -> wf_vou acc ->
  0 < size ->
  start <= offset + size - 1 ->
  m <> [] ->
  offset + size - 1 <= om_last_hi m ->
  (start <= offset -> vou_val acc <> VBot) ->
  gamma_offsetmap le m M ->
  gamma_stitch cb le size (prefix_mask (Z.max offset start - offset)) acc
    (prefix_cword M offset (Z.max offset start - offset)) ->
  gamma_stitch cb le size (prefix_mask size)
    (read_slices_stitch fuel le cb offset size m acc)
    (prefix_cword M offset size).
Proof.
  intros fuel le cb offset size M start m. revert start.
  induction m as [| s tl IH]; intros start acc Hw Hwa Hsz Hst Hne Hlast Hne_acc Hg Hacc; [congruence |].
  simpl. destruct Hw as (Hws & Hlos & Hrt).
  assert (Hlh : sl_lo s <= sl_hi s) by (destruct Hws; lia).
  inversion Hg as [| ? ? Hgs Hgtl]; subst.
  destruct (sl_hi s <? offset) eqn:Hlt_off.
  - apply Z.ltb_lt in Hlt_off.
    destruct tl as [| s2 tl']; [simpl in Hlast; lia |].
    apply (IH (sl_hi s + 1) acc); try assumption; try lia; try discriminate.
    + intro Hle. apply Hne_acc; destruct Hws; lia.
    + replace (Z.max offset (sl_hi s + 1) - offset) with (Z.max offset (sl_lo s) - offset) by (destruct Hws; lia). exact Hacc.
  - apply Z.ltb_ge in Hlt_off.
    replace (offset + size - 1 <? sl_lo s) with false by (symmetry; apply Z.ltb_ge; lia).
    set (a := Z.max offset (sl_lo s)).
    set (b := Z.min (offset + size - 1) (sl_hi s)).
    assert (Hwa' : wf_vou (read_slice_windows fuel le cb offset size s a b acc))
      by (apply read_slice_windows_wf; assumption).
    assert (Hacc' : gamma_stitch cb le size (prefix_mask (b + 1 - offset))
                      (read_slice_windows fuel le cb offset size s a b acc)
                      (prefix_cword M offset (b + 1 - offset))).
    { apply read_slice_windows_sound; try assumption; unfold a, b; try lia.
      - intro Heq. apply Hne_acc; unfold a in Heq; lia. }
    destruct (offset + size - 1 <=? sl_hi s) eqn:Edone.
    + apply Z.leb_le in Edone.
      replace (b + 1 - offset) with size in Hacc' by (unfold b; lia). exact Hacc'.
    + apply Z.leb_gt in Edone.
      destruct tl as [| s2 tl']; [simpl in Hlast; lia |].
      apply (IH (sl_hi s + 1) (read_slice_windows fuel le cb offset size s a b acc));
        try assumption; try lia; try discriminate.
      replace (Z.max offset (sl_hi s + 1) - offset) with (b + 1 - offset) by (unfold b; lia). exact Hacc'.
Qed.

Theorem om_find_single_sound : forall le (cb : bool) offset size m M,
  wf_offsetmap m ->
  0 < size -> 0 <= offset -> offset + size <= om_size m ->
  gamma_offsetmap le m M ->
  if cb then gamma_v_conflated le size (om_find_single le true offset size m) (mem_read_slice M offset)
  else gamma_v le size (om_find_single le false offset size m) (mem_read_slice M offset).
Proof.
  intros le cb offset size m M Hwf Hsz Hoff Hbound Hg.
  unfold om_find_single.
  replace ((size <=? 0) || (offset <? 0) || (om_size m <? offset + size)) with false.
  2:{ symmetry. apply orb_false_iff; split; [apply orb_false_iff; split |];
      first [apply Z.leb_gt; lia | apply Z.ltb_ge; lia]. }
  destruct (find_single_fast le offset size m) as [v|] eqn:Efast.
  - pose proof (find_single_fast_sound le offset size m M v Hwf Hsz Hg Efast) as Hgv.
    destruct cb; [apply gamma_v_to_conflated; exact Hgv | exact Hgv].
  - assert (Hne : m <> []).
    { intro Hnil; subst m. unfold om_size in Hbound; simpl in Hbound; lia. }
    assert (Hinit : gamma_stitch cb le size (prefix_mask (Z.max offset 0 - offset))
                      vou_merge_neutral_element (prefix_cword M offset (Z.max offset 0 - offset))).
    { replace (Z.max offset 0 - offset) with 0 by lia.
      assert (Hp0 : forall k, 0 <= k < size -> (fun _ => false) k = prefix_mask 0 k)
        by (intros k Hk; unfold prefix_mask; replace (k <? 0) with false by (symmetry; apply Z.ltb_ge; lia); rewrite andb_false_r; reflexivity).
      assert (Hcw0 : cword_eq_on size cword_zero (prefix_cword M offset 0)).
      { intros k Hk. unfold cword_zero, prefix_cword, prefix_mask.
        replace (k <? 0) with false by (symmetry; apply Z.ltb_ge; lia). rewrite andb_false_r. reflexivity. }
      destruct cb; unfold gamma_stitch.
      - apply gamma_v_masked_conflated_ext with (fun _ => false) cword_zero;
          [exact Hp0 | exact Hcw0 | apply gamma_v_masked_to_conflated; apply gamma_v_masked_neutral].
      - apply gamma_v_masked_ext with (fun _ => false) cword_zero;
          [exact Hp0 | exact Hcw0 | apply gamma_v_masked_neutral]. }
    pose proof (read_slices_stitch_sound_clean 256%nat le cb offset size M 0 m vou_merge_neutral_element
                  (wf_slices_from_raw 0 m Hwf) I Hsz (ltac:(lia)) Hne
                  (ltac:(unfold om_size in Hbound; lia)) (ltac:(intros _; simpl; discriminate)) Hg Hinit) as Hst.
    assert (Hfull : forall k, 0 <= k < size -> prefix_mask size k = true)
      by (intros k Hk; unfold prefix_mask; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    assert (Hcw_eq : cword_eq_on size (prefix_cword M offset size) (mem_read_slice M offset)).
    { intros k Hk. unfold prefix_cword, mem_read_slice. rewrite Hfull by exact Hk. reflexivity. }
    destruct cb; unfold gamma_stitch in Hst.
    + eapply gamma_v_conflated_eq_on; [exact Hcw_eq | eapply gamma_v_masked_conflated_full; eassumption].
    + eapply gamma_v_eq_on; [exact Hcw_eq | eapply gamma_v_masked_full; eassumption].
Qed.

(** ========================================================================= *)
(** 3. Full offsetmap read: om_find (with Tr_offset validity trimming)        *)
(** ========================================================================= *)

Fixpoint om_find_set (le cb : bool) (size : Z) (m : offsetmap) (l : list Z) : v_or_uninit :=
  match l with
  | [] => vou_bottom
  | o :: tl => vou_join (om_find_single le cb o size m) (om_find_set le cb size m tl)
  end.

Fixpoint om_find_interval_loop
  (fuel : nat) (le cb : bool) (cur modu size : Z) (m : offsetmap) (acc : v_or_uninit) : v_or_uninit :=
  match fuel with
  | O => acc
  | S fuel' =>
      let acc' := vou_join acc (om_find_single le cb cur size m) in
      om_find_interval_loop fuel' le cb (cur + modu) modu size m acc'
  end.

Definition om_find (le conflate_bottom : bool) (validity : base_validity)
  (offsets : ival_in) (size : Z) (m : offsetmap) : v_or_uninit :=
  match trim_by_validity offsets size validity with
  | TrInvalid => vou_bottom
  | TrSet l => om_find_set le conflate_bottom size m l
  | TrInterval lo hi modu =>
      let n_steps := (hi - lo) / modu + 1 in
      if (0 <? n_steps) && (n_steps <=? 256) then
        om_find_interval_loop (Z.to_nat n_steps) le conflate_bottom lo modu size m vou_bottom
      else
        om_find_imprecise (itv_inject_bounds lo (hi + size - 1)) m
  | TrOverlap lo hi =>
      om_find_imprecise (itv_inject_bounds lo hi) m
  end.

Lemma om_find_set_wf : forall le cb size m l,
  wf_offsetmap m -> wf_vou (om_find_set le cb size m l).
Proof.
  intros le cb size m l Hwf.
  induction l as [| o tl IH]; simpl; [exact I |].
  apply vou_join_wf; [apply om_find_single_wf; exact Hwf | exact IH].
Qed.

Lemma om_find_interval_loop_wf : forall fuel le cb cur modu size m acc,
  wf_offsetmap m -> wf_vou acc ->
  wf_vou (om_find_interval_loop fuel le cb cur modu size m acc).
Proof.
  induction fuel as [| fuel' IH]; intros le cb cur modu size m acc Hwf Hwa; simpl; [exact Hwa |].
  apply IH; [exact Hwf | apply vou_join_wf; [exact Hwa | apply om_find_single_wf; exact Hwf]].
Qed.

Theorem om_find_wf : forall le cb validity offsets size m,
  wf_offsetmap m -> wf_vou (om_find le cb validity offsets size m).
Proof.
  intros le cb validity offsets size m Hwf.
  unfold om_find.
  destruct (trim_by_validity offsets size validity) as [| l | lo hi modu | lo hi].
  - exact I.
  - apply om_find_set_wf; exact Hwf.
  - destruct ((0 <? (hi - lo) / modu + 1) && ((hi - lo) / modu + 1 <=? 256)).
    + apply om_find_interval_loop_wf; [exact Hwf | exact I].
    + apply om_find_imprecise_wf; exact Hwf.
  - apply om_find_imprecise_wf; exact Hwf.
Qed.

Lemma om_find_set_sound : forall le (cb : bool) size m M l o,
  wf_offsetmap m -> 0 < size ->
  In o l -> 0 <= o -> o + size <= om_size m ->
  gamma_offsetmap le m M ->
  if cb then gamma_v_conflated le size (om_find_set le true size m l) (mem_read_slice M o)
  else gamma_v le size (om_find_set le false size m l) (mem_read_slice M o).
Proof.
  intros le cb size m M l o Hwf Hsz Hin Ho Hbound Hg.
  induction l as [| o1 tl IH]; [simpl in Hin; contradiction |].
  simpl. destruct Hin as [<- | Hin].
  - pose proof (om_find_single_sound le cb o1 size m M Hwf Hsz Ho Hbound Hg) as Hs.
    destruct cb.
    + apply vou_join_sound_conflated_l; [apply om_find_single_wf; exact Hwf | apply om_find_set_wf; exact Hwf | exact Hsz | exact Hs].
    + apply vou_join_sound_l; [apply om_find_single_wf; exact Hwf | apply om_find_set_wf; exact Hwf | exact Hsz | exact Hs].
  - specialize (IH Hin).
    destruct cb.
    + apply vou_join_sound_conflated_r; [apply om_find_single_wf; exact Hwf | apply om_find_set_wf; exact Hwf | exact Hsz | exact IH].
    + apply vou_join_sound_r; [apply om_find_single_wf; exact Hwf | apply om_find_set_wf; exact Hwf | exact Hsz | exact IH].
Qed.

Lemma om_find_interval_loop_mono : forall fuel le (cb : bool) cur modu size m acc cw,
  wf_offsetmap m -> wf_vou acc -> 0 < size ->
  (if cb then gamma_v_conflated le size acc cw else gamma_v le size acc cw) ->
  if cb then gamma_v_conflated le size (om_find_interval_loop fuel le true cur modu size m acc) cw
  else gamma_v le size (om_find_interval_loop fuel le false cur modu size m acc) cw.
Proof.
  induction fuel as [| fuel' IH]; intros le cb cur modu size m acc cw Hwf Hwa Hsz Hacc; simpl; [exact Hacc |].
  destruct cb.
  - apply (IH le true (cur + modu) modu size m _ cw Hwf
             (vou_join_wf _ _ Hwa (om_find_single_wf _ _ _ _ _ Hwf)) Hsz).
    apply vou_join_sound_conflated_l; [exact Hwa | apply om_find_single_wf; exact Hwf | exact Hsz | exact Hacc].
  - apply (IH le false (cur + modu) modu size m _ cw Hwf
             (vou_join_wf _ _ Hwa (om_find_single_wf _ _ _ _ _ Hwf)) Hsz).
    apply vou_join_sound_l; [exact Hwa | apply om_find_single_wf; exact Hwf | exact Hsz | exact Hacc].
Qed.

Lemma om_find_interval_loop_hits : forall fuel le (cb : bool) cur modu size m acc M k,
  wf_offsetmap m -> wf_vou acc -> 0 < size ->
  (k < fuel)%nat ->
  0 <= cur + Z.of_nat k * modu ->
  cur + Z.of_nat k * modu + size <= om_size m ->
  gamma_offsetmap le m M ->
  if cb then
    gamma_v_conflated le size (om_find_interval_loop fuel le true cur modu size m acc)
      (mem_read_slice M (cur + Z.of_nat k * modu))
  else
    gamma_v le size (om_find_interval_loop fuel le false cur modu size m acc)
      (mem_read_slice M (cur + Z.of_nat k * modu)).
Proof.
  induction fuel as [| fuel' IH]; intros le cb cur modu size m acc M k Hwf Hwa Hsz Hk Ho Hbound Hg; [lia |].
  simpl. destruct k as [| k'].
  - replace (cur + Z.of_nat 0 * modu) with cur in * by lia.
    pose proof (om_find_single_sound le cb cur size m M Hwf Hsz Ho Hbound Hg) as Hs.
    destruct cb.
    + apply (om_find_interval_loop_mono fuel' le true (cur + modu) modu size m _ _ Hwf
               (vou_join_wf _ _ Hwa (om_find_single_wf _ _ _ _ _ Hwf)) Hsz).
      apply vou_join_sound_conflated_r; [exact Hwa | apply om_find_single_wf; exact Hwf | exact Hsz | exact Hs].
    + apply (om_find_interval_loop_mono fuel' le false (cur + modu) modu size m _ _ Hwf
               (vou_join_wf _ _ Hwa (om_find_single_wf _ _ _ _ _ Hwf)) Hsz).
      apply vou_join_sound_r; [exact Hwa | apply om_find_single_wf; exact Hwf | exact Hsz | exact Hs].
  - replace (cur + Z.of_nat (S k') * modu) with ((cur + modu) + Z.of_nat k' * modu) in * by (rewrite Nat2Z.inj_succ; lia).
    destruct cb.
    + exact (IH le true (cur + modu) modu size m _ M k' Hwf
               (vou_join_wf _ _ Hwa (om_find_single_wf _ _ _ _ _ Hwf)) Hsz (ltac:(lia)) Ho Hbound Hg).
    + exact (IH le false (cur + modu) modu size m _ M k' Hwf
               (vou_join_wf _ _ Hwa (om_find_single_wf _ _ _ _ _ Hwf)) Hsz (ltac:(lia)) Ho Hbound Hg).
Qed.

Theorem om_find_sound : forall le (cb : bool) validity offsets size m M o,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity ->
  gamma_offsetmap le m M ->
  gamma_ival_in offsets o ->
  valid_access validity o size ->
  0 <= o -> o + size <= om_size m ->
  if cb then gamma_v_conflated le size (om_find le true validity offsets size m) (mem_read_slice M o)
  else gamma_v le size (om_find le false validity offsets size m) (mem_read_slice M o).
Proof.
  intros le cb validity offsets size m M o Hwf Hwiv Hwv Hg Hgo Hva Ho Hbound.
  pose proof (trim_by_validity_wf offsets size validity Hwiv) as Hwtr.
  pose proof (trim_by_validity_sound offsets size validity o Hwiv Hgo Hva) as Hcov.
  destruct Hva as [Hsz _].
  unfold om_find.
  destruct (trim_by_validity offsets size validity) as [| l | lo hi modu | lo hi]; simpl in *.
  - contradiction.
  - apply om_find_set_sound; assumption.
  - destruct Hwtr as (_ & Hsm & Hlh & Hmod_hi & _).
    destruct Hcov as [Hlohi Hmod_o].
    set (n_steps := (hi - lo) / modu + 1).
    destruct ((0 <? n_steps) && (n_steps <=? 256)) eqn:Esmall.
    + assert (Hq_nn : 0 <= (o - lo) / modu) by (apply Z.div_pos; lia).
      assert (Hq_lt : (o - lo) / modu < n_steps).
      { unfold n_steps. assert ((o - lo) / modu <= (hi - lo) / modu) by (apply Z.div_le_mono; lia). lia. }
      assert (Ho_eq : o = lo + Z.of_nat (Z.to_nat ((o - lo) / modu)) * modu).
      { rewrite Z2Nat.id by exact Hq_nn.
        pose proof (Z.div_mod (o - lo) modu (ltac:(lia))) as Hdm.
        rewrite Hmod_o in Hdm. lia. }
      rewrite Ho_eq in Ho, Hbound |- *.
      apply om_find_interval_loop_hits; try assumption; try exact I.
      apply Z2Nat.inj_lt; lia.
    + assert (Himp : gamma_v le size (om_find_imprecise (itv_inject_bounds lo (hi + size - 1)) m) (mem_read_slice M o)).
      { apply om_find_imprecise_sound; try assumption; [apply itv_inject_bounds_wf |].
        intros p Hp. apply itv_inject_bounds_iff. lia. }
      destruct cb; [apply gamma_v_to_conflated; exact Himp | exact Himp].
  - assert (Himp : gamma_v le size (om_find_imprecise (itv_inject_bounds lo hi) m) (mem_read_slice M o)).
    { apply om_find_imprecise_sound; try assumption; [apply itv_inject_bounds_wf |].
      intros p Hp. apply itv_inject_bounds_iff. lia. }
    destruct cb; [apply gamma_v_to_conflated; exact Himp | exact Himp].
Qed.
