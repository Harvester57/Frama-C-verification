From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
Import ListNotations.
Open Scope Z_scope.

(** Extended [ival_in_ext] input supporting explicit small sets ([IExtSet])
    alongside congruence intervals ([IExtItv]), dynamic [plevel]-parameterized
    [Int_Intervals] conversions, and extended [Tr_offset] validity trimming.

    Preserves 100% backward compatibility with [BitVal.ival_in],
    [IntIntervals], and [TrOffset]. *)

(** ========================================================================= *)
(** 1. Extended ival_in_ext with IExtSet support                              *)
(** ========================================================================= *)

Inductive ival_in_ext : Type :=
| IExtBot
| IExtSet (l : list Z)
| IExtItv (lo hi : option Z) (rem modu : Z).

Definition wf_ival_in_ext (iv : ival_in_ext) : Prop :=
  match iv with
  | IExtBot => True
  | IExtSet _ => True
  | IExtItv lo hi rem modu => wf_ival_in (IRange lo hi rem modu)
  end.

Definition gamma_ival_in_ext (iv : ival_in_ext) (z : Z) : Prop :=
  match iv with
  | IExtBot => False
  | IExtSet l => In z l
  | IExtItv lo hi rem modu => gamma_ival_in (IRange lo hi rem modu) z
  end.

Definition ival_in_to_ext (iv : ival_in) : ival_in_ext :=
  match iv with
  | IBot => IExtBot
  | IRange lo hi rem modu => IExtItv lo hi rem modu
  end.

Lemma ival_in_to_ext_wf : forall iv,
  wf_ival_in iv -> wf_ival_in_ext (ival_in_to_ext iv).
Proof.
  intros [| lo hi r m] H; exact H.
Qed.

Lemma ival_in_to_ext_gamma : forall iv z,
  gamma_ival_in_ext (ival_in_to_ext iv) z <-> gamma_ival_in iv z.
Proof.
  intros [| lo hi r m] z; reflexivity.
Qed.

(** ========================================================================= *)
(** 2. Complete Int_Intervals lattice aliases (inject_itv, link, meet)        *)
(** ========================================================================= *)

Definition itv_inject_itv (p : Z * Z) : int_intervals :=
  itv_inject_bounds (fst p) (snd p).

Definition itv_link (s1 s2 : int_intervals) : int_intervals :=
  itv_join s1 s2.

Definition itv_meet (s1 s2 : int_intervals) : int_intervals :=
  itv_narrow s1 s2.

Theorem itv_inject_itv_wf : forall p, wf_itvs (itv_inject_itv p).
Proof.
  intros [lo hi]. apply itv_inject_bounds_wf.
Qed.

Theorem itv_inject_itv_iff : forall lo hi p,
  gamma_itvs (itv_inject_itv (lo, hi)) p <-> lo <= p <= hi.
Proof.
  intros lo hi p. apply itv_inject_bounds_iff.
Qed.

Theorem itv_link_wf : forall s1 s2,
  wf_itvs s1 -> wf_itvs s2 -> wf_itvs (itv_link s1 s2).
Proof.
  exact itv_join_wf.
Qed.

Theorem itv_link_iff : forall s1 s2 p,
  wf_itvs s1 -> wf_itvs s2 ->
  (gamma_itvs (itv_link s1 s2) p <-> gamma_itvs s1 p \/ gamma_itvs s2 p).
Proof.
  exact itv_join_iff.
Qed.

Theorem itv_meet_wf : forall s1 s2,
  wf_itvs s1 -> wf_itvs s2 -> wf_itvs (itv_meet s1 s2).
Proof.
  exact itv_narrow_wf.
Qed.

Theorem itv_meet_iff : forall s1 s2 p,
  wf_itvs s1 -> wf_itvs s2 ->
  (gamma_itvs (itv_meet s1 s2) p <-> gamma_itvs s1 p /\ gamma_itvs s2 p).
Proof.
  exact itv_narrow_iff.
Qed.

(** ========================================================================= *)
(** 3. Dynamic-plevel Int_Intervals.from_ival_size{,_under} with IExtSet      *)
(** ========================================================================= *)

Lemma in_itv_list_map_spans_iff : forall l size p,
  0 < size ->
  (in_itv_list (map (fun o => (o, o + size - 1)) l) p <->
   exists o, In o l /\ o <= p < o + size).
Proof.
  induction l as [| x tl IH]; intros size p Hsz; simpl.
  - split; [contradiction | intros [o [[] _]]].
  - rewrite IH by exact Hsz.
    split.
    + intros [Hcur | [o [Hin Ho]]].
      * exists x. split; [left; reflexivity | lia].
      * exists o. split; [right; exact Hin | exact Ho].
    + intros [o [[-> | Hin] Ho]].
      * left; lia.
      * right; exists o; split; assumption.
Qed.

Definition itv_from_ival_size_ext (plevel : Z) (iv : ival_in_ext) (size : Z) : int_intervals :=
  if size <=? 0 then IItvBot
  else
    match iv with
    | IExtBot => IItvBot
    | IExtSet l =>
        itv_inject_list (map (fun o => (o, o + size - 1)) l)
    | IExtItv (Some lo) (Some hi) _ modu =>
        if modu <=? 0 then IItvTop
        else if hi <? lo then IItvBot
        else if modu <=? size then IItvList [(lo, hi + size - 1)]
        else
          let count := (hi - lo) / modu in
          if count + 1 <=? plevel then
            IItvList (enum_strided lo modu size (Z.to_nat count))
          else
            IItvList [(lo, hi + size - 1)]
    | IExtItv _ _ _ _ => IItvTop
    end.

Definition itv_from_ival_size_under_ext (plevel : Z) (iv : ival_in_ext) (size : Z) : int_intervals :=
  if size <=? 0 then IItvBot
  else
    match iv with
    | IExtBot => IItvBot
    | IExtSet l =>
        itv_inject_list (map (fun o => (o, o + size - 1)) l)
    | IExtItv (Some lo) (Some hi) _ modu =>
        if (modu <=? 0) || (hi <? lo) then IItvBot
        else if modu <=? size then IItvList [(lo, hi + size - 1)]
        else
          let count := (hi - lo) / modu in
          if count + 1 <=? plevel then
            IItvList (enum_strided lo modu size (Z.to_nat count))
          else
            IItvBot
    | IExtItv _ _ _ _ => IItvBot
    end.

Theorem itv_from_ival_size_ext_wf : forall plevel iv size,
  wf_ival_in_ext iv -> wf_itvs (itv_from_ival_size_ext plevel iv size).
Proof.
  intros plevel iv size Hwf. unfold itv_from_ival_size_ext.
  destruct (size <=? 0) eqn:Hsz; [exact I |].
  apply Z.leb_gt in Hsz.
  destruct iv as [| l | [lo|] [hi|] rem modu]; simpl in *; try exact I.
  - apply itv_inject_list_wf.
  - destruct Hwf as (Hm & Hr & Hlo & Hhi & Hle).
    replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
    replace (hi <? lo) with false by (symmetry; apply Z.ltb_ge; lia).
    destruct (modu <=? size) eqn:Hms.
    + split; [discriminate | simpl; split; [lia | exact I]].
    + apply Z.leb_gt in Hms.
      destruct (((hi - lo) / modu) + 1 <=? plevel).
      * split; [apply enum_strided_nonempty | apply enum_strided_wf; lia].
      * split; [discriminate | simpl; split; [lia | exact I]].
Qed.

Theorem itv_from_ival_size_under_ext_wf : forall plevel iv size,
  wf_ival_in_ext iv -> wf_itvs (itv_from_ival_size_under_ext plevel iv size).
Proof.
  intros plevel iv size Hwf. unfold itv_from_ival_size_under_ext.
  destruct (size <=? 0) eqn:Hsz; [exact I |].
  apply Z.leb_gt in Hsz.
  destruct iv as [| l | [lo|] [hi|] rem modu]; simpl in *; try exact I.
  - apply itv_inject_list_wf.
  - destruct Hwf as (Hm & Hr & Hlo & Hhi & Hle).
    replace ((modu <=? 0) || (hi <? lo)) with false.
    2:{ symmetry. apply orb_false_iff; split; [apply Z.leb_gt | apply Z.ltb_ge]; lia. }
    destruct (modu <=? size) eqn:Hms.
    + split; [discriminate | simpl; split; [lia | exact I]].
    + apply Z.leb_gt in Hms.
      destruct (((hi - lo) / modu) + 1 <=? plevel); [| exact I].
      split; [apply enum_strided_nonempty | apply enum_strided_wf; lia].
Qed.

Theorem itv_from_ival_size_ext_sound : forall plevel iv size o p,
  wf_ival_in_ext iv ->
  gamma_ival_in_ext iv o ->
  o <= p < o + size ->
  gamma_itvs (itv_from_ival_size_ext plevel iv size) p.
Proof.
  intros plevel iv size o p Hwf Ho Hp.
  unfold itv_from_ival_size_ext.
  destruct (size <=? 0) eqn:Hsz; [apply Z.leb_le in Hsz; lia |].
  apply Z.leb_gt in Hsz.
  destruct iv as [| l | [lo|] [hi|] rem modu]; simpl in *; try contradiction; try exact I.
  - rewrite itv_inject_list_iff.
    rewrite in_itv_list_map_spans_iff by exact Hsz.
    exists o. split; assumption.
  - destruct Hwf as (Hm & Hr & Hlo & Hhi & Hle).
    destruct Ho as (Hlo_o & Ho_hi & Ho_mod).
    replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
    replace (hi <? lo) with false by (symmetry; apply Z.ltb_ge; lia).
    destruct (modu <=? size) eqn:Hms.
    + simpl. left. lia.
    + apply Z.leb_gt in Hms.
      destruct (((hi - lo) / modu) + 1 <=? plevel) eqn:Hcnt.
      * simpl. rewrite enum_strided_in_iff.
        set (k := (o - lo) / modu).
        assert (Ho_eq : o = lo + k * modu) by (apply cong_diff_exact_div with rem; assumption).
        assert (Hhi_eq : hi = lo + ((hi - lo) / modu) * modu) by (apply cong_diff_exact_div with rem; assumption).
        assert (Hk0 : 0 <= k) by (apply Z.div_pos; lia).
        assert (Hkh : k <= (hi - lo) / modu) by (apply Z.div_le_mono; lia).
        exists k. rewrite Z2Nat.id by (apply Z.div_pos; lia).
        split; lia.
      * simpl. left. lia.
Qed.

Theorem itv_from_ival_size_under_ext_sound : forall plevel iv size p,
  wf_ival_in_ext iv ->
  gamma_itvs (itv_from_ival_size_under_ext plevel iv size) p ->
  exists o, gamma_ival_in_ext iv o /\ o <= p < o + size.
Proof.
  intros plevel iv size p Hwf Hp.
  unfold itv_from_ival_size_under_ext in Hp.
  destruct (size <=? 0) eqn:Hsz; [simpl in Hp; contradiction |].
  apply Z.leb_gt in Hsz.
  destruct iv as [| l | [lo|] [hi|] rem modu]; simpl in *; try contradiction.
  - rewrite itv_inject_list_iff in Hp.
    rewrite in_itv_list_map_spans_iff in Hp by exact Hsz.
    exact Hp.
  - destruct Hwf as (Hm & Hr & Hlo & Hhi & Hle).
    replace ((modu <=? 0) || (hi <? lo)) with false in Hp.
    2:{ symmetry. apply orb_false_iff; split; [apply Z.leb_gt | apply Z.ltb_ge]; lia. }
    destruct (modu <=? size) eqn:Hms.
    + apply Z.leb_le in Hms.
      simpl in Hp. destruct Hp as [Hp | []].
      set (r := round_down_mod p rem modu).
      assert (Hr_le : r <= p) by (apply round_down_mod_le; exact Hm).
      assert (Hr_gt : p - modu < r) by (apply round_down_mod_gt; exact Hm).
      assert (Hr_mod : r mod modu = rem) by (apply round_down_mod_mod; assumption).
      assert (Hlo_r : lo <= r) by (apply round_down_mod_greatest; lia || assumption).
      destruct (Z_le_gt_dec r hi) as [Hr_hi | Hr_hi].
      * exists r. repeat split; try lia; exact Hr_mod.
      * exists hi. repeat split; try lia; exact Hhi.
    + apply Z.leb_gt in Hms.
      destruct (((hi - lo) / modu) + 1 <=? plevel) eqn:Hcnt; [| contradiction].
      simpl in Hp. rewrite enum_strided_in_iff in Hp.
      destruct Hp as [k [Hk Hpk]].
      rewrite Z2Nat.id in Hk by (apply Z.div_pos; lia).
      assert (Hhi_eq : hi = lo + ((hi - lo) / modu) * modu) by (apply cong_diff_exact_div with rem; assumption).
      exists (lo + k * modu).
      repeat split; try lia.
      * nia.
      * rewrite Z.mod_add by lia. exact Hlo.
Qed.

Theorem itv_from_ival_size_ext_set_exact : forall plevel l size p,
  0 < size ->
  (gamma_itvs (itv_from_ival_size_ext plevel (IExtSet l) size) p <->
   exists o, In o l /\ o <= p < o + size) /\
  itv_from_ival_size_under_ext plevel (IExtSet l) size =
  itv_from_ival_size_ext plevel (IExtSet l) size.
Proof.
  intros plevel l size p Hsz.
  unfold itv_from_ival_size_ext, itv_from_ival_size_under_ext.
  replace (size <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  split; [| reflexivity].
  rewrite itv_inject_list_iff.
  apply in_itv_list_map_spans_iff; exact Hsz.
Qed.

Theorem itv_from_ival_size_ext_under_incl_over : forall plevel iv size,
  wf_ival_in_ext iv ->
  itv_is_included
    (itv_from_ival_size_under_ext plevel iv size)
    (itv_from_ival_size_ext plevel iv size) = true.
Proof.
  intros plevel iv size Hwf.
  apply itv_is_included_iff.
  - apply itv_from_ival_size_under_ext_wf; exact Hwf.
  - apply itv_from_ival_size_ext_wf; exact Hwf.
  - intros p Hp.
    destruct (itv_from_ival_size_under_ext_sound plevel iv size p Hwf Hp) as [o [Ho Hpo]].
    eapply itv_from_ival_size_ext_sound; eassumption.
Qed.

(** ========================================================================= *)
(** 4. Extended Tr_offset trimming with IExtSet + dynamic plevel plan         *)
(** ========================================================================= *)

Definition trim_by_validity_ext (iv : ival_in_ext) (size : Z) (val : base_validity) : tr_offset :=
  if size <=? 0 then TrInvalid
  else
    match validity_bounds val with
    | None => TrInvalid
    | Some (vmin, vmax) =>
        let omax := vmax - size + 1 in
        if omax <? vmin then TrInvalid
        else
          match iv with
          | IExtBot => TrInvalid
          | IExtSet l =>
              let l' := filter (fun o => (vmin <=? o) && (o <=? omax)) l in
              match l' with
              | [] => TrInvalid
              | _ => TrSet l'
              end
          | IExtItv lo_opt hi_opt rem modu =>
              trim_by_validity (IRange lo_opt hi_opt rem modu) size val
          end
    end.

Theorem trim_by_validity_ext_compat : forall iv size val,
  trim_by_validity_ext (ival_in_to_ext iv) size val =
  trim_by_validity iv size val.
Proof.
  intros [| lo hi r m] size val; unfold trim_by_validity_ext.
  - unfold trim_by_validity.
    destruct (size <=? 0); [reflexivity |].
    destruct (validity_bounds val) as [[vmin vmax] |]; [| reflexivity].
    destruct (vmax - size + 1 <? vmin); reflexivity.
  - destruct (size <=? 0) eqn:Hsz.
    + unfold trim_by_validity. rewrite Hsz. reflexivity.
    + destruct (validity_bounds val) as [[vmin vmax] |] eqn:Hvb.
      * destruct (vmax - size + 1 <? vmin) eqn:Hemp; [| reflexivity].
        unfold trim_by_validity. rewrite Hsz, Hvb, Hemp. reflexivity.
      * unfold trim_by_validity. rewrite Hsz, Hvb. reflexivity.
Qed.

Theorem trim_by_validity_ext_wf : forall iv size val,
  wf_ival_in_ext iv ->
  wf_tr_offset size val (trim_by_validity_ext iv size val).
Proof.
  intros iv size val Hwf.
  unfold trim_by_validity_ext.
  destruct (size <=? 0) eqn:Hsz; [exact I |].
  apply Z.leb_gt in Hsz.
  destruct (validity_bounds val) as [[vmin vmax] |] eqn:Hvb; [| exact I].
  destruct (vmax - size + 1 <? vmin) eqn:Hemp; [exact I |].
  destruct iv as [| l | lo hi rem modu].
  - exact I.
  - destruct (filter (fun o => (vmin <=? o) && (o <=? vmax - size + 1)) l)
      as [| x xs] eqn:Hl'; [exact I |].
    simpl. repeat split; [exact Hsz | discriminate |].
    rewrite Forall_forall. intros o Ho.
    assert (Hin : In o (filter (fun o0 => (vmin <=? o0) && (o0 <=? vmax - size + 1)) l))
      by (rewrite Hl'; exact Ho).
    apply filter_In in Hin. destruct Hin as [_ Hcond].
    apply andb_true_iff in Hcond; destruct Hcond as [H1 H2].
    apply Z.leb_le in H1; apply Z.leb_le in H2.
    unfold valid_access. rewrite Hvb. split; lia.
  - apply trim_by_validity_wf; exact Hwf.
Qed.

Theorem trim_by_validity_ext_sound : forall iv size val o,
  wf_ival_in_ext iv ->
  gamma_ival_in_ext iv o ->
  valid_access val o size ->
  tr_offset_covers size (trim_by_validity_ext iv size val) o.
Proof.
  intros iv size val o Hwf Hgo Hva.
  destruct Hva as [Hsz Hvb_o].
  unfold trim_by_validity_ext.
  replace (size <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  destruct (validity_bounds val) as [[vmin vmax] |] eqn:Hvb; [| contradiction].
  destruct Hvb_o as [Hvmin Hvmax].
  replace (vmax - size + 1 <? vmin) with false by (symmetry; apply Z.ltb_ge; lia).
  destruct iv as [| l | lo hi rem modu].
  - simpl in Hgo; contradiction.
  - set (l' := filter (fun o0 => (vmin <=? o0) && (o0 <=? vmax - size + 1)) l).
    assert (Hin : In o l').
    { unfold l'. apply filter_In. split; [exact Hgo |].
      apply andb_true_iff; split; apply Z.leb_le; lia. }
    destruct l' as [| x xs]; [inversion Hin | exact Hin].
  - apply trim_by_validity_sound; [exact Hwf | exact Hgo |].
    unfold valid_access. rewrite Hvb. split; lia.
Qed.

Theorem trim_by_validity_ext_bounds_preserved : forall iv size val o,
  wf_ival_in_ext iv ->
  tr_offset_covers size (trim_by_validity_ext iv size val) o ->
  valid_access val o size.
Proof.
  intros iv size val o Hwf Hcov.
  pose proof (trim_by_validity_ext_wf iv size val Hwf) as Hwtr.
  destruct (trim_by_validity_ext iv size val) as [| l | lo hi modu | lo hi]; simpl in *.
  - contradiction.
  - destruct Hwtr as (_ & _ & Hfa).
    rewrite Forall_forall in Hfa. apply Hfa; exact Hcov.
  - destruct Hwtr as (Hsz & _ & _ & _ & [_ Hvlo] & [_ Hvhi]).
    unfold valid_access. split; [exact Hsz |].
    destruct (validity_bounds val) as [[vmin vmax] |]; [lia | contradiction].
  - destruct Hwtr as (Hsz & _ & Hvb).
    unfold valid_access. split; [exact Hsz |].
    destruct (validity_bounds val) as [[vmin vmax] |]; [lia | contradiction].
Qed.

Theorem trim_by_validity_ext_non_overlap_complete : forall iv size val o,
  wf_ival_in_ext iv ->
  (match trim_by_validity_ext iv size val with TrOverlap _ _ => False | _ => True end) ->
  tr_offset_covers size (trim_by_validity_ext iv size val) o ->
  gamma_ival_in_ext iv o /\ valid_access val o size.
Proof.
  intros iv size val o Hwf Hnoov Hcov.
  assert (Hva : valid_access val o size)
    by (apply trim_by_validity_ext_bounds_preserved with iv; assumption).
  split; [| exact Hva].
  unfold trim_by_validity_ext in Hcov, Hnoov.
  destruct (size <=? 0) eqn:Hsz; [simpl in Hcov; contradiction |].
  destruct (validity_bounds val) as [[vmin vmax] |] eqn:Hvb; [| simpl in Hcov; contradiction].
  destruct (vmax - size + 1 <? vmin) eqn:Hemp; [simpl in Hcov; contradiction |].
  destruct iv as [| l | lo hi rem modu].
  - simpl in Hcov; contradiction.
  - destruct (filter (fun o0 => (vmin <=? o0) && (o0 <=? vmax - size + 1)) l)
      as [| x xs] eqn:Hl'; [simpl in Hcov; contradiction |].
    simpl in Hcov.
    assert (Hin : In o (filter (fun o0 => (vmin <=? o0) && (o0 <=? vmax - size + 1)) l))
      by (rewrite Hl'; exact Hcov).
    apply filter_In in Hin. exact (proj1 Hin).
  - destruct (trim_by_validity_non_overlap_complete (IRange lo hi rem modu) size val o Hwf Hnoov Hcov) as [Hg _].
    exact Hg.
Qed.

(** Dynamic-[plevel] classification plan for [Offsetmap.Make] updates/reads. *)
Inductive tr_offset_plan : Type :=
| TrPlanInvalid
| TrPlanExactSet (l : list Z)
| TrPlanExactInterval (lo hi modu : Z)
| TrPlanImpreciseInterval (lo abs_max size modu : Z) (must_topify : bool)
| TrPlanOverlap (lo hi : Z).

Definition tr_plan_covers (size : Z) (plan : tr_offset_plan) (o : Z) : Prop :=
  match plan with
  | TrPlanInvalid => False
  | TrPlanExactSet l => In o l
  | TrPlanExactInterval lo hi modu => lo <= o <= hi /\ (o - lo) mod modu = 0
  | TrPlanImpreciseInterval lo abs_max sz modu _ =>
      lo <= o /\ o + sz - 1 <= abs_max /\ (o - lo) mod modu = 0
  | TrPlanOverlap lo hi => lo <= o /\ o + size - 1 <= hi
  end.

Definition om_trim_by_validity_ext (plevel : Z) (iv : ival_in_ext) (size : Z) (val : base_validity)
  : tr_offset_plan :=
  match val with
  | VEmpty => TrPlanExactSet []
  | VInvalid => TrPlanInvalid
  | _ =>
      if Z.eqb size 0 then TrPlanExactSet []
      else
        match trim_by_validity_ext iv size val with
        | TrInvalid => TrPlanInvalid
        | TrSet l => TrPlanExactSet l
        | TrOverlap lo hi => TrPlanOverlap lo hi
        | TrInterval lo hi modu =>
            let number := (hi - lo) / modu + 1 in
            if (number <=? plevel) || (Z.eqb modu size) then
              TrPlanExactInterval lo hi modu
            else
              TrPlanImpreciseInterval lo (hi + size - 1) size modu (negb (Z.eqb (modu mod size) 0))
        end
  end.

Lemma om_trim_by_validity_ext_nonzero : forall plevel iv size val,
  val <> VEmpty ->
  val <> VInvalid ->
  Z.eqb size 0 = false ->
  om_trim_by_validity_ext plevel iv size val =
  match trim_by_validity_ext iv size val with
  | TrInvalid => TrPlanInvalid
  | TrSet l => TrPlanExactSet l
  | TrOverlap lo hi => TrPlanOverlap lo hi
  | TrInterval lo hi modu =>
      let number := (hi - lo) / modu + 1 in
      if (number <=? plevel) || (Z.eqb modu size) then
        TrPlanExactInterval lo hi modu
      else
        TrPlanImpreciseInterval lo (hi + size - 1) size modu (negb (Z.eqb (modu mod size) 0))
  end.
Proof.
  intros plevel iv size [| | lo hi | lo kh mh | w ma mxa] Hne Hni Hz0;
    try contradiction; unfold om_trim_by_validity_ext; rewrite Hz0; reflexivity.
Qed.

Theorem om_trim_by_validity_ext_sound : forall plevel iv size val o,
  wf_ival_in_ext iv ->
  gamma_ival_in_ext iv o ->
  valid_access val o size ->
  tr_plan_covers size (om_trim_by_validity_ext plevel iv size val) o.
Proof.
  intros plevel iv size val o Hwf Hgo Hva.
  pose proof (trim_by_validity_ext_sound iv size val o Hwf Hgo Hva) as Hcov.
  assert (Hne : val <> VEmpty) by (intro E; subst; destruct Hva as [_ H]; contradiction).
  assert (Hni : val <> VInvalid) by (intro E; subst; destruct Hva as [_ H]; contradiction).
  assert (Hz0 : Z.eqb size 0 = false) by (apply Z.eqb_neq; destruct Hva; lia).
  rewrite om_trim_by_validity_ext_nonzero by assumption.
  destruct (trim_by_validity_ext iv size val) as [| l | lo hi modu | lo hi]; simpl in *;
    try exact Hcov.
  cbv zeta.
  destruct (((hi - lo) / modu + 1 <=? plevel) || (modu =? size)); simpl.
  - exact Hcov.
  - destruct Hcov as [Hlohi Hmod]. repeat split; try lia; exact Hmod.
Qed.

Theorem om_trim_by_validity_ext_imprecise_align : forall plevel iv size val lo abs_max sz modu o,
  wf_ival_in_ext iv ->
  om_trim_by_validity_ext plevel iv size val = TrPlanImpreciseInterval lo abs_max sz modu false ->
  tr_plan_covers size (TrPlanImpreciseInterval lo abs_max sz modu false) o ->
  sz = size /\ 0 < size /\ (o - lo) mod size = 0.
Proof.
  intros plevel iv size val lo abs_max sz modu o Hwf Hplan Hcov.
  pose proof (trim_by_validity_ext_wf iv size val Hwf) as Hwtr.
  assert (Hne : val <> VEmpty) by (intro E; subst; discriminate Hplan).
  assert (Hni : val <> VInvalid) by (intro E; subst; discriminate Hplan).
  assert (Hz0 : Z.eqb size 0 = false).
  { destruct (Z.eqb size 0) eqn:E; [| reflexivity].
    destruct val; try contradiction; unfold om_trim_by_validity_ext in Hplan; rewrite E in Hplan; discriminate. }
  rewrite om_trim_by_validity_ext_nonzero in Hplan by assumption.
  destruct (trim_by_validity_ext iv size val) as [| l | lo0 hi0 m0 | lo0 hi0]; try discriminate.
  cbv zeta in Hplan.
  destruct (((hi0 - lo0) / m0 + 1 <=? plevel) || (m0 =? size)); try discriminate.
  injection Hplan as Hlo Habs Hsz0 Hm0 Hneg; subst.
  destruct Hwtr as (Hsz & Hsm & _).
  destruct Hcov as (_ & _ & Hmod).
  apply negb_false_iff in Hneg. apply Z.eqb_eq in Hneg.
  repeat split; [exact Hsz |].
  assert (Hm0_eq : modu = (modu / sz) * sz).
  { pose proof (Z.div_mod modu sz (ltac:(lia))). lia. }
  assert (Hdiff_eq : o - lo = ((o - lo) / modu) * modu).
  { pose proof (Z.div_mod (o - lo) modu (ltac:(lia))). lia. }
  rewrite Hdiff_eq. rewrite Hm0_eq at 2.
  replace (((o - lo) / modu) * ((modu / sz) * sz))
     with ((((o - lo) / modu) * (modu / sz)) * sz) by lia.
  apply Z_mod_mult.
Qed.
