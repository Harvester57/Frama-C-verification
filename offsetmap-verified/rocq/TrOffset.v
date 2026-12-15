From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import BitVal.
Import ListNotations.
Open Scope Z_scope.

(** Base validity and trimmed offset classification mirroring Frama-C Tr_offset. *)

Inductive base_validity : Type :=
| VInvalid
| VEmpty
| VKnown (lo hi : Z)
| VUnknown (lo known_hi max_hi : Z)
| VVariable (weak : bool) (min_alloc max_alloc : Z).

Inductive tr_offset : Type :=
| TrInvalid
| TrSet (l : list Z)
| TrInterval (lo hi modu : Z)
| TrOverlap (lo hi : Z).

Definition wf_validity (val : base_validity) : Prop :=
  match val with
  | VInvalid => True
  | VEmpty => True
  | VKnown lo hi => 0 <= lo /\ lo <= hi
  | VUnknown lo known_hi max_hi => 0 <= lo /\ lo - 1 <= known_hi /\ known_hi <= max_hi
  | VVariable _ min_alloc max_alloc => -1 <= min_alloc /\ min_alloc <= max_alloc
  end.

Definition is_weak_validity (val : base_validity) : bool :=
  match val with
  | VVariable weak _ _ => weak
  | _ => false
  end.

Definition size_from_validity (val : base_validity) : or_bottom Z :=
  match val with
  | VInvalid => Bottom
  | VEmpty => Value 0
  | VKnown _ hi => if 0 <=? hi + 1 then Value (hi + 1) else Bottom
  | VUnknown _ _ max_hi => if 0 <=? max_hi + 1 then Value (max_hi + 1) else Bottom
  | VVariable _ _ max_alloc => if 0 <=? max_alloc + 1 then Value (max_alloc + 1) else Bottom
  end.

Definition validity_bounds (val : base_validity) : option (Z * Z) :=
  match val with
  | VInvalid => None
  | VEmpty => None
  | VKnown lo hi => if lo <=? hi then Some (lo, hi) else None
  | VUnknown lo _ max_hi => if lo <=? max_hi then Some (lo, max_hi) else None
  | VVariable _ _ max_alloc => if 0 <=? max_alloc then Some (0, max_alloc) else None
  end.

Definition valid_access (val : base_validity) (o size : Z) : Prop :=
  0 < size /\
  match validity_bounds val with
  | None => False
  | Some (vmin, vmax) => vmin <= o /\ o + size - 1 <= vmax
  end.

Definition wf_tr_offset (size : Z) (val : base_validity) (tr : tr_offset) : Prop :=
  match tr with
  | TrInvalid => True
  | TrSet l =>
      0 < size /\ l <> [] /\ Forall (fun o => valid_access val o size) l
  | TrInterval lo hi modu =>
      0 < size /\ size <= modu /\ lo <= hi /\ (hi - lo) mod modu = 0 /\
      valid_access val lo size /\ valid_access val hi size
  | TrOverlap lo hi =>
      0 < size /\ lo + size - 1 <= hi /\
      match validity_bounds val with
      | None => False
      | Some (vmin, vmax) => vmin <= lo /\ hi <= vmax
      end
  end.

Definition tr_offset_covers (size : Z) (tr : tr_offset) (o : Z) : Prop :=
  match tr with
  | TrInvalid => False
  | TrSet l => In o l
  | TrInterval lo hi modu => lo <= o <= hi /\ (o - lo) mod modu = 0
  | TrOverlap lo hi => lo <= o /\ o + size - 1 <= hi
  end.

Definition trim_by_validity (iv : ival_in) (size : Z) (val : base_validity) : tr_offset :=
  if size <=? 0 then TrInvalid
  else
    match validity_bounds val with
    | None => TrInvalid
    | Some (vmin, vmax) =>
        let omax := vmax - size + 1 in
        if omax <? vmin then TrInvalid
        else
          match iv with
          | IBot => TrInvalid
          | IRange lo_opt hi_opt rem modu =>
              if modu <=? 0 then TrInvalid
              else
                let raw_lo := match lo_opt with Some a => Z.max a vmin | None => vmin end in
                let raw_hi := match hi_opt with Some b => Z.min b omax | None => omax end in
                let lo := round_up_mod raw_lo rem modu in
                let hi := round_down_mod raw_hi rem modu in
                if hi <? lo then TrInvalid
                else if Z.eqb lo hi then TrSet [lo]
                else if size <=? modu then TrInterval lo hi modu
                else TrOverlap lo (hi + size - 1)
          end
    end.

(** Helper lemmas for validity and size. *)

Theorem size_from_validity_nonneg : forall val sz,
  size_from_validity val = Value sz -> 0 <= sz.
Proof.
  intros [| | lo hi | lo kh mh | w ma mxa] sz H; simpl in *; try discriminate.
  - inversion H; lia.
  - destruct (0 <=? hi + 1) eqn:E; [apply Z.leb_le in E; inversion H; lia | discriminate].
  - destruct (0 <=? mh + 1) eqn:E; [apply Z.leb_le in E; inversion H; lia | discriminate].
  - destruct (0 <=? mxa + 1) eqn:E; [apply Z.leb_le in E; inversion H; lia | discriminate].
Qed.

Theorem size_from_validity_bounds : forall val sz vmin vmax,
  wf_validity val ->
  size_from_validity val = Value sz ->
  validity_bounds val = Some (vmin, vmax) ->
  0 <= vmin /\ vmin <= vmax /\ vmax < sz.
Proof.
  intros [| | lo hi | lo kh mh | w ma mxa] sz vmin vmax Hwf Hsz Hb; simpl in *; try discriminate.
  - destruct (0 <=? hi + 1) eqn:E1; [| discriminate].
    destruct (lo <=? hi) eqn:E2; [| discriminate].
    inversion Hsz; inversion Hb; subst. lia.
  - destruct (0 <=? mh + 1) eqn:E1; [| discriminate].
    destruct (lo <=? mh) eqn:E2; [| discriminate].
    inversion Hsz; inversion Hb; subst. lia.
  - destruct (0 <=? mxa + 1) eqn:E1; [| discriminate].
    destruct (0 <=? mxa) eqn:E2; [| discriminate].
    apply Z.leb_le in E2.
    inversion Hsz; inversion Hb; subst. lia.
Qed.

Theorem size_from_validity_empty :
  size_from_validity VEmpty = Value 0.
Proof.
  reflexivity.
Qed.

Theorem size_from_validity_exact : forall val sz vmin vmax,
  size_from_validity val = Value sz ->
  validity_bounds val = Some (vmin, vmax) ->
  sz = vmax + 1.
Proof.
  intros [| | lo hi | lo kh mh | w ma mxa] sz vmin vmax Hsz Hb; simpl in *; try discriminate.
  - destruct (0 <=? hi + 1); [| discriminate].
    destruct (lo <=? hi); [| discriminate].
    inversion Hsz; inversion Hb; subst; reflexivity.
  - destruct (0 <=? mh + 1); [| discriminate].
    destruct (lo <=? mh); [| discriminate].
    inversion Hsz; inversion Hb; subst; reflexivity.
  - destruct (0 <=? mxa + 1); [| discriminate].
    destruct (0 <=? mxa); [| discriminate].
    inversion Hsz; inversion Hb; subst; reflexivity.
Qed.

Theorem trim_by_validity_invalid : forall iv size,
  trim_by_validity iv size VInvalid = TrInvalid.
Proof.
  intros iv size. unfold trim_by_validity.
  destruct (size <=? 0); reflexivity.
Qed.

Theorem trim_by_validity_empty : forall iv size,
  trim_by_validity iv size VEmpty = TrInvalid.
Proof.
  intros iv size. unfold trim_by_validity.
  destruct (size <=? 0); reflexivity.
Qed.

Theorem trim_by_validity_bot : forall size val,
  trim_by_validity IBot size val = TrInvalid.
Proof.
  intros size val. unfold trim_by_validity.
  destruct (size <=? 0); [reflexivity |].
  destruct (validity_bounds val) as [[vmin vmax] |]; [| reflexivity].
  destruct (vmax - size + 1 <? vmin); reflexivity.
Qed.

Lemma cong_diff_mod_zero : forall x y rem modu,
  0 < modu -> x mod modu = rem -> y mod modu = rem ->
  (y - x) mod modu = 0.
Proof.
  intros x y rem modu Hm Hx Hy.
  rewrite Zminus_mod, Hy, Hx.
  replace (rem - rem) with 0 by lia.
  apply Z.mod_0_l; lia.
Qed.

Lemma cong_from_diff_zero : forall x y rem modu,
  0 < modu -> 0 <= rem < modu ->
  x mod modu = rem -> (y - x) mod modu = 0 ->
  y mod modu = rem.
Proof.
  intros x y rem modu Hm Hr Hx Hdiff.
  replace y with (x + (y - x)) by lia.
  rewrite Z.add_mod by lia.
  rewrite Hx, Hdiff, Z.add_0_r.
  apply Z.mod_small; exact Hr.
Qed.

Theorem trim_by_validity_wf : forall iv size val,
  wf_ival_in iv ->
  wf_tr_offset size val (trim_by_validity iv size val).
Proof.
  intros iv size val Hwf.
  unfold trim_by_validity.
  destruct (size <=? 0) eqn:Hsz; [exact I |].
  apply Z.leb_gt in Hsz.
  destruct (validity_bounds val) as [[vmin vmax] |] eqn:Hvb; [| exact I].
  destruct (vmax - size + 1 <? vmin) eqn:Hempty; [exact I |].
  apply Z.ltb_ge in Hempty.
  destruct iv as [| lo_opt hi_opt rem modu]; [exact I |].
  destruct Hwf as (Hm & Hr & Hlo_m & Hhi_m & Hlh).
  replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  set (raw_lo := match lo_opt with Some a => Z.max a vmin | None => vmin end).
  set (raw_hi := match hi_opt with Some b => Z.min b (vmax - size + 1) | None => vmax - size + 1 end).
  set (lo := round_up_mod raw_lo rem modu).
  set (hi := round_down_mod raw_hi rem modu).
  assert (Hlo_ge : raw_lo <= lo) by (apply round_up_mod_ge; exact Hm).
  assert (Hhi_le : hi <= raw_hi) by (apply round_down_mod_le; exact Hm).
  assert (Hlo_mod : lo mod modu = rem) by (apply round_up_mod_mod; assumption).
  assert (Hhi_mod : hi mod modu = rem) by (apply round_down_mod_mod; assumption).
  assert (Hraw_lo : vmin <= raw_lo) by (unfold raw_lo; destruct lo_opt; lia).
  assert (Hraw_hi : raw_hi <= vmax - size + 1) by (unfold raw_hi; destruct hi_opt; lia).
  destruct (hi <? lo) eqn:Hhl; [exact I |].
  apply Z.ltb_ge in Hhl.
  destruct (Z.eqb lo hi) eqn:Heq.
  - simpl. repeat split; [exact Hsz | discriminate |].
    constructor; [| constructor].
    unfold valid_access. rewrite Hvb. split; lia.
  - destruct (size <=? modu) eqn:Hsm.
    + apply Z.leb_le in Hsm. simpl.
      repeat split; try lia.
      * apply cong_diff_mod_zero with rem; assumption.
      * unfold valid_access. rewrite Hvb. split; lia.
      * unfold valid_access. rewrite Hvb. split; lia.
    + simpl. repeat split; try lia.
      rewrite Hvb. lia.
Qed.

Theorem trim_by_validity_sound : forall iv size val o,
  wf_ival_in iv ->
  gamma_ival_in iv o ->
  valid_access val o size ->
  tr_offset_covers size (trim_by_validity iv size val) o.
Proof.
  intros iv size val o Hwf Hgo Hva.
  destruct Hva as [Hsz Hvb_o].
  unfold trim_by_validity.
  replace (size <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  destruct (validity_bounds val) as [[vmin vmax] |] eqn:Hvb; [| contradiction].
  destruct Hvb_o as [Hvmin Hvmax].
  replace (vmax - size + 1 <? vmin) with false by (symmetry; apply Z.ltb_ge; lia).
  destruct iv as [| lo_opt hi_opt rem modu]; [simpl in Hgo; contradiction |].
  destruct Hwf as (Hm & Hr & Hlo_m & Hhi_m & Hlh).
  destruct Hgo as (Hble & Hbge & Ho_mod).
  replace (modu <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  set (raw_lo := match lo_opt with Some a => Z.max a vmin | None => vmin end).
  set (raw_hi := match hi_opt with Some b => Z.min b (vmax - size + 1) | None => vmax - size + 1 end).
  set (lo := round_up_mod raw_lo rem modu).
  set (hi := round_down_mod raw_hi rem modu).
  assert (Ho_rlo : raw_lo <= o) by (unfold raw_lo; destruct lo_opt; simpl in Hble; lia).
  assert (Ho_rhi : o <= raw_hi) by (unfold raw_hi; destruct hi_opt; simpl in Hbge; lia).
  assert (Hlo_o : lo <= o) by (apply round_up_mod_least; assumption).
  assert (Ho_hi : o <= hi) by (apply round_down_mod_greatest; assumption).
  assert (Hlo_mod : lo mod modu = rem) by (apply round_up_mod_mod; assumption).
  replace (hi <? lo) with false by (symmetry; apply Z.ltb_ge; lia).
  destruct (Z.eqb lo hi) eqn:Heq.
  - apply Z.eqb_eq in Heq. simpl. left. lia.
  - destruct (size <=? modu) eqn:Hsm; simpl.
    + split; [lia | apply cong_diff_mod_zero with rem; assumption].
    + lia.
Qed.

Theorem trim_by_validity_bounds_preserved : forall iv size val o,
  wf_ival_in iv ->
  tr_offset_covers size (trim_by_validity iv size val) o ->
  valid_access val o size.
Proof.
  intros iv size val o Hwf Hcov.
  pose proof (trim_by_validity_wf iv size val Hwf) as Hwtr.
  destruct (trim_by_validity iv size val) as [| l | lo hi modu | lo hi]; simpl in *.
  - contradiction.
  - destruct Hwtr as (Hsz & _ & Hfa).
    rewrite Forall_forall in Hfa. apply Hfa; exact Hcov.
  - destruct Hwtr as (Hsz & _ & _ & _ & [_ Hvlo] & [_ Hvhi]).
    unfold valid_access. split; [exact Hsz |].
    destruct (validity_bounds val) as [[vmin vmax] |]; [lia | contradiction].
  - destruct Hwtr as (Hsz & _ & Hvb).
    unfold valid_access. split; [exact Hsz |].
    destruct (validity_bounds val) as [[vmin vmax] |]; [lia | contradiction].
Qed.

Theorem trim_by_validity_non_overlap_complete : forall iv size val o,
  wf_ival_in iv ->
  (match trim_by_validity iv size val with TrOverlap _ _ => False | _ => True end) ->
  tr_offset_covers size (trim_by_validity iv size val) o ->
  gamma_ival_in iv o /\ valid_access val o size.
Proof.
  intros iv size val o Hwf Hnoov Hcov.
  assert (Hva : valid_access val o size) by (apply trim_by_validity_bounds_preserved with iv; assumption).
  split; [| exact Hva].
  unfold trim_by_validity in Hcov, Hnoov.
  destruct (size <=? 0) eqn:Hsz; [simpl in Hcov; contradiction |].
  apply Z.leb_gt in Hsz.
  destruct (validity_bounds val) as [[vmin vmax] |] eqn:Hvb; [| simpl in Hcov; contradiction].
  destruct (vmax - size + 1 <? vmin) eqn:Hempty; [simpl in Hcov; contradiction |].
  destruct iv as [| lo_opt hi_opt rem modu]; [simpl in Hcov; contradiction |].
  destruct Hwf as (Hm & Hr & Hlo_m & Hhi_m & Hlh).
  replace (modu <=? 0) with false in Hcov, Hnoov by (symmetry; apply Z.leb_gt; lia).
  set (raw_lo := match lo_opt with Some a => Z.max a vmin | None => vmin end) in *.
  set (raw_hi := match hi_opt with Some b => Z.min b (vmax - size + 1) | None => vmax - size + 1 end) in *.
  set (lo := round_up_mod raw_lo rem modu) in *.
  set (hi := round_down_mod raw_hi rem modu) in *.
  assert (Hlo_ge : raw_lo <= lo) by (apply round_up_mod_ge; exact Hm).
  assert (Hhi_le : hi <= raw_hi) by (apply round_down_mod_le; exact Hm).
  assert (Hlo_mod : lo mod modu = rem) by (apply round_up_mod_mod; assumption).
  destruct (hi <? lo) eqn:Hhl; [simpl in Hcov; contradiction |].
  destruct (Z.eqb lo hi) eqn:Heq.
  - apply Z.eqb_eq in Heq. simpl in Hcov.
    destruct Hcov as [Heqo | []]; subst o.
    simpl. repeat split.
    + destruct lo_opt; unfold raw_lo in Hlo_ge; simpl; lia || exact I.
    + destruct hi_opt; unfold raw_hi in Hhi_le; simpl; lia || exact I.
    + exact Hlo_mod.
  - destruct (size <=? modu) eqn:Hsm; [| contradiction].
    simpl in Hcov. destruct Hcov as [Hlohi Hdiff].
    simpl. repeat split.
    + destruct lo_opt; unfold raw_lo in Hlo_ge; simpl; lia || exact I.
    + destruct hi_opt; unfold raw_hi in Hhi_le; simpl; lia || exact I.
    + apply cong_from_diff_zero with lo; assumption.
Qed.
