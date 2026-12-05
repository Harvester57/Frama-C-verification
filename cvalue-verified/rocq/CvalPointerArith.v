From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith IvalBitwise IvalBackward.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalBackward.
From CvalueVerified Require Import CvalTypes CvalSpec CvalLattice.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** CvalPointerArith.v: Pointer and scalar arithmetic, bitwise/shift ops,     *)
(** integer casts preserving pointer offsets, and forward/backward            *)
(** comparisons and multiplication on Cvalue.V.                               *)
(** ========================================================================= *)

Local Arguments sorted_strict _ : simpl never.
Local Arguments bs_union _ _ : simpl never.
Local Arguments base_set_mem _ _ : simpl never.
Local Arguments cv_map_bases _ : simpl never.
Local Arguments map_lookup _ _ : simpl never.

(** ========================================================================= *)
(** Part 1: Helper map transformations and generic scalar lifters             *)
(** ========================================================================= *)

Definition cv_topify_pair (v1 v2 : cval) : cval :=
  cv_join default_small_cardinal (cv_topify_with_origin 0 v1) (cv_topify_with_origin 0 v2).

Lemma cv_topify_pair_wf : forall sc v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc (cv_topify_pair v1 v2).
Proof.
  intros sc v1 v2 H1 H2. unfold cv_topify_pair.
  destruct v1 as [bs1 o1 | [| p1 r1]], v2 as [bs2 o2 | [| p2 r2]];
    cbn [cv_topify_with_origin cv_join wf_cval] in *;
    try apply cv_bottom_wf; try exact H1; try exact H2;
    try (apply bs_union_wf; try exact H1; try exact H2; apply cv_map_bases_wf; tauto);
    try (destruct H1 as [Hs1 _]; apply cv_map_bases_wf; exact Hs1);
    try (destruct H2 as [Hs2 _]; apply cv_map_bases_wf; exact Hs2).
Qed.

Lemma cv_topify_pair_sound_int : forall v1 v2 c1 c2 z,
  gamma_cval v1 c1 -> gamma_cval v2 c2 ->
  gamma_cval (cv_topify_pair v1 v2) (CCInt z).
Proof.
  intros v1 v2 c1 c2 z H1 H2. unfold cv_topify_pair.
  destruct v1 as [bs1 o1 | [| p1 r1]], v2 as [bs2 o2 | [| p2 r2]];
    try (simpl; exact I);
    try (exfalso; exact (cv_bottom_sound c1 H1));
    try (exfalso; exact (cv_bottom_sound c2 H2)).
Qed.

Lemma cv_topify_pair_sound_ptr_l : forall sc v1 v2 b ofs c2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCPtr b ofs) -> gamma_cval v2 c2 ->
  forall ofs', gamma_cval (cv_topify_pair v1 v2) (CCPtr b ofs').
Proof.
  intros sc v1 v2 b ofs c2 H1 H2 Hg1 Hg2 ofs'. unfold cv_topify_pair.
  destruct v1 as [bs1 o1 | [| p1 r1]], v2 as [bs2 o2 | [| p2 r2]];
    try (exfalso; exact (cv_bottom_sound _ Hg1));
    try (exfalso; exact (cv_bottom_sound _ Hg2));
    cbn [cv_topify_with_origin cv_join gamma_cval wf_cval] in *.
  - destruct Hg1 as [Hb Hm]. split; [exact Hb |].
    rewrite bs_union_mem by assumption; left; exact Hm.
  - destruct H2 as [Hs2 _]. destruct Hg1 as [Hb Hm]. split; [exact Hb |].
    rewrite bs_union_mem by (try exact H1; apply cv_map_bases_wf; exact Hs2); left; exact Hm.
  - destruct H1 as [Hs1 _]. destruct Hg1 as [Hb Hlk].
    destruct (map_lookup b (p1 :: r1)) as [iv|] eqn:Ef; [| contradiction].
    split; [exact Hb |].
    rewrite bs_union_mem by (try exact H2; apply cv_map_bases_wf; exact Hs1).
    left. rewrite cv_map_bases_mem by exact Hs1. split; [exact Hb | exists iv; exact Ef].
  - destruct H1 as [Hs1 _], H2 as [Hs2 _]. destruct Hg1 as [Hb Hlk].
    destruct (map_lookup b (p1 :: r1)) as [iv|] eqn:Ef; [| contradiction].
    split; [exact Hb |].
    rewrite bs_union_mem by (apply cv_map_bases_wf; assumption).
    left. rewrite cv_map_bases_mem by exact Hs1. split; [exact Hb | exists iv; exact Ef].
Qed.

Lemma cv_topify_pair_sound_ptr_r : forall sc v1 v2 c1 b ofs,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 c1 -> gamma_cval v2 (CCPtr b ofs) ->
  forall ofs', gamma_cval (cv_topify_pair v1 v2) (CCPtr b ofs').
Proof.
  intros sc v1 v2 c1 b ofs H1 H2 Hg1 Hg2 ofs'. unfold cv_topify_pair.
  destruct v1 as [bs1 o1 | [| p1 r1]], v2 as [bs2 o2 | [| p2 r2]];
    try (exfalso; exact (cv_bottom_sound _ Hg1));
    try (exfalso; exact (cv_bottom_sound _ Hg2));
    cbn [cv_topify_with_origin cv_join gamma_cval wf_cval] in *.
  - destruct Hg2 as [Hb Hm]. split; [exact Hb |].
    rewrite bs_union_mem by assumption; right; exact Hm.
  - destruct H2 as [Hs2 _]. destruct Hg2 as [Hb Hlk].
    destruct (map_lookup b (p2 :: r2)) as [iv|] eqn:Ef; [| contradiction].
    split; [exact Hb |].
    rewrite bs_union_mem by (try exact H1; apply cv_map_bases_wf; exact Hs2).
    right. rewrite cv_map_bases_mem by exact Hs2. split; [exact Hb | exists iv; exact Ef].
  - destruct H1 as [Hs1 _]. destruct Hg2 as [Hb Hm]. split; [exact Hb |].
    rewrite bs_union_mem by (try exact H2; apply cv_map_bases_wf; exact Hs1); right; exact Hm.
  - destruct H1 as [Hs1 _], H2 as [Hs2 _]. destruct Hg2 as [Hb Hlk].
    destruct (map_lookup b (p2 :: r2)) as [iv|] eqn:Ef; [| contradiction].
    split; [exact Hb |].
    rewrite bs_union_mem by (apply cv_map_bases_wf; assumption).
    right. rewrite cv_map_bases_mem by exact Hs2. split; [exact Hb | exists iv; exact Ef].
Qed.

Definition cv_map_all_int_only (m : list (base_id * ival)) : bool :=
  forallb (fun kv => ival_is_int_only_b (snd kv)) m.

Definition cv_map_values (f : base_id -> ival -> ival) (m : list (base_id * ival))
  : list (base_id * ival) :=
  map (fun kv => (fst kv, f (fst kv) (snd kv))) m.

Lemma cv_map_values_keys : forall f m,
  map fst (cv_map_values f m) = map fst m.
Proof.
  intros f m. induction m as [| [k v] rest IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma cv_map_values_lookup : forall f m b,
  map_lookup b (cv_map_values f m) =
  match map_lookup b m with
  | Some iv => Some (f b iv)
  | None => None
  end.
Proof.
  intros f m b. induction m as [| [k v] rest IH].
  - reflexivity.
  - unfold cv_map_values; cbn [map fst snd].
    change (map_lookup b ((k, f k v) :: map (fun kv => (fst kv, f (fst kv) (snd kv))) rest))
      with (if Z.eqb k b then Some (f k v) else if Z.ltb b k then None else map_lookup b (cv_map_values f rest)).
    change (map_lookup b ((k, v) :: rest))
      with (if Z.eqb k b then Some v else if Z.ltb b k then None else map_lookup b rest).
    destruct (Z.eqb_spec k b) as [-> | Hne]; [reflexivity |].
    destruct (Z.ltb_spec b k); [reflexivity | exact IH].
Qed.

Lemma cv_map_values_Forall : forall sc f m,
  (forall k iv, wf_cval_entry sc (k, iv) -> wf_cval_entry sc (k, f k iv)) ->
  Forall (wf_cval_entry sc) m ->
  Forall (wf_cval_entry sc) (cv_map_values f m).
Proof.
  intros sc f m Hf Hm. induction Hm as [| [k iv] rest Hkv Hrest IH]; simpl.
  - constructor.
  - constructor; [apply Hf; exact Hkv | exact IH].
Qed.

(** Generic binary/unary scalar lifters on cval. *)

Definition cv_lift_binop_itv (f : IvalSpec.itv -> IvalSpec.itv -> IvalSpec.itv)
  (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else
    match v1, v2 with
    | CVMap [(b1, iv1)], CVMap [(b2, iv2)] =>
        if Z.eqb b1 base_null && Z.eqb b2 base_null &&
           ival_is_int_only_b iv1 && ival_is_int_only_b iv2
        then CVMap [(base_null, ITop (f (ival_to_itv_over iv1) (ival_to_itv_over iv2)))]
        else cv_topify_pair v1 v2
    | _, _ => cv_topify_pair v1 v2
    end.

Definition cv_lift_binop_itv_opt (f : IvalSpec.itv -> IvalSpec.itv -> IvalSpec.or_bottom IvalSpec.itv)
  (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else
    match v1, v2 with
    | CVMap [(b1, iv1)], CVMap [(b2, iv2)] =>
        if Z.eqb b1 base_null && Z.eqb b2 base_null &&
           ival_is_int_only_b iv1 && ival_is_int_only_b iv2
        then
          match f (ival_to_itv_over iv1) (ival_to_itv_over iv2) with
          | IvalSpec.Bottom => cv_bottom
          | IvalSpec.Value res => CVMap [(base_null, ITop res)]
          end
        else cv_topify_pair v1 v2
    | _, _ => cv_topify_pair v1 v2
    end.

Definition cv_lift_unop_itv (f : IvalSpec.itv -> IvalSpec.itv) (v : cval) : cval :=
  match v with
  | CVMap [] => cv_bottom
  | CVMap [(b, iv)] =>
      if Z.eqb b base_null && ival_is_int_only_b iv
      then CVMap [(base_null, ITop (f (ival_to_itv_over iv)))]
      else cv_topify_with_origin 0 v
  | _ => cv_topify_with_origin 0 v
  end.

Lemma cv_lift_binop_itv_wf : forall sc f v1 v2,
  (forall t1 t2, IvalSpec.wf t1 -> IvalSpec.wf t2 -> IvalSpec.wf (f t1 t2)) ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_lift_binop_itv f v1 v2).
Proof.
  intros sc f v1 v2 Hf H1 H2. unfold cv_lift_binop_itv.
  destruct (cv_is_bottom v1 || cv_is_bottom v2); [apply cv_bottom_wf |].
  destruct v1 as [bs1 o1 | [| [b1 iv1] [| p1 r1]]]; try (apply cv_topify_pair_wf; assumption).
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; try (apply cv_topify_pair_wf; assumption).
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null &&
            ival_is_int_only_b iv1 && ival_is_int_only_b iv2);
    [| apply cv_topify_pair_wf; assumption].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst.
  inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
  constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
  split; [lia | split; [| split; [exact I | intro; lia]]].
  apply Hf; apply (ival_to_itv_over_wf sc); assumption.
Qed.

Lemma cv_lift_binop_itv_sound_int : forall sc f op v1 v2 z1 z2,
  (forall t1 t2, IvalSpec.wf t1 -> IvalSpec.wf t2 ->
     forall x y, IvalSpec.gamma t1 x -> IvalSpec.gamma t2 y -> IvalSpec.gamma (f t1 t2) (op x y)) ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_lift_binop_itv f v1 v2) (CCInt (op z1 z2)).
Proof.
  intros sc f op v1 v2 z1 z2 Hf H1 H2 Hg1 Hg2. unfold cv_lift_binop_itv.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct v1 as [bs1 o1 | [| [b1 iv1] [| p1 r1]]]; try (eapply cv_topify_pair_sound_int; eauto).
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; try (eapply cv_topify_pair_sound_int; eauto).
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null &&
            ival_is_int_only_b iv1 && ival_is_int_only_b iv2) eqn:Hc;
    [| eapply cv_topify_pair_sound_int; eauto].
  rewrite !andb_true_iff, !Z.eqb_eq in Hc. destruct Hc as [[[-> ->] _] _].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst.
  inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  cbn [gamma_cval] in *. unfold map_lookup in *; simpl in *.
  apply Hf; try (apply (ival_to_itv_over_wf sc); assumption);
    apply (ival_to_itv_over_sound sc); assumption.
Qed.

Lemma cv_lift_binop_itv_opt_wf : forall sc f v1 v2,
  (forall t1 t2 r, IvalSpec.wf t1 -> IvalSpec.wf t2 -> f t1 t2 = IvalSpec.Value r -> IvalSpec.wf r) ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_lift_binop_itv_opt f v1 v2).
Proof.
  intros sc f v1 v2 Hf H1 H2. unfold cv_lift_binop_itv_opt.
  destruct (cv_is_bottom v1 || cv_is_bottom v2); [apply cv_bottom_wf |].
  destruct v1 as [bs1 o1 | [| [b1 iv1] [| p1 r1]]]; try (apply cv_topify_pair_wf; assumption).
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; try (apply cv_topify_pair_wf; assumption).
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null &&
            ival_is_int_only_b iv1 && ival_is_int_only_b iv2);
    [| apply cv_topify_pair_wf; assumption].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst.
  inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  destruct (f (ival_to_itv_over iv1) (ival_to_itv_over iv2)) as [| res] eqn:Ef.
  - apply cv_bottom_wf.
  - cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
    constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [| split; [exact I | intro; lia]]].
    eapply Hf; [apply (ival_to_itv_over_wf sc); exact Hw1 | apply (ival_to_itv_over_wf sc); exact Hw2 | exact Ef].
Qed.

Lemma cv_lift_binop_itv_opt_sound_int : forall sc f op (P : Z -> Z -> Prop) v1 v2 z1 z2,
  (forall t1 t2, IvalSpec.wf t1 -> IvalSpec.wf t2 ->
     forall x y, IvalSpec.gamma t1 x -> IvalSpec.gamma t2 y -> P x y ->
     exists r, f t1 t2 = IvalSpec.Value r /\ IvalSpec.gamma r (op x y)) ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  P z1 z2 ->
  gamma_cval (cv_lift_binop_itv_opt f v1 v2) (CCInt (op z1 z2)).
Proof.
  intros sc f op P v1 v2 z1 z2 Hf H1 H2 Hg1 Hg2 HP. unfold cv_lift_binop_itv_opt.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct v1 as [bs1 o1 | [| [b1 iv1] [| p1 r1]]]; try (eapply cv_topify_pair_sound_int; eauto).
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; try (eapply cv_topify_pair_sound_int; eauto).
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null &&
            ival_is_int_only_b iv1 && ival_is_int_only_b iv2) eqn:Hc;
    [| eapply cv_topify_pair_sound_int; eauto].
  rewrite !andb_true_iff, !Z.eqb_eq in Hc. destruct Hc as [[[-> ->] _] _].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst.
  inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  cbn [gamma_cval] in *. unfold map_lookup in *; simpl in *.
  destruct (Hf (ival_to_itv_over iv1) (ival_to_itv_over iv2)
               (ival_to_itv_over_wf sc iv1 Hw1) (ival_to_itv_over_wf sc iv2 Hw2)
               z1 z2
               (ival_to_itv_over_sound sc iv1 z1 Hw1 Hg1)
               (ival_to_itv_over_sound sc iv2 z2 Hw2 Hg2) HP) as [res [Ef Hres]].
  rewrite Ef. exact Hres.
Qed.

Lemma cv_lift_unop_itv_wf : forall sc f v,
  (forall t, IvalSpec.wf t -> IvalSpec.wf (f t)) ->
  wf_cval sc v ->
  wf_cval sc (cv_lift_unop_itv f v).
Proof.
  intros sc f v Hf Hwf. unfold cv_lift_unop_itv.
  destruct v as [bs o | [| [b iv] [| p r]]]; try (apply cv_topify_with_origin_wf; exact Hwf).
  - apply cv_bottom_wf.
  - destruct (Z.eqb b base_null && ival_is_int_only_b iv); [| apply cv_topify_with_origin_wf; exact Hwf].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hw & _ & _). simpl in Hw.
    cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
    constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [| split; [exact I | intro; lia]]].
    apply Hf; apply (ival_to_itv_over_wf sc); exact Hw.
Qed.

Lemma cv_lift_unop_itv_sound_int : forall sc f op v z,
  (forall t, IvalSpec.wf t -> forall x, IvalSpec.gamma t x -> IvalSpec.gamma (f t) (op x)) ->
  wf_cval sc v ->
  gamma_cval v (CCInt z) ->
  gamma_cval (cv_lift_unop_itv f v) (CCInt (op z)).
Proof.
  intros sc f op v z Hf Hwf Hgam. unfold cv_lift_unop_itv.
  destruct v as [bs o | [| [b iv] [| p r]]]; try (simpl; exact I).
  - exfalso; exact (cv_bottom_sound _ Hgam).
  - destruct (Z.eqb b base_null && ival_is_int_only_b iv) eqn:Hc; [| simpl; exact I].
    rewrite andb_true_iff, Z.eqb_eq in Hc. destruct Hc as [-> _].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    destruct Hkv as (_ & Hw & _ & _). simpl in Hw.
    cbn [gamma_cval] in *. unfold map_lookup in *; simpl in *.
    apply Hf; [apply (ival_to_itv_over_wf sc); exact Hw | apply (ival_to_itv_over_sound sc); assumption].
Qed.

(** ========================================================================= *)
(** Part 2: Pointer addition, subtraction, and integer-to-integer cast        *)
(** ========================================================================= *)

Definition cv_add_untyped (factor : Z) (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else
    match v1, v2 with
    | CVMap m1, CVMap m2 =>
        match m2 with
        | [(b2, iv2)] =>
            if Z.eqb b2 base_null && ival_is_int_only_b iv2 && cv_map_all_int_only m1 then
              let delta := IvalArith.scale factor (ival_to_itv_over iv2) in
              CVMap (cv_map_values (fun _ iv1 => ITop (IvalArith.add (ival_to_itv_over iv1) delta)) m1)
            else
              match m1 with
              | [(b1, iv1)] =>
                  if Z.eqb b1 base_null && Z.eqb factor 1 &&
                     ival_is_int_only_b iv1 && ival_is_int_only_b iv2 then
                    CVMap [(b2, ITop (IvalArith.add (ival_to_itv_over iv1) (ival_to_itv_over iv2)))]
                  else cv_topify_pair v1 v2
              | _ => cv_topify_pair v1 v2
              end
        | _ =>
            match m1 with
            | [(b1, iv1)] =>
                if Z.eqb b1 base_null && Z.eqb factor 1 &&
                   ival_is_int_only_b iv1 && cv_map_all_int_only m2 then
                  let t1 := ival_to_itv_over iv1 in
                  CVMap (cv_map_values (fun _ iv2 => ITop (IvalArith.add t1 (ival_to_itv_over iv2))) m2)
                else cv_topify_pair v1 v2
            | _ => cv_topify_pair v1 v2
            end
        end
    | _, _ => cv_topify_pair v1 v2
    end.

Definition cv_sub_untyped_pointwise (factor : Z) (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else if Z.eqb factor 0 then cv_topify_pair v1 v2
  else
    match v1, v2 with
    | CVMap [(b1, iv1)], CVMap [(b2, iv2)] =>
        if ival_is_int_only_b iv1 && ival_is_int_only_b iv2 then
          if Z.eqb b1 b2 then
            let diff := IvalArith.sub (ival_to_itv_over iv1) (ival_to_itv_over iv2) in
            if Z.eqb factor 1 then CVMap [(base_null, ITop diff)]
            else
              match IvalArith.div diff (IvalSpec.inject_singleton factor) with
              | IvalSpec.Bottom => cv_bottom
              | IvalSpec.Value res => CVMap [(base_null, ITop res)]
              end
          else if Z.eqb b2 base_null then
            let delta := IvalArith.scale factor (ival_to_itv_over iv2) in
            CVMap [(b1, ITop (IvalArith.sub (ival_to_itv_over iv1) delta))]
          else cv_topify_pair v1 v2
        else cv_topify_pair v1 v2
    | _, _ => cv_topify_pair v1 v2
    end.

Definition cv_cast_int_to_int (size : Z) (signed : bool) (v : cval) : cval :=
  if Z.leb size 0 then cv_topify_with_origin 0 v
  else
    match v with
    | CVTop bs org => CVTop bs org
    | CVMap m =>
        CVMap (cv_map_values
                 (fun k iv =>
                    if Z.eqb k base_null then
                      ITop (IvalArith.cast size signed (ival_to_itv_over iv))
                    else iv) m)
    end.

Theorem cv_add_untyped_wf : forall sc factor v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_add_untyped factor v1 v2).
Proof.
  intros sc factor v1 v2 H1 H2. unfold cv_add_untyped.
  destruct (cv_is_bottom v1) eqn:Hb1; [apply cv_bottom_wf |].
  destruct (cv_is_bottom v2) eqn:Hb2; [simpl; apply cv_bottom_wf |].
  simpl.
  destruct v1 as [bs1 o1 | [| [b1 iv1] r1]]; simpl in Hb1; try discriminate; try (apply cv_topify_pair_wf; assumption).
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; simpl in Hb2; try discriminate; try (apply cv_topify_pair_wf; assumption).
  - destruct (Z.eqb b2 base_null && ival_is_int_only_b iv2 && cv_map_all_int_only ((b1, iv1) :: r1)).
    + destruct H1 as [Hs1 Hf1], H2 as [_ Hf2].
      inversion Hf2 as [| ? ? Hkv2 _]; subst.
      destruct Hkv2 as (_ & Hw2 & _ & _). simpl in Hw2.
      cbn [wf_cval]. split.
      * rewrite cv_map_values_keys. exact Hs1.
      * apply cv_map_values_Forall; [| exact Hf1].
        intros k iv (Hk & Hw & _ & _). simpl in *.
        unfold wf_cval_entry; simpl.
        split; [exact Hk | split; [| split; [exact I | intro; exact I]]].
        apply IvalArith.add_wf; [apply (ival_to_itv_over_wf sc); exact Hw |].
        apply IvalArith.scale_wf; apply (ival_to_itv_over_wf sc); exact Hw2.
    + destruct r1 as [| p1 r1']; [| apply cv_topify_pair_wf; assumption].
      destruct (Z.eqb b1 base_null && Z.eqb factor 1 &&
                ival_is_int_only_b iv1 && ival_is_int_only_b iv2);
        [| apply cv_topify_pair_wf; assumption].
      destruct H1 as [_ Hf1], H2 as [_ Hf2].
      inversion Hf1 as [| ? ? Hkv1 _]; subst.
      inversion Hf2 as [| ? ? Hkv2 _]; subst.
      destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (Hpos2 & Hw2 & _ & _). simpl in *.
      cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
      constructor; [| constructor]. unfold wf_cval_entry; simpl.
      split; [exact Hpos2 | split; [| split; [exact I | intro; exact I]]].
      apply IvalArith.add_wf; apply (ival_to_itv_over_wf sc); assumption.
  - destruct r1 as [| p1 r1']; [| apply cv_topify_pair_wf; assumption].
    destruct (Z.eqb b1 base_null && Z.eqb factor 1 &&
              ival_is_int_only_b iv1 && cv_map_all_int_only ((b2, iv2) :: p2 :: r2));
      [| apply cv_topify_pair_wf; assumption].
    destruct H1 as [_ Hf1], H2 as [Hs2 Hf2].
    inversion Hf1 as [| ? ? Hkv1 _]; subst.
    destruct Hkv1 as (_ & Hw1 & _ & _). simpl in Hw1.
    cbn [wf_cval]. split.
    + rewrite cv_map_values_keys. exact Hs2.
    + apply cv_map_values_Forall; [| exact Hf2].
      intros k iv (Hk & Hw & _ & _). simpl in *.
      unfold wf_cval_entry; simpl.
      split; [exact Hk | split; [| split; [exact I | intro; exact I]]].
      apply IvalArith.add_wf; apply (ival_to_itv_over_wf sc); assumption.
Qed.

Theorem cv_add_untyped_sound_int : forall sc factor v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_add_untyped factor v1 v2) (CCInt (z1 + factor * z2)).
Proof.
  intros sc factor v1 v2 z1 z2 H1 H2 Hg1 Hg2. unfold cv_add_untyped.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct v1 as [bs1 o1 | [| [b1 iv1] r1]]; simpl in Hb1; try discriminate; try (eapply cv_topify_pair_sound_int; eauto).
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; simpl in Hb2; try discriminate; try (eapply cv_topify_pair_sound_int; eauto).
  - destruct (Z.eqb b2 base_null && ival_is_int_only_b iv2 && cv_map_all_int_only ((b1, iv1) :: r1)) eqn:Hc.
    + rewrite !andb_true_iff, Z.eqb_eq in Hc. destruct Hc as [[-> _] _].
      destruct H1 as [Hs1 Hf1], H2 as [_ Hf2].
      inversion Hf2 as [| ? ? Hkv2 _]; subst.
      destruct Hkv2 as (_ & Hw2 & _ & _). simpl in Hw2.
      cbn [gamma_cval] in *. rewrite cv_map_values_lookup.
      destruct (map_lookup base_null ((b1, iv1) :: r1)) as [iv1'|] eqn:Hlk1; [| contradiction].
      apply map_lookup_In in Hlk1; [| exact Hs1].
      rewrite Forall_forall in Hf1.
      pose proof (Hf1 _ Hlk1) as (_ & Hw1 & _ & _). simpl in Hw1.
      unfold map_lookup in Hg2; simpl in Hg2.
      apply IvalArith.add_sound.
      * apply (ival_to_itv_over_wf sc); exact Hw1.
      * apply IvalArith.scale_wf; apply (ival_to_itv_over_wf sc); exact Hw2.
      * apply (ival_to_itv_over_sound sc); assumption.
      * apply IvalArith.scale_sound; [apply (ival_to_itv_over_wf sc); exact Hw2 | apply (ival_to_itv_over_sound sc); assumption].
    + destruct r1 as [| p1 r1']; [| eapply cv_topify_pair_sound_int; eauto].
      destruct (Z.eqb b1 base_null && Z.eqb factor 1 &&
                ival_is_int_only_b iv1 && ival_is_int_only_b iv2) eqn:Hc2;
        [| eapply cv_topify_pair_sound_int; eauto].
      rewrite !andb_true_iff, !Z.eqb_eq in Hc2. destruct Hc2 as [[[-> ->] _] _].
      destruct H1 as [_ Hf1], H2 as [_ Hf2].
      inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
      destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
      cbn [gamma_cval] in *. unfold map_lookup in *.
      rewrite Z.eqb_refl in Hg1.
      destruct (Z.eqb_spec b2 base_null) as [-> | Hne];
        [try rewrite Z.eqb_refl in * | destruct (Z.ltb_spec base_null b2); contradiction].
      replace (z1 + 1 * z2) with (z1 + z2) by lia.
      apply IvalArith.add_sound;
        try (apply (ival_to_itv_over_wf sc); assumption);
        apply (ival_to_itv_over_sound sc); assumption.
  - destruct r1 as [| p1 r1']; [| eapply cv_topify_pair_sound_int; eauto].
    destruct (Z.eqb b1 base_null && Z.eqb factor 1 &&
              ival_is_int_only_b iv1 && cv_map_all_int_only ((b2, iv2) :: p2 :: r2)) eqn:Hc;
      [| eapply cv_topify_pair_sound_int; eauto].
    rewrite !andb_true_iff, !Z.eqb_eq in Hc. destruct Hc as [[[-> ->] _] _].
    destruct H1 as [_ Hf1], H2 as [Hs2 Hf2].
    inversion Hf1 as [| ? ? Hkv1 _]; subst.
    destruct Hkv1 as (_ & Hw1 & _ & _). simpl in Hw1.
    cbn [gamma_cval] in *. rewrite cv_map_values_lookup.
    destruct (map_lookup base_null ((b2, iv2) :: p2 :: r2)) as [iv2'|] eqn:Hlk2; [| contradiction].
    apply map_lookup_In in Hlk2; [| exact Hs2].
    rewrite Forall_forall in Hf2.
    pose proof (Hf2 _ Hlk2) as (_ & Hw2 & _ & _). simpl in Hw2.
    unfold map_lookup in Hg1; simpl in Hg1.
    replace (z1 + 1 * z2) with (z1 + z2) by lia.
    apply IvalArith.add_sound;
      try (apply (ival_to_itv_over_wf sc); assumption);
      apply (ival_to_itv_over_sound sc); assumption.
Qed.

Theorem cv_add_untyped_sound_ptr_int : forall sc factor v1 v2 b ofs z,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCPtr b ofs) -> gamma_cval v2 (CCInt z) ->
  gamma_cval (cv_add_untyped factor v1 v2) (CCPtr b (ofs + factor * z)).
Proof.
  intros sc factor v1 v2 b ofs z H1 H2 Hg1 Hg2. unfold cv_add_untyped.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct v1 as [bs1 o1 | [| [b1 iv1] r1]]; simpl in Hb1; try discriminate; try (eapply cv_topify_pair_sound_ptr_l; eauto).
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; simpl in Hb2; try discriminate; try (eapply cv_topify_pair_sound_ptr_l; eauto).
  - destruct (Z.eqb b2 base_null && ival_is_int_only_b iv2 && cv_map_all_int_only ((b1, iv1) :: r1)) eqn:Hc.
    + rewrite !andb_true_iff, Z.eqb_eq in Hc. destruct Hc as [[-> _] _].
      destruct H1 as [Hs1 Hf1], H2 as [_ Hf2].
      inversion Hf2 as [| ? ? Hkv2 _]; subst.
      destruct Hkv2 as (_ & Hw2 & _ & _). simpl in Hw2.
      cbn [gamma_cval] in *. destruct Hg1 as [Hb Hlk1].
      split; [exact Hb |]. rewrite cv_map_values_lookup.
      destruct (map_lookup b ((b1, iv1) :: r1)) as [iv1'|] eqn:Ef; [| contradiction].
      apply map_lookup_In in Ef; [| exact Hs1].
      rewrite Forall_forall in Hf1.
      pose proof (Hf1 _ Ef) as (_ & Hw1 & _ & _). simpl in Hw1.
      unfold map_lookup in Hg2; simpl in Hg2.
      apply IvalArith.add_sound.
      * apply (ival_to_itv_over_wf sc); exact Hw1.
      * apply IvalArith.scale_wf; apply (ival_to_itv_over_wf sc); exact Hw2.
      * apply (ival_to_itv_over_sound sc); assumption.
      * apply IvalArith.scale_sound; [apply (ival_to_itv_over_wf sc); exact Hw2 | apply (ival_to_itv_over_sound sc); assumption].
    + destruct r1 as [| p1 r1']; [| eapply cv_topify_pair_sound_ptr_l; eauto].
      destruct (Z.eqb b1 base_null && Z.eqb factor 1 &&
                ival_is_int_only_b iv1 && ival_is_int_only_b iv2) eqn:Hc2;
        [| eapply cv_topify_pair_sound_ptr_l; eauto].
      rewrite !andb_true_iff, !Z.eqb_eq in Hc2. destruct Hc2 as [[[-> _] _] _].
      cbn [gamma_cval] in Hg1. destruct Hg1 as [Hb Hlk1].
      unfold map_lookup, base_null in Hlk1. destruct b; [lia | contradiction | lia].
  - destruct r1 as [| p1 r1']; [| eapply cv_topify_pair_sound_ptr_l; eauto].
    destruct (Z.eqb b1 base_null && Z.eqb factor 1 &&
              ival_is_int_only_b iv1 && cv_map_all_int_only ((b2, iv2) :: p2 :: r2)) eqn:Hc;
      [| eapply cv_topify_pair_sound_ptr_l; eauto].
    rewrite !andb_true_iff, !Z.eqb_eq in Hc. destruct Hc as [[[-> _] _] _].
    cbn [gamma_cval] in Hg1. destruct Hg1 as [Hb Hlk1].
    unfold map_lookup, base_null in Hlk1. destruct b; [lia | contradiction | lia].
Qed.

Theorem cv_add_untyped_sound_int_ptr : forall sc v1 v2 z b ofs,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z) -> gamma_cval v2 (CCPtr b ofs) ->
  gamma_cval (cv_add_untyped 1 v1 v2) (CCPtr b (z + ofs)).
Proof.
  intros sc v1 v2 z b ofs H1 H2 Hg1 Hg2. unfold cv_add_untyped.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct v1 as [bs1 o1 | [| [b1 iv1] r1]]; simpl in Hb1; try discriminate; try (eapply cv_topify_pair_sound_ptr_r; eauto).
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; simpl in Hb2; try discriminate; try (eapply cv_topify_pair_sound_ptr_r; eauto).
  - destruct (Z.eqb b2 base_null && ival_is_int_only_b iv2 && cv_map_all_int_only ((b1, iv1) :: r1)) eqn:Hc.
    + rewrite !andb_true_iff, Z.eqb_eq in Hc. destruct Hc as [[-> _] _].
      cbn [gamma_cval] in Hg2. destruct Hg2 as [Hb Hlk2].
      unfold map_lookup, base_null in Hlk2. destruct b; [lia | contradiction | lia].
    + destruct r1 as [| p1 r1']; [| eapply cv_topify_pair_sound_ptr_r; eauto].
      destruct (Z.eqb b1 base_null && true &&
                ival_is_int_only_b iv1 && ival_is_int_only_b iv2) eqn:Hc2;
        [| eapply cv_topify_pair_sound_ptr_r; eauto].
      rewrite !andb_true_iff, Z.eqb_eq in Hc2. destruct Hc2 as [[[-> _] _] _].
      destruct H1 as [_ Hf1], H2 as [_ Hf2].
      inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
      destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
      cbn [gamma_cval] in *. destruct Hg2 as [Hb Hlk2].
      split; [exact Hb |]. unfold map_lookup in *.
      rewrite Z.eqb_refl in Hg1.
      destruct (Z.eqb_spec b2 b) as [-> | Hne];
        [try rewrite Z.eqb_refl in * | destruct (Z.ltb b b2); contradiction].
      apply IvalArith.add_sound;
        try (apply (ival_to_itv_over_wf sc); assumption);
        apply (ival_to_itv_over_sound sc); assumption.
  - destruct r1 as [| p1 r1']; [| eapply cv_topify_pair_sound_ptr_r; eauto].
    destruct (Z.eqb b1 base_null && true &&
              ival_is_int_only_b iv1 && cv_map_all_int_only ((b2, iv2) :: p2 :: r2)) eqn:Hc;
      [| eapply cv_topify_pair_sound_ptr_r; eauto].
    rewrite !andb_true_iff, Z.eqb_eq in Hc. destruct Hc as [[[-> _] _] _].
    destruct H1 as [_ Hf1], H2 as [Hs2 Hf2].
    inversion Hf1 as [| ? ? Hkv1 _]; subst.
    destruct Hkv1 as (_ & Hw1 & _ & _). simpl in Hw1.
    cbn [gamma_cval] in *. destruct Hg2 as [Hb Hlk2].
    split; [exact Hb |]. rewrite cv_map_values_lookup.
    destruct (map_lookup b ((b2, iv2) :: p2 :: r2)) as [iv2'|] eqn:Ef; [| contradiction].
    apply map_lookup_In in Ef; [| exact Hs2].
    rewrite Forall_forall in Hf2.
    pose proof (Hf2 _ Ef) as (_ & Hw2 & _ & _). simpl in Hw2.
    unfold map_lookup in Hg1; simpl in Hg1.
    apply IvalArith.add_sound;
      try (apply (ival_to_itv_over_wf sc); assumption);
      apply (ival_to_itv_over_sound sc); assumption.
Qed.

Theorem cv_sub_untyped_pointwise_wf : forall sc factor v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_sub_untyped_pointwise factor v1 v2).
Proof.
  intros sc factor v1 v2 H1 H2. unfold cv_sub_untyped_pointwise.
  destruct (cv_is_bottom v1 || cv_is_bottom v2); [apply cv_bottom_wf |].
  destruct (Z.eqb factor 0); [apply cv_topify_pair_wf; assumption |].
  destruct v1 as [bs1 o1 | [| [b1 iv1] [| p1 r1]]]; try (apply cv_topify_pair_wf; assumption).
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; try (apply cv_topify_pair_wf; assumption).
  destruct (ival_is_int_only_b iv1 && ival_is_int_only_b iv2); [| apply cv_topify_pair_wf; assumption].
  pose proof H1 as [_ Hf1]. pose proof H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst.
  inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (Hb1 & Hw1 & _ & _), Hkv2 as (Hb2 & Hw2 & _ & _). simpl in *.
  destruct (Z.eqb b1 b2).
  - destruct (Z.eqb factor 1).
    + cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
      constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
      split; [lia | split; [| split; [exact I | intro; lia]]].
      apply IvalArith.sub_wf; apply (ival_to_itv_over_wf sc); assumption.
    + destruct (IvalArith.div (IvalArith.sub (ival_to_itv_over iv1) (ival_to_itv_over iv2))
                              (IvalSpec.inject_singleton factor)) as [| res] eqn:Ediv.
      * apply cv_bottom_wf.
      * cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
        constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
        split; [lia | split; [| split; [exact I | intro; lia]]].
        eapply IvalArith.div_wf; exact Ediv.
  - destruct (Z.eqb b2 base_null); [| apply cv_topify_pair_wf; assumption].
    cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
    constructor; [| constructor]. unfold wf_cval_entry; simpl.
    split; [exact Hb1 | split; [| split; [exact I | intro; exact I]]].
    apply IvalArith.sub_wf; [apply (ival_to_itv_over_wf sc); exact Hw1 |].
    apply IvalArith.scale_wf; apply (ival_to_itv_over_wf sc); exact Hw2.
Qed.

Theorem cv_sub_untyped_pointwise_sound_same_ptr : forall sc factor v1 v2 b o1 o2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  factor <> 0 ->
  gamma_cval v1 (CCPtr b o1) -> gamma_cval v2 (CCPtr b o2) ->
  gamma_cval (cv_sub_untyped_pointwise factor v1 v2) (CCInt (Z.quot (o1 - o2) factor)).
Proof.
  intros sc factor v1 v2 b o1 o2 H1 H2 Hfac Hg1 Hg2. unfold cv_sub_untyped_pointwise.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl. destruct (Z.eqb_spec factor 0); [lia |].
  destruct v1 as [bs1 org1 | [| [b1 iv1] [| p1 r1]]]; try (eapply cv_topify_pair_sound_int; eauto).
  destruct v2 as [bs2 org2 | [| [b2 iv2] [| p2 r2]]]; try (eapply cv_topify_pair_sound_int; eauto).
  destruct (ival_is_int_only_b iv1 && ival_is_int_only_b iv2); [| eapply cv_topify_pair_sound_int; eauto].
  cbn [gamma_cval] in Hg1, Hg2. destruct Hg1 as [Hb Hlk1], Hg2 as [_ Hlk2].
  unfold map_lookup in Hlk1, Hlk2.
  destruct (Z.eqb_spec b1 b) as [-> |]; [| destruct (Z.ltb b b1); contradiction].
  destruct (Z.eqb_spec b2 b) as [-> |]; [| destruct (Z.ltb b b2); contradiction].
  rewrite Z.eqb_refl.
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  assert (Hdiff_wf : IvalSpec.wf (IvalArith.sub (ival_to_itv_over iv1) (ival_to_itv_over iv2)))
    by (apply IvalArith.sub_wf; apply (ival_to_itv_over_wf sc); assumption).
  assert (Hdiff_g : IvalSpec.gamma (IvalArith.sub (ival_to_itv_over iv1) (ival_to_itv_over iv2)) (o1 - o2))
    by (apply IvalArith.sub_sound; try (apply (ival_to_itv_over_wf sc); assumption);
        apply (ival_to_itv_over_sound sc); assumption).
  destruct (Z.eqb_spec factor 1) as [-> | Hnf1].
  - rewrite Z.quot_1_r. cbn [gamma_cval]. unfold map_lookup; simpl. exact Hdiff_g.
  - destruct (IvalArith.div_sound _ (IvalSpec.inject_singleton factor) Hdiff_wf
                (IvalSpec.inject_singleton_wf factor) (o1 - o2) factor Hdiff_g
                (proj2 (IvalSpec.inject_singleton_sound factor factor) eq_refl) Hfac)
      as [res [Ediv Hres]].
    rewrite Ediv. cbn [gamma_cval]. unfold map_lookup; simpl. exact Hres.
Qed.

Theorem cv_sub_untyped_pointwise_sound_int : forall sc factor v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  factor <> 0 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_sub_untyped_pointwise factor v1 v2) (CCInt (Z.quot (z1 - z2) factor)).
Proof.
  intros sc factor v1 v2 z1 z2 H1 H2 Hfac Hg1 Hg2. unfold cv_sub_untyped_pointwise.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl. destruct (Z.eqb_spec factor 0); [lia |].
  destruct v1 as [bs1 org1 | [| [b1 iv1] [| p1 r1]]]; try (eapply cv_topify_pair_sound_int; eauto).
  destruct v2 as [bs2 org2 | [| [b2 iv2] [| p2 r2]]]; try (eapply cv_topify_pair_sound_int; eauto).
  destruct (ival_is_int_only_b iv1 && ival_is_int_only_b iv2); [| eapply cv_topify_pair_sound_int; eauto].
  cbn [gamma_cval] in Hg1, Hg2. unfold map_lookup in Hg1, Hg2.
  destruct (Z.eqb_spec b1 base_null) as [-> |]; [| destruct (Z.ltb base_null b1); contradiction].
  destruct (Z.eqb_spec b2 base_null) as [-> |]; [| destruct (Z.ltb base_null b2); contradiction].
  rewrite Z.eqb_refl.
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  assert (Hdiff_wf : IvalSpec.wf (IvalArith.sub (ival_to_itv_over iv1) (ival_to_itv_over iv2)))
    by (apply IvalArith.sub_wf; apply (ival_to_itv_over_wf sc); assumption).
  assert (Hdiff_g : IvalSpec.gamma (IvalArith.sub (ival_to_itv_over iv1) (ival_to_itv_over iv2)) (z1 - z2))
    by (apply IvalArith.sub_sound; try (apply (ival_to_itv_over_wf sc); assumption);
        apply (ival_to_itv_over_sound sc); assumption).
  destruct (Z.eqb_spec factor 1) as [-> | Hnf1].
  - rewrite Z.quot_1_r. cbn [gamma_cval]. unfold map_lookup; simpl. exact Hdiff_g.
  - destruct (IvalArith.div_sound _ (IvalSpec.inject_singleton factor) Hdiff_wf
                (IvalSpec.inject_singleton_wf factor) (z1 - z2) factor Hdiff_g
                (proj2 (IvalSpec.inject_singleton_sound factor factor) eq_refl) Hfac)
      as [res [Ediv Hres]].
    rewrite Ediv. cbn [gamma_cval]. unfold map_lookup; simpl. exact Hres.
Qed.

Theorem cv_sub_untyped_pointwise_sound_ptr_int : forall sc factor v1 v2 b o1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  factor <> 0 ->
  gamma_cval v1 (CCPtr b o1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_sub_untyped_pointwise factor v1 v2) (CCPtr b (o1 - factor * z2)).
Proof.
  intros sc factor v1 v2 b o1 z2 H1 H2 Hfac Hg1 Hg2. unfold cv_sub_untyped_pointwise.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl. destruct (Z.eqb_spec factor 0); [lia |].
  destruct v1 as [bs1 org1 | [| [b1 iv1] [| p1 r1]]]; try (eapply cv_topify_pair_sound_ptr_l; eauto).
  destruct v2 as [bs2 org2 | [| [b2 iv2] [| p2 r2]]]; try (eapply cv_topify_pair_sound_ptr_l; eauto).
  destruct (ival_is_int_only_b iv1 && ival_is_int_only_b iv2); [| eapply cv_topify_pair_sound_ptr_l; eauto].
  cbn [gamma_cval] in Hg1, Hg2. destruct Hg1 as [Hb Hlk1].
  unfold map_lookup in Hlk1, Hg2.
  destruct (Z.eqb_spec b1 b) as [-> |]; [| destruct (Z.ltb b b1); contradiction].
  destruct (Z.eqb_spec b2 base_null) as [-> |]; [| destruct (Z.ltb base_null b2); contradiction].
  destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia |].
  try rewrite Z.eqb_refl.
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  cbn [gamma_cval]. split; [exact Hb |]. unfold map_lookup. rewrite Z.eqb_refl.
  apply IvalArith.sub_sound.
  - apply (ival_to_itv_over_wf sc); exact Hw1.
  - apply IvalArith.scale_wf; apply (ival_to_itv_over_wf sc); exact Hw2.
  - apply (ival_to_itv_over_sound sc); assumption.
  - apply IvalArith.scale_sound; [apply (ival_to_itv_over_wf sc); exact Hw2 | apply (ival_to_itv_over_sound sc); assumption].
Qed.

Theorem cv_cast_int_to_int_wf : forall sc size signed v,
  wf_cval sc v ->
  wf_cval sc (cv_cast_int_to_int size signed v).
Proof.
  intros sc size signed v Hwf. unfold cv_cast_int_to_int.
  destruct (Z.leb_spec size 0) as [Hle | Hpos]; [apply cv_topify_with_origin_wf; exact Hwf |].
  destruct v as [bs org | m]; [exact Hwf |].
  destruct Hwf as [Hsort Hfor]. cbn [wf_cval]. split.
  - rewrite cv_map_values_keys. exact Hsort.
  - apply cv_map_values_Forall; [| exact Hfor].
    intros k iv Hkv. destruct (Z.eqb_spec k base_null) as [-> | Hne]; [| exact Hkv].
    destruct Hkv as (_ & Hw & _ & _). simpl in Hw.
    unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [| split; [exact I | intro; lia]]].
    apply IvalArith.cast_wf; [lia | apply (ival_to_itv_over_wf sc); exact Hw].
Qed.

Theorem cv_cast_int_to_int_sound_int : forall sc size signed v z,
  wf_cval sc v ->
  1 <= size ->
  gamma_cval v (CCInt z) ->
  gamma_cval (cv_cast_int_to_int size signed v) (CCInt (IvalSpec.z_cast size signed z)).
Proof.
  intros sc size signed v z Hwf Hsz Hgam. unfold cv_cast_int_to_int.
  destruct (Z.leb_spec size 0); [lia |].
  destruct v as [bs org | m]; [simpl; exact I |].
  destruct Hwf as [Hsort Hfor]. cbn [gamma_cval] in *.
  rewrite cv_map_values_lookup.
  destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
  rewrite Z.eqb_refl.
  apply map_lookup_In in Hlk; [| exact Hsort].
  rewrite Forall_forall in Hfor. pose proof (Hfor _ Hlk) as (_ & Hw & _ & _). simpl in Hw.
  apply IvalArith.cast_sound; [exact Hsz | apply (ival_to_itv_over_wf sc); exact Hw | apply (ival_to_itv_over_sound sc); assumption].
Qed.

Theorem cv_cast_int_to_int_sound_ptr : forall sc size signed v b ofs,
  wf_cval sc v ->
  1 <= size ->
  gamma_cval v (CCPtr b ofs) ->
  gamma_cval (cv_cast_int_to_int size signed v) (CCPtr b ofs).
Proof.
  intros sc size signed v b ofs Hwf Hsz Hgam. unfold cv_cast_int_to_int.
  destruct (Z.leb_spec size 0); [lia |].
  destruct v as [bs org | m]; [exact Hgam |].
  cbn [gamma_cval] in *. destruct Hgam as [Hb Hlk].
  split; [exact Hb |]. rewrite cv_map_values_lookup.
  destruct (map_lookup b m) as [iv|]; [| contradiction].
  destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | exact Hlk].
Qed.

(** ========================================================================= *)
(** Part 3: Scalar arithmetic, shifts, and bitwise ops lifted to cval         *)
(** ========================================================================= *)

Definition cv_mul : cval -> cval -> cval := cv_lift_binop_itv IvalArith.mul.
Definition cv_div : cval -> cval -> cval := cv_lift_binop_itv_opt IvalArith.div.
Definition cv_c_rem : cval -> cval -> cval := cv_lift_binop_itv_opt IvalArith.c_rem.
Definition cv_shift_left : cval -> cval -> cval := cv_lift_binop_itv_opt IvalBitwise.shift_left.
Definition cv_shift_right : cval -> cval -> cval := cv_lift_binop_itv_opt IvalBitwise.shift_right.
Definition cv_bitwise_and : cval -> cval -> cval := cv_lift_binop_itv IvalBitwise.bitwise_and.
Definition cv_bitwise_or : cval -> cval -> cval := cv_lift_binop_itv IvalBitwise.bitwise_or.
Definition cv_bitwise_xor : cval -> cval -> cval := cv_lift_binop_itv IvalBitwise.bitwise_xor.
Definition cv_bitwise_not : cval -> cval := cv_lift_unop_itv IvalBitwise.bitwise_signed_not.

Theorem cv_mul_wf : forall sc v1 v2, wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc (cv_mul v1 v2).
Proof. intros sc v1 v2. apply cv_lift_binop_itv_wf, IvalArith.mul_wf. Qed.

Theorem cv_mul_sound_int : forall sc v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_mul v1 v2) (CCInt (z1 * z2)).
Proof. intros sc v1 v2 z1 z2. apply (cv_lift_binop_itv_sound_int sc _ Z.mul), IvalArith.mul_sound. Qed.

Theorem cv_div_wf : forall sc v1 v2, wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc (cv_div v1 v2).
Proof. intros sc v1 v2. apply cv_lift_binop_itv_opt_wf; intros t1 t2 r _ _; apply IvalArith.div_wf. Qed.

Theorem cv_div_sound_int : forall sc v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) -> z2 <> 0 ->
  gamma_cval (cv_div v1 v2) (CCInt (Z.quot z1 z2)).
Proof. intros sc v1 v2 z1 z2. apply (cv_lift_binop_itv_opt_sound_int sc _ Z.quot (fun _ y => y <> 0)), IvalArith.div_sound. Qed.

Theorem cv_c_rem_wf : forall sc v1 v2, wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc (cv_c_rem v1 v2).
Proof. intros sc v1 v2. apply cv_lift_binop_itv_opt_wf; intros t1 t2 r _ _; apply IvalArith.c_rem_wf. Qed.

Theorem cv_c_rem_sound_int : forall sc v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) -> z2 <> 0 ->
  gamma_cval (cv_c_rem v1 v2) (CCInt (Z.rem z1 z2)).
Proof. intros sc v1 v2 z1 z2. apply (cv_lift_binop_itv_opt_sound_int sc _ Z.rem (fun _ y => y <> 0)), IvalArith.c_rem_sound. Qed.

Theorem cv_shift_left_wf : forall sc v1 v2, wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc (cv_shift_left v1 v2).
Proof. intros sc v1 v2. apply cv_lift_binop_itv_opt_wf, IvalBitwise.shift_left_wf. Qed.

Theorem cv_shift_left_sound_int : forall sc v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) -> 0 <= z2 ->
  gamma_cval (cv_shift_left v1 v2) (CCInt (Z.shiftl z1 z2)).
Proof. intros sc v1 v2 z1 z2. apply (cv_lift_binop_itv_opt_sound_int sc _ Z.shiftl (fun _ y => 0 <= y)), IvalBitwise.shift_left_sound. Qed.

Theorem cv_shift_right_wf : forall sc v1 v2, wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc (cv_shift_right v1 v2).
Proof. intros sc v1 v2. apply cv_lift_binop_itv_opt_wf, IvalBitwise.shift_right_wf. Qed.

Theorem cv_shift_right_sound_int : forall sc v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) -> 0 <= z2 ->
  gamma_cval (cv_shift_right v1 v2) (CCInt (Z.shiftr z1 z2)).
Proof. intros sc v1 v2 z1 z2. apply (cv_lift_binop_itv_opt_sound_int sc _ Z.shiftr (fun _ y => 0 <= y)), IvalBitwise.shift_right_sound. Qed.

Theorem cv_bitwise_and_wf : forall sc v1 v2, wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc (cv_bitwise_and v1 v2).
Proof. intros sc v1 v2. apply cv_lift_binop_itv_wf, IvalBitwise.bitwise_and_wf. Qed.

Theorem cv_bitwise_and_sound_int : forall sc v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_bitwise_and v1 v2) (CCInt (Z.land z1 z2)).
Proof. intros sc v1 v2 z1 z2. apply (cv_lift_binop_itv_sound_int sc _ Z.land), IvalBitwise.bitwise_and_sound. Qed.

Theorem cv_bitwise_or_wf : forall sc v1 v2, wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc (cv_bitwise_or v1 v2).
Proof. intros sc v1 v2. apply cv_lift_binop_itv_wf, IvalBitwise.bitwise_or_wf. Qed.

Theorem cv_bitwise_or_sound_int : forall sc v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_bitwise_or v1 v2) (CCInt (Z.lor z1 z2)).
Proof. intros sc v1 v2 z1 z2. apply (cv_lift_binop_itv_sound_int sc _ Z.lor), IvalBitwise.bitwise_or_sound. Qed.

Theorem cv_bitwise_xor_wf : forall sc v1 v2, wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc (cv_bitwise_xor v1 v2).
Proof. intros sc v1 v2. apply cv_lift_binop_itv_wf, IvalBitwise.bitwise_xor_wf. Qed.

Theorem cv_bitwise_xor_sound_int : forall sc v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_bitwise_xor v1 v2) (CCInt (Z.lxor z1 z2)).
Proof. intros sc v1 v2 z1 z2. apply (cv_lift_binop_itv_sound_int sc _ Z.lxor), IvalBitwise.bitwise_xor_sound. Qed.

Theorem cv_bitwise_not_wf : forall sc v, wf_cval sc v -> wf_cval sc (cv_bitwise_not v).
Proof. intros sc v. apply cv_lift_unop_itv_wf, IvalBitwise.bitwise_signed_not_wf. Qed.

Theorem cv_bitwise_not_sound_int : forall sc v z,
  wf_cval sc v ->
  gamma_cval v (CCInt z) ->
  gamma_cval (cv_bitwise_not v) (CCInt (Z.lnot z)).
Proof. intros sc v z. apply (cv_lift_unop_itv_sound_int sc _ Z.lnot), IvalBitwise.bitwise_signed_not_sound. Qed.

(** ========================================================================= *)
(** Part 4: Forward/backward integer & float comparisons and backward mult    *)
(** ========================================================================= *)

Definition cv_forward_comp_int (op : crel) (v1 v2 : cval) : ctruth :=
  match v1, v2 with
  | CVMap [(b1, iv1)], CVMap [(b2, iv2)] =>
      if Z.eqb b1 base_null && Z.eqb b2 base_null &&
         ival_is_int_only_b iv1 && ival_is_int_only_b iv2
      then ctruth_of_ival (IvalBackward.forward_comp (crel_to_ival op)
                                                     (ival_to_itv_over iv1)
                                                     (ival_to_itv_over iv2))
      else CTUnknown
  | _, _ => CTUnknown
  end.

Definition cv_backward_comp_int_left (op : crel) (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else
    match v1, v2 with
    | CVMap [(b1, iv1)], CVMap [(b2, iv2)] =>
        if Z.eqb b1 base_null && Z.eqb b2 base_null &&
           ival_is_int_only_b iv1 && ival_is_int_only_b iv2
        then
          match IvalBackward.backward_comp_left (crel_to_ival op)
                                                (ival_to_itv_over iv1)
                                                (ival_to_itv_over iv2) with
          | IvalSpec.Bottom => cv_bottom
          | IvalSpec.Value res => CVMap [(base_null, ITop res)]
          end
        else v1
    | _, _ => v1
    end.

Definition cv_backward_comp_float32_left_true (op : crel) (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else
    match v1, v2 with
    | CVMap [(b1, IFloat32 fv1)], CVMap [(b2, IFloat32 fv2)] =>
        if Z.eqb b1 base_null && Z.eqb b2 base_null then
          match FvalBackward.backward_comp_left_true 24 128 f32_prec_gt_1 f32_prec_lt_emax
                  (crel_to_fval op) fv1 fv2 with
          | FvalSpec.Bottom => cv_bottom
          | FvalSpec.Value fv => CVMap [(base_null, IFloat32 fv)]
          end
        else v1
    | _, _ => v1
    end.

Definition cv_backward_comp_float32_left_false (op : crel) (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else
    match v1, v2 with
    | CVMap [(b1, IFloat32 fv1)], CVMap [(b2, IFloat32 fv2)] =>
        if Z.eqb b1 base_null && Z.eqb b2 base_null then
          match FvalBackward.backward_comp_left_false 24 128 f32_prec_gt_1 f32_prec_lt_emax
                  (crel_to_fval op) fv1 fv2 with
          | FvalSpec.Bottom => cv_bottom
          | FvalSpec.Value fv => CVMap [(base_null, IFloat32 fv)]
          end
        else v1
    | _, _ => v1
    end.

Definition cv_backward_comp_float64_left_true (op : crel) (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else
    match v1, v2 with
    | CVMap [(b1, IFloat64 fv1)], CVMap [(b2, IFloat64 fv2)] =>
        if Z.eqb b1 base_null && Z.eqb b2 base_null then
          match FvalBackward.backward_comp_left_true 53 1024 f64_prec_gt_1 f64_prec_lt_emax
                  (crel_to_fval op) fv1 fv2 with
          | FvalSpec.Bottom => cv_bottom
          | FvalSpec.Value fv => CVMap [(base_null, IFloat64 fv)]
          end
        else v1
    | _, _ => v1
    end.

Definition cv_backward_comp_float64_left_false (op : crel) (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else
    match v1, v2 with
    | CVMap [(b1, IFloat64 fv1)], CVMap [(b2, IFloat64 fv2)] =>
        if Z.eqb b1 base_null && Z.eqb b2 base_null then
          match FvalBackward.backward_comp_left_false 53 1024 f64_prec_gt_1 f64_prec_lt_emax
                  (crel_to_fval op) fv1 fv2 with
          | FvalSpec.Bottom => cv_bottom
          | FvalSpec.Value fv => CVMap [(base_null, IFloat64 fv)]
          end
        else v1
    | _, _ => v1
    end.

Definition cv_backward_mult_int_left (right result : cval) : cval_or_bottom (option cval) :=
  if cv_is_bottom right || cv_is_bottom result then CVBot
  else
    match right, result with
    | CVMap [(b1, iv1)], CVMap [(b2, iv2)] =>
        if Z.eqb b1 base_null && Z.eqb b2 base_null &&
           ival_is_int_only_b iv1 && ival_is_int_only_b iv2
        then
          match IvalBackward.backward_mult_int_left (ival_to_itv_over iv1)
                                                    (ival_to_itv_over iv2) with
          | IvalSpec.Bottom => CVBot
          | IvalSpec.Value None => CVVal None
          | IvalSpec.Value (Some t) => CVVal (Some (CVMap [(base_null, ITop t)]))
          end
        else CVVal None
    | _, _ => CVVal None
    end.

Theorem cv_forward_comp_int_sound : forall sc op v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  match cv_forward_comp_int op v1 v2 with
  | CTTrue => eval_crel op z1 z2
  | CTFalse => ~ eval_crel op z1 z2
  | CTUnknown => Logic.True
  end.
Proof.
  intros sc op v1 v2 z1 z2 H1 H2 Hg1 Hg2. unfold cv_forward_comp_int.
  destruct v1 as [bs1 o1 | [| [b1 iv1] [| p1 r1]]]; try exact I.
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; try exact I.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null &&
            ival_is_int_only_b iv1 && ival_is_int_only_b iv2) eqn:Hc; [| exact I].
  rewrite !andb_true_iff, !Z.eqb_eq in Hc. destruct Hc as [[[-> ->] _] _].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  cbn [gamma_cval] in Hg1, Hg2. unfold map_lookup in Hg1, Hg2; simpl in Hg1, Hg2.
  pose proof (IvalBackward.forward_comp_sound (crel_to_ival op)
                (ival_to_itv_over iv1) (ival_to_itv_over iv2)
                (ival_to_itv_over_wf sc iv1 Hw1) (ival_to_itv_over_wf sc iv2 Hw2)
                z1 z2
                (ival_to_itv_over_sound sc iv1 z1 Hw1 Hg1)
                (ival_to_itv_over_sound sc iv2 z2 Hw2 Hg2)) as [Ht Hf].
  destruct (IvalBackward.forward_comp (crel_to_ival op) (ival_to_itv_over iv1) (ival_to_itv_over iv2));
    simpl; [apply Ht; reflexivity | apply Hf; reflexivity | exact I].
Qed.

Theorem cv_backward_comp_int_left_wf : forall sc op v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_backward_comp_int_left op v1 v2).
Proof.
  intros sc op v1 v2 H1 H2. unfold cv_backward_comp_int_left.
  destruct (cv_is_bottom v1 || cv_is_bottom v2); [apply cv_bottom_wf |].
  destruct v1 as [bs1 o1 | [| [b1 iv1] [| p1 r1]]]; try exact H1.
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; try exact H1.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null &&
            ival_is_int_only_b iv1 && ival_is_int_only_b iv2); [| exact H1].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  destruct (IvalBackward.backward_comp_left (crel_to_ival op) (ival_to_itv_over iv1) (ival_to_itv_over iv2))
    as [| res] eqn:E.
  - apply cv_bottom_wf.
  - cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
    constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [| split; [exact I | intro; lia]]].
    eapply IvalBackward.backward_comp_left_wf;
      [apply (ival_to_itv_over_wf sc); exact Hw1 | apply (ival_to_itv_over_wf sc); exact Hw2 | exact E].
Qed.

Theorem cv_backward_comp_int_left_sound : forall sc op v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  eval_crel op z1 z2 ->
  gamma_cval (cv_backward_comp_int_left op v1 v2) (CCInt z1).
Proof.
  intros sc op v1 v2 z1 z2 H1 H2 Hg1 Hg2 Hrel. unfold cv_backward_comp_int_left.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct v1 as [bs1 o1 | [| [b1 iv1] [| p1 r1]]]; try exact Hg1.
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; try exact Hg1.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null &&
            ival_is_int_only_b iv1 && ival_is_int_only_b iv2) eqn:Hc; [| exact Hg1].
  rewrite !andb_true_iff, !Z.eqb_eq in Hc. destruct Hc as [[[-> ->] _] _].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  cbn [gamma_cval] in *. unfold map_lookup in *; simpl in *.
  destruct (IvalBackward.backward_comp_left_sound (crel_to_ival op)
              (ival_to_itv_over iv1) (ival_to_itv_over iv2)
              (ival_to_itv_over_wf sc iv1 Hw1) (ival_to_itv_over_wf sc iv2 Hw2)
              z1 z2
              (ival_to_itv_over_sound sc iv1 z1 Hw1 Hg1)
              (ival_to_itv_over_sound sc iv2 z2 Hw2 Hg2) Hrel) as [res [E Hres]].
  rewrite E. exact Hres.
Qed.

Theorem cv_backward_comp_float32_left_true_wf : forall sc op v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_backward_comp_float32_left_true op v1 v2).
Proof.
  intros sc op v1 v2 H1 H2. unfold cv_backward_comp_float32_left_true.
  destruct (cv_is_bottom v1 || cv_is_bottom v2); [apply cv_bottom_wf |].
  destruct v1 as [bs1 o1 | [| [b1 [s1 | fv1 | fv1 | it1]] [| p1 r1]]]; try exact H1.
  destruct v2 as [bs2 o2 | [| [b2 [s2 | fv2 | fv2 | it2]] [| p2 r2]]]; try exact H1.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null); [| exact H1].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  destruct (FvalBackward.backward_comp_left_true 24 128 f32_prec_gt_1 f32_prec_lt_emax
              (crel_to_fval op) fv1 fv2) as [| fv] eqn:E.
  - apply cv_bottom_wf.
  - cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
    constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [| split; [exact I | intro; lia]]].
    eapply FvalBackward.backward_comp_left_true_wf; [exact Hw1 | exact Hw2 | exact E].
Qed.

Theorem cv_backward_comp_float32_left_true_sound : forall sc op v1 v2 f1 f2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCFloat32 f1) -> gamma_cval v2 (CCFloat32 f2) ->
  flt_rel_eval 24 128 (crel_to_fval op) f1 f2 = true ->
  gamma_cval (cv_backward_comp_float32_left_true op v1 v2) (CCFloat32 f1).
Proof.
  intros sc op v1 v2 f1 f2 H1 H2 Hg1 Hg2 Hrel. unfold cv_backward_comp_float32_left_true.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct v1 as [bs1 o1 | [| [b1 [s1 | fv1 | fv1 | it1]] [| p1 r1]]]; try exact Hg1.
  destruct v2 as [bs2 o2 | [| [b2 [s2 | fv2 | fv2 | it2]] [| p2 r2]]]; try exact Hg1.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null) eqn:Hc; [| exact Hg1].
  rewrite andb_true_iff, !Z.eqb_eq in Hc. destruct Hc as [-> ->].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  cbn [gamma_cval] in *. unfold map_lookup in *; simpl in *.
  destruct (FvalBackward.backward_comp_left_true_sound 24 128 f32_prec_gt_1 f32_prec_lt_emax
              (crel_to_fval op) fv1 fv2 f1 f2 Hw1 Hw2 Hg1 Hg2 Hrel) as [fv' [E Hfv']].
  rewrite E. exact Hfv'.
Qed.

Theorem cv_backward_comp_float32_left_false_wf : forall sc op v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_backward_comp_float32_left_false op v1 v2).
Proof.
  intros sc op v1 v2 H1 H2. unfold cv_backward_comp_float32_left_false.
  destruct (cv_is_bottom v1 || cv_is_bottom v2); [apply cv_bottom_wf |].
  destruct v1 as [bs1 o1 | [| [b1 [s1 | fv1 | fv1 | it1]] [| p1 r1]]]; try exact H1.
  destruct v2 as [bs2 o2 | [| [b2 [s2 | fv2 | fv2 | it2]] [| p2 r2]]]; try exact H1.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null); [| exact H1].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  destruct (FvalBackward.backward_comp_left_false 24 128 f32_prec_gt_1 f32_prec_lt_emax
              (crel_to_fval op) fv1 fv2) as [| fv] eqn:E.
  - apply cv_bottom_wf.
  - cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
    constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [| split; [exact I | intro; lia]]].
    eapply FvalBackward.backward_comp_left_false_wf; [exact Hw1 | exact Hw2 | exact E].
Qed.

Theorem cv_backward_comp_float32_left_false_sound : forall sc op v1 v2 f1 f2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCFloat32 f1) -> gamma_cval v2 (CCFloat32 f2) ->
  flt_rel_eval 24 128 (crel_to_fval op) f1 f2 = false ->
  gamma_cval (cv_backward_comp_float32_left_false op v1 v2) (CCFloat32 f1).
Proof.
  intros sc op v1 v2 f1 f2 H1 H2 Hg1 Hg2 Hrel. unfold cv_backward_comp_float32_left_false.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct v1 as [bs1 o1 | [| [b1 [s1 | fv1 | fv1 | it1]] [| p1 r1]]]; try exact Hg1.
  destruct v2 as [bs2 o2 | [| [b2 [s2 | fv2 | fv2 | it2]] [| p2 r2]]]; try exact Hg1.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null) eqn:Hc; [| exact Hg1].
  rewrite andb_true_iff, !Z.eqb_eq in Hc. destruct Hc as [-> ->].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  cbn [gamma_cval] in *. unfold map_lookup in *; simpl in *.
  destruct (FvalBackward.backward_comp_left_false_sound 24 128 f32_prec_gt_1 f32_prec_lt_emax
              (crel_to_fval op) fv1 fv2 f1 f2 Hw1 Hw2 Hg1 Hg2 Hrel) as [fv' [E Hfv']].
  rewrite E. exact Hfv'.
Qed.

Theorem cv_backward_comp_float64_left_true_wf : forall sc op v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_backward_comp_float64_left_true op v1 v2).
Proof.
  intros sc op v1 v2 H1 H2. unfold cv_backward_comp_float64_left_true.
  destruct (cv_is_bottom v1 || cv_is_bottom v2); [apply cv_bottom_wf |].
  destruct v1 as [bs1 o1 | [| [b1 [s1 | fv1 | fv1 | it1]] [| p1 r1]]]; try exact H1.
  destruct v2 as [bs2 o2 | [| [b2 [s2 | fv2 | fv2 | it2]] [| p2 r2]]]; try exact H1.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null); [| exact H1].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  destruct (FvalBackward.backward_comp_left_true 53 1024 f64_prec_gt_1 f64_prec_lt_emax
              (crel_to_fval op) fv1 fv2) as [| fv] eqn:E.
  - apply cv_bottom_wf.
  - cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
    constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [| split; [exact I | intro; lia]]].
    eapply FvalBackward.backward_comp_left_true_wf; [exact Hw1 | exact Hw2 | exact E].
Qed.

Theorem cv_backward_comp_float64_left_true_sound : forall sc op v1 v2 f1 f2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCFloat64 f1) -> gamma_cval v2 (CCFloat64 f2) ->
  flt_rel_eval 53 1024 (crel_to_fval op) f1 f2 = true ->
  gamma_cval (cv_backward_comp_float64_left_true op v1 v2) (CCFloat64 f1).
Proof.
  intros sc op v1 v2 f1 f2 H1 H2 Hg1 Hg2 Hrel. unfold cv_backward_comp_float64_left_true.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct v1 as [bs1 o1 | [| [b1 [s1 | fv1 | fv1 | it1]] [| p1 r1]]]; try exact Hg1.
  destruct v2 as [bs2 o2 | [| [b2 [s2 | fv2 | fv2 | it2]] [| p2 r2]]]; try exact Hg1.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null) eqn:Hc; [| exact Hg1].
  rewrite andb_true_iff, !Z.eqb_eq in Hc. destruct Hc as [-> ->].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  cbn [gamma_cval] in *. unfold map_lookup in *; simpl in *.
  destruct (FvalBackward.backward_comp_left_true_sound 53 1024 f64_prec_gt_1 f64_prec_lt_emax
              (crel_to_fval op) fv1 fv2 f1 f2 Hw1 Hw2 Hg1 Hg2 Hrel) as [fv' [E Hfv']].
  rewrite E. exact Hfv'.
Qed.

Theorem cv_backward_comp_float64_left_false_wf : forall sc op v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (cv_backward_comp_float64_left_false op v1 v2).
Proof.
  intros sc op v1 v2 H1 H2. unfold cv_backward_comp_float64_left_false.
  destruct (cv_is_bottom v1 || cv_is_bottom v2); [apply cv_bottom_wf |].
  destruct v1 as [bs1 o1 | [| [b1 [s1 | fv1 | fv1 | it1]] [| p1 r1]]]; try exact H1.
  destruct v2 as [bs2 o2 | [| [b2 [s2 | fv2 | fv2 | it2]] [| p2 r2]]]; try exact H1.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null); [| exact H1].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  destruct (FvalBackward.backward_comp_left_false 53 1024 f64_prec_gt_1 f64_prec_lt_emax
              (crel_to_fval op) fv1 fv2) as [| fv] eqn:E.
  - apply cv_bottom_wf.
  - cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
    constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
    split; [lia | split; [| split; [exact I | intro; lia]]].
    eapply FvalBackward.backward_comp_left_false_wf; [exact Hw1 | exact Hw2 | exact E].
Qed.

Theorem cv_backward_comp_float64_left_false_sound : forall sc op v1 v2 f1 f2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCFloat64 f1) -> gamma_cval v2 (CCFloat64 f2) ->
  flt_rel_eval 53 1024 (crel_to_fval op) f1 f2 = false ->
  gamma_cval (cv_backward_comp_float64_left_false op v1 v2) (CCFloat64 f1).
Proof.
  intros sc op v1 v2 f1 f2 H1 H2 Hg1 Hg2 Hrel. unfold cv_backward_comp_float64_left_false.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct v1 as [bs1 o1 | [| [b1 [s1 | fv1 | fv1 | it1]] [| p1 r1]]]; try exact Hg1.
  destruct v2 as [bs2 o2 | [| [b2 [s2 | fv2 | fv2 | it2]] [| p2 r2]]]; try exact Hg1.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null) eqn:Hc; [| exact Hg1].
  rewrite andb_true_iff, !Z.eqb_eq in Hc. destruct Hc as [-> ->].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  cbn [gamma_cval] in *. unfold map_lookup in *; simpl in *.
  destruct (FvalBackward.backward_comp_left_false_sound 53 1024 f64_prec_gt_1 f64_prec_lt_emax
              (crel_to_fval op) fv1 fv2 f1 f2 Hw1 Hw2 Hg1 Hg2 Hrel) as [fv' [E Hfv']].
  rewrite E. exact Hfv'.
Qed.

Theorem cv_backward_mult_int_left_wf : forall sc right result cv,
  wf_cval sc right -> wf_cval sc result ->
  cv_backward_mult_int_left right result = CVVal (Some cv) ->
  wf_cval sc cv.
Proof.
  intros sc right result cv H1 H2 Heq. unfold cv_backward_mult_int_left in Heq.
  destruct (cv_is_bottom right || cv_is_bottom result); [discriminate |].
  destruct right as [bs1 o1 | [| [b1 iv1] [| p1 r1]]]; try discriminate.
  destruct result as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; try discriminate.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null &&
            ival_is_int_only_b iv1 && ival_is_int_only_b iv2); [| discriminate].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  destruct (IvalBackward.backward_mult_int_left (ival_to_itv_over iv1) (ival_to_itv_over iv2))
    as [| [t|]] eqn:E; try discriminate.
  inversion Heq; subst cv.
  cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
  constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
  split; [lia | split; [| split; [exact I | intro; lia]]].
  eapply IvalBackward.backward_mult_int_left_wf;
    [apply (ival_to_itv_over_wf sc); exact Hw1 | apply (ival_to_itv_over_wf sc); exact Hw2 | exact E].
Qed.

Theorem cv_backward_mult_int_left_sound : forall sc right result zl zr,
  wf_cval sc right -> wf_cval sc result ->
  gamma_cval right (CCInt zr) -> gamma_cval result (CCInt (zl * zr)) ->
  match cv_backward_mult_int_left right result with
  | CVBot => Logic.False
  | CVVal None => Logic.True
  | CVVal (Some cv) => gamma_cval cv (CCInt zl)
  end.
Proof.
  intros sc right result zl zr H1 H2 Hgr Hgres. unfold cv_backward_mult_int_left.
  destruct (cv_is_bottom right) eqn:Hb1; [exfalso; eapply cv_is_bottom_sound; eauto |].
  destruct (cv_is_bottom result) eqn:Hb2; [exfalso; eapply cv_is_bottom_sound; eauto |].
  simpl.
  destruct right as [bs1 o1 | [| [b1 iv1] [| p1 r1]]]; try exact I.
  destruct result as [bs2 o2 | [| [b2 iv2] [| p2 r2]]]; try exact I.
  destruct (Z.eqb b1 base_null && Z.eqb b2 base_null &&
            ival_is_int_only_b iv1 && ival_is_int_only_b iv2) eqn:Hc; [| exact I].
  rewrite !andb_true_iff, !Z.eqb_eq in Hc. destruct Hc as [[[-> ->] _] _].
  destruct H1 as [_ Hf1], H2 as [_ Hf2].
  inversion Hf1 as [| ? ? Hkv1 _]; subst. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv1 as (_ & Hw1 & _ & _), Hkv2 as (_ & Hw2 & _ & _). simpl in Hw1, Hw2.
  cbn [gamma_cval] in Hgr, Hgres. unfold map_lookup in Hgr, Hgres; simpl in Hgr, Hgres.
  pose proof (IvalBackward.backward_mult_int_left_sound
                (ival_to_itv_over iv1) (ival_to_itv_over iv2)
                (ival_to_itv_over_wf sc iv1 Hw1) (ival_to_itv_over_wf sc iv2 Hw2)
                zl zr
                (ival_to_itv_over_sound sc iv1 zr Hw1 Hgr)
                (ival_to_itv_over_sound sc iv2 (zl * zr) Hw2 Hgres)) as Hbm.
  destruct (IvalBackward.backward_mult_int_left (ival_to_itv_over iv1) (ival_to_itv_over iv2))
    as [| [t|]]; [exact Hbm | cbn [gamma_cval]; unfold map_lookup; simpl; exact Hbm | exact I].
Qed.
