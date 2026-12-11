From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith IvalBackward IvalExtended IvalReduce.
Open Scope Z_scope.

(** Formal soundness predicates for the three operations with known Frama-C 34.0~beta bugs. *)

Definition sound_complement_under (f : Z -> Z -> itv -> or_bottom itv) : Prop :=
  forall lo hi t r,
    wf t ->
    f lo hi t = Value r ->
    forall x, gamma r x -> lo <= x <= hi /\ ~ gamma t x.

Definition sound_c_rem (f : itv -> itv -> or_bottom itv) : Prop :=
  forall t1 t2,
    wf t1 -> wf t2 ->
    forall x y, gamma t1 x -> gamma t2 y -> y <> 0 ->
    exists r, f t1 t2 = Value r /\ gamma r (Z.rem x y).

Definition sound_backward_mult_int_left (f : itv -> itv -> or_bottom (option itv)) : Prop :=
  forall right result,
    wf right -> wf result ->
    forall l r, gamma right r -> gamma result (l * r) ->
    match f right result with
    | Bottom => Logic.False
    | Value None => Logic.True
    | Value (Some t) => gamma t l
    end.

(** Confirm our fixed implementations satisfy the exact same predicates. *)

Theorem fixed_complement_under_satisfies_spec :
  sound_complement_under complement_under.
Proof. exact complement_under_sound. Qed.

Theorem fixed_c_rem_satisfies_spec :
  sound_c_rem c_rem.
Proof. exact c_rem_sound. Qed.

Theorem fixed_backward_mult_int_left_satisfies_spec :
  sound_backward_mult_int_left backward_mult_int_left.
Proof. exact backward_mult_int_left_sound. Qed.

(** 1. Frama-C 34.0~beta Int_interval.complement_under (unclamped bounds). *)

Definition buggy_complement_under (lo hi : Z) (t : itv) : or_bottom itv :=
  let mk_rng a b :=
    if Z.leb a b then Value (inject_range (Some a) (Some b)) else Bottom
  in
  match t.(min), t.(max) with
  | None, None => Bottom
  | Some b, None => mk_rng lo (b - 1)
  | None, Some e => mk_rng (e + 1) hi
  | Some b, Some e =>
    let delta_min := b - lo in
    let delta_max := hi - e in
    if Z.leb delta_min delta_max
    then mk_rng (e + 1) hi
    else mk_rng lo (b - 1)
  end.

Theorem refute_buggy_complement_under :
  ~ sound_complement_under buggy_complement_under.
Proof.
  intros Hsound.
  specialize (Hsound 0 5 (inject_range (Some 10) (Some 20))
                     (inject_range (Some 0) (Some 9))).
  assert (Hwf : wf (inject_range (Some 10) (Some 20))).
  { apply inject_range_wf. lia. }
  assert (Heq : buggy_complement_under 0 5 (inject_range (Some 10) (Some 20)) =
                Value (inject_range (Some 0) (Some 9))).
  { reflexivity. }
  assert (Hmem : gamma (inject_range (Some 0) (Some 9)) 6).
  { apply inject_range_sound. unfold bound_le, bound_ge. lia. }
  destruct (Hsound Hwf Heq 6 Hmem) as [Hbounds _].
  lia.
Qed.

(** 2. Frama-C 34.0~beta Int_interval.c_rem (checks only max2 = 0). *)

Definition buggy_c_rem (t1 t2 : itv) : or_bottom itv :=
  match t2.(min), t2.(max) with
  | None, _ | _, None => Value top
  | Some min2, Some max2 =>
    if Z.eqb max2 0 then Bottom
    else
      let is_neg := min_le_elt t1.(min) (-1) in
      let is_pos := max_ge_elt t1.(max) 1 in
      let max_x :=
        match t1.(min), t1.(max) with
        | Some mn, Some mx => Some (Z.max (Z.abs mn) (Z.abs mx))
        | _, _ => None
        end in
      let pos_rem := Z.max (Z.abs min2) (Z.abs max2) in
      let b0 := Z.pred pos_rem in
      let bound :=
        match max_x with
        | Some mx => Z.min b0 mx
        | None => b0
        end in
      let mn := if is_neg then Some (- bound) else Some 0 in
      let mx := if is_pos then Some bound else Some 0 in
      Value (inject_range mn mx)
  end.

Theorem refute_buggy_c_rem :
  ~ sound_c_rem buggy_c_rem.
Proof.
  intros Hsound.
  specialize (Hsound (inject_singleton 3)
                     (inject_range (Some (-5)) (Some 0))).
  assert (Hwf1 : wf (inject_singleton 3)) by apply inject_singleton_wf.
  assert (Hwf2 : wf (inject_range (Some (-5)) (Some 0))).
  { apply inject_range_wf. lia. }
  assert (Hx : gamma (inject_singleton 3) 3).
  { apply inject_singleton_sound. reflexivity. }
  assert (Hy : gamma (inject_range (Some (-5)) (Some 0)) (-2)).
  { apply inject_range_sound. unfold bound_le, bound_ge. lia. }
  destruct (Hsound Hwf1 Hwf2 3 (-2) Hx Hy ltac:(lia)) as [r [Hr _]].
  compute in Hr. discriminate.
Qed.

(** 3. Frama-C 34.0~beta Ival.backward_mult_int_left (passes 1 instead of -1 when right straddles 0). *)

Definition buggy_backward_mult_int_left (right result : itv) : or_bottom (option itv) :=
  match right.(min), right.(max) with
  | None, None => Value None
  | Some a, Some b =>
    if Z.gtb a b then Bottom
    else if Z.eqb a 0 && Z.eqb b 0 then
      if mem 0 result then Value None else Bottom
    else if Z.gtb a 0 then
      Value (Some (backward_mult_pos_left a (Some b) result))
    else if Z.geb a 0 then
      if mem 0 result then Value None
      else Value (Some (backward_mult_pos_left 1 (Some b) result))
    else if Z.ltb b 0 then
      Value (Some (backward_mult_neg_left (Some a) b result))
    else if Z.eqb b 0 then
      if mem 0 result then Value None
      else Value (Some (backward_mult_neg_left (Some a) (-1) result))
    else
      if mem 0 result then Value None
      else Value (Some (join
                          (backward_mult_pos_left 1 (Some b) result)
                          (backward_mult_neg_left (Some a) 1 result)))
  | Some a, None =>
    if Z.gtb a 0 then
      Value (Some (backward_mult_pos_left a None result))
    else if Z.geb a 0 then
      if mem 0 result then Value None
      else Value (Some (backward_mult_pos_left 1 None result))
    else
      if mem 0 result then Value None
      else Value (Some (join
                          (backward_mult_pos_left 1 None result)
                          (backward_mult_neg_left (Some a) 1 result)))
  | None, Some b =>
    if Z.ltb b 0 then
      Value (Some (backward_mult_neg_left None b result))
    else if Z.eqb b 0 then
      if mem 0 result then Value None
      else Value (Some (backward_mult_neg_left None (-1) result))
    else
      if mem 0 result then Value None
      else Value (Some (join
                          (backward_mult_pos_left 1 (Some b) result)
                          (backward_mult_neg_left None 1 result)))
  end.

Theorem refute_buggy_backward_mult_int_left :
  ~ sound_backward_mult_int_left buggy_backward_mult_int_left.
Proof.
  intros Hsound.
  specialize (Hsound (inject_range (Some (-2)) (Some 2))
                     (inject_singleton 4)).
  assert (Hwf1 : wf (inject_range (Some (-2)) (Some 2))).
  { apply inject_range_wf. lia. }
  assert (Hwf2 : wf (inject_singleton 4)) by apply inject_singleton_wf.
  assert (Hr : gamma (inject_range (Some (-2)) (Some 2)) (-2)).
  { apply inject_range_sound. unfold bound_le, bound_ge. lia. }
  assert (Hres : gamma (inject_singleton 4) ((-2) * (-2))).
  { apply inject_singleton_sound. lia. }
  specialize (Hsound Hwf1 Hwf2 (-2) (-2) Hr Hres).
  vm_compute in Hsound.
  destruct Hsound as [Hlo _].
  exact (Hlo eq_refl).
Qed.

(** 4. Frama-C 34.0~beta Int_interval.reduce_sign (inverted all_positives/all_negatives guards). *)

Definition sound_reduce_sign (f : itv -> bool -> or_bottom itv) : Prop :=
  forall t (b : bool) x,
    wf t ->
    ((gamma t x /\ (if b then x < 0 else 0 <= x)) <->
     match f t b with
     | Bottom => Logic.False
     | Value r => gamma r x
     end).

Theorem fixed_reduce_sign_satisfies_spec :
  sound_reduce_sign reduce_sign.
Proof. exact reduce_sign_exact. Qed.

Definition buggy_reduce_sign (t : itv) (b : bool) : or_bottom itv :=
  let r := t.(rem) in
  let m := t.(modu) in
  if b then
    if all_positives t then Value t
    else
      let mx := Some (round_down_to_r (-1) r m) in
      make_or_bottom t.(min) mx r m
  else
    if all_negatives t then Value t
    else
      let mn := Some (round_up_to_r 0 r m) in
      make_or_bottom mn t.(max) r m.

Theorem refute_buggy_reduce_sign :
  ~ sound_reduce_sign buggy_reduce_sign.
Proof.
  intros Hsound.
  set (t := inject_range (Some 1) (Some 10)).
  assert (Hwf : wf t) by (apply inject_range_wf; lia).
  specialize (Hsound t true 1 Hwf).
  assert (Heq : buggy_reduce_sign t true = Value t) by reflexivity.
  rewrite Heq in Hsound.
  assert (Hmem : gamma t 1) by (apply inject_range_sound; unfold bound_le, bound_ge; lia).
  destruct (proj2 Hsound Hmem) as [_ Hlt].
  lia.
Qed.

Theorem refute_buggy_reduce_sign_neg_false :
  ~ sound_reduce_sign buggy_reduce_sign.
Proof.
  intros Hsound.
  set (t := inject_range (Some (-10)) (Some (-1))).
  assert (Hwf : wf t) by (apply inject_range_wf; lia).
  specialize (Hsound t false (-1) Hwf).
  assert (Heq : buggy_reduce_sign t false = Value t) by reflexivity.
  rewrite Heq in Hsound.
  assert (Hmem : gamma t (-1)) by (apply inject_range_sound; unfold bound_le, bound_ge; lia).
  destruct (proj2 Hsound Hmem) as [_ Hge].
  lia.
Qed.

Theorem refute_buggy_reduce_sign_zero_false :
  ~ sound_reduce_sign buggy_reduce_sign.
Proof.
  intros Hsound.
  set (t := inject_range (Some (-10)) (Some 0)).
  assert (Hwf : wf t) by (apply inject_range_wf; lia).
  specialize (Hsound t false (-1) Hwf).
  assert (Heq : buggy_reduce_sign t false = Value t) by reflexivity.
  rewrite Heq in Hsound.
  assert (Hmem : gamma t (-1)) by (apply inject_range_sound; unfold bound_le, bound_ge; lia).
  destruct (proj2 Hsound Hmem) as [_ Hge].
  lia.
Qed.

Theorem refute_buggy_reduce_sign_expands :
  ~ (forall t (b : bool) r,
       wf t -> buggy_reduce_sign t b = Value r ->
       forall x, gamma r x -> gamma t x).
Proof.
  intros Hsub.
  set (t := inject_range (Some (-10)) (Some (-5))).
  set (r := inject_range (Some (-10)) (Some (-1))).
  assert (Hwf : wf t) by (apply inject_range_wf; lia).
  assert (Heq : buggy_reduce_sign t true = Value r) by reflexivity.
  assert (Hmem : gamma r (-1)) by (apply inject_range_sound; unfold bound_le, bound_ge; lia).
  specialize (Hsub t true r Hwf Heq (-1) Hmem).
  apply inject_range_sound in Hsub. unfold bound_le, bound_ge in Hsub. lia.
Qed.

(** 5. Frama-C 34.0~beta Int_interval.link (missing gap check between disjoint intervals). *)

Definition sound_link (f : itv -> itv -> itv) : Prop :=
  forall t1 t2,
    wf t1 -> wf t2 ->
    forall x, gamma (f t1 t2) x -> gamma t1 x \/ gamma t2 x.

Theorem fixed_link_satisfies_spec :
  sound_link link.
Proof. exact link_sound. Qed.

Definition buggy_link (t1 t2 : itv) : itv :=
  if Z.eqb t1.(rem) t2.(rem) && Z.eqb t1.(modu) t2.(modu) then
    mk_itv (min_min t1.(min) t2.(min)) (max_max t1.(max) t2.(max)) t1.(rem) t1.(modu)
  else t1.

Theorem refute_buggy_link :
  ~ sound_link buggy_link.
Proof.
  intros Hsound.
  set (t1 := inject_range (Some 0) (Some 10)).
  set (t2 := inject_range (Some 20) (Some 30)).
  assert (Hwf1 : wf t1) by (apply inject_range_wf; lia).
  assert (Hwf2 : wf t2) by (apply inject_range_wf; lia).
  assert (Hmem : gamma (buggy_link t1 t2) 15).
  { unfold buggy_link, t1, t2, inject_range, min_min, max_max; simpl.
    unfold gamma, bound_le, bound_ge; simpl.
    rewrite Z.mod_1_r. repeat split; lia. }
  destruct (Hsound t1 t2 Hwf1 Hwf2 15 Hmem) as [H1 | H2];
    apply inject_range_sound in H1 || apply inject_range_sound in H2;
    unfold bound_le, bound_ge in *; lia.
Qed.

(** 6. Frama-C 34.0~beta Int_interval.subdivide (produces inverted [max+1..max] on singletons). *)

Definition wf_subdivide_spec (f : itv -> option (itv * itv)) : Prop :=
  forall t t1 t2, wf t -> f t = Some (t1, t2) -> wf t1 /\ wf t2.

Theorem fixed_subdivide_satisfies_wf :
  wf_subdivide_spec subdivide.
Proof. exact subdivide_wf. Qed.

Definition buggy_subdivide (t : itv) : option (itv * itv) :=
  match t.(min), t.(max) with
  | Some mn, Some mx =>
    let mean := ediv_eucl (mn + mx) 2 in
    let succmean := mean + 1 in
    let r := t.(rem) in
    let m := t.(modu) in
    Some (mk_itv (Some mn) (Some (round_down_to_r mean r m)) r m,
          mk_itv (Some (round_up_to_r succmean r m)) (Some mx) r m)
  | _, _ => None
  end.

Theorem refute_buggy_subdivide :
  ~ wf_subdivide_spec buggy_subdivide.
Proof.
  intros Hwf_spec.
  set (t := inject_singleton 5).
  assert (Hwf : wf t) by apply inject_singleton_wf.
  assert (Heq : buggy_subdivide t =
                Some (inject_range (Some 5) (Some 5), inject_range (Some 6) (Some 5)))
    by reflexivity.
  destruct (Hwf_spec t _ _ Hwf Heq) as [_ [_ [_ [_ [_ Hord]]]]].
  simpl in Hord. lia.
Qed.
