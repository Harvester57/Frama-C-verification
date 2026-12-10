(** * EvaGapOffsmValue: Offsm_value Abstract Value and Cvalue x Offsm_value
      Mutual Product Reduction (Area 1b).

    Formalizes [plugins/eva/src/values/offsm_value.ml] (offsetmap-as-value
    representation, lattice [join]/[narrow]/[is_included], [forward_unop],
    [forward_binop], [shift], [forward_cast], [backward_binop]) and its mutual
    reduction with [Cvalue.V] inside [offsm_value.ml] and
    [plugins/eva/src/values/value_product.ml] (including [narrow_any_truth]).

    All types are non-dependent and pure ASCII for clean OCaml extraction. *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require Import IvalSpec.
From CvalueVerified Require Import CvalTypes IntSet IvalUnified CvalLattice.
From EvaGapVerified Require Import EvaGapPointerMem.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Bit-Level Offsm_value Lattice                                  *)
(** ========================================================================= *)

Definition bit_join (b1 b2 : bit_val) : bit_val :=
  match b1, b2 with
  | BOff, BOff => BOff
  | BOn, BOn => BOn
  | _, _ => BBoth
  end.

Definition bit_narrow (b1 b2 : bit_val) : option bit_val :=
  match b1, b2 with
  | BBoth, b | b, BBoth => Some b
  | BOff, BOff => Some BOff
  | BOn, BOn => Some BOn
  | BOff, BOn | BOn, BOff => None
  end.

Definition bit_is_included (b1 b2 : bit_val) : bool :=
  match b1, b2 with
  | _, BBoth => true
  | BOff, BOff => true
  | BOn, BOn => true
  | _, _ => false
  end.

Definition bit_not (b : bit_val) : bit_val :=
  match b with
  | BOff => BOn
  | BOn => BOff
  | BBoth => BBoth
  end.

Lemma bit_join_sound : forall b1 b2 v,
  (gamma_bit b1 v \/ gamma_bit b2 v) ->
  gamma_bit (bit_join b1 b2) v.
Proof.
  intros [] [] [] [H | H]; simpl in *; subst; try reflexivity; try exact I; discriminate.
Qed.

Lemma bit_narrow_sound : forall b1 b2 v,
  gamma_bit b1 v -> gamma_bit b2 v ->
  exists b, bit_narrow b1 b2 = Some b /\ gamma_bit b v.
Proof.
  intros [] [] [] H1 H2; simpl in *; subst; try discriminate;
    eexists; split; try reflexivity; simpl; try reflexivity; exact I.
Qed.

Lemma bit_is_included_sound : forall b1 b2 v,
  bit_is_included b1 b2 = true ->
  gamma_bit b1 v -> gamma_bit b2 v.
Proof.
  intros [] [] [] Hinc Hg; simpl in *; subst;
    try reflexivity; try exact I; discriminate.
Qed.

Lemma bit_not_sound : forall b v,
  gamma_bit b v -> gamma_bit (bit_not b) (negb v).
Proof.
  intros [] [] H; simpl in *; subst; try reflexivity; try exact I; discriminate.
Qed.

(** Non-dependent offsetmap-as-value representation:
    - [OVTop]: unconstrained (Top)
    - [OVBits sz bs]: bit-width [sz] (> 0) with LSB-first list [bs] of length
      [Z.to_nat sz] representing bit constraints on bits [0 .. sz-1]. *)
Inductive offsm_val : Type :=
| OVTop
| OVBits (sz : Z) (bs : list bit_val).

Definition wf_offsm_val (o : offsm_val) : Prop :=
  match o with
  | OVTop => Logic.True
  | OVBits sz bs => 0 < sz /\ Z.of_nat (length bs) = sz
  end.

Definition gamma_offsm_val (o : offsm_val) (z : Z) : Prop :=
  match o with
  | OVTop => Logic.True
  | OVBits sz bs =>
      forall i, 0 <= i < sz -> gamma_bit (nth (Z.to_nat i) bs BBoth) (Z.testbit z i)
  end.

Fixpoint list_bit_join (l1 l2 : list bit_val) : list bit_val :=
  match l1, l2 with
  | b1 :: r1, b2 :: r2 => bit_join b1 b2 :: list_bit_join r1 r2
  | _, _ => []
  end.

Fixpoint list_bit_narrow (l1 l2 : list bit_val) : option (list bit_val) :=
  match l1, l2 with
  | [], [] => Some []
  | b1 :: r1, b2 :: r2 =>
      match bit_narrow b1 b2, list_bit_narrow r1 r2 with
      | Some b, Some r => Some (b :: r)
      | _, _ => None
      end
  | _, _ => None
  end.

Fixpoint list_bit_is_included (l1 l2 : list bit_val) : bool :=
  match l1, l2 with
  | [], [] => true
  | b1 :: r1, b2 :: r2 => bit_is_included b1 b2 && list_bit_is_included r1 r2
  | _, _ => false
  end.

Definition ov_top : offsm_val := OVTop.

Definition ov_join (o1 o2 : offsm_val) : offsm_val :=
  match o1, o2 with
  | OVTop, _ | _, OVTop => OVTop
  | OVBits s1 b1, OVBits s2 b2 =>
      if s1 =? s2 then OVBits s1 (list_bit_join b1 b2) else OVTop
  end.

Definition ov_narrow (o1 o2 : offsm_val) : option offsm_val :=
  match o1, o2 with
  | OVTop, o | o, OVTop => Some o
  | OVBits s1 b1, OVBits s2 b2 =>
      if s1 =? s2 then
        match list_bit_narrow b1 b2 with
        | Some bs => Some (OVBits s1 bs)
        | None => None
        end
      else Some o1
  end.

Definition ov_is_included (o1 o2 : offsm_val) : bool :=
  match o1, o2 with
  | _, OVTop => true
  | OVTop, OVBits _ _ => false
  | OVBits s1 b1, OVBits s2 b2 =>
      (s1 =? s2) && list_bit_is_included b1 b2
  end.

Lemma list_bit_join_length : forall l1 l2,
  length l1 = length l2 -> length (list_bit_join l1 l2) = length l1.
Proof.
  induction l1 as [| b1 r1 IH]; intros [| b2 r2] Hlen; simpl in *; try lia; auto.
Qed.

Lemma list_bit_join_nth : forall l1 l2 k,
  (k < length l1)%nat -> length l1 = length l2 ->
  nth k (list_bit_join l1 l2) BBoth = bit_join (nth k l1 BBoth) (nth k l2 BBoth).
Proof.
  induction l1 as [| b1 r1 IH]; intros [| b2 r2] k Hk Hlen; simpl in *; try lia.
  destruct k as [| k']; [reflexivity | apply IH; lia].
Qed.

Lemma list_bit_narrow_length : forall l1 l2 r,
  list_bit_narrow l1 l2 = Some r ->
  length r = length l1 /\ length l1 = length l2.
Proof.
  induction l1 as [| b1 r1 IH]; intros [| b2 r2] r H; simpl in *; try discriminate.
  - inversion H; subst. split; reflexivity.
  - destruct (bit_narrow b1 b2) as [b |] eqn:Hb; [| discriminate].
    destruct (list_bit_narrow r1 r2) as [rr |] eqn:Hrr; [| discriminate].
    inversion H; subst.
    destruct (IH r2 rr Hrr) as [Hl1 Hl2]. simpl; lia.
Qed.

Lemma list_bit_narrow_sound : forall l1 l2 z,
  length l1 = length l2 ->
  (forall k, (k < length l1)%nat -> gamma_bit (nth k l1 BBoth) (Z.testbit z (Z.of_nat k))) ->
  (forall k, (k < length l2)%nat -> gamma_bit (nth k l2 BBoth) (Z.testbit z (Z.of_nat k))) ->
  exists r, list_bit_narrow l1 l2 = Some r /\
    length r = length l1 /\
    forall k, (k < length r)%nat -> gamma_bit (nth k r BBoth) (Z.testbit z (Z.of_nat k)).
Proof.
  induction l1 as [| b1 r1 IH]; intros [| b2 r2] z Hlen H1 H2; simpl in *; try lia.
  - exists []. split; [reflexivity | split; [reflexivity | intros k Hk; simpl in Hk; lia]].
  - assert (Hb : exists b, bit_narrow b1 b2 = Some b /\ gamma_bit b (Z.testbit z 0)).
    { apply bit_narrow_sound.
      - exact (H1 0%nat ltac:(lia)).
      - exact (H2 0%nat ltac:(lia)). }
    destruct Hb as [b [Hbn Hbg]].
    assert (Hr : exists rr, list_bit_narrow r1 r2 = Some rr /\
      length rr = length r1 /\
      forall k, (k < length rr)%nat ->
        gamma_bit (nth k rr BBoth) (Z.testbit (z / 2) (Z.of_nat k))).
    { apply IH; [lia | |].
      - intros k Hk. rewrite Z.div2_bits by lia.
        replace (Z.succ (Z.of_nat k)) with (Z.of_nat (S k)) by lia.
        exact (H1 (S k) ltac:(lia)).
      - intros k Hk. rewrite Z.div2_bits by lia.
        replace (Z.succ (Z.of_nat k)) with (Z.of_nat (S k)) by lia.
        exact (H2 (S k) ltac:(lia)). }
    destruct Hr as [rr [Hrr [Hrrlen Hrrg]]].
    exists (b :: rr). rewrite Hbn, Hrr. repeat split; [simpl; lia |].
    intros [| k'] Hk'; simpl in *.
    + exact Hbg.
    + specialize (Hrrg k' ltac:(lia)).
      rewrite Z.div2_bits in Hrrg by lia.
      replace (Z.succ (Z.of_nat k')) with (Z.of_nat (S k')) in Hrrg by lia.
      exact Hrrg.
Qed.

Lemma list_bit_is_included_sound : forall l1 l2 k v,
  list_bit_is_included l1 l2 = true ->
  (k < length l1)%nat ->
  gamma_bit (nth k l1 BBoth) v ->
  gamma_bit (nth k l2 BBoth) v.
Proof.
  induction l1 as [| b1 r1 IH]; intros [| b2 r2] k v Hinc Hk Hg; simpl in *;
    try discriminate; try lia.
  rewrite andb_true_iff in Hinc. destruct Hinc as [Hb Hr].
  destruct k as [| k']; simpl in *.
  - eapply bit_is_included_sound; eauto.
  - apply IH; [exact Hr | lia | exact Hg].
Qed.

Theorem ov_join_wf : forall o1 o2,
  wf_offsm_val o1 -> wf_offsm_val o2 -> wf_offsm_val (ov_join o1 o2).
Proof.
  intros [| s1 b1] [| s2 b2] H1 H2; simpl in *; try exact I.
  destruct (Z.eqb_spec s1 s2) as [Heq | Hne]; [| exact I].
  subst s2. destruct H1 as [Hs1 Hl1], H2 as [_ Hl2].
  split; [exact Hs1 | rewrite list_bit_join_length; lia].
Qed.

Theorem ov_join_sound : forall o1 o2 z,
  wf_offsm_val o1 -> wf_offsm_val o2 ->
  (gamma_offsm_val o1 z \/ gamma_offsm_val o2 z) ->
  gamma_offsm_val (ov_join o1 o2) z.
Proof.
  intros [| s1 b1] [| s2 b2] z H1 H2 Hor; simpl in *; try exact I.
  destruct (Z.eqb_spec s1 s2) as [Heq | Hne]; [| exact I].
  subst s2. destruct H1 as [Hs1 Hl1], H2 as [_ Hl2].
  intros i Hi.
  rewrite list_bit_join_nth by lia.
  apply bit_join_sound.
  destruct Hor as [Hg1 | Hg2]; [left; apply Hg1 | right; apply Hg2]; exact Hi.
Qed.

Theorem ov_narrow_wf : forall o1 o2 r,
  wf_offsm_val o1 -> wf_offsm_val o2 ->
  ov_narrow o1 o2 = Some r ->
  wf_offsm_val r.
Proof.
  intros [| s1 b1] [| s2 b2] r H1 H2 Hn; simpl in *.
  - inversion Hn; subst; exact I.
  - inversion Hn; subst; exact H2.
  - inversion Hn; subst; exact H1.
  - destruct (Z.eqb_spec s1 s2) as [Heq | Hne].
    + destruct (list_bit_narrow b1 b2) as [bs |] eqn:Hbn; [| discriminate].
      inversion Hn; subst. destruct H1 as [Hs1 Hl1].
      destruct (list_bit_narrow_length b1 b2 bs Hbn) as [Hbl _].
      split; [exact Hs1 | lia].
    + inversion Hn; subst; exact H1.
Qed.

Theorem ov_narrow_sound : forall o1 o2 z,
  wf_offsm_val o1 -> wf_offsm_val o2 ->
  gamma_offsm_val o1 z -> gamma_offsm_val o2 z ->
  exists r, ov_narrow o1 o2 = Some r /\ gamma_offsm_val r z.
Proof.
  intros [| s1 b1] [| s2 b2] z H1 H2 Hg1 Hg2; simpl in *.
  - exists OVTop. split; [reflexivity | exact I].
  - exists (OVBits s2 b2). split; [reflexivity | exact Hg2].
  - exists (OVBits s1 b1). split; [reflexivity | exact Hg1].
  - destruct (Z.eqb_spec s1 s2) as [Heq | Hne].
    + subst s2. destruct H1 as [Hs1 Hl1], H2 as [_ Hl2].
      assert (Hres : exists r, list_bit_narrow b1 b2 = Some r /\
        length r = length b1 /\
        forall k, (k < length r)%nat -> gamma_bit (nth k r BBoth) (Z.testbit z (Z.of_nat k))).
      { apply list_bit_narrow_sound; [lia | |].
        - intros k Hk. specialize (Hg1 (Z.of_nat k) ltac:(lia)).
          rewrite Nat2Z.id in Hg1. exact Hg1.
        - intros k Hk. specialize (Hg2 (Z.of_nat k) ltac:(lia)).
          rewrite Nat2Z.id in Hg2. exact Hg2. }
      destruct Hres as [r [Hr [Hrlen Hrg]]].
      rewrite Hr. exists (OVBits s1 r). split; [reflexivity |].
      intros i Hi. specialize (Hrg (Z.to_nat i) ltac:(lia)).
      rewrite Z2Nat.id in Hrg by lia. exact Hrg.
    + exists (OVBits s1 b1). split; [reflexivity | exact Hg1].
Qed.

Theorem ov_is_included_sound : forall o1 o2 z,
  wf_offsm_val o1 -> wf_offsm_val o2 ->
  ov_is_included o1 o2 = true ->
  gamma_offsm_val o1 z -> gamma_offsm_val o2 z.
Proof.
  intros [| s1 b1] [| s2 b2] z H1 H2 Hinc Hg; simpl in *; try exact I; try discriminate.
  rewrite andb_true_iff, Z.eqb_eq in Hinc. destruct Hinc as [Heq Hli].
  subst s2. destruct H1 as [Hs1 Hl1].
  intros i Hi. eapply list_bit_is_included_sound; [exact Hli | lia | apply Hg; exact Hi].
Qed.

(** ========================================================================= *)
(** Section 2: Forward Unary, Binary, Shift, Cast & Backward Transfer Ops     *)
(** ========================================================================= *)

Definition ov_inject_int (sz : Z) (z : Z) : offsm_val :=
  if sz <=? 0 then OVTop
  else OVBits sz (bm_low_of_z_aux z 0 (Z.to_nat sz)).

Lemma bm_low_of_z_aux_len : forall z idx n,
  length (bm_low_of_z_aux z idx n) = n.
Proof.
  intros z idx n. revert idx.
  induction n as [| n' IH]; intros idx; simpl; [reflexivity | f_equal; apply IH].
Qed.

Lemma bm_low_of_z_aux_nth : forall z idx n k,
  (k < n)%nat ->
  nth k (bm_low_of_z_aux z idx n) BBoth =
  if Z.testbit z (idx + Z.of_nat k) then BOn else BOff.
Proof.
  intros z idx n. revert idx.
  induction n as [| n' IH]; intros idx k Hk; simpl in *; [lia |].
  destruct k as [| k']; simpl.
  - replace (idx + 0) with idx by lia. reflexivity.
  - rewrite IH by lia.
    replace (idx + 1 + Z.of_nat k') with (idx + Z.pos (Pos.of_succ_nat k')) by lia.
    reflexivity.
Qed.

Theorem ov_inject_int_wf : forall sz z,
  wf_offsm_val (ov_inject_int sz z).
Proof.
  intros sz z. unfold ov_inject_int.
  destruct (sz <=? 0) eqn:Hsz; simpl; [exact I |].
  rewrite Z.leb_gt in Hsz.
  rewrite bm_low_of_z_aux_len, Z2Nat.id by lia. split; lia.
Qed.

Theorem ov_inject_int_sound : forall sz z,
  gamma_offsm_val (ov_inject_int sz z) z.
Proof.
  intros sz z. unfold ov_inject_int.
  destruct (sz <=? 0) eqn:Hsz; simpl; [exact I |].
  rewrite Z.leb_gt in Hsz.
  intros i Hi.
  rewrite bm_low_of_z_aux_nth by lia.
  rewrite Z.add_0_l, Z2Nat.id by lia.
  destruct (Z.testbit z i); simpl; reflexivity.
Qed.

Definition ov_forward_unop (op : CvalTypes.unop) (o : offsm_val) : offsm_val :=
  match op, o with
  | CvalTypes.UBNot, OVBits sz bs => OVBits sz (map bit_not bs)
  | _, _ => OVTop
  end.

Theorem ov_forward_unop_wf : forall op o,
  wf_offsm_val o -> wf_offsm_val (ov_forward_unop op o).
Proof.
  intros [] [| sz bs] H; simpl in *; try exact I.
  rewrite length_map. exact H.
Qed.

Theorem ov_forward_unop_bnot_sound : forall o z,
  wf_offsm_val o ->
  gamma_offsm_val o z ->
  gamma_offsm_val (ov_forward_unop CvalTypes.UBNot o) (Z.lnot z).
Proof.
  intros [| sz bs] z Hwf Hg; simpl in *; [exact I |].
  destruct Hwf as [Hsz Hlen]. intros i Hi.
  rewrite Z.lnot_spec by lia.
  replace BBoth with (bit_not BBoth) at 1 by reflexivity.
  rewrite map_nth. apply bit_not_sound. apply Hg. exact Hi.
Qed.

Fixpoint list_bit_binop (op : bit_op) (l1 l2 : list bit_val) : list bit_val :=
  match l1, l2 with
  | b1 :: r1, b2 :: r2 => bit_op_forward op b1 b2 :: list_bit_binop op r1 r2
  | _, _ => []
  end.

Lemma list_bit_binop_length : forall op l1 l2,
  length l1 = length l2 -> length (list_bit_binop op l1 l2) = length l1.
Proof.
  intros op. induction l1 as [| b1 r1 IH]; intros [| b2 r2] Hlen; simpl in *; try lia; auto.
Qed.

Lemma list_bit_binop_nth : forall op l1 l2 k,
  (k < length l1)%nat -> length l1 = length l2 ->
  nth k (list_bit_binop op l1 l2) BBoth =
  bit_op_forward op (nth k l1 BBoth) (nth k l2 BBoth).
Proof.
  intros op. induction l1 as [| b1 r1 IH]; intros [| b2 r2] k Hk Hlen; simpl in *; try lia.
  destruct k as [| k']; [reflexivity | apply IH; lia].
Qed.

Definition ov_forward_binop (op : CvalTypes.binop) (o1 o2 : offsm_val)
  : offsm_val :=
  match op, o1, o2 with
  | CvalTypes.BBAnd, OVBits s1 b1, OVBits s2 b2 =>
      if s1 =? s2 then OVBits s1 (list_bit_binop BwAnd b1 b2) else OVTop
  | CvalTypes.BBOr, OVBits s1 b1, OVBits s2 b2 =>
      if s1 =? s2 then OVBits s1 (list_bit_binop BwOr b1 b2) else OVTop
  | CvalTypes.BBXor, OVBits s1 b1, OVBits s2 b2 =>
      if s1 =? s2 then OVBits s1 (list_bit_binop BwXor b1 b2) else OVTop
  | _, _, _ => OVTop
  end.

Theorem ov_forward_binop_wf : forall op o1 o2,
  wf_offsm_val o1 -> wf_offsm_val o2 ->
  wf_offsm_val (ov_forward_binop op o1 o2).
Proof.
  intros [] [| s1 b1] [| s2 b2] H1 H2; simpl in *; try exact I;
    destruct (Z.eqb_spec s1 s2) as [Heq | Hne]; try exact I;
    subst s2; destruct H1 as [Hs1 Hl1], H2 as [_ Hl2];
    split; try exact Hs1; rewrite list_bit_binop_length; lia.
Qed.

Theorem ov_forward_binop_bitwise_sound : forall bop o1 o2 z1 z2,
  wf_offsm_val o1 -> wf_offsm_val o2 ->
  gamma_offsm_val o1 z1 -> gamma_offsm_val o2 z2 ->
  let cop := match bop with BwAnd => CvalTypes.BBAnd | BwOr => CvalTypes.BBOr | BwXor => CvalTypes.BBXor end in
  gamma_offsm_val (ov_forward_binop cop o1 o2) (bit_op_concrete_z bop z1 z2).
Proof.
  intros [] [| s1 b1] [| s2 b2] z1 z2 H1 H2 Hg1 Hg2; simpl in *; try exact I;
    destruct (Z.eqb_spec s1 s2) as [Heq | Hne]; try exact I;
    subst s2; destruct H1 as [Hs1 Hl1], H2 as [_ Hl2];
    intros i Hi;
    rewrite list_bit_binop_nth by lia;
    first [rewrite Z.lor_spec | rewrite Z.land_spec | rewrite Z.lxor_spec];
    (apply bit_op_forward_sound; [apply Hg1 | apply Hg2]; exact Hi).
Qed.

(** Shift transfer on offsetmap-as-value (left logical, right logical/arithmetic). *)
Definition ov_shift (dir_left : bool) (signed : bool) (n : Z) (o : offsm_val)
  : offsm_val :=
  match o with
  | OVTop => OVTop
  | OVBits sz bs =>
      if (n <? 0) || (sz <=? n) then OVTop
      else
        let nn := Z.to_nat n in
        let keep := Z.to_nat (sz - n) in
        if dir_left then
          OVBits sz (repeat BOff nn ++ firstn keep bs)
        else
          let fill := if signed then nth (Z.to_nat (sz - 1)) bs BBoth else BOff in
          OVBits sz (skipn nn bs ++ repeat fill nn)
  end.

Theorem ov_shift_wf : forall dir_left signed n o,
  wf_offsm_val o -> wf_offsm_val (ov_shift dir_left signed n o).
Proof.
  intros dir_left signed n [| sz bs] H; simpl in *; [exact I |].
  destruct (n <? 0) eqn:Hn0; simpl; [exact I |].
  destruct (sz <=? n) eqn:Hns; simpl; [exact I |].
  rewrite Z.ltb_ge in Hn0. rewrite Z.leb_gt in Hns.
  destruct H as [Hsz Hlen].
  destruct dir_left; simpl; split; try exact Hsz;
    rewrite length_app, repeat_length.
  - rewrite length_firstn. lia.
  - rewrite length_skipn. lia.
Qed.

Theorem ov_shift_left_sound : forall signed n o z,
  wf_offsm_val o ->
  0 <= n ->
  gamma_offsm_val o z ->
  gamma_offsm_val (ov_shift true signed n o) (Z.shiftl z n).
Proof.
  intros signed n [| sz bs] z Hwf Hn Hg; simpl in *; [exact I |].
  replace (n <? 0) with false by (symmetry; apply Z.ltb_ge; exact Hn).
  destruct (sz <=? n) eqn:Hns; simpl; [exact I |].
  rewrite Z.leb_gt in Hns. destruct Hwf as [Hsz Hlen].
  intros i Hi.
  destruct (Z.lt_ge_cases i n) as [Hlt | Hge].
  - rewrite app_nth1 by (rewrite repeat_length; lia).
    rewrite (nth_indep _ BBoth BOff) by (rewrite repeat_length; lia).
    rewrite nth_repeat. simpl.
    apply Z.shiftl_spec_low. exact Hlt.
  - rewrite app_nth2 by (rewrite repeat_length; lia).
    rewrite repeat_length.
    rewrite nth_firstn.
    replace (Z.to_nat i - Z.to_nat n <? Z.to_nat (sz - n))%nat with true
      by (symmetry; apply Nat.ltb_lt; lia).
    rewrite Z.shiftl_spec_high by lia.
    replace (Z.to_nat i - Z.to_nat n)%nat with (Z.to_nat (i - n)) by lia.
    apply Hg. lia.
Qed.

(** Cast transfer (truncation, zero-extension, sign-extension) matching offsm_value.ml. *)
Definition ov_forward_cast (old_size new_size : Z) (signed : bool)
  (o : offsm_val) : offsm_val :=
  match o with
  | OVTop => OVTop
  | OVBits sz bs =>
      if negb (sz =? old_size) || (new_size <=? 0) then OVTop
      else if new_size =? old_size then OVBits sz bs
      else if new_size <? old_size then
        OVBits new_size (firstn (Z.to_nat new_size) bs)
      else
        let ext := Z.to_nat (new_size - old_size) in
        let fill := if signed then nth (Z.to_nat (old_size - 1)) bs BBoth else BOff in
        OVBits new_size (bs ++ repeat fill ext)
  end.

Theorem ov_forward_cast_wf : forall old_sz new_sz signed o,
  wf_offsm_val o -> wf_offsm_val (ov_forward_cast old_sz new_sz signed o).
Proof.
  intros old_sz new_sz signed [| sz bs] H; simpl in *; [exact I |].
  destruct (sz =? old_sz) eqn:Hso; simpl; [| exact I].
  destruct (new_sz <=? 0) eqn:Hn0; simpl; [exact I |].
  rewrite Z.eqb_eq in Hso. rewrite Z.leb_gt in Hn0.
  destruct H as [Hsz Hlen].
  destruct (new_sz =? old_sz) eqn:Heq; [split; lia |].
  destruct (new_sz <? old_sz) eqn:Hlt.
  - rewrite Z.ltb_lt in Hlt. split; [exact Hn0 | rewrite length_firstn; lia].
  - rewrite Z.ltb_ge in Hlt. split; [exact Hn0 | rewrite length_app, repeat_length; lia].
Qed.

Theorem ov_forward_cast_trunc_sound : forall old_sz new_sz signed o z,
  wf_offsm_val o ->
  0 < new_sz <= old_sz ->
  gamma_offsm_val o z ->
  gamma_offsm_val (ov_forward_cast old_sz new_sz signed o) z.
Proof.
  intros old_sz new_sz signed [| sz bs] z Hwf [Hn0 Hle] Hg; simpl in *; [exact I |].
  destruct (sz =? old_sz) eqn:Hso; simpl; [| exact I].
  rewrite Z.eqb_eq in Hso. subst old_sz.
  replace (new_sz <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hn0).
  destruct Hwf as [Hsz Hlen].
  destruct (Z.eqb_spec new_sz sz) as [Heq | Hne].
  - subst new_sz. exact Hg.
  - replace (new_sz <? sz) with true by (symmetry; apply Z.ltb_lt; lia).
    intros i Hi. rewrite nth_firstn.
    replace (Z.to_nat i <? Z.to_nat new_sz)%nat with true
      by (symmetry; apply Nat.ltb_lt; lia).
    apply Hg. lia.
Qed.

Theorem ov_forward_cast_zext_sound : forall old_sz new_sz o z,
  wf_offsm_val o ->
  0 < old_sz <= new_sz ->
  0 <= z < Z.pow 2 old_sz ->
  gamma_offsm_val o z ->
  gamma_offsm_val (ov_forward_cast old_sz new_sz false o) z.
Proof.
  intros old_sz new_sz [| sz bs] z Hwf [Ho0 Hle] [Hz0 Hzhi] Hg; simpl in *; [exact I |].
  destruct (sz =? old_sz) eqn:Hso; simpl; [| exact I].
  rewrite Z.eqb_eq in Hso. subst old_sz.
  replace (new_sz <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  destruct Hwf as [Hsz Hlen].
  destruct (Z.eqb_spec new_sz sz) as [Heq | Hne]; [subst; exact Hg |].
  replace (new_sz <? sz) with false by (symmetry; apply Z.ltb_ge; lia).
  intros i Hi.
  destruct (Z.lt_ge_cases i sz) as [Hlt | Hge].
  - rewrite app_nth1 by lia. apply Hg. lia.
  - rewrite app_nth2 by lia.
    rewrite (nth_indep _ BBoth BOff) by (rewrite repeat_length; lia).
    rewrite nth_repeat. simpl.
    apply Z.bits_above_log2; [exact Hz0 |].
    destruct (Z.eq_dec z 0) as [-> | Hnz].
    + simpl. lia.
    + assert (Hlog : Z.log2 z < sz).
      { apply Z.log2_lt_pow2; lia. }
      lia.
Qed.

(** Backward refinement for bitwise binary operators on offsm_val. *)
Fixpoint list_bit_backward (op : bit_op) (l1 l2 lres : list bit_val)
  : option (list bit_val * list bit_val) :=
  match l1, l2, lres with
  | [], [], [] => Some ([], [])
  | b1 :: r1, b2 :: r2, br :: rr =>
      let b1' :=
        match br with
        | BOff => bit_narrow b1 (bit_op_backward op b2 false)
        | BOn => bit_narrow b1 (bit_op_backward op b2 true)
        | BBoth => Some b1
        end in
      let b2' :=
        match br with
        | BOff => bit_narrow b2 (bit_op_backward op b1 false)
        | BOn => bit_narrow b2 (bit_op_backward op b1 true)
        | BBoth => Some b2
        end in
      match b1', b2', list_bit_backward op r1 r2 rr with
      | Some x1, Some x2, Some (tl1, tl2) => Some (x1 :: tl1, x2 :: tl2)
      | _, _, _ => None
      end
  | _, _, _ => None
  end.

Definition ov_backward_binop (op : CvalTypes.binop) (o1 o2 res : offsm_val)
  : option (offsm_val * offsm_val) :=
  match op, o1, o2, res with
  | CvalTypes.BBAnd, OVBits s1 b1, OVBits s2 b2, OVBits sr br =>
      if (s1 =? s2) && (s1 =? sr) then
        match list_bit_backward BwAnd b1 b2 br with
        | Some (b1', b2') => Some (OVBits s1 b1', OVBits s2 b2')
        | None => None
        end
      else Some (o1, o2)
  | CvalTypes.BBOr, OVBits s1 b1, OVBits s2 b2, OVBits sr br =>
      if (s1 =? s2) && (s1 =? sr) then
        match list_bit_backward BwOr b1 b2 br with
        | Some (b1', b2') => Some (OVBits s1 b1', OVBits s2 b2')
        | None => None
        end
      else Some (o1, o2)
  | CvalTypes.BBXor, OVBits s1 b1, OVBits s2 b2, OVBits sr br =>
      if (s1 =? s2) && (s1 =? sr) then
        match list_bit_backward BwXor b1 b2 br with
        | Some (b1', b2') => Some (OVBits s1 b1', OVBits s2 b2')
        | None => None
        end
      else Some (o1, o2)
  | _, _, _, _ => Some (o1, o2)
  end.

Lemma bit_op_concrete_bool_comm : forall op v1 v2,
  bit_op_concrete_bool op v1 v2 = bit_op_concrete_bool op v2 v1.
Proof.
  intros [] [] []; reflexivity.
Qed.

Lemma list_bit_backward_sound : forall op l1 l2 lres z1 z2,
  length l1 = length l2 -> length l1 = length lres ->
  (forall k, (k < length l1)%nat -> gamma_bit (nth k l1 BBoth) (Z.testbit z1 (Z.of_nat k))) ->
  (forall k, (k < length l2)%nat -> gamma_bit (nth k l2 BBoth) (Z.testbit z2 (Z.of_nat k))) ->
  (forall k, (k < length lres)%nat ->
    gamma_bit (nth k lres BBoth) (Z.testbit (bit_op_concrete_z op z1 z2) (Z.of_nat k))) ->
  exists r1 r2, list_bit_backward op l1 l2 lres = Some (r1, r2) /\
    length r1 = length l1 /\ length r2 = length l2 /\
    (forall k, (k < length r1)%nat -> gamma_bit (nth k r1 BBoth) (Z.testbit z1 (Z.of_nat k))) /\
    (forall k, (k < length r2)%nat -> gamma_bit (nth k r2 BBoth) (Z.testbit z2 (Z.of_nat k))).
Proof.
  intros op.
  induction l1 as [| b1 t1 IH]; intros [| b2 t2] [| br tr] z1 z2 Hl12 Hl1r H1 H2 Hr;
    simpl in *; try lia.
  - exists [], []. repeat split; try reflexivity; intros k Hk; simpl in Hk; lia.
  - assert (Hbit0 : bit_op_concrete_bool op (Z.testbit z1 0) (Z.testbit z2 0) =
                    Z.testbit (bit_op_concrete_z op z1 z2) 0).
    { symmetry. apply bit_op_testbit. lia. }
    assert (Hb1 : exists x1,
      (match br with
       | BOff => bit_narrow b1 (bit_op_backward op b2 false)
       | BOn => bit_narrow b1 (bit_op_backward op b2 true)
       | BBoth => Some b1
       end) = Some x1 /\ gamma_bit x1 (Z.testbit z1 0)).
    { specialize (H1 0%nat ltac:(lia)). specialize (H2 0%nat ltac:(lia)).
      specialize (Hr 0%nat ltac:(lia)). simpl in *.
      destruct br.
      - apply bit_narrow_sound; [exact H1 |].
        eapply bit_op_backward_sound; [exact H2 | congruence].
      - apply bit_narrow_sound; [exact H1 |].
        eapply bit_op_backward_sound; [exact H2 | congruence].
      - exists b1. split; [reflexivity | exact H1]. }
    assert (Hb2 : exists x2,
      (match br with
       | BOff => bit_narrow b2 (bit_op_backward op b1 false)
       | BOn => bit_narrow b2 (bit_op_backward op b1 true)
       | BBoth => Some b2
       end) = Some x2 /\ gamma_bit x2 (Z.testbit z2 0)).
    { specialize (H1 0%nat ltac:(lia)). specialize (H2 0%nat ltac:(lia)).
      specialize (Hr 0%nat ltac:(lia)). simpl in *.
      rewrite bit_op_concrete_bool_comm in Hbit0.
      destruct br.
      - apply bit_narrow_sound; [exact H2 |].
        eapply bit_op_backward_sound; [exact H1 | congruence].
      - apply bit_narrow_sound; [exact H2 |].
        eapply bit_op_backward_sound; [exact H1 | congruence].
      - exists b2. split; [reflexivity | exact H2]. }
    assert (Htl : exists r1 r2, list_bit_backward op t1 t2 tr = Some (r1, r2) /\
      length r1 = length t1 /\ length r2 = length t2 /\
      (forall k, (k < length r1)%nat -> gamma_bit (nth k r1 BBoth) (Z.testbit (z1 / 2) (Z.of_nat k))) /\
      (forall k, (k < length r2)%nat -> gamma_bit (nth k r2 BBoth) (Z.testbit (z2 / 2) (Z.of_nat k)))).
    { apply IH; [lia | lia | | |].
      - intros k Hk. rewrite Z.div2_bits by lia.
        replace (Z.succ (Z.of_nat k)) with (Z.of_nat (S k)) by lia.
        exact (H1 (S k) ltac:(lia)).
      - intros k Hk. rewrite Z.div2_bits by lia.
        replace (Z.succ (Z.of_nat k)) with (Z.of_nat (S k)) by lia.
        exact (H2 (S k) ltac:(lia)).
      - intros k Hk. rewrite bit_op_testbit by lia.
        rewrite Z.div2_bits, Z.div2_bits by lia.
        replace (Z.succ (Z.of_nat k)) with (Z.of_nat (S k)) by lia.
        rewrite <- bit_op_testbit by lia.
        exact (Hr (S k) ltac:(lia)). }
    destruct Hb1 as [x1 [Hx1 Hx1g]], Hb2 as [x2 [Hx2 Hx2g]],
             Htl as [r1 [r2 [Htl [Hr1l [Hr2l [Hr1g Hr2g]]]]]].
    rewrite Hx1, Hx2, Htl. exists (x1 :: r1), (x2 :: r2).
    repeat split; try (simpl; lia).
    + intros [| k'] Hk'; simpl in *; [exact Hx1g |].
      specialize (Hr1g k' ltac:(lia)). rewrite Z.div2_bits in Hr1g by lia.
      replace (Z.succ (Z.of_nat k')) with (Z.of_nat (S k')) in Hr1g by lia.
      exact Hr1g.
    + intros [| k'] Hk'; simpl in *; [exact Hx2g |].
      specialize (Hr2g k' ltac:(lia)). rewrite Z.div2_bits in Hr2g by lia.
      replace (Z.succ (Z.of_nat k')) with (Z.of_nat (S k')) in Hr2g by lia.
      exact Hr2g.
Qed.

Theorem ov_backward_binop_sound : forall bop o1 o2 res z1 z2,
  wf_offsm_val o1 -> wf_offsm_val o2 -> wf_offsm_val res ->
  gamma_offsm_val o1 z1 -> gamma_offsm_val o2 z2 ->
  gamma_offsm_val res (bit_op_concrete_z bop z1 z2) ->
  let cop := match bop with BwAnd => CvalTypes.BBAnd | BwOr => CvalTypes.BBOr | BwXor => CvalTypes.BBXor end in
  exists o1' o2', ov_backward_binop cop o1 o2 res = Some (o1', o2') /\
    gamma_offsm_val o1' z1 /\ gamma_offsm_val o2' z2.
Proof.
  intros bop o1 o2 res z1 z2 H1 H2 Hr Hg1 Hg2 Hgr.
  destruct o1 as [| s1 b1], o2 as [| s2 b2], res as [| sr br];
    try (destruct bop; (simpl; eexists; eexists; split; [reflexivity | split; assumption])).
  destruct (Z.eqb_spec s1 s2) as [Heq12 | Hne12];
    destruct (Z.eqb_spec s1 sr) as [Heq1r | Hne1r];
    try (destruct bop; (simpl;
         try rewrite (proj2 (Z.eqb_neq _ _) Hne12);
         try rewrite (proj2 (Z.eqb_neq _ _) Hne1r);
         try rewrite andb_false_r;
         eexists; eexists; split; [reflexivity | split; assumption])).
  subst s2 sr. destruct H1 as [Hs1 Hl1], H2 as [_ Hl2], Hr as [_ Hlr].
  assert (Hres : exists r1 r2,
    list_bit_backward bop b1 b2 br = Some (r1, r2) /\
    length r1 = length b1 /\ length r2 = length b2 /\
    (forall k, (k < length r1)%nat -> gamma_bit (nth k r1 BBoth) (Z.testbit z1 (Z.of_nat k))) /\
    (forall k, (k < length r2)%nat -> gamma_bit (nth k r2 BBoth) (Z.testbit z2 (Z.of_nat k)))).
  { apply list_bit_backward_sound; [lia | lia | | |].
    - intros k Hk. specialize (Hg1 (Z.of_nat k) ltac:(lia)). rewrite Nat2Z.id in Hg1. exact Hg1.
    - intros k Hk. specialize (Hg2 (Z.of_nat k) ltac:(lia)). rewrite Nat2Z.id in Hg2. exact Hg2.
    - intros k Hk. specialize (Hgr (Z.of_nat k) ltac:(lia)). rewrite Nat2Z.id in Hgr. exact Hgr. }
  destruct Hres as [r1 [r2 [Hlb [Hr1l [Hr2l [Hr1g Hr2g]]]]]].
  destruct bop; (simpl in *; rewrite Z.eqb_refl; simpl; rewrite Hlb;
    exists (OVBits s1 r1), (OVBits s1 r2);
    split; [reflexivity | split; intros i Hi;
    [specialize (Hr1g (Z.to_nat i) ltac:(lia)) | specialize (Hr2g (Z.to_nat i) ltac:(lia))];
    rewrite Z2Nat.id in * by lia; assumption]).
Qed.

(** ========================================================================= *)
(** Section 3: Cvalue.V x Offsm_value Mutual Product Reduction                *)
(** ========================================================================= *)

Record cval_offsm_prod : Type := mk_co_prod {
  cop_cv : CvalTypes.cval;
  cop_ov : offsm_val
}.

Definition wf_co_prod (sc : Z) (p : cval_offsm_prod) : Prop :=
  CvalTypes.wf_cval sc (cop_cv p) /\ wf_offsm_val (cop_ov p).

(** Concrete integer states of width [sz] (unsigned in [0, 2^sz - 1]). *)
Definition gamma_co_prod_u (sz : Z) (p : cval_offsm_prod) (z : Z) : Prop :=
  0 <= z < Z.pow 2 sz /\
  CvalTypes.gamma_cval (cop_cv p) (CvalTypes.CCInt z) /\
  gamma_offsm_val (cop_ov p) z.

(** Convert a Cvalue.V into an offsm_val of width [sz]:
    - singleton integer [z] -> exact bit vector [ov_inject_int sz z]
    - finite int_set -> join of exact bit vectors
    - otherwise -> [OVTop]. *)
Fixpoint ov_of_int_set (sz : Z) (s : list Z) : offsm_val :=
  match s with
  | [] => OVTop
  | [z] => ov_inject_int sz z
  | z :: rest => ov_join (ov_inject_int sz z) (ov_of_int_set sz rest)
  end.

Definition ov_of_cval (sz : Z) (cv : CvalTypes.cval) : offsm_val :=
  match cv with
  | CvalTypes.CVTop _ _ => OVTop
  | CvalTypes.CVMap m =>
      match CvalTypes.map_lookup CvalTypes.base_null m with
      | Some (CvalTypes.ISet s) => ov_of_int_set sz s
      | _ => OVTop
      end
  end.

Lemma ov_of_int_set_wf : forall sz s,
  wf_offsm_val (ov_of_int_set sz s).
Proof.
  intros sz. induction s as [| z rest IH]; simpl; [exact I |].
  destruct rest as [| z2 r2].
  - apply ov_inject_int_wf.
  - apply ov_join_wf; [apply ov_inject_int_wf | exact IH].
Qed.

Lemma ov_of_int_set_sound : forall sz s z,
  In z s -> gamma_offsm_val (ov_of_int_set sz s) z.
Proof.
  intros sz. induction s as [| x rest IH]; intros z Hin; simpl in *; [contradiction |].
  destruct rest as [| x2 r2].
  - destruct Hin as [Heq | []]. subst x. apply ov_inject_int_sound.
  - apply ov_join_sound; [apply ov_inject_int_wf | apply ov_of_int_set_wf |].
    destruct Hin as [Heq | Hin'].
    + subst x. left. apply ov_inject_int_sound.
    + right. apply IH. exact Hin'.
Qed.

Theorem ov_of_cval_wf : forall sz cv,
  wf_offsm_val (ov_of_cval sz cv).
Proof.
  intros sz [bs org | m]; simpl; [exact I |].
  destruct (CvalTypes.map_lookup CvalTypes.base_null m) as [[s | | |]|];
    try exact I.
  apply ov_of_int_set_wf.
Qed.

Theorem ov_of_cval_sound : forall sz cv z,
  CvalTypes.gamma_cval cv (CvalTypes.CCInt z) ->
  gamma_offsm_val (ov_of_cval sz cv) z.
Proof.
  intros sz [bs org | m] z Hg; simpl in *; [exact I |].
  destruct (CvalTypes.map_lookup CvalTypes.base_null m) as [[s | | |]|];
    try contradiction; try exact I.
  apply ov_of_int_set_sound. exact Hg.
Qed.

(** Reconstruct unsigned Cvalue.V bounds from an offsm_val of width [sz]. *)
Definition cval_of_ov_u (ov : offsm_val) : CvalTypes.cval :=
  match ov with
  | OVTop => CvalTypes.CVMap [(CvalTypes.base_null, IvalUnified.iv_top)]
  | OVBits sz bs =>
      let lo := bm_min_unsigned bs in
      let hi := bm_max_unsigned bs in
      let iv := CvalTypes.ITop (IvalSpec.mk_itv (Some lo) (Some hi) 0 1) in
      CvalTypes.CVMap [(CvalTypes.base_null, iv)]
  end.

Lemma bm_min_le_max : forall bs, bm_min_unsigned bs <= bm_max_unsigned bs.
Proof.
  induction bs as [| [] rest IH];
    unfold bm_min_unsigned, bm_max_unsigned;
    fold bm_min_unsigned bm_max_unsigned; lia.
Qed.

Theorem cval_of_ov_u_wf : forall sc ov,
  CvalTypes.wf_cval sc (cval_of_ov_u ov).
Proof.
  intros sc [| sz bs]; unfold cval_of_ov_u; simpl.
  - split; [exact I | constructor; [| constructor]].
    unfold CvalTypes.wf_cval_entry, CvalTypes.base_null,
           IvalUnified.iv_top, IvalSpec.wf, IvalSpec.top; simpl.
    repeat split; simpl; lia.
  - split; [exact I | constructor; [| constructor]].
    unfold CvalTypes.wf_cval_entry, CvalTypes.base_null, IvalSpec.wf; simpl.
    pose proof (bm_min_le_max bs).
    repeat split; simpl; try lia; apply Z.mod_1_r.
Qed.

Theorem cval_of_ov_u_sound : forall sz ov z,
  wf_offsm_val ov ->
  0 <= z < Z.pow 2 sz ->
  (match ov with OVTop => Logic.True | OVBits s _ => s = sz end) ->
  gamma_offsm_val ov z ->
  CvalTypes.gamma_cval (cval_of_ov_u ov) (CvalTypes.CCInt z).
Proof.
  intros sz [| s bs] z Hwf [Hz0 Hzhi] Hs Hg; simpl in *.
  - unfold IvalUnified.iv_top, IvalSpec.gamma, IvalSpec.top; simpl.
    repeat split; apply Z.mod_1_r.
  - subst s. destruct Hwf as [Hsz Hlen].
    unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    assert (Hbm : gamma_bit_mask (mk_bit_mask bs BOff) z).
    { intros i Hi. unfold bm_get; simpl.
      replace (i <? 0) with false by (symmetry; apply Z.ltb_ge; exact Hi).
      destruct (Z.lt_ge_cases i sz) as [Hlt | Hge].
      - rewrite nth_indep with (d' := BBoth) by lia. apply Hg. lia.
      - rewrite nth_overflow by lia. simpl.
        apply Z.bits_above_log2; [exact Hz0 |].
        destruct (Z.eq_dec z 0) as [-> | Hnz]; [simpl; lia |].
        assert (Z.log2 z < sz) by (apply Z.log2_lt_pow2; lia). lia. }
    pose proof (bm_unsigned_bounds_sound (mk_bit_mask bs BOff) z eq_refl Hz0 Hbm) as Hbnd.
    simpl in Hbnd. repeat split; [lia | lia | apply Z.mod_1_r].
Qed.

(** Mutual reduction: strengthen offsm from cvalue, then narrow cvalue from offsm. *)
Definition co_strengthen_offsm (sz : Z) (p : cval_offsm_prod)
  : option cval_offsm_prod :=
  match ov_narrow (cop_ov p) (ov_of_cval sz (cop_cv p)) with
  | None => None
  | Some ov' => Some (mk_co_prod (cop_cv p) ov')
  end.

Definition co_strengthen_cval (p : cval_offsm_prod) : cval_offsm_prod :=
  mk_co_prod (CvalLattice.cv_narrow (cop_cv p) (cval_of_ov_u (cop_ov p))) (cop_ov p).

Definition co_mutual_reduce (sz : Z) (p : cval_offsm_prod)
  : option cval_offsm_prod :=
  match co_strengthen_offsm sz p with
  | None => None
  | Some p1 => Some (co_strengthen_cval p1)
  end.

Theorem co_mutual_reduce_wf : forall sc sz p p',
  0 <= sc ->
  wf_co_prod sc p ->
  co_mutual_reduce sz p = Some p' ->
  wf_co_prod sc p'.
Proof.
  intros sc sz p p' Hsc [Hcv Hov] Hred.
  unfold co_mutual_reduce, co_strengthen_offsm in Hred.
  destruct (ov_narrow (cop_ov p) (ov_of_cval sz (cop_cv p))) as [ov' |] eqn:Hn;
    [| discriminate].
  inversion Hred; subst p'. unfold co_strengthen_cval, wf_co_prod; simpl.
  split.
  - apply CvalLattice.cv_narrow_wf; [exact Hsc | exact Hcv | apply cval_of_ov_u_wf].
  - eapply ov_narrow_wf; [exact Hov | apply ov_of_cval_wf | exact Hn].
Qed.

Theorem co_mutual_reduce_sound : forall sc sz p z,
  0 <= sc ->
  wf_co_prod sc p ->
  (match cop_ov p with OVTop => Logic.True | OVBits s _ => s = sz end) ->
  gamma_co_prod_u sz p z ->
  exists p', co_mutual_reduce sz p = Some p' /\ gamma_co_prod_u sz p' z.
Proof.
  intros sc sz p z Hsc [Hcv Hov] Hsz [Hz [Hgcv Hgov]].
  assert (Hov_c : gamma_offsm_val (ov_of_cval sz (cop_cv p)) z)
    by (apply ov_of_cval_sound; exact Hgcv).
  destruct (ov_narrow_sound (cop_ov p) (ov_of_cval sz (cop_cv p)) z
              Hov (ov_of_cval_wf sz (cop_cv p)) Hgov Hov_c) as [ov' [Hn Hgov']].
  unfold co_mutual_reduce, co_strengthen_offsm. rewrite Hn.
  eexists. split; [reflexivity |].
  unfold co_strengthen_cval, gamma_co_prod_u; simpl.
  repeat split; [lia | lia | | exact Hgov'].
  apply (CvalLattice.cv_narrow_sound sc (cop_cv p) (cval_of_ov_u ov')
           Hcv (cval_of_ov_u_wf sc ov') (CvalTypes.CCInt z) Hgcv).
  apply cval_of_ov_u_sound with (sz := sz);
    [eapply ov_narrow_wf; [exact Hov | apply ov_of_cval_wf | exact Hn] | exact Hz | | exact Hgov'].
  destruct (cop_ov p) as [| s1 b1] eqn:Hp; simpl in *.
  - inversion Hn; subst ov'.
    unfold ov_of_cval. destruct (cop_cv p) as [| m]; simpl; [exact I |].
    destruct (CvalTypes.map_lookup CvalTypes.base_null m) as [[s | | |]|]; try exact I.
    clear Hn Hgov' Hov_c.
    destruct s as [| x rest]; [simpl; exact I |].
    destruct rest as [| x2 r2].
    + simpl. unfold ov_inject_int. destruct (sz <=? 0); simpl; [exact I | reflexivity].
    + change (ov_of_int_set sz (x :: x2 :: r2))
        with (ov_join (ov_inject_int sz x) (ov_of_int_set sz (x2 :: r2))).
      unfold ov_inject_int. destruct (sz <=? 0); [simpl; exact I |].
      destruct (ov_of_int_set sz (x2 :: r2)) as [| s2 b2]; [simpl; exact I |].
      simpl. destruct (sz =? s2); simpl; [reflexivity | exact I].
  - subst s1. destruct (ov_of_cval sz (cop_cv p)) as [| s2 b2]; simpl in *.
    + inversion Hn; subst ov'. reflexivity.
    + destruct (Z.eqb_spec sz s2).
      * destruct (list_bit_narrow b1 b2); [inversion Hn; subst; reflexivity | discriminate].
      * inversion Hn; subst; reflexivity.
Qed.

(** Product truth narrowing from [plugins/eva/src/values/value_product.ml]. *)
Inductive prod_truth (A : Type) : Type :=
| PTUnreachable
| PTFalse
| PTTrue
| PTTrueReduced (v : A)
| PTUnknown (v : A).

Arguments PTUnreachable {A}.
Arguments PTFalse {A}.
Arguments PTTrue {A}.
Arguments PTTrueReduced {A} _.
Arguments PTUnknown {A} _.

Definition narrow_any_truth {A B C : Type} (combine : A -> B -> C)
  (v1 : A) (t1 : prod_truth A) (v2 : B) (t2 : prod_truth B) : prod_truth C :=
  match t1, t2 with
  | PTUnreachable, _ | _, PTUnreachable => PTUnreachable
  | PTTrue, PTFalse | PTTrueReduced _, PTFalse => PTUnreachable
  | PTFalse, PTTrue | PTFalse, PTTrueReduced _ => PTUnreachable
  | PTFalse, _ | _, PTFalse => PTFalse
  | PTUnknown a1, PTUnknown b2 => PTUnknown (combine a1 b2)
  | PTUnknown a1, PTTrue | PTTrueReduced a1, PTTrue => PTTrueReduced (combine a1 v2)
  | PTTrue, PTUnknown b2 | PTTrue, PTTrueReduced b2 => PTTrueReduced (combine v1 b2)
  | PTTrueReduced a1, PTUnknown b2
  | PTUnknown a1, PTTrueReduced b2
  | PTTrueReduced a1, PTTrueReduced b2 => PTTrueReduced (combine a1 b2)
  | PTTrue, PTTrue => PTTrue
  end.

Definition prod_truth_sound {A X : Type} (gamma : A -> X -> Prop)
  (P : X -> Prop) (v : A) (t : prod_truth A) : Prop :=
  match t with
  | PTUnreachable => forall x, gamma v x -> Logic.False
  | PTFalse => forall x, gamma v x -> ~ P x
  | PTTrue => forall x, gamma v x -> P x
  | PTTrueReduced v' => forall x, gamma v x -> P x /\ gamma v' x
  | PTUnknown v' => forall x, gamma v x -> P x -> gamma v' x
  end.

Theorem narrow_any_truth_sound :
  forall {A B X : Type} (gA : A -> X -> Prop) (gB : B -> X -> Prop)
    (P : X -> Prop) (v1 : A) (t1 : prod_truth A) (v2 : B) (t2 : prod_truth B),
  prod_truth_sound gA P v1 t1 ->
  prod_truth_sound gB P v2 t2 ->
  prod_truth_sound (fun p x => gA (fst p) x /\ gB (snd p) x) P (v1, v2)
    (narrow_any_truth pair v1 t1 v2 t2).
Proof.
  intros A B X gA gB P v1 t1 v2 t2 H1 H2.
  destruct t1, t2; simpl in *; intros x [Hx1 Hx2];
    try (exfalso; exact (H1 x Hx1));
    try (exfalso; exact (H2 x Hx2));
    try exact (H1 x Hx1);
    try exact (H2 x Hx2).
  - exfalso. exact (H1 x Hx1 (H2 x Hx2)).
  - exfalso. exact (H1 x Hx1 (proj1 (H2 x Hx2))).
  - exfalso. exact (H2 x Hx2 (H1 x Hx1)).
  - split; [exact (H1 x Hx1) | split; [exact Hx1 | exact (proj2 (H2 x Hx2))]].
  - split; [exact (H1 x Hx1) | split; [exact Hx1 | exact (H2 x Hx2 (H1 x Hx1))]].
  - exfalso. exact (H2 x Hx2 (proj1 (H1 x Hx1))).
  - split; [exact (proj1 (H1 x Hx1)) | split; [exact (proj2 (H1 x Hx1)) | exact Hx2]].
  - split; [exact (proj1 (H1 x Hx1)) | split; [exact (proj2 (H1 x Hx1)) | exact (proj2 (H2 x Hx2))]].
  - split; [exact (proj1 (H1 x Hx1)) | split; [exact (proj2 (H1 x Hx1)) | exact (H2 x Hx2 (proj1 (H1 x Hx1)))]].
  - split; [exact (H2 x Hx2) | split; [exact (H1 x Hx1 (H2 x Hx2)) | exact Hx2]].
  - split; [exact (proj1 (H2 x Hx2)) | split; [exact (H1 x Hx1 (proj1 (H2 x Hx2))) | exact (proj2 (H2 x Hx2))]].
  - intros HP. split; [exact (H1 x Hx1 HP) | exact (H2 x Hx2 HP)].
Qed.

(** ========================================================================= *)
(** Section 4: Clean API Exports for EvaGapApi.v                              *)
(** ========================================================================= *)

Definition api_ov_join (o1 o2 : offsm_val) : offsm_val := ov_join o1 o2.
Definition api_ov_narrow (o1 o2 : offsm_val) : option offsm_val := ov_narrow o1 o2.
Definition api_ov_is_included (o1 o2 : offsm_val) : bool := ov_is_included o1 o2.
Definition api_ov_inject_int (sz z : Z) : offsm_val := ov_inject_int sz z.
Definition api_ov_forward_unop (op : CvalTypes.unop) (o : offsm_val) : offsm_val :=
  ov_forward_unop op o.
Definition api_ov_forward_binop (op : CvalTypes.binop) (o1 o2 : offsm_val) : offsm_val :=
  ov_forward_binop op o1 o2.
Definition api_ov_shift (dir_left signed : bool) (n : Z) (o : offsm_val) : offsm_val :=
  ov_shift dir_left signed n o.
Definition api_ov_forward_cast (old_sz new_sz : Z) (signed : bool) (o : offsm_val) : offsm_val :=
  ov_forward_cast old_sz new_sz signed o.
Definition api_ov_backward_binop (op : CvalTypes.binop) (o1 o2 res : offsm_val)
  : option (offsm_val * offsm_val) :=
  ov_backward_binop op o1 o2 res.
Definition api_co_mutual_reduce (sz : Z) (p : cval_offsm_prod) : option cval_offsm_prod :=
  co_mutual_reduce sz p.
