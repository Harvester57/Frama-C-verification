(** * RteSound: soundness of the verified RTE generator

    Main theorem ([rte_expr_sound]): in a state where the variables of
    [e] are allocated as RTE assumes ([var_ok], [mem_ok]), if every
    alarm that the verified generator emits for [e] holds, then the
    evaluation of [e] raises no enabled undefined behavior:
    [eval fl en m e = Ub k -> ub_enabled fl k = false]. With every check
    on ([flags_all]) evaluation raises no undefined behavior at all
    ([rte_expr_sound_all]).

    The proof needs the soundness of the constant folder used by the
    trivial-alarm removal ([cfold_sound]): a folded constant is the value
    of the expression whenever the latter is defined. *)

From Stdlib Require Import ZArith Bool List Lia QArith.
From compcert Require Import IEEE754_extra Floats.
From RteVerified Require Import RteTypes RteFloat RteSem RteAlarms RteGen.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Evaluation inversion                                                    *)
(* ========================================================================= *)

Lemma bind_ok : forall {A B} (r : res A) (f : A -> res B) b,
  bind r f = Ok b -> exists a, r = Ok a /\ f a = Ok b.
Proof. intros A B [a|k|] f b H; simpl in H; try discriminate; eauto. Qed.

Lemma raise_ok : forall fl k v0 v, raise fl k v0 = Ok v -> v = v0.
Proof.
  intros fl k v0 v H; unfold raise in H.
  destruct (ub_is_c99 k || ub_enabled fl k); inversion H; auto.
Qed.

Lemma eval_unop_ok : forall fl en m op e1 t v,
  eval fl en m (EUnOp op e1 t) = Ok v ->
  exists v1, eval fl en m e1 = Ok v1 /\ unop_sem fl op t v1 = Ok v /\ fits t v = true.
Proof.
  intros fl en m op e1 t v H; cbn [eval typeof] in H.
  apply tc_ok in H as [H F]. apply bind_ok in H as (v1 & H1 & H2); eauto.
Qed.

Lemma eval_binop_ok : forall fl en m op e1 e2 t v,
  eval fl en m (EBinOp op e1 e2 t) = Ok v ->
  exists v1 v2, eval fl en m e1 = Ok v1 /\ eval fl en m e2 = Ok v2 /\
    binop_sem fl m op t v1 v2 = Ok v /\ fits t v = true.
Proof.
  intros fl en m op e1 e2 t v H; cbn [eval typeof] in H.
  apply tc_ok in H as [H F]. apply bind_ok in H as (v1 & H1 & H2).
  apply bind_ok in H2 as (v2 & H2 & H3); eauto 7.
Qed.

Lemma eval_cast_ok : forall fl en m t e1 v,
  eval fl en m (ECast t e1) = Ok v ->
  exists v1, eval fl en m e1 = Ok v1 /\ cast_sem fl m (typeof e1) t v1 = Ok v /\ fits t v = true.
Proof.
  intros fl en m t e1 v H; cbn [eval typeof] in H.
  apply tc_ok in H as [H F]. apply bind_ok in H as (v1 & H1 & H2); eauto.
Qed.

Lemma eval_unop_ub : forall fl en m op e1 t k,
  eval fl en m (EUnOp op e1 t) = Ub k ->
  eval fl en m e1 = Ub k \/ exists v1, eval fl en m e1 = Ok v1 /\ unop_sem fl op t v1 = Ub k.
Proof.
  intros fl en m op e1 t k H; cbn [eval typeof] in H. apply tc_ub in H.
  apply bind_ub in H as [H|(v1 & H1 & H2)]; eauto.
Qed.

Lemma eval_binop_ub : forall fl en m op e1 e2 t k,
  eval fl en m (EBinOp op e1 e2 t) = Ub k ->
  eval fl en m e1 = Ub k \/ eval fl en m e2 = Ub k \/
  exists v1 v2, eval fl en m e1 = Ok v1 /\ eval fl en m e2 = Ok v2 /\
    binop_sem fl m op t v1 v2 = Ub k.
Proof.
  intros fl en m op e1 e2 t k H; cbn [eval typeof] in H. apply tc_ub in H.
  apply bind_ub in H as [H|(v1 & H1 & H2)]; auto.
  apply bind_ub in H2 as [H2|(v2 & H2 & H3)]; eauto 8.
Qed.

Lemma eval_cast_ub : forall fl en m t e1 k,
  eval fl en m (ECast t e1) = Ub k ->
  eval fl en m e1 = Ub k \/
  exists v1, eval fl en m e1 = Ok v1 /\ cast_sem fl m (typeof e1) t v1 = Ub k.
Proof.
  intros fl en m t e1 k H; cbn [eval typeof] in H. apply tc_ub in H.
  apply bind_ub in H as [H|(v1 & H1 & H2)]; eauto.
Qed.

(* ========================================================================= *)
(* 2. Integer facts                                                           *)
(* ========================================================================= *)

Lemma pow2_pos : forall w, 0 <= w -> 0 < 2 ^ w.
Proof. intros; apply Z.pow_pos_nonneg; lia. Qed.

Lemma wrap_rng : forall s w z, rng_min s w <= z <= rng_max s w -> wrap s w z = z.
Proof.
  intros s w z H; unfold wrap, rng_min, rng_max, min_signed, max_signed, max_unsigned in *.
  destruct (Z_lt_le_dec w 0) as [Hw|Hw].
  { rewrite (Z.pow_neg_r 2 w Hw) in *; destruct s; try rewrite (Z.pow_neg_r 2 (w - 1)) in * by lia; lia. }
  destruct s.
  - destruct (Z.eq_dec w 0) as [->|Hw0].
    { simpl in H. lia. }
    assert (E : 2 ^ w = 2 * 2 ^ (w - 1)).
    { rewrite <- Z.pow_succ_r by lia. f_equal; lia. }
    assert (P := pow2_pos (w - 1) ltac:(lia)).
    destruct (Z_lt_le_dec z 0) as [Hz|Hz].
    + assert (M : z mod 2 ^ w = z + 2 ^ w).
      { symmetry; apply (Z.mod_unique_pos z (2 ^ w) (-1)); lia. }
      rewrite M. destruct (2 ^ (w - 1) <=? z + 2 ^ w) eqn:B; apply Z.leb_le in B || apply Z.leb_gt in B; lia.
    + rewrite Z.mod_small by lia.
      destruct (2 ^ (w - 1) <=? z) eqn:B; apply Z.leb_le in B || apply Z.leb_gt in B; lia.
  - rewrite Z.mod_small by lia; reflexivity.
Qed.

Lemma wrap_ik : forall k z, ik_min k <= z <= ik_max k -> wrap (ik_signed k) (ik_bits k) z = z.
Proof.
  intros k z H. destruct k; try (apply wrap_rng; exact H).
  unfold wrap; simpl in *. rewrite Z.mod_small; lia.
Qed.

Lemma ik_min_le_0 : forall k, ik_min k <= 0.
Proof. destruct k; cbv; discriminate. Qed.

Lemma ik_max_ge_0 : forall k, 0 <= ik_max k.
Proof. destruct k; cbv; discriminate. Qed.

Lemma dst_range_wrap : forall t s w lo hi z, dst_range t = Some (s, w, lo, hi) ->
  lo <= z <= hi -> wrap s w z = z.
Proof.
  intros t s w lo hi z H Hz; unfold dst_range in H.
  destruct (unroll t); inversion H; subst; auto using wrap_rng, wrap_ik.
Qed.

Lemma dst_range_int : forall t s w lo hi, dst_range t = Some (s, w, lo, hi) ->
  exists k, ty_int_kind t = Some k.
Proof.
  intros t s w lo hi H; unfold dst_range, ty_int_kind in *; destruct (unroll t); inversion H; eauto.
Qed.

Lemma int_res_ok : forall fl k r v, int_res fl k r = Ok v ->
  (v = VInt r /\ ik_min k <= r <= ik_max k) \/
  (v = VInt (wrap false (ik_bits k) r) /\ ik_signed k = false).
Proof.
  intros fl k r v H; unfold int_res in H.
  destruct (in_range (ik_min k) (ik_max k) r) eqn:E.
  - inversion H; left; split; auto; apply in_range_iff; auto.
  - destruct (ik_signed k) eqn:S; [discriminate|]. apply raise_ok in H; right; auto.
Qed.

(** The integer an [Ok] value of an integer kind carries. *)
Lemma fits_int : forall t k v, ty_int_kind t = Some k -> fits t v = true ->
  exists z, v = VInt z /\ ik_min k <= z <= ik_max k.
Proof.
  intros t k v Hk F; unfold fits, ty_int_kind in *.
  destruct (unroll t); inversion Hk; subst; destruct v; try discriminate;
    eexists; split; try reflexivity; apply in_range_iff; auto.
Qed.

Lemma mem_ok_null : forall m, mem_ok m -> ptr_int m 0 0 = 0.
Proof. intros m [_ H]; unfold ptr_int; rewrite H; reflexivity. Qed.

(* ========================================================================= *)
(* 3. Constant folding is sound ([Cil.constFoldToInt])                        *)
(* ========================================================================= *)

Lemma flit_sound : forall fl en m e zo v, flit e = Some zo -> eval fl en m e = Ok v ->
  (exists x, v = VF64 x /\ ZofB _ _ x = zo) \/ (exists x, v = VF32 x /\ ZofB _ _ x = zo).
Proof.
  intros fl en m e zo v Hf He.
  destruct e as [| x | x | | | | | op e1 t | | | |]; simpl in Hf; try discriminate.
  - inversion Hf; subst. cbn [eval typeof] in He. apply tc_ok in He as [He _].
    unfold fres32 in He; destruct (special32 fl x); [apply raise_ok in He|inversion He]; subst; eauto.
  - inversion Hf; subst. cbn [eval typeof] in He. apply tc_ok in He as [He _].
    unfold fres64 in He; destruct (special64 fl x); [apply raise_ok in He|inversion He]; subst; eauto.
  - destruct op; try discriminate; destruct e1 as [| x | x | | | | | | | | |]; try discriminate;
      inversion Hf; subst; apply eval_unop_ok in He as (v1 & H1 & H2 & _);
      cbn [eval typeof] in H1; apply tc_ok in H1 as [H1 _].
    + unfold fres32 in H1; destruct (special32 fl x); [apply raise_ok in H1|inversion H1]; subst;
        simpl in H2; unfold fres32 in H2;
        (destruct (special32 fl (Float32.neg x)); [apply raise_ok in H2|inversion H2]); subst; eauto.
    + unfold fres64 in H1; destruct (special64 fl x); [apply raise_ok in H1|inversion H1]; subst;
        simpl in H2; unfold fres64 in H2;
        (destruct (special64 fl (Float.neg x)); [apply raise_ok in H2|inversion H2]); subst; eauto.
Qed.

Definition cval (v : val) (c : Z) : Prop := v = VInt c \/ (v = VPtr 0 0 /\ c = 0).

Lemma cast_int_ok : forall fl src dst a v s w lo hi,
  dst_range dst = Some (s, w, lo, hi) -> cast_int fl src dst a = Ok v ->
  v = VInt (if is_bool_ty dst then b2z (negb (a =? 0)) else wrap s w a).
Proof.
  intros fl src dst a v s w lo hi Hd H; unfold cast_int in H.
  destruct (is_bool_ty dst); [inversion H; auto|]. rewrite Hd in H.
  destruct (in_range lo hi a) eqn:E.
  - inversion H; subst; f_equal; symmetry; eapply dst_range_wrap; eauto; apply in_range_iff; auto.
  - destruct (is_narrowing src dst); [apply raise_ok in H|inversion H]; subst; auto.
Qed.

Lemma dst_range_unroll : forall t s w lo hi, dst_range t = Some (s, w, lo, hi) ->
  match unroll t with TInt _ | TEnum _ | TBitfield _ _ => True | _ => False end.
Proof. intros t s w lo hi H; unfold dst_range in H; destruct (unroll t); try discriminate; auto. Qed.

Definition is_cmp (op : binop) : bool :=
  match op with Lt | Gt | Le | Ge | Eq | Ne => true | _ => false end.

Definition binop_int_spec (op : binop) (k : ikind) (a b z : Z) : Prop :=
  let s := ik_signed k in
  let w := ik_bits k in
  match op with
  | PlusA => z = wrap s w (a + b)
  | MinusA => z = wrap s w (a - b)
  | Mult => z = wrap s w (a * b)
  | Div => b <> 0 /\ z = wrap s w (Z.quot a b)
  | Mod => b <> 0 /\ z = wrap s w (Z.rem a b)
  | Shiftlt => 0 <= b < w /\ z = wrap s w (a * 2 ^ b)
  | Shiftrt => 0 <= b < w /\ z = wrap s w (Z.shiftr a b)
  | BAnd => z = wrap s w (Z.land a b)
  | BOr => z = wrap s w (Z.lor a b)
  | BXor => z = wrap s w (Z.lxor a b)
  | _ => True
  end.

Lemma int_res_wrap : forall fl k r z, int_res fl k r = Ok (VInt z) ->
  ik_min k <= z <= ik_max k -> z = wrap (ik_signed k) (ik_bits k) r.
Proof.
  intros fl k r z H R. apply int_res_ok in H as [[HH R']|[HH S]]; inversion HH; subst.
  - symmetry; apply wrap_ik; auto.
  - rewrite S; reflexivity.
Qed.

(** An integer result of a non-comparison operator comes from integer
    operands, and is the wrapped mathematical result. *)
Lemma binop_int_inv : forall fl m op t v1 v2 z k,
  ty_int_kind t = Some k -> ik_min k <= z <= ik_max k ->
  binop_sem fl m op t v1 v2 = Ok (VInt z) -> is_cmp op = false ->
  exists a b, v1 = VInt a /\ v2 = VInt b /\ binop_int_spec op k a b z.
Proof.
  intros fl m op t v1 v2 z k Hk R H Cmp.
  destruct op; try discriminate Cmp; destruct v1 as [a|f1|f1|p1 q1|i1]; destruct v2 as [b|f2|f2|p2 q2|i2];
    cbn [binop_sem] in H; try discriminate; rewrite ?Hk in H;
    try (destruct (fop64 _ _ _); [unfold fres64 in H; destruct (special64 fl _);
         [apply raise_ok in H|]; discriminate|discriminate]);
    try (destruct (fop32 _ _ _); [unfold fres32 in H; destruct (special32 fl _);
         [apply raise_ok in H|]; discriminate|discriminate]);
    try (unfold obj_check in H; destruct (_ || _); discriminate);
    exists a, b; split; auto; split; auto; cbn [binop_int_spec].
  all: try (eapply int_res_wrap; eauto; fail).
  all: try (inversion H; auto; fail).
  - destruct (b =? 0) eqn:E; simpl in H; [discriminate|]. apply Z.eqb_neq in E.
    destruct (ik_signed k && negb (in_range (ik_min k) (ik_max k) (Z.quot a b))); [discriminate|].
    inversion H; subst; split; auto; symmetry; apply wrap_ik; auto.
  - destruct (b =? 0) eqn:E; simpl in H; [discriminate|]. apply Z.eqb_neq in E.
    destruct (ik_signed k && negb (in_range (ik_min k) (ik_max k) (Z.quot a b))); [discriminate|].
    inversion H; subst; split; auto; symmetry; apply wrap_ik; auto.
  - destruct (shift_count_ok k b) eqn:E; simpl in H; [|discriminate].
    unfold shift_count_ok in E; apply andb_true_iff in E as [E1 E2];
      apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    destruct (ik_signed k && (a <? 0)); [discriminate|].
    split; [lia|]. eapply int_res_wrap; eauto.
  - destruct (shift_count_ok k b) eqn:E; simpl in H; [|discriminate].
    unfold shift_count_ok in E; apply andb_true_iff in E as [E1 E2];
      apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    split; [lia|].
    destruct (ik_signed k && (a <? 0)); [apply raise_ok in H|]; inversion H; subst;
      symmetry; apply wrap_ik; auto.
Qed.

Theorem cfold_sound : forall fl en m e c v, mem_ok m ->
  cfold e = Some c -> eval fl en m e = Ok v -> cval v c.
Proof.
  intros fl en m e; induction e as [z k | x | x | lv | t | e1 IH1 | t | op e1 IH1 t
                                    | op e1 IH1 e2 IH2 t | t e1 IH1 | lv | lv];
    intros c v Hm Hc He; cbn [cfold] in Hc; try discriminate.
  - (* EConst *)
    inversion Hc; subst. cbn [eval] in He. apply tc_ok in He as [He _]; inversion He; left; auto.
  - cbn [eval] in He. apply tc_ok in He as [He _]; inversion He; inversion Hc; left; auto.
  - cbn [eval] in He. apply tc_ok in He as [He _]; inversion He; inversion Hc; left; auto.
  - cbn [eval] in He. apply tc_ok in He as [He _]; inversion He; inversion Hc; left; auto.
  - (* EUnOp *)
    destruct (ty_int_kind t) as [k|] eqn:Hk; [|discriminate].
    destruct (cfold e1) as [c1|] eqn:Hc1; [|discriminate].
    apply eval_unop_ok in He as (v1 & H1 & H2 & F).
    destruct (IH1 c1 v1 Hm eq_refl H1) as [->|[-> ->]].
    + destruct op; cbn [unop_sem] in H2; rewrite ?Hk in H2.
      * destruct (ik_signed k) eqn:S.
        -- destruct (int_res_ok _ _ _ _ H2) as [[-> R]|[-> S']].
           ++ left; inversion Hc; subst; f_equal.
              pose proof (wrap_ik k (- c1) R) as W; rewrite S in W; unfold wrap in W; exact (eq_sym W).
           ++ congruence.
        -- inversion H2; subst; left; inversion Hc; subst; unfold wrap; reflexivity.
      * inversion H2; inversion Hc; left; reflexivity.
      * inversion H2; inversion Hc; left; reflexivity.
    + destruct op; cbn [unop_sem] in H2; try discriminate.
      inversion H2; inversion Hc; left; reflexivity.
  - (* EBinOp *)
    destruct (ty_int_kind t) as [k|] eqn:Hk; [|discriminate].
    apply eval_binop_ok in He as (v1 & v2 & H1 & H2 & H3 & F).
    destruct (fits_int _ _ _ Hk F) as (z & -> & Rz).
    left; f_equal.
    assert (C1 : forall c1, cfold e1 = Some c1 -> cval v1 c1) by (intros; eapply IH1; eauto).
    assert (C2 : forall c2, cfold e2 = Some c2 -> cval v2 c2) by (intros; eapply IH2; eauto).
    clear IH1 IH2. pose proof (ik_min_le_0 k). pose proof (ik_max_ge_0 k).
    assert (W0 : wrap (ik_signed k) (ik_bits k) 0 = 0) by (apply wrap_ik; lia).
    destruct (is_cmp op) eqn:Cmp.
    + destruct (cfold e1) as [c1|] eqn:Hc1; [|destruct op; discriminate].
      destruct (cfold e2) as [c2|] eqn:Hc2; [|destruct op; discriminate].
      destruct (C1 c1 eq_refl) as [->|[-> ->]]; destruct (C2 c2 eq_refl) as [->|[-> ->]];
        destruct op; try discriminate Cmp; cbn [binop_sem zcmp option_map] in H3, Hc;
        inversion H3; inversion Hc; subst; reflexivity.
    + destruct (binop_int_inv _ _ _ _ _ _ _ _ Hk Rz H3 Cmp) as (a & b & -> & -> & S).
      assert (A : forall c1, cfold e1 = Some c1 -> a = c1)
        by (intros c1 E; destruct (C1 c1 E) as [HH|[HH _]]; inversion HH; auto).
      assert (B : forall c2, cfold e2 = Some c2 -> b = c2)
        by (intros c2 E; destruct (C2 c2 E) as [HH|[HH _]]; inversion HH; auto).
      clear C1 C2 H1 H2 H3 F.
      destruct (cfold e1) as [c1|]; [rewrite <- (A c1 eq_refl) in Hc|];
      (destruct (cfold e2) as [c2|]; [rewrite <- (B c2 eq_refl) in Hc|]);
      destruct op; try discriminate Cmp; cbn [binop_int_spec] in S; cbn [is_zero_opt orb] in Hc;
      try discriminate;
      repeat match goal with
      | H : Some _ = Some _ |- _ => injection H as H; subst
      | H : context [if ?b then _ else _] |- _ => let E := fresh "E" in destruct b eqn:E
      | H : context [match ?x with 0 => _ | _ => _ end] |- _ => destruct x
      | H : _ /\ _ |- _ => destruct H
      end; try discriminate;
      rewrite ?Z.mul_0_l, ?Z.mul_0_r, ?Z.land_0_l, ?Z.land_0_r, ?Z.shiftr_0_l in *;
      try (subst; reflexivity); try (subst; rewrite W0; reflexivity); try (subst; congruence).
  - (* ECast *)
    destruct (dst_range t) as [[[[s w] lo] hi]|] eqn:Hd.
    + apply eval_cast_ok in He as (v1 & H1 & H2 & F).
      pose proof (dst_range_unroll _ _ _ _ _ Hd) as Hu.
      destruct (cfold e1) as [c1|] eqn:Hc1.
      * destruct (IH1 c1 v1 Hm eq_refl H1) as [->|[-> ->]].
        -- unfold cast_sem in H2. destruct (unroll t); try contradiction;
             apply (cast_int_ok _ _ _ _ _ _ _ _ _ Hd) in H2; subst; left;
             destruct (is_bool_ty t); inversion Hc; reflexivity.
        -- unfold cast_sem in H2. rewrite (mem_ok_null _ Hm) in H2.
           destruct (unroll t); try contradiction;
           (destruct (is_bool_ty t) eqn:B; [inversion H2; inversion Hc; left; reflexivity|]);
           rewrite Hd in H2;
           (destruct (in_range lo hi 0) eqn:E;
            [inversion H2; inversion Hc; left; f_equal; symmetry;
             eapply dst_range_wrap; eauto; apply in_range_iff; auto|]);
           (destruct (is_narrowing (TPtr TVoid) t && negb (is_intptr_name t));
            [apply raise_ok in H2|inversion H2]); subst; inversion Hc; left; reflexivity.
      * destruct (flit e1) as [[i|]|] eqn:Hf; try discriminate.
        destruct (negb (is_bool_ty t) && (lo <=? i) && (i <=? hi)) eqn:B; [|discriminate].
        inversion Hc; subst. apply andb_true_iff in B as [B B2]; apply andb_true_iff in B as [B B1].
        apply negb_true_iff in B.
        destruct (flit_sound _ _ _ _ _ _ Hf H1) as [(x & -> & Hx)|(x & -> & Hx)];
          unfold cast_sem in H2; destruct (unroll t); try contradiction;
          rewrite Hx in H2; unfold cast_f2i in H2; rewrite B, Hd in H2;
          (destruct (in_range lo hi c) eqn:E; [inversion H2; left; reflexivity|]);
          unfold in_range in E; rewrite B1, B2 in E; discriminate.
    + destruct (is_ptr t) eqn:Hp; [|discriminate].
      apply eval_cast_ok in He as (v1 & H1 & H2 & F).
      destruct (IH1 c v1 Hm Hc H1) as [->|[-> ->]]; unfold cast_sem in H2; unfold is_ptr in Hp;
        destruct (unroll t); try discriminate.
      * destruct c; try discriminate; inversion H2; right; auto.
      * destruct (aligned m 0 0 t0); inversion H2; right; auto.
Qed.

(* ========================================================================= *)
(* 4. Alignment ([Rte.pointer_alignment], [trivially_aligned])                *)
(* ========================================================================= *)

Definition vars_ok (en : env) (m : mem) (l : list var) : Prop :=
  forall v, In v l -> var_ok en m v.

Lemma vars_ok_app : forall en m l1 l2, vars_ok en m (l1 ++ l2) <-> vars_ok en m l1 /\ vars_ok en m l2.
Proof.
  unfold vars_ok; split.
  - intros H; split; intros v Hv; apply H; apply in_or_app; auto.
  - intros [H1 H2] v Hv; apply in_app_or in Hv as [Hv|Hv]; auto.
Qed.

Lemma mod_trans : forall x a t, 1 <= a -> 1 <= t -> x mod a = 0 -> a mod t = 0 -> x mod t = 0.
Proof.
  intros x a t Ha Ht H1 H2.
  apply Z.mod_divide in H1; [|lia]. apply Z.mod_divide in H2; [|lia].
  apply Z.mod_divide; [lia|]. eapply Z.divide_trans; eauto.
Qed.

Lemma strip_casts_vars : forall e, vars_exp (strip_casts e) = vars_exp e.
Proof. induction e; simpl; auto. Qed.

Lemma cast_int_vint : forall fl src dst a v, cast_int fl src dst a = Ok v -> exists z, v = VInt z.
Proof.
  intros fl src dst a v H; unfold cast_int in H.
  destruct (is_bool_ty dst); [inversion H; eauto|].
  destruct (dst_range dst) as [[[[s w] lo] hi]|]; [|discriminate].
  destruct (in_range lo hi a); [inversion H; eauto|].
  destruct (is_narrowing src dst); [apply raise_ok in H|inversion H]; subst; eauto.
Qed.

Lemma cast_f2i_vint : forall dst zo b v, cast_f2i dst zo b = Ok v -> exists z, v = VInt z.
Proof.
  intros dst zo b v H; unfold cast_f2i in H.
  destruct (is_bool_ty dst); [inversion H; eauto|].
  destruct (dst_range dst) as [[[[s w] lo] hi]|]; destruct zo as [n|]; try discriminate.
  destruct (in_range lo hi n); inversion H; eauto.
Qed.

(** The pointer results of a conversion. *)
Lemma cast_sem_ptr : forall fl m src dst v1 b o, cast_sem fl m src dst v1 = Ok (VPtr b o) ->
  (exists u, unroll dst = TPtr u /\ aligned m b o u = true /\ v1 = VPtr b o) \/
  (v1 = VInt 0 /\ b = 0 /\ o = 0).
Proof.
  intros fl m src dst v1 b o H; unfold cast_sem in H.
  destruct (unroll dst) eqn:U; destruct v1 as [z|x1|x2|b1 o1|f1]; try discriminate.
  all: try (apply cast_int_vint in H as (zz & HH); discriminate).
  all: try (apply cast_f2i_vint in H as (zz & HH); discriminate).
  all: try (match type of H with context [match ?c with FFloat => _ | FDouble => _ end] =>
              destruct c end; simpl in H; try discriminate;
            unfold fres32 in H; destruct (special32 fl _); try apply raise_ok in H; discriminate).
  all: try (destruct (is_bool_ty dst); simpl in H; try discriminate;
            destruct (dst_range dst) as [[[[s0 w0] lo0] hi0]|]; simpl in H; try discriminate;
            destruct (in_range lo0 hi0 (ptr_int m b1 o1)); simpl in H; try discriminate;
            destruct (is_narrowing (TPtr TVoid) dst && negb (is_intptr_name dst)); simpl in H;
            try apply raise_ok in H; discriminate).
  - destruct z; try discriminate; inversion H; subst; right; auto.
  - destruct (aligned m b1 o1 t) eqn:A; inversion H; subst; left; eauto.
Qed.

(** Casts never change a non-null pointer: a pointer value of a cast
    chain is the value of its innermost operand. *)
Lemma strip_casts_ptr : forall fl en m e b o, eval fl en m e = Ok (VPtr b o) ->
  (b = 0 /\ o = 0) \/ eval fl en m (strip_casts e) = Ok (VPtr b o).
Proof.
  intros fl en m e; induction e; intros b o H; cbn [strip_casts]; auto.
  apply eval_cast_ok in H as (v1 & H1 & H2 & _).
  apply cast_sem_ptr in H2 as [(u & _ & _ & ->)|(_ & -> & ->)]; auto.
Qed.

Lemma aligned_of_mod : forall m b o t, ptr_int m b o mod alignof t = 0 -> aligned m b o t = true.
Proof. intros m b o t H; unfold aligned; destruct (unroll t); rewrite ?H; reflexivity. Qed.

Lemma aligned_null : forall m t, mem_ok m -> aligned m 0 0 t = true.
Proof. intros m t Hm; apply aligned_of_mod; rewrite (mem_ok_null _ Hm); reflexivity. Qed.

Lemma load_ok : forall m t a v, load m t a = Ok v -> m_cont m (fst a) (snd a) = Some v.
Proof.
  intros m t [b o] v H; unfold load in H; cbn [fst snd].
  destruct (negb (is_scalar t)); [discriminate|]. destruct (negb (valid_access m b o t)); [discriminate|].
  destruct (m_cont m b o) as [x|]; [|discriminate].
  destruct (is_bool_ty t).
  - destruct x as [[|[p|p|]|p]|x|x|bb oo|f]; simpl in H; inversion H; subst; auto.
  - inversion H; subst; auto.
Qed.

Lemma eval_lval_ok : forall fl en m lv v, eval fl en m (ELval lv) = Ok v ->
  exists a, eval_lval fl en m lv = Ok a /\ eval_align fl en m lv = Ok tt /\
            load m (typeof_lval lv) a = Ok v.
Proof.
  intros fl en m lv v H; cbn [eval typeof] in H. apply tc_ok in H as [H _].
  apply bind_ok in H as (a & H1 & H2). apply bind_ok in H2 as ([] & H2 & H3); eauto.
Qed.

Lemma fits_ptr : forall t b o, fits t (VPtr b o) = true -> exists u, unroll t = TPtr u.
Proof.
  intros t b o H; unfold fits in H; destruct (unroll t); try destruct f; simpl in H;
    try discriminate; eauto.
Qed.

(** [Rte.trivially_aligned] answers [Yes] only for aligned pointers. *)
Lemma trivially_aligned_sound : forall fl en m e pt b o, mem_ok m ->
  vars_ok en m (vars_exp e) -> eval fl en m e = Ok (VPtr b o) ->
  trivially_aligned e pt = Some true -> aligned m b o pt = true.
Proof.
  intros fl en m e pt b o Hm Hv He H. unfold trivially_aligned in H.
  destruct (strip_casts_ptr _ _ _ _ _ _ He) as [[-> ->]|Hs]; [apply aligned_null; auto|].
  rewrite <- strip_casts_vars in Hv.
  remember (strip_casts e) as e' eqn:Ee. clear He Ee.
  pose proof (eval_fits _ _ _ _ _ Hs) as F. destruct (fits_ptr _ _ _ F) as (u & Hu).
  assert (Hk : ty_int_kind (typeof e') = None) by (unfold ty_int_kind; rewrite Hu; reflexivity).
  destruct (unroll pt) eqn:U; try (unfold aligned; rewrite U; reflexivity);
    apply aligned_of_mod; rewrite Hk in H;
    destruct (is_void_or_fun_ptr (typeof e')) eqn:V; try discriminate;
    destruct e' as [| | |[[v|eh] [|fty foff o'|i o']]| | | | | | |[[v|eh] [|fty foff o'|i o']]
                    |[[v|eh] [|fty foff o'|i o']]]; try discriminate.
  all: assert (Hvar : var_ok en m v) by (apply Hv; simpl; auto).
  all: destruct Hvar as (_ & _ & _ & Halign & Hptr).
  (* local pointer variable *)
  all: try (destruct (negb (vglob v) && negb (vaddrof v) && (alignof (pointee (typeof (ELval (LV (LVar v) ONo)))) mod alignof pt =? 0)) eqn:C; [|discriminate];
            apply andb_true_iff in C as [C C3]; apply andb_true_iff in C as [C1 C2];
            apply negb_true_iff in C1; apply negb_true_iff in C2; apply Z.eqb_eq in C3;
            apply eval_lval_ok in Hs as ((bb & oo) & Hl & _ & Hld);
            cbn [eval_lval eval_lhost eval_offset bind typeof_lhost] in Hl; inversion Hl; subst;
            apply load_ok in Hld; cbn [fst snd] in Hld;
            specialize (Hptr C1 C2 b o Hld);
            cbn [typeof typeof_lval offset_type] in Hu, V, C3;
            unfold aligned, is_void_or_fun_ptr, pointee in Hptr, V, C3; rewrite Hu in Hptr, V, C3;
            destruct (unroll u); try discriminate;
            (eapply mod_trans; [apply alignof_pos | apply alignof_pos | | exact C3]);
            apply Z.eqb_eq; exact Hptr).
  (* address of a variable *)
  all: destruct (alignof (vtype v) mod alignof pt =? 0) eqn:C; try discriminate;
    apply Z.eqb_eq in C;
    cbn [eval typeof eval_lval eval_lhost eval_offset bind typeof_lhost] in Hs;
    apply tc_ok in Hs as [Hs _]; inversion Hs; subst;
    (eapply mod_trans; [apply alignof_pos | apply alignof_pos | exact Halign | exact C]).
Qed.

Lemma aligned_of_holds : forall q fl en m e pt b o, mem_ok m ->
  eval fl en m e = Ok (VPtr b o) -> holds q fl en m (AUnalignedPointer (strip_casts e) pt) ->
  aligned m b o pt = true.
Proof.
  intros q fl en m e pt b o Hm He H.
  destruct (strip_casts_ptr _ _ _ _ _ _ He) as [[-> ->]|Hs]; [apply aligned_null; auto|].
  unfold holds in H; cbn [create_pred eval_pred] in H; rewrite Hs in H.
  injection H as H'. apply aligned_of_mod. apply Z.eqb_eq; exact H'.
Qed.

Theorem pointer_alignment_sound : forall q fl en m rt e t b o, mem_ok m ->
  vars_ok en m (vars_exp e) -> eval fl en m e = Ok (VPtr b o) ->
  all_hold q fl en m (pointer_alignment rt e t) -> aligned m b o (pointee t) = true.
Proof.
  intros q fl en m rt e t b o Hm Hv He H. unfold pointer_alignment in H.
  destruct (negb rt).
  - eapply aligned_of_holds; eauto. apply (H _ false); left; reflexivity.
  - destruct (trivially_aligned e (pointee t)) as [[]|] eqn:T.
    + eapply trivially_aligned_sound; eauto.
    + eapply aligned_of_holds; eauto. apply (H _ true); left; reflexivity.
    + eapply aligned_of_holds; eauto. apply (H _ false); left; reflexivity.
Qed.

(* ========================================================================= *)
(* 5. Memory accesses ([Rte.lval_assertion], [valid_index])                   *)
(* ========================================================================= *)

Lemma all_hold_in : forall q fl en m l a inv, all_hold q fl en m l -> In (a, inv) l -> holds q fl en m a.
Proof. intros q fl en m l a inv H Hin; exact (H a inv Hin). Qed.

Lemma eval_offset_block : forall fl en m o t b cur b' fin,
  eval_offset fl en m t o (b, cur) = Ok (b', fin) -> b' = b.
Proof.
  intros fl en m o; induction o as [|fty foff o' IH|i o' IH]; intros t b cur b' fin H;
    cbn [eval_offset] in H.
  - inversion H; auto.
  - eapply IH; exact H.
  - apply bind_ok in H as (v & _ & H). destruct v; try discriminate.
    destruct (unroll t); try discriminate. eapply IH; exact H.
Qed.


Lemma check_access_def : forall q fl en m lv acc o t in_s a a',
  eval_offset fl en m t o a = Ok a' ->
  In (AMemAccess lv acc, false) (check_access q fl lv acc true o t in_s).
Proof.
  intros q fl en m lv acc o; induction o as [|fty foff o' IH|i o' IH]; intros t in_s a a' H;
    cbn [eval_offset check_access] in *.
  - left; reflexivity.
  - eapply IH; exact H.
  - apply bind_ok in H as (v & _ & H). destruct v; try discriminate.
    destruct (unroll t) as [| | | | | |bt [n|] | | | ]; try discriminate.
    + destruct (f_safe_arrays fl || negb in_s).
      * destruct (valid_index q (f_remove_trivial fl) i n) as [al fb].
        apply in_or_app; right; rewrite orb_true_l; eapply IH; exact H.
      * eapply IH; exact H.
    + eapply IH; exact H.
Qed.

Lemma ik_min_unsigned : forall k, ik_signed k = false -> ik_min k = 0.
Proof. destruct k; simpl; intros; try discriminate; reflexivity. Qed.

Lemma index_lower : forall q fl en m i z, eval fl en m i = Ok (VInt z) ->
  holds q fl en m (AIndexBound i None) -> 0 <= z.
Proof.
  intros q fl en m i z He H; unfold holds in H; cbn [create_pred eval_pred eval_term obind] in H.
  rewrite (eval_tc_int _ _ _ _ _ He) in H; cbn [obind eval_rel] in H.
  injection H as H; apply Z.leb_le; exact H.
Qed.

Lemma index_upper : forall q fl en m i z n, eval fl en m i = Ok (VInt z) ->
  holds q fl en m (AIndexBound i (Some n)) -> z < n.
Proof.
  intros q fl en m i z n He H; unfold holds in H; cbn [create_pred eval_pred eval_term obind] in H.
  rewrite (eval_tc_int _ _ _ _ _ He) in H; cbn [obind eval_rel] in H.
  injection H as H; apply Z.ltb_lt; exact H.
Qed.

Lemma cfold_int : forall fl en m e c z, mem_ok m -> cfold e = Some c ->
  eval fl en m e = Ok (VInt z) -> z = c.
Proof.
  intros fl en m e c z Hm Hc He. destruct (cfold_sound _ _ _ _ _ _ Hm Hc He) as [H|[H _]];
    inversion H; auto.
Qed.

(** The index alarms of [Rte.valid_index] (and their trivial removal)
    put the index inside a non-empty array. *)
Lemma valid_index_sound : forall q fl en m rt i n z, mem_ok m -> 0 < n ->
  eval fl en m i = Ok (VInt z) ->
  all_hold q fl en m (fst (valid_index q_verified rt i n)) -> 0 <= z < n.
Proof.
  intros q fl en m rt i n z Hm Hn He H. unfold valid_index in H; cbn [fst] in H.
  destruct (n =? 0) eqn:E0; [apply Z.eqb_eq in E0; lia|].
  assert (Lo : all_hold q fl en m [(AIndexBound i None, false)] -> 0 <= z)
    by (intros HH; eapply index_lower; eauto; apply (HH _ false); left; reflexivity).
  assert (Up : all_hold q fl en m [(AIndexBound i (Some n), false)] -> z < n)
    by (intros HH; eapply index_upper; eauto; apply (HH _ false); left; reflexivity).
  destruct rt; [|apply all_hold_app in H as [H1 H2]; auto].
  apply all_hold_app in H as [H1 H2]. split.
  - destruct (match cfold i with Some c => 0 <=? c | None => false end || is_unsigned_ty (typeof i)) eqn:N;
      [|apply Lo; exact H1].
    apply orb_true_iff in N as [N|N].
    + destruct (cfold i) as [c|] eqn:Hc; [|discriminate].
      rewrite (cfold_int _ _ _ _ _ _ Hm Hc He); apply Z.leb_le; exact N.
    + unfold is_unsigned_ty in N. destruct (ty_int_kind (typeof i)) as [k|] eqn:Hk; [|discriminate].
      pose proof (eval_int_range _ _ _ _ _ _ He Hk). apply negb_true_iff in N.
      rewrite (ik_min_unsigned _ N) in *; lia.
  - destruct (match cfold i with Some c => c <? n | None => false end) eqn:P; [|apply Up; exact H2].
    destruct (cfold i) as [c|] eqn:Hc; [|discriminate].
    rewrite (cfold_int _ _ _ _ _ _ Hm Hc He); apply Z.ltb_lt; exact P.
Qed.

(** [check_array_access]: either the access ends with a [\valid] alarm,
    or every index is checked and the final offset stays inside the
    object the offset starts from. *)
Lemma check_access_sound : forall q fl en m lv acc o t def in_s b cur b' fin N, mem_ok m ->
  wf_offset t o -> eval_offset fl en m t o (b, cur) = Ok (b', fin) ->
  all_hold q fl en m (check_access q_verified fl lv acc def o t in_s) ->
  In (AMemAccess lv acc, false) (check_access q_verified fl lv acc def o t in_s) \/
  (0 <= cur -> cur + sizeof t <= N -> 0 <= fin /\ fin + sizeof (offset_type t o) <= N).
Proof.
  intros q fl en m lv acc o; induction o as [|fty foff o' IH|i o' IH];
    intros t def in_s b cur b' fin N Hm Hw He H; cbn [eval_offset check_access offset_type wf_offset] in *.
  - inversion He; subst. destruct def; [left; left; reflexivity|right; auto].
  - destruct Hw as (_ & Hf1 & Hf2 & Hw).
    destruct (IH fty def true b (cur + foff) b' fin N Hm Hw He H) as [L|R]; [left; exact L|].
    right; intros H1 H2; apply R; lia.
  - apply bind_ok in He as (v & Hi & He). destruct v as [z| | | |]; try discriminate.
    destruct (unroll t) as [| | | | | |bt [n|] | | | ] eqn:U; try discriminate.
    + destruct Hw as [Hn Hw].
      assert (Sz : sizeof t = Z.max 0 n * sizeof bt) by (rewrite <- sizeof_unroll, U; reflexivity).
      pose proof (sizeof_nonneg bt).
      destruct (f_safe_arrays fl || negb in_s).
      * destruct (valid_index q_verified (f_remove_trivial fl) i n) as [al fb] eqn:VI.
        apply all_hold_app in H as [Hal Hrest].
        assert (Fb : fb = (n <=? 0)) by (unfold valid_index in VI; inversion VI; reflexivity).
        destruct (n <=? 0) eqn:Np.
        -- left; apply in_or_app; right; subst fb; rewrite orb_true_r; eapply check_access_def; exact He.
        -- apply Z.leb_gt in Np. rewrite Fb, orb_false_r in *.
           assert (Hz : 0 <= z < n).
           { eapply valid_index_sound; eauto. rewrite VI; exact Hal. }
           destruct (IH bt def in_s b (cur + z * sizeof bt) b' fin N Hm Hw He Hrest) as [L|R].
           ++ left; apply in_or_app; right; exact L.
           ++ right; intros H1 H2; apply R; [nia|]. rewrite Sz in H2. nia.
      * left; eapply check_access_def; exact He.
    + left; eapply check_access_def; exact He.
Qed.

Lemma mem_access_holds : forall q fl en m lv acc b o,
  eval_lval fl en m lv = Ok (b, o) -> holds q fl en m (AMemAccess lv acc) ->
  valid_access m b o (typeof_lval lv) = true.
Proof.
  intros q fl en m lv acc b o He H; unfold holds in H.
  destruct acc; cbn [create_pred eval_pred] in H; rewrite He in H; injection H as H; exact H.
Qed.

(** [Rte.lval_assertion]: the alarms make the access valid. *)
Theorem lval_assertion_sound : forall q fl en m lv acc b o, mem_ok m ->
  vars_ok en m (vars_lval lv) -> wf_lval lv -> eval_lval fl en m lv = Ok (b, o) ->
  is_fun (typeof_lval lv) = false ->
  all_hold q fl en m (lval_assertion q_verified fl lv acc) ->
  valid_access m b o (typeof_lval lv) = true.
Proof.
  intros q fl en m lv acc b o Hm Hv Hw He Hf H.
  destruct lv as [[v|e] off]; cbn [lval_assertion] in H.
  - assert (Vv : var_ok en m v) by (apply Hv; left; reflexivity).
    destruct Vv as (Hsz & _).
    destruct Hw as (_ & _ & Hw); cbn [typeof_lhost] in Hw.
    pose proof He as He'. cbn [eval_lval eval_lhost bind typeof_lhost] in He'.
    pose proof (eval_offset_block _ _ _ _ _ _ _ _ _ He') as ->.
    destruct (check_access_sound q fl en m _ acc off (vtype v) false false _ 0 _ o
                (sizeof (vtype v)) Hm Hw He' H) as [L|R].
    + eapply mem_access_holds; eauto.
    + destruct (R ltac:(lia) ltac:(lia)) as [R1 R2].
      apply valid_access_iff. exists (sizeof (vtype v)); split; [exact Hsz|]. cbn [typeof_lval]; lia.
  - rewrite Hf in H.
    pose proof He as He'. cbn [eval_lval] in He'. apply bind_ok in He' as (a & _ & He').
    eapply mem_access_holds; eauto. apply (H _ false). eapply check_access_def. exact He'.
Qed.

(* ========================================================================= *)
(* 6. Guards on the node itself, special floats                               *)
(* ========================================================================= *)

Local Transparent Float.neg Float32.neg.

Lemma is_nan_Bopp : forall prec emax f (x : Binary.binary_float prec emax),
  Binary.is_nan _ _ (Binary.Bopp _ _ f x) = Binary.is_nan _ _ x.
Proof. intros prec emax f x; destruct x; simpl; auto; apply Binary.is_nan_build_nan. Qed.

Lemma special64_neg : forall fl x, special64 fl (Float.neg x) = special64 fl x.
Proof.
  intros fl x; unfold special64, Float.neg.
  destruct (f_nan_only fl); [apply is_nan_Bopp | rewrite Binary.is_finite_Bopp; reflexivity].
Qed.

Lemma special32_neg : forall fl x, special32 fl (Float32.neg x) = special32 fl x.
Proof.
  intros fl x; unfold special32, Float32.neg.
  destruct (f_nan_only fl); [apply is_nan_Bopp | rewrite Binary.is_finite_Bopp; reflexivity].
Qed.

Lemma finite_alarm_ok : forall fl en m e fk v, all_hold q_verified fl en m (finite_alarm fl e fk) ->
  eval fl en m e = Ok v ->
  match v with VF64 x => special64 fl x = false | VF32 x => special32 fl x = false | _ => False end.
Proof.
  intros fl en m e fk v H He. unfold finite_alarm, special64, special32 in *.
  destruct (f_nan_only fl);
    specialize (H _ false (or_introl eq_refl)); unfold holds in H; cbn [create_pred eval_pred] in H;
    rewrite He in H; destruct v; try discriminate; cbn [option_map] in H; injection H as H;
    try (apply negb_true_iff in H); rewrite H; reflexivity.
Qed.

Lemma finite_alarm_self : forall fl en m e fk, all_hold q_verified fl en m (finite_alarm fl e fk) ->
  exists v, eval fl en m e = Ok v.
Proof.
  intros fl en m e fk H. unfold finite_alarm in H.
  destruct (f_nan_only fl); specialize (H _ false (or_introl eq_refl)); unfold holds in H;
    cbn [create_pred eval_pred] in H; destruct (eval fl en m e) as [v| |]; try discriminate; eauto;
    destruct v; discriminate.
Qed.

Lemma pointer_value_self : forall fl en m rt e,
  all_hold q_verified fl en m (pointer_value rt e) -> is_safe_pointer_value e = false ->
  exists v, eval fl en m e = Ok v.
Proof.
  intros fl en m rt e H S. unfold pointer_value in H; rewrite S, andb_false_r in H.
  specialize (H _ false (or_introl eq_refl)); unfold holds in H; cbn [create_pred eval_pred] in H.
  destruct (eval fl en m e) as [v| |]; try discriminate; eauto.
Qed.

Lemma ok_not_ub : forall {A} (r : res A) v k, r = Ok v -> r = Ub k -> False.
Proof. intros A r v k H1 H2; rewrite H1 in H2; discriminate. Qed.

(** The operand of a float negation already carries its own finiteness
    guard ([unop_node] does not duplicate it). *)
Lemma node_finite_incl : forall q fl e1, node_has_finite_alarm e1 = true -> f_finite_float fl = true ->
  exists fk, forall a inv, In (a, inv) (finite_alarm fl e1 fk) -> In (a, inv) (rte_exp q fl e1).
Proof.
  intros q fl e1 H F. destruct e1; cbn [node_has_finite_alarm] in H; try discriminate.
  - exists FFloat; intros a inv Hin; cbn [rte_exp]; unfold fconst_node, gate; rewrite F, H; exact Hin.
  - exists FDouble; intros a inv Hin; cbn [rte_exp]; unfold fconst_node, gate; rewrite F, H; exact Hin.
  - destruct op; try discriminate; destruct (unroll t) as [| | | |fk| | | | | ] eqn:U; try discriminate;
      exists fk; intros a inv Hin; cbn [rte_exp];
      apply in_or_app; right; apply in_or_app; right; unfold binop_node, gate; rewrite U, F; exact Hin.
  - destruct (unroll t) as [| | | |tf| | | | | ] eqn:U; try discriminate;
      destruct (unroll (typeof e1)) as [| | | |ff| | | | | ] eqn:U'; try discriminate.
    exists tf; intros a inv Hin; cbn [rte_exp]; apply in_or_app; right.
    unfold cast_node, intlike, gate; rewrite U, U', F, H; exact Hin.
Qed.

Lemma all_hold_incl : forall q fl en m l1 l2,
  (forall a inv, In (a, inv) l1 -> In (a, inv) l2) -> all_hold q fl en m l2 -> all_hold q fl en m l1.
Proof. intros q fl en m l1 l2 I H a inv Hin; exact (H a inv (I a inv Hin)). Qed.

(* ========================================================================= *)
(* 7. Mathematical terms of signed operations                                 *)
(* ========================================================================= *)

Lemma ik_signed_not_bool : forall k, ik_signed k = true -> k <> IBool.
Proof. intros k H E; subst; discriminate. Qed.

Lemma ik_bounds_signed : forall k, ik_signed k = true ->
  ik_min k = min_signed (ik_bits k) /\ ik_max k = max_signed (ik_bits k).
Proof. destruct k; simpl; intros H; try discriminate; split; reflexivity. Qed.

Lemma ik_bounds_unsigned : forall k, ik_signed k = false -> k <> IBool ->
  ik_min k = 0 /\ ik_max k = max_unsigned (ik_bits k).
Proof. destruct k; simpl; intros H B; try discriminate; try (split; reflexivity); congruence. Qed.

Lemma ik_bits_ge8 : forall k, 8 <= ik_bits k.
Proof. destruct k; cbv; discriminate. Qed.

Lemma signed_bounds : forall k, ik_signed k = true ->
  ik_min k = - ik_max k - 1 /\ 1 <= ik_max k.
Proof.
  intros k S; destruct (ik_bounds_signed k S) as [-> ->].
  unfold min_signed, max_signed. pose proof (ik_bits_ge8 k).
  assert (2 ^ 7 <= 2 ^ (ik_bits k - 1)) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma binop_signed_exact : forall fl m op t a b z k tv,
  ty_int_kind t = Some k -> ik_signed k = true ->
  binop_sem fl m op t (VInt a) (VInt b) = Ok (VInt z) ->
  math_bin op (TVZ a) (TVZ b) = Some tv -> tv = TVZ z.
Proof.
  intros fl m op t a b z k tv Hk S H Hm.
  destruct op; cbn [binop_sem math_bin] in H, Hm; rewrite ?Hk in H; try discriminate.
  - apply int_res_ok in H as [[HH _]|[_ S']]; [inversion HH; inversion Hm; auto|congruence].
  - apply int_res_ok in H as [[HH _]|[_ S']]; [inversion HH; inversion Hm; auto|congruence].
  - apply int_res_ok in H as [[HH _]|[_ S']]; [inversion HH; inversion Hm; auto|congruence].
  - destruct (b =? 0); [discriminate|]. rewrite S in H; cbn [andb] in H.
    destruct (negb (in_range (ik_min k) (ik_max k) (Z.quot a b))); [discriminate|].
    inversion H; inversion Hm; auto.
  - destruct (b =? 0); [discriminate|]. rewrite S in H; cbn [andb] in H.
    destruct (negb (in_range (ik_min k) (ik_max k) (Z.quot a b))); [discriminate|].
    inversion H; inversion Hm; auto.
  - destruct (negb (shift_count_ok k b)); [discriminate|].
    destruct (ik_signed k && (a <? 0)); [discriminate|].
    destruct ((0 <=? b) && (b <=? shift_cap)); [|discriminate].
    apply int_res_ok in H as [[HH _]|[_ S']]; [inversion HH; inversion Hm; auto|congruence].
  - destruct (negb (shift_count_ok k b)); [discriminate|].
    destruct ((0 <=? b) && (b <=? shift_cap)); [|discriminate].
    destruct (ik_signed k && (a <? 0)); [apply raise_ok in H|]; inversion H; inversion Hm; auto.
Qed.

(** The mathematical reading of a defined signed expression is its value. *)
Lemma math_term_signed : forall fl en m e z k tv,
  eval fl en m e = Ok (VInt z) -> ty_int_kind (typeof e) = Some k -> ik_signed k = true ->
  eval_term fl en m (TmMath e) = Some tv -> tv = TVZ z.
Proof.
  intros fl en m e z k tv He Hk S Ht.
  assert (Def : eval_tc fl en m e = Some tv -> tv = TVZ z)
    by (intros HH; rewrite (eval_tc_int _ _ _ _ _ He) in HH; inversion HH; auto).
  destruct e; cbn [eval_term] in Ht; auto.
  - destruct op; auto. cbn [typeof] in Hk.
    apply eval_unop_ok in He as (v1 & H1 & H2 & _).
    destruct v1 as [a| | | |]; cbn [unop_sem] in H2; try discriminate;
      try (unfold fres64, fres32 in H2; destruct (special64 fl _) || destruct (special32 fl _);
           [apply raise_ok in H2|]; discriminate).
    rewrite Hk, S in H2. apply int_res_ok in H2 as [[HH _]|[_ S']]; [|congruence].
    rewrite (eval_tc_int _ _ _ _ _ H1) in Ht; cbn [obind] in Ht. inversion HH; inversion Ht; auto.
  - destruct (math_op op) eqn:Mo; auto. cbn [typeof] in Hk.
    apply eval_binop_ok in He as (v1 & v2 & H1 & H2 & H3 & F).
    destruct (fits_int _ _ _ Hk F) as (zz & HZ & Rz); inversion HZ; subst zz.
    assert (Cmp : is_cmp op = false) by (destruct op; try discriminate; reflexivity).
    destruct (binop_int_inv _ _ _ _ _ _ _ _ Hk Rz H3 Cmp) as (a & b & -> & -> & _).
    rewrite (eval_tc_int _ _ _ _ _ H1), (eval_tc_int _ _ _ _ _ H2) in Ht; cbn [obind] in Ht.
    eapply binop_signed_exact; eauto.
Qed.

Lemma bound_holds_math : forall fl en m e z k n b,
  eval fl en m e = Ok (VInt z) -> ty_int_kind (typeof e) = Some k -> ik_signed k = true ->
  holds q_verified fl en m (AOverflow OSigned e n b) ->
  match b with Lower => n <= z | Upper => z <= n end.
Proof.
  intros fl en m e z k n b He Hk S H. unfold holds in H; cbn [create_pred] in H.
  destruct (eval_term fl en m (TmMath e)) as [tv|] eqn:Ht.
  - rewrite (math_term_signed _ _ _ _ _ _ _ He Hk S Ht) in Ht.
    destruct b; unfold bound_rel in H; cbn [eval_pred] in H;
      change (eval_term fl en m (TmZ n)) with (Some (TVZ n)) in H; rewrite Ht in H;
      cbn [obind eval_rel] in H; injection H as H; apply Z.leb_le; exact H.
  - destruct b; unfold bound_rel in H; cbn [eval_pred] in H;
      change (eval_term fl en m (TmZ n)) with (Some (TVZ n)) in H; rewrite Ht in H;
      cbn [obind] in H; discriminate.
Qed.

(* ========================================================================= *)
(* 8. Unary operators                                                         *)
(* ========================================================================= *)

Lemma uminus_sound : forall fl en m rt e1 k a, mem_ok m -> ik_signed k = true ->
  ty_int_kind (typeof e1) = Some k -> eval fl en m e1 = Ok (VInt a) ->
  all_hold q_verified fl en m (uminus rt e1 k) -> ik_min k <= - a <= ik_max k.
Proof.
  intros fl en m rt e1 k a Hm S Hk He H.
  pose proof (eval_int_range _ _ _ _ _ _ He Hk) as R.
  destruct (signed_bounds k S) as [Bmin Bmax].
  assert (Lo : min_signed (ik_bits k) + 1 <= a).
  { unfold uminus in H.
    assert (A : holds q_verified fl en m (AOverflow OSigned e1 (min_signed (ik_bits k) + 1) Lower) ->
                min_signed (ik_bits k) + 1 <= a)
      by (intros HH; exact (bound_holds_math _ _ _ _ _ _ _ Lower He Hk S HH)).
    destruct rt; [|apply A; apply (H _ false); left; reflexivity].
    destruct (cfold e1) as [c|] eqn:Hc; [|apply A; apply (H _ false); left; reflexivity].
    rewrite (cfold_int _ _ _ _ _ _ Hm Hc He) in *.
    destruct (c =? min_signed (ik_bits k)) eqn:E.
    - apply A; apply (H _ true); left; reflexivity.
    - apply Z.eqb_neq in E. destruct (ik_bounds_signed k S) as [M _]. lia. }
  destruct (ik_bounds_signed k S) as [M1 M2]. lia.
Qed.

Theorem unop_node_sound : forall fl en m op e1 t v1 k, mem_ok m -> wt_unop op e1 t ->
  eval fl en m e1 = Ok v1 -> all_hold q_verified fl en m (rte_exp q_verified fl e1) ->
  all_hold q_verified fl en m (unop_node fl (EUnOp op e1 t) op e1 t) ->
  unop_sem fl op t v1 = Ub k -> ub_enabled fl k = false.
Proof.
  intros fl en m op e1 t v1 k Hm Hw He Hc H Hu.
  destruct op.
  - unfold wt_unop in Hw. unfold unop_node in H.
    destruct (unroll t) as [| kk | | |fk| | | | | ] eqn:U; try contradiction.
    + destruct Hw as [NB Hk1].
      destruct (fits_int _ _ _ Hk1 (eval_fits _ _ _ _ _ He)) as (a & -> & Ra).
      assert (Hk : ty_int_kind t = Some kk) by (unfold ty_int_kind; rewrite U; reflexivity).
      cbn [unop_sem] in Hu; rewrite Hk in Hu.
      destruct (ik_signed kk) eqn:S; [|discriminate].
      unfold int_res in Hu; rewrite S in Hu.
      destruct (in_range (ik_min kk) (ik_max kk) (- a)) eqn:NR; [discriminate|]. injection Hu as <-.
      cbn [ub_enabled]. destruct (f_signed_overflow fl) eqn:F; auto.
      cbn [gate andb] in H.
      pose proof (uminus_sound _ _ _ _ _ _ _ Hm S Hk1 He H) as R.
      unfold in_range in NR. apply andb_false_iff in NR as [NR|NR]; apply Z.leb_gt in NR; lia.
    + assert (Hk0 : ty_int_kind t = None) by (unfold ty_int_kind; rewrite U; reflexivity).
      destruct v1 as [a|x|x| |]; cbn [unop_sem] in Hu; rewrite ?Hk0 in Hu; try discriminate.
      * unfold fres32 in Hu. destruct (special32 fl (Float32.neg x)) eqn:Sp; [|discriminate].
        apply raise_ub in Hu as [-> [C|C]]; [discriminate|]. cbn [ub_enabled] in *.
        rewrite special32_neg in Sp.
        destruct (node_has_finite_alarm e1) eqn:N.
        -- destruct (node_finite_incl q_verified fl e1 N C) as (fk' & I).
           pose proof (finite_alarm_ok _ _ _ _ _ _ (all_hold_incl _ _ _ _ _ _ I Hc) He) as P.
           cbn in P; congruence.
        -- rewrite C in H; cbn [gate] in H.
           pose proof (finite_alarm_ok _ _ _ _ _ _ H He) as P; cbn in P; congruence.
      * unfold fres64 in Hu. destruct (special64 fl (Float.neg x)) eqn:Sp; [|discriminate].
        apply raise_ub in Hu as [-> [C|C]]; [discriminate|]. cbn [ub_enabled] in *.
        rewrite special64_neg in Sp.
        destruct (node_has_finite_alarm e1) eqn:N.
        -- destruct (node_finite_incl q_verified fl e1 N C) as (fk' & I).
           pose proof (finite_alarm_ok _ _ _ _ _ _ (all_hold_incl _ _ _ _ _ _ I Hc) He) as P.
           cbn in P; congruence.
        -- rewrite C in H; cbn [gate] in H.
           pose proof (finite_alarm_ok _ _ _ _ _ _ H He) as P; cbn in P; congruence.
  - destruct v1; cbn [unop_sem] in Hu; try discriminate; destruct (ty_int_kind t); discriminate.
  - destruct v1; cbn [unop_sem] in Hu; discriminate.
Qed.

(* ========================================================================= *)
(* 9. Binary operator guards                                                  *)
(* ========================================================================= *)

Lemma ik_bits_le64 : forall k, ik_bits k <= 64.
Proof. destruct k; cbv; discriminate. Qed.

Lemma kind_bounds : forall k, k <> IBool ->
  ik_min k = rng_min (ik_signed k) (ik_bits k) /\ ik_max k = rng_max (ik_signed k) (ik_bits k).
Proof. destruct k; intros B; try congruence; split; reflexivity. Qed.

Lemma overflow_holds : forall q fl en m ok op e1 e2 t n bk a b r,
  (ok = OSigned \/ ok = OUnsigned) ->
  eval fl en m e1 = Ok (VInt a) -> eval fl en m e2 = Ok (VInt b) ->
  math_bin op (TVZ a) (TVZ b) = Some (TVZ r) ->
  holds q fl en m (AOverflow ok (EBinOp op e1 e2 t) n bk) ->
  match bk with Lower => n <= r | Upper => r <= n end.
Proof.
  intros q fl en m ok op e1 e2 t n bk a b r Hok H1 H2 Hm H.
  apply (math_holds_int q fl en m ok op e1 e2 t n bk a b r H1 H2 Hm Hok); exact H.
Qed.

(** [Rte.mult_sub_add_assertion] with trivial removal. *)
Lemma msa_sound : forall fl en m rt op e1 e2 t k a b sg, mem_ok m -> k <> IBool ->
  (op = PlusA \/ op = MinusA \/ op = Mult) ->
  eval fl en m e1 = Ok (VInt a) -> eval fl en m e2 = Ok (VInt b) ->
  ik_min k <= a <= ik_max k -> ik_min k <= b <= ik_max k -> sg = ik_signed k ->
  all_hold q_verified fl en m (msa rt sg (EBinOp op e1 e2 t) op e1 e2 k) ->
  let r := match op with PlusA => a + b | MinusA => a - b | _ => a * b end in
  ik_min k <= r <= ik_max k.
Proof.
  intros fl en m rt op e1 e2 t k a b sg Hm NB Hop H1 H2 Ra Rb Hsg H r. subst sg.
  destruct (kind_bounds k NB) as [Bmin Bmax].
  assert (SB : ik_signed k = true -> ik_min k = - ik_max k - 1 /\ 1 <= ik_max k)
    by (intros; apply signed_bounds; auto).
  assert (UB : ik_signed k = false -> ik_min k = 0) by (intros; apply ik_min_unsigned; auto).
  assert (Hm' : math_bin op (TVZ a) (TVZ b) = Some (TVZ r))
    by (destruct Hop as [-> | [-> | ->]]; reflexivity).
  set (s := ik_signed k) in *.
  assert (Hok : (if s then OSigned else OUnsigned) = OSigned \/ (if s then OSigned else OUnsigned) = OUnsigned)
    by (destruct s; auto).
  assert (Lo : forall inv, In (AOverflow (if s then OSigned else OUnsigned) (EBinOp op e1 e2 t)
                              (if s then min_signed (ik_bits k) else 0) Lower, inv)
                           (msa rt s (EBinOp op e1 e2 t) op e1 e2 k) ->
               ik_min k <= r).
  { intros inv Hin. pose proof (overflow_holds _ _ _ _ _ _ _ _ _ _ Lower _ _ _ Hok H1 H2 Hm' (H _ _ Hin)).
    rewrite Bmin; unfold rng_min; destruct s; lia. }
  assert (Up : forall inv, In (AOverflow (if s then OSigned else OUnsigned) (EBinOp op e1 e2 t)
                              (if s then max_signed (ik_bits k) else max_unsigned (ik_bits k)) Upper, inv)
                           (msa rt s (EBinOp op e1 e2 t) op e1 e2 k) ->
               r <= ik_max k).
  { intros inv Hin. pose proof (overflow_holds _ _ _ _ _ _ _ _ _ _ Upper _ _ _ Hok H1 H2 Hm' (H _ _ Hin)).
    rewrite Bmax; unfold rng_max; destruct s; lia. }
  clear H. unfold msa in Lo, Up.
  destruct rt; [|split; [apply (Lo false) | apply (Up false)]; simpl; auto].
  destruct (cfold e1) as [c1|] eqn:Hc1; destruct (cfold e2) as [c2|] eqn:Hc2;
    try (pose proof (cfold_int _ _ _ _ _ _ Hm Hc1 H1) as Ea; subst c1);
    try (pose proof (cfold_int _ _ _ _ _ _ Hm Hc2 H2) as Eb; subst c2);
    try (split; [apply (Lo false) | apply (Up false)]; simpl; auto; fail).
  - (* both constant *)
    set (w := ik_bits k) in *.
    set (v := match op with PlusA => a + b | MinusA => a - b | _ => a * b end) in *.
    assert (Rv : r = v) by (subst r v; destruct Hop as [-> | [-> | ->]]; reflexivity).
    clearbody r v. subst r.
    destruct ((if s then max_signed w else max_unsigned w) <? v) eqn:E1.
    + assert (v <= ik_max k) by (apply (Up true); left; reflexivity). split; [|auto].
      apply Z.ltb_lt in E1. rewrite Bmax in *. unfold rng_max in *. lia.
    + destruct (v <? (if s then min_signed w else 0)) eqn:E2.
      * assert (ik_min k <= v) by (apply (Lo true); left; reflexivity). split; [auto|].
        apply Z.ltb_lt in E2. rewrite Bmin in *. unfold rng_min in *. lia.
      * apply Z.ltb_ge in E1, E2. rewrite Bmin, Bmax; unfold rng_min, rng_max; split; lia.
  - (* left constant *)
    destruct Hop as [-> | [-> | ->]]; subst r.
    + destruct (0 <? a) eqn:E1; [|destruct (a <? 0) eqn:E2].
      * assert (a + b <= ik_max k) by (apply (Up false); simpl; auto). apply Z.ltb_lt in E1. lia.
      * assert (ik_min k <= a + b) by (apply (Lo false); simpl; auto). apply Z.ltb_lt in E2. lia.
      * apply Z.ltb_ge in E1, E2. lia.
    + destruct s eqn:Es.
      * destruct (-1 <? a) eqn:E1; [|destruct (a <? -1) eqn:E2].
        -- assert (a - b <= ik_max k) by (apply (Up false); simpl; auto). apply Z.ltb_lt in E1.
           destruct (SB eq_refl). lia.
        -- assert (ik_min k <= a - b) by (apply (Lo false); simpl; auto). apply Z.ltb_lt in E2.
           destruct (SB eq_refl). lia.
        -- apply Z.ltb_ge in E1, E2. destruct (SB eq_refl). lia.
      * assert (ik_min k <= a - b) by (apply (Lo false); simpl; auto).
        rewrite (UB eq_refl) in *. lia.
    + destruct ((a =? 0) || (a =? 1)) eqn:E.
      * apply orb_true_iff in E as [E|E]; apply Z.eqb_eq in E; subst; lia.
      * split; [apply (Lo false) | apply (Up false)]; simpl; auto.
  - (* right constant *)
    destruct Hop as [-> | [-> | ->]]; subst r.
    + destruct (0 <? b) eqn:E1; [|destruct (b <? 0) eqn:E2].
      * assert (a + b <= ik_max k) by (apply (Up false); simpl; auto). apply Z.ltb_lt in E1. lia.
      * assert (ik_min k <= a + b) by (apply (Lo false); simpl; auto). apply Z.ltb_lt in E2. lia.
      * apply Z.ltb_ge in E1, E2. lia.
    + destruct (0 <? b) eqn:E1; [|destruct (b <? 0) eqn:E2].
      * assert (ik_min k <= a - b) by (apply (Lo false); simpl; auto). apply Z.ltb_lt in E1. lia.
      * assert (a - b <= ik_max k) by (apply (Up false); simpl; auto). apply Z.ltb_lt in E2. lia.
      * apply Z.ltb_ge in E1, E2. lia.
    + destruct ((b =? 0) || (b =? 1)) eqn:E.
      * apply orb_true_iff in E as [E|E]; apply Z.eqb_eq in E; subst; lia.
      * split; [apply (Lo false) | apply (Up false)]; simpl; auto.
Qed.

Lemma divmod_sound : forall fl en m rt d b, mem_ok m -> eval fl en m d = Ok (VInt b) ->
  all_hold q_verified fl en m (divmod rt d) -> b <> 0.
Proof.
  intros fl en m rt d b Hm He H.
  assert (A : holds q_verified fl en m (ADivByZero d) -> b <> 0)
    by (intros HH; apply (div_pred_exact q_verified _ _ _ _ _ He); exact HH).
  unfold divmod in H. destruct rt; [|apply A; apply (H _ false); left; reflexivity].
  destruct (cfold d) as [c|] eqn:Hc; [|apply A; apply (H _ false); left; reflexivity].
  pose proof (cfold_int _ _ _ _ _ _ Hm Hc He) as Eb.
  destruct (c =? 0) eqn:E; [apply A; apply (H _ true); left; reflexivity|].
  apply Z.eqb_neq in E; lia.
Qed.

Lemma quot_facts : forall a b, b <> 0 ->
  Z.abs (Z.quot a b) <= Z.abs a /\ (Z.abs b >= 2 -> 2 * Z.abs (Z.quot a b) <= Z.abs a).
Proof.
  intros a b Hb.
  pose proof (Z.quot_rem' a b) as E. pose proof (Z.rem_bound_abs a b Hb) as R.
  assert (S : 0 <= a -> 0 <= Z.rem a b) by (intros; apply Z.rem_nonneg; auto).
  assert (S' : a <= 0 -> Z.rem a b <= 0) by (intros; apply Z.rem_nonpos; auto).
  set (q := Z.quot a b) in *. set (r := Z.rem a b) in *.
  destruct (Z_le_gt_dec 0 a); destruct (Z_le_gt_dec 0 b); destruct (Z_le_gt_dec 0 q);
    repeat rewrite Z.abs_eq in * by lia; repeat rewrite Z.abs_neq in * by lia; split; nia.
Qed.

(** [Rte.signed_div_assertion] with trivial removal. *)
Lemma signed_div_sound : forall fl en m rt e1 e2 t k a b, mem_ok m -> ik_signed k = true ->
  bits_bf (typeof e2) = ik_bits k ->
  eval fl en m e1 = Ok (VInt a) -> eval fl en m e2 = Ok (VInt b) -> b <> 0 ->
  ik_min k <= a <= ik_max k -> ik_min k <= b <= ik_max k ->
  all_hold q_verified fl en m (signed_div rt (EBinOp Div e1 e2 t) e1 e2) ->
  ik_min k <= Z.quot a b <= ik_max k.
Proof.
  intros fl en m rt e1 e2 t k a b Hm S Hw H1 H2 Hb Ra Rb H.
  destruct (signed_bounds k S) as [Bmin Bpos]. destruct (ik_bounds_signed k S) as [M1 M2].
  destruct (quot_facts a b Hb) as [Q1 Q2].
  assert (Lo : ik_min k <= Z.quot a b) by (apply Z.abs_le in Q1 || idtac; lia).
  split; [exact Lo|].
  assert (Gen : b <> -1 -> Z.quot a b <= ik_max k).
  { intros Hb1. destruct (Z.eq_dec b 1) as [->|Hb2]; [rewrite Z.quot_1_r; lia|].
    assert (Z.abs b >= 2) by lia. specialize (Q2 H0). lia. }
  assert (Gen2 : a <> ik_min k -> Z.quot a b <= ik_max k) by lia.
  assert (A : holds q_verified fl en m (AOverflow OSigned (EBinOp Div e1 e2 t) (max_signed (bits_bf (typeof e2))) Upper) ->
              Z.quot a b <= ik_max k).
  { intros HH. assert (Hm' : math_bin Div (TVZ a) (TVZ b) = Some (TVZ (Z.quot a b))).
    { cbn [math_bin]. destruct (b =? 0) eqn:E; [apply Z.eqb_eq in E; contradiction|reflexivity]. }
    pose proof (overflow_holds _ _ _ _ _ _ _ _ _ _ Upper _ _ _ (or_introl eq_refl) H1 H2 Hm' HH).
    rewrite Hw, <- M2 in H0. exact H0. }
  unfold signed_div in H. rewrite Hw in *. rewrite <- M1 in *.
  destruct rt; [|apply A; apply (H _ false); left; reflexivity].
  destruct (cfold e1) as [c|] eqn:Hc1.
  - rewrite (cfold_int _ _ _ _ _ _ Hm Hc1 H1) in *.
    destruct (negb (c =? ik_min k)) eqn:E1.
    + apply Gen2. apply negb_true_iff, Z.eqb_neq in E1; exact E1.
    + destruct (cfold e2) as [d|] eqn:Hc2.
      * rewrite (cfold_int _ _ _ _ _ _ Hm Hc2 H2) in *.
        destruct (negb (d =? -1)) eqn:E2.
        -- apply Gen. apply negb_true_iff, Z.eqb_neq in E2; exact E2.
        -- apply A; apply (H _ true); left; reflexivity.
      * apply A; apply (H _ false); left; reflexivity.
  - destruct (cfold e2) as [d|] eqn:Hc2.
    + rewrite (cfold_int _ _ _ _ _ _ Hm Hc2 H2) in *.
      destruct (negb (d =? -1)) eqn:E2.
      * apply Gen. apply negb_true_iff, Z.eqb_neq in E2; exact E2.
      * apply A; apply (H _ false); left; reflexivity.
    + apply A; apply (H _ false); left; reflexivity.
Qed.

Lemma shift_check_sound : forall fl en m rt e c ub, mem_ok m -> eval fl en m e = Ok (VInt c) ->
  all_hold q_verified fl en m (shift_check rt e ub) ->
  0 <= c /\ match ub with Some u => c < u | None => True end.
Proof.
  intros fl en m rt e c ub Hm He H.
  assert (A : holds q_verified fl en m (AInvalidShift e ub) ->
              0 <= c /\ match ub with Some u => c < u | None => True end).
  { intros HH. destruct ub as [u|].
    - apply (shift_pred_exact q_verified _ _ _ _ _ u He) in HH; exact HH.
    - unfold holds in HH; cbn [create_pred eval_pred eval_term obind] in HH.
      rewrite (eval_tc_int _ _ _ _ _ He) in HH; cbn [obind eval_rel] in HH.
      injection HH as HH; split; auto; apply Z.leb_le; exact HH. }
  unfold shift_check in H. destruct rt; [|apply A; apply (H _ false); left; reflexivity].
  destruct (cfold e) as [cc|] eqn:Hc; [|apply A; apply (H _ false); left; reflexivity].
  rewrite (cfold_int _ _ _ _ _ _ Hm Hc He) in *.
  destruct ((0 <=? cc) && match ub with None => true | Some u => cc <? u end) eqn:E.
  - apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1. split; auto.
    destruct ub; auto. apply Z.ltb_lt; exact E2.
  - apply A; apply (H _ true); left; reflexivity.
Qed.

Lemma shift_overflow_sound : forall fl en m rt e1 e2 t k a c, mem_ok m ->
  eval fl en m e1 = Ok (VInt a) -> eval fl en m e2 = Ok (VInt c) ->
  0 <= a -> 0 <= c < ik_bits k ->
  all_hold q_verified fl en m (shift_overflow q_verified rt (ik_signed k) (EBinOp Shiftlt e1 e2 t) Shiftlt e1 e2 k) ->
  a * 2 ^ c <= rng_max (ik_signed k) (ik_bits k).
Proof.
  intros fl en m rt e1 e2 t k a c Hm H1 H2 Ha Hc H.
  pose proof (ik_bits_le64 k).
  assert (A : holds q_verified fl en m (AOverflow (if ik_signed k then OSigned else OUnsigned)
                (EBinOp Shiftlt e1 e2 t) (rng_max (ik_signed k) (ik_bits k)) Upper) ->
              a * 2 ^ c <= rng_max (ik_signed k) (ik_bits k)).
  { intros HH. assert (Hm' : math_bin Shiftlt (TVZ a) (TVZ c) = Some (TVZ (a * 2 ^ c))).
    { cbn [math_bin]. unfold shift_cap.
      destruct ((0 <=? c) && (c <=? 1024)) eqn:E; [reflexivity|].
      apply andb_false_iff in E as [E|E]; apply Z.leb_gt in E; lia. }
    destruct (ik_signed k);
      [exact (overflow_holds _ _ _ _ _ _ _ _ _ _ Upper _ _ _ (or_introl eq_refl) H1 H2 Hm' HH)
      |exact (overflow_holds _ _ _ _ _ _ _ _ _ _ Upper _ _ _ (or_intror eq_refl) H1 H2 Hm' HH)]. }
  unfold shift_overflow in H. destruct rt; [|apply A; apply (H _ false); left; reflexivity].
  destruct (cfold e1) as [lv|] eqn:Hc1; [|apply A; apply (H _ false); left; reflexivity].
  destruct (cfold e2) as [rv|] eqn:Hc2; [|apply A; apply (H _ false); left; reflexivity].
  rewrite (cfold_int _ _ _ _ _ _ Hm Hc1 H1), (cfold_int _ _ _ _ _ _ Hm Hc2 H2) in *.
  destruct ((0 <=? rv) && shl_exceeds (negb (q_shift_ge q_verified)) lv rv (rng_max (ik_signed k) (ik_bits k))) eqn:E.
  - apply A; apply (H _ true); left; reflexivity.
  - apply andb_false_iff in E as [E|E]; [apply Z.leb_gt in E; lia|].
    unfold shl_exceeds in E. cbn [q_shift_ge q_verified negb] in E.
    destruct (rv <? 128) eqn:E'; [apply Z.ltb_ge in E; lia|apply Z.ltb_ge in E'; lia].
Qed.

Lemma float_self : forall fl en m e fk k,
  eval fl en m e = Ub k -> f_finite_float fl = true ->
  all_hold q_verified fl en m (gate (f_finite_float fl) (finite_alarm fl e fk)) -> False.
Proof.
  intros fl en m e fk k He F H. rewrite F in H; cbn [gate] in H.
  destruct (finite_alarm_self _ _ _ _ _ H) as (v & Ev). rewrite Ev in He; discriminate.
Qed.

Lemma fres64_ub : forall fl x k, fres64 fl x = Ub k -> k = UB_special_float /\ f_finite_float fl = true.
Proof.
  intros fl x k H; unfold fres64 in H. destruct (special64 fl x); [|discriminate].
  apply raise_ub in H as [-> [C|C]]; [discriminate|auto].
Qed.

Lemma fres32_ub : forall fl x k, fres32 fl x = Ub k -> k = UB_special_float /\ f_finite_float fl = true.
Proof.
  intros fl x k H; unfold fres32 in H. destruct (special32 fl x); [|discriminate].
  apply raise_ub in H as [-> [C|C]]; [discriminate|auto].
Qed.

(** Float arithmetic: the result guard sits on the node itself. *)
Lemma binop_float_sound : forall fl en m op e1 e2 t v1 v2 k fk,
  unroll t = TFloat fk -> eval fl en m (EBinOp op e1 e2 t) = Ub k ->
  all_hold q_verified fl en m (gate (f_finite_float fl) (finite_alarm fl (EBinOp op e1 e2 t) fk)) ->
  match op with PlusA | MinusA | Mult | Div | Mod => True | _ => False end ->
  binop_sem fl m op t v1 v2 = Ub k -> ub_enabled fl k = false.
Proof.
  intros fl en m op e1 e2 t v1 v2 k fk U Hself H Op Hb.
  assert (Hk : ty_int_kind t = None) by (unfold ty_int_kind; rewrite U; reflexivity).
  destruct op; try contradiction;
    destruct v1 as [a|x|x|p1 q1|f1]; destruct v2 as [b|y|y|p2 q2|f2]; cbn [binop_sem fop64 fop32] in Hb;
    rewrite ?Hk in Hb; try discriminate;
    first [apply fres64_ub in Hb as [-> F] | apply fres32_ub in Hb as [-> F]];
    exfalso; exact (float_self _ _ _ _ _ _ Hself F H).
Qed.

Lemma ty_int_kind_tint : forall t k, unroll t = TInt k -> ty_int_kind t = Some k.
Proof. intros t k U; unfold ty_int_kind; rewrite U; reflexivity. Qed.

Lemma int_operand : forall fl en m e v k, eval fl en m e = Ok v -> ty_int_kind (typeof e) = Some k ->
  exists a, v = VInt a /\ ik_min k <= a <= ik_max k.
Proof. intros fl en m e v k He Hk; exact (fits_int _ _ _ Hk (eval_fits _ _ _ _ _ He)). Qed.

Lemma in_range_iff_false : forall lo hi z, in_range lo hi z = false -> ~ (lo <= z <= hi).
Proof. intros lo hi z H R; apply in_range_iff in R; congruence. Qed.

Ltac pick_op := first [left; reflexivity | right; left; reflexivity | right; right; reflexivity].

Theorem binop_node_sound : forall fl en m op e1 e2 t v1 v2 k, mem_ok m -> wt_binop op e1 e2 t ->
  eval fl en m e1 = Ok v1 -> eval fl en m e2 = Ok v2 ->
  all_hold q_verified fl en m (binop_node q_verified fl (EBinOp op e1 e2 t) op e1 e2 t) ->
  eval fl en m (EBinOp op e1 e2 t) = Ub k ->
  binop_sem fl m op t v1 v2 = Ub k -> ub_enabled fl k = false.
Proof.
  intros fl en m op e1 e2 t v1 v2 k Hm Hw H1 H2 H Hself Hb.
  unfold binop_node in H.
  destruct op; unfold wt_binop in Hw.
  (* + - * *)
  1-3: destruct (unroll t) as [| kk | | |fk| | | | | ] eqn:U; try contradiction; cbn [gate] in H;
    [ destruct Hw as (NB & Hk1 & Hk2 & _);
      destruct (int_operand _ _ _ _ _ _ H1 Hk1) as (a & -> & Ra);
      destruct (int_operand _ _ _ _ _ _ H2 Hk2) as (b & -> & Rb);
      cbn [binop_sem] in Hb; rewrite (ty_int_kind_tint _ _ U) in Hb;
      unfold int_res in Hb;
      match type of Hb with context [in_range ?lo ?hi ?r] =>
        destruct (in_range lo hi r) eqn:NR; [discriminate|] end;
      apply in_range_iff_false in NR;
      destruct (ik_signed kk) eqn:S;
      [ injection Hb as <-; cbn [ub_enabled]; destruct (f_signed_overflow fl) eqn:F; auto; exfalso;
        cbn [gate] in H; apply NR;
        refine (msa_sound _ _ _ _ _ _ _ _ _ _ _ true Hm NB _ H1 H2 Ra Rb (eq_sym S) H); pick_op
      | apply raise_ub in Hb as [-> [C|C]]; [discriminate|]; exfalso; cbn [ub_enabled] in C;
        rewrite C in H; cbn [gate] in H; apply NR;
        refine (msa_sound _ _ _ _ _ _ _ _ _ _ _ false Hm NB _ H1 H2 Ra Rb (eq_sym S) H); pick_op ]
    | exact (binop_float_sound _ _ _ _ _ _ _ _ _ _ fk U Hself H I Hb) ].
  (* / % *)
  1-2: destruct (unroll t) as [| kk | | |fk| | | | | ] eqn:U; try contradiction; cbn [gate] in H;
    [ destruct Hw as (NB & Hk1 & Hk2 & Hbits);
      destruct (int_operand _ _ _ _ _ _ H1 Hk1) as (a & -> & Ra);
      destruct (int_operand _ _ _ _ _ _ H2 Hk2) as (b & -> & Rb);
      cbn [binop_sem] in Hb; rewrite (ty_int_kind_tint _ _ U) in Hb;
      apply all_hold_app in H as [Hd Hs];
      destruct (b =? 0) eqn:B;
      [ injection Hb as <-; cbn [ub_enabled]; destruct (f_div_mod fl) eqn:F; auto; exfalso;
        cbn [gate] in Hd; apply Z.eqb_eq in B; exact (divmod_sound _ _ _ _ _ _ Hm H2 Hd B)
      | apply Z.eqb_neq in B;
        destruct (ik_signed kk && negb (in_range (ik_min kk) (ik_max kk) (Z.quot a b))) eqn:O; [|discriminate];
        injection Hb as <-; cbn [ub_enabled]; apply andb_true_iff in O as [S O];
        apply negb_true_iff, in_range_iff_false in O;
        destruct (f_signed_overflow fl) eqn:F; auto; exfalso; rewrite S in Hs; cbn [gate andb] in Hs;
        apply O; exact (signed_div_sound _ _ _ _ _ _ _ _ _ _ Hm S Hbits H1 H2 B Ra Rb Hs) ]
    | exact (binop_float_sound _ _ _ _ _ _ _ _ _ _ fk U Hself H I Hb) ].
  (* shifts *)
  1-2: destruct (unroll t) as [| kk | | | | | | | | ] eqn:U; try contradiction; cbn [gate] in H;
    destruct Hw as (NB & Hk1);
    destruct (int_operand _ _ _ _ _ _ H1 Hk1) as (a & -> & Ra);
    destruct v2 as [c| | | |]; cbn [binop_sem] in Hb; rewrite ?(ty_int_kind_tint _ _ U) in Hb; try discriminate;
    apply all_hold_app in H as [Hsc H]; apply all_hold_app in H as [Hneg Hov];
    destruct (shift_count_ok kk c) eqn:SC; cbn [negb] in Hb;
    [ | injection Hb as <-; cbn [ub_enabled]; destruct (f_shift fl) eqn:F; auto; exfalso;
        cbn [gate] in Hsc; destruct (shift_check_sound _ _ _ _ _ _ _ Hm H2 Hsc) as [C1 C2];
        unfold shift_count_ok in SC; rewrite (proj2 (Z.leb_le 0 c) C1), (proj2 (Z.ltb_lt c _) C2) in SC;
        discriminate ].
  (* comparisons and bitwise operators never fail *)
  all: try (destruct v1, v2; cbn [binop_sem zcmp fcmp_op] in Hb; try discriminate;
            destruct (ty_int_kind t); discriminate).
  (* pointer arithmetic *)
  all: try (destruct v1, v2; cbn [binop_sem] in Hb; try discriminate;
    unfold obj_check in Hb; match type of Hb with context [if ?c then _ else _] => destruct c end;
    try discriminate; injection Hb as <-; cbn [ub_enabled];
    destruct (f_pointer_value fl) eqn:F; auto; exfalso; cbn [gate] in H;
    destruct (pointer_value_self _ _ _ _ _ H eq_refl) as (v & Ev); rewrite Ev in Hself; discriminate).
  - (* << *)
    unfold shift_count_ok in SC; apply andb_true_iff in SC as [C1 C2];
      apply Z.leb_le in C1; apply Z.ltb_lt in C2.
    destruct (ik_signed kk && (a <? 0)) eqn:NL.
    + injection Hb as <-; cbn [ub_enabled]. apply andb_true_iff in NL as [S NL]; apply Z.ltb_lt in NL.
      destruct (f_left_shift_negative fl) eqn:F; auto; exfalso. rewrite S in Hneg; cbn [gate andb] in Hneg.
      destruct (shift_check_sound _ _ _ _ _ _ _ Hm H1 Hneg) as [C _]; lia.
    + assert (A0 : 0 <= a).
      { destruct (ik_signed kk) eqn:S; [apply andb_false_iff in NL as [NL|NL]; [discriminate|apply Z.ltb_ge in NL; auto]|].
        rewrite (ik_min_unsigned _ S) in Ra; lia. }
      unfold int_res in Hb.
      destruct (in_range (ik_min kk) (ik_max kk) (a * 2 ^ c)) eqn:NR; [discriminate|].
      apply in_range_iff_false in NR.
      assert (P : 0 <= a * 2 ^ c) by (apply Z.mul_nonneg_nonneg; [lia|apply Z.pow_nonneg; lia]).
      destruct (kind_bounds kk NB) as [Bmin Bmax].
      assert (Lo0 : ik_min kk <= 0) by apply ik_min_le_0.
      assert (SO : all_hold q_verified fl en m
                     (shift_overflow q_verified (f_remove_trivial fl) (ik_signed kk) (EBinOp Shiftlt e1 e2 t) Shiftlt e1 e2 kk) ->
                   ik_min kk <= a * 2 ^ c <= ik_max kk).
      { intros HH. split; [lia|]. rewrite Bmax. eapply shift_overflow_sound; eauto. }
      destruct (ik_signed kk) eqn:S.
      * injection Hb as <-; cbn [ub_enabled]. destruct (f_signed_overflow fl) eqn:F; auto; exfalso.
        cbn [gate andb orb] in Hov. apply NR, SO, Hov.
      * apply raise_ub in Hb as [-> [C|C]]; [discriminate|]; exfalso; cbn [ub_enabled] in C.
        rewrite C in Hov. cbn [gate andb orb negb] in Hov. destruct (f_signed_overflow fl); apply NR, SO, Hov.
  - (* >> *)
    destruct (ik_signed kk && (a <? 0)) eqn:NL; [|discriminate].
    apply raise_ub in Hb as [-> [C|C]]; [discriminate|]; cbn [ub_enabled] in *; exfalso.
    apply andb_true_iff in NL as [S NL]; apply Z.ltb_lt in NL.
    rewrite S, C in Hneg; cbn [gate andb] in Hneg.
    destruct (shift_check_sound _ _ _ _ _ _ _ Hm H1 Hneg) as [C' _]; lia.
Qed.
