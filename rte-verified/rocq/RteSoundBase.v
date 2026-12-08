(** * RteSoundBase: lemmas for the soundness of the RTE generator

    Evaluation inversion, integer facts, soundness of the constant
    folder behind trivial-alarm removal ([cfold_sound]), alignment
    ([pointer_alignment_sound]) and memory accesses
    ([lval_assertion_sound]). The main theorem is in [RteSound]. *)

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

