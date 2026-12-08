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
From RteVerified Require Import RteTypes RteFloat RteSem RteAlarms RteGen RteSoundBase.

Import ListNotations.
Open Scope Z_scope.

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

Lemma finite_alarm_raw_ok : forall fl en m e fk v, all_hold q_verified fl en m (finite_alarm fl e fk) ->
  eval_raw fl en m e = Some v ->
  match v with VF64 x => special64 fl x = false | VF32 x => special32 fl x = false | _ => False end.
Proof.
  intros fl en m e fk v H Hr. unfold finite_alarm, special64, special32 in *.
  destruct (f_nan_only fl) eqn:Fn; specialize (H _ false (or_introl eq_refl)).
  - destruct v as [|x|x| |].
    + unfold holds in H; cbn [create_pred eval_pred] in H; rewrite Hr in H; discriminate.
    + exact (proj1 (nan_pred_exact32 q_verified fl en m e fk x Hr) H).
    + exact (proj1 (nan_pred_exact64 q_verified fl en m e fk x Hr) H).
    + unfold holds in H; cbn [create_pred eval_pred] in H; rewrite Hr in H; discriminate.
    + unfold holds in H; cbn [create_pred eval_pred] in H; rewrite Hr in H; discriminate.
  - destruct v as [|x|x| |].
    + unfold holds in H; cbn [create_pred eval_pred] in H; rewrite Hr in H; discriminate.
    + rewrite (proj1 (finite_pred_exact32 q_verified fl en m e fk x Hr) H); reflexivity.
    + rewrite (proj1 (finite_pred_exact64 q_verified fl en m e fk x Hr) H); reflexivity.
    + unfold holds in H; cbn [create_pred eval_pred] in H; rewrite Hr in H; discriminate.
    + unfold holds in H; cbn [create_pred eval_pred] in H; rewrite Hr in H; discriminate.
Qed.

Lemma finite_alarm_ok : forall fl en m e fk v, all_hold q_verified fl en m (finite_alarm fl e fk) ->
  eval fl en m e = Ok v ->
  match v with VF64 x => special64 fl x = false | VF32 x => special32 fl x = false | _ => False end.
Proof.
  intros fl en m e fk v H He.
  exact (finite_alarm_raw_ok fl en m e fk v H (eval_ok_raw fl en m e v He)).
Qed.

Lemma pointer_value_raw_ok : forall fl en m rt e b o,
  all_hold q_verified fl en m (pointer_value rt e) -> is_safe_pointer_value e = false ->
  eval_raw fl en m e = Some (VPtr b o) ->
  is_null b o || object_pointer m b o = true.
Proof.
  intros fl en m rt e b o H S Hr. unfold pointer_value in H; rewrite S, andb_false_r in H.
  exact (proj1 (pointer_value_pred_exact q_verified fl en m e b o Hr) (H _ false (or_introl eq_refl))).
Qed.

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

Lemma fres64_ub : forall fl x k, fres64 fl x = Ub k ->
  k = UB_special_float /\ f_finite_float fl = true /\ special64 fl x = true.
Proof.
  intros fl x k H; unfold fres64 in H. destruct (special64 fl x) eqn:Sp; [|discriminate].
  apply raise_ub in H as [-> [C|C]]; [discriminate|auto].
Qed.

Lemma fres32_ub : forall fl x k, fres32 fl x = Ub k ->
  k = UB_special_float /\ f_finite_float fl = true /\ special32 fl x = true.
Proof.
  intros fl x k H; unfold fres32 in H. destruct (special32 fl x) eqn:Sp; [|discriminate].
  apply raise_ub in H as [-> [C|C]]; [discriminate|auto].
Qed.

(** Float arithmetic: the result guard checks the raw IEEE result directly. *)
Lemma binop_float_sound : forall fl en m op e1 e2 t v1 v2 k fk,
  unroll t = TFloat fk ->
  eval fl en m e1 = Ok v1 -> eval fl en m e2 = Ok v2 ->
  all_hold q_verified fl en m (gate (f_finite_float fl) (finite_alarm fl (EBinOp op e1 e2 t) fk)) ->
  match op with PlusA | MinusA | Mult | Div | Mod => True | _ => False end ->
  binop_sem fl m op t v1 v2 = Ub k -> ub_enabled fl k = false.
Proof.
  intros fl en m op e1 e2 t v1 v2 k fk U H1 H2 H Op Hb.
  assert (Hk : ty_int_kind t = None) by (unfold ty_int_kind; rewrite U; reflexivity).
  destruct op; try contradiction;
    destruct v1 as [a|x|x|p1 q1|f1]; destruct v2 as [b|y|y|p2 q2|f2]; cbn [binop_sem fop64 fop32] in Hb;
    rewrite ?Hk in Hb; try discriminate;
    first [ apply fres64_ub in Hb as [-> [F Sp]]; exfalso; rewrite F in H; cbn [gate] in H;
            pose proof (finite_alarm_raw_ok _ _ _ _ _ _ H ltac:(cbn [eval_raw]; rewrite H1, H2; reflexivity)) as P;
            cbn in P; congruence
          | apply fres32_ub in Hb as [-> [F Sp]]; exfalso; rewrite F in H; cbn [gate] in H;
            pose proof (finite_alarm_raw_ok _ _ _ _ _ _ H ltac:(cbn [eval_raw]; rewrite H1, H2; reflexivity)) as P;
            cbn in P; congruence ].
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
  binop_sem fl m op t v1 v2 = Ub k -> ub_enabled fl k = false.
Proof.
  intros fl en m op e1 e2 t v1 v2 k Hm Hw H1 H2 H Hb.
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
    | exact (binop_float_sound _ _ _ _ _ _ _ _ _ _ fk U H1 H2 H I Hb) ].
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
    | exact (binop_float_sound _ _ _ _ _ _ _ _ _ _ fk U H1 H2 H I Hb) ].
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
  all: try (destruct v1 as [| | |pb po|], v2 as [ii| | | |]; cbn [binop_sem] in Hb; try discriminate;
    unfold obj_check in Hb;
    match type of Hb with context [if ?c then _ else _] => destruct c eqn:Obj end;
    try discriminate; injection Hb as <-; cbn [ub_enabled];
    destruct (f_pointer_value fl) eqn:F; auto; exfalso; cbn [gate] in H;
    pose proof (pointer_value_raw_ok _ _ _ _ _ _ _ H eq_refl
                  ltac:(cbn [eval_raw]; rewrite H1, H2; reflexivity)) as P; congruence).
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

(* ========================================================================= *)
(* 10. Conversions                                                            *)
(* ========================================================================= *)

Lemma rng_sign : forall s w, 1 <= w -> rng_min s w <= 0 <= rng_max s w.
Proof.
  intros s w Hw; unfold rng_min, rng_max, min_signed, max_signed, max_unsigned.
  assert (1 <= 2 ^ (w - 1)) by (apply Z.pow_pos_nonneg in Hw || idtac;
    pose proof (pow2_pos (w - 1) ltac:(lia)); lia).
  assert (1 <= 2 ^ w) by (pose proof (pow2_pos w ltac:(lia)); lia).
  destruct s; lia.
Qed.

Definition bf_ok (t : typ) : Prop := match unroll t with TBitfield _ w => 1 <= w | _ => True end.

Lemma dst_bounds : forall t s w lo hi, dst_range t = Some (s, w, lo, hi) -> is_bool_ty t = false ->
  bf_ok t ->
  lo = rng_min s w /\ hi = rng_max s w /\ lo <= 0 <= hi /\ s = is_signed_int t /\ w = bits_bf t.
Proof.
  intros t s w lo hi H B Hw. unfold bf_ok, dst_range, is_bool_ty, is_signed_int, ty_int_kind, bits_bf in *.
  destruct (unroll t) eqn:U; inversion H; subst; clear H.
  - assert (NB : k <> IBool) by (intros ->; discriminate B).
    destruct (kind_bounds k NB) as [-> ->]. pose proof (ik_bits_ge8 k).
    repeat split; try apply rng_sign; try lia; cbn [sizeof]; reflexivity.
  - repeat split; try apply rng_sign; auto.
  - assert (NB : k <> IBool) by (intros ->; discriminate B).
    destruct (kind_bounds k NB) as [-> ->]. pose proof (ik_bits_ge8 k).
    repeat split; try apply rng_sign; try lia; cbn [sizeof]; reflexivity.
Qed.

Lemma Qtrunc_lower : forall q lo, lo <= 0 -> (inject_Z (lo - 1) < q)%Q -> lo <= Qtrunc q.
Proof.
  intros [n d] lo Hlo H. unfold Qlt, Qtrunc, inject_Z in *; simpl in *. rewrite Z.mul_1_r in H.
  set (D := Z.pos d) in *. assert (HD : 0 < D) by (unfold D; lia).
  destruct (Z_lt_le_dec n 0) as [Hn | Hn].
  - pose proof (quot_bounds_neg n D HD Hn) as [B1 B2]. nia.
  - assert (0 <= Z.quot n D) by (rewrite Z.quot_div_nonneg by lia; apply Z.div_pos; lia). lia.
Qed.

Lemma Qtrunc_upper : forall q hi, 0 <= hi -> (q < inject_Z (hi + 1))%Q -> Qtrunc q <= hi.
Proof.
  intros [n d] hi Hhi H. unfold Qlt, Qtrunc, inject_Z in *; simpl in *. rewrite Z.mul_1_r in H.
  set (D := Z.pos d) in *. assert (HD : 0 < D) by (unfold D; lia).
  destruct (Z_lt_le_dec n 0) as [Hn | Hn].
  - pose proof (quot_bounds_neg n D HD Hn) as [B1 B2].
    assert (Z.quot n D <= 0) by (destruct (Z_le_gt_dec (Z.quot n D) 0); auto; nia). lia.
  - pose proof (quot_bounds_pos n D HD Hn) as [B1 B2]. nia.
Qed.

Definition fzofb (v : val) : option Z :=
  match v with VF64 x => ZofB _ _ x | VF32 x => ZofB _ _ x | _ => None end.

(** One [Float_to_int] bound on its own, for an operand whose conversion
    is [i]. *)
Lemma f2i_one_bound : forall fl en m e v n b i, eval fl en m e = Ok v -> fzofb v = Some i ->
  holds q_verified fl en m (AFloatToInt e n b) ->
  match b with Lower => n <= 0 -> n <= i | Upper => 0 <= n -> i <= n end.
Proof.
  intros fl en m e v n b i He Hz H. unfold holds in H; cbn [create_pred q_f2i_real_pred q_verified] in H.
  destruct v as [|x|x| |]; cbn [fzofb] in Hz; try discriminate;
    rewrite zofb_qtrunc in Hz; destruct (bf_to_Q x) as [qx|] eqn:Eq; try discriminate;
    injection Hz as <-;
    destruct b; cbn [eval_pred eval_term obind] in H; unfold eval_tc in H; rewrite He in H;
    cbn [val_term option_map obind eval_rel tv_Q] in H; unfold f32_to_Q, f64_to_Q in H; rewrite Eq in H;
    cbn [option_map obind eval_rel tv_Q] in H; injection H as H; apply Qltb_spec in H; intros Hn.
  - apply Qtrunc_lower; auto.
  - apply Qtrunc_upper; auto.
  - apply Qtrunc_lower; auto.
  - apply Qtrunc_upper; auto.
Qed.

Lemma downcast_holds : forall fl en m ok e n b a, (ok = OSignedDowncast \/ ok = OUnsignedDowncast) ->
  eval fl en m e = Ok (VInt a) -> holds q_verified fl en m (AOverflow ok e n b) ->
  match b with Lower => n <= a | Upper => a <= n end.
Proof.
  intros fl en m ok e n b a Hok He H. unfold holds in H.
  assert (P : create_pred q_verified (AOverflow ok e n b) = bound_rel b n (TmC e))
    by (destruct Hok as [-> | ->]; reflexivity).
  rewrite P in H. destruct b; unfold bound_rel in H; cbn [eval_pred eval_term obind] in H;
    rewrite (eval_tc_int _ _ _ _ _ He) in H; cbn [obind eval_rel] in H; injection H as H;
    apply Z.leb_le; exact H.
Qed.

Lemma is_narrowing_ptr : forall src dst, is_ptr src = true ->
  is_narrowing src dst = is_narrowing (TPtr TVoid) dst.
Proof.
  intros src dst P. unfold is_ptr in P. unfold is_narrowing, is_signed_int, ty_int_kind.
  rewrite <- (sizeof_unroll src). destruct (unroll src); try discriminate. reflexivity.
Qed.

Lemma fits_shape : forall t v, fits t v = true ->
  match v with
  | VInt _ => exists k, ty_int_kind t = Some k /\
              match unroll t with TInt _ | TBitfield _ _ | TEnum _ => True | _ => False end
  | VF64 _ => unroll t = TFloat FDouble
  | VF32 _ => unroll t = TFloat FFloat
  | VPtr _ _ | VFun _ => exists u, unroll t = TPtr u
  end.
Proof.
  intros t v H; unfold fits in H; unfold ty_int_kind.
  destruct (unroll t) eqn:U; destruct v; try destruct f; try discriminate; eauto.
Qed.

Lemma downcast_int_sound : forall fl en m rt t e1 a ks s w lo hi, mem_ok m -> bf_ok t ->
  eval fl en m e1 = Ok (VInt a) -> ty_int_kind (typeof e1) = Some ks ->
  is_ptr (typeof e1) = false -> is_bool_ty t = false -> is_narrowing (typeof e1) t = true ->
  dst_range t = Some (s, w, lo, hi) ->
  all_hold q_verified fl en m (downcast rt t e1) -> lo <= a <= hi.
Proof.
  intros fl en m rt t e1 a ks s w lo hi Hm Hbf He Hks P B N D H.
  destruct (dst_bounds _ _ _ _ _ D B Hbf) as (Elo & Ehi & Bd & Es & Ew).
  pose proof (eval_int_range _ _ _ _ _ _ He Hks) as Ra.
  assert (Uns : is_signed_int (typeof e1) = false -> 0 <= a).
  { unfold is_signed_int; rewrite Hks; intros S. rewrite (ik_min_unsigned _ S) in Ra; lia. }
  unfold downcast in H. rewrite B, N, P in H. cbn [andb negb orb] in H.
  rewrite <- Es, <- Ew, <- Elo, <- Ehi in H.
  set (ok := if s then OSignedDowncast else OUnsignedDowncast) in *.
  assert (Hok : ok = OSignedDowncast \/ ok = OUnsignedDowncast) by (subst ok; destruct s; auto).
  destruct rt; [destruct (cfold e1) as [c|] eqn:Hc|].
  - pose proof (cfold_int _ _ _ _ _ _ Hm Hc He) as Ea; subst c.
    destruct (a <? lo) eqn:E1; [|destruct (hi <? a) eqn:E2].
    + apply Z.ltb_lt in E1. destruct (is_signed_int (typeof e1)) eqn:Ss.
      * pose proof (downcast_holds _ _ _ _ _ _ Lower _ Hok He (H _ true (or_introl eq_refl))) as PP; cbn in PP; lia.
      * specialize (Uns eq_refl); lia.
    + apply Z.ltb_lt in E2.
      pose proof (downcast_holds _ _ _ _ _ _ Upper _ Hok He (H _ true (or_introl eq_refl))) as PP; cbn in PP; lia.
    + apply Z.ltb_ge in E1, E2; lia.
  - pose proof (downcast_holds _ _ _ _ _ _ Upper _ Hok He (H _ false (or_introl eq_refl))) as PP0; cbn in PP0.
    split; [|lia]. destruct (is_signed_int (typeof e1)) eqn:Ss; [|specialize (Uns eq_refl); lia].
    pose proof (downcast_holds _ _ _ _ _ _ Lower _ Hok He (H _ false (or_intror (or_introl eq_refl)))) as PP; cbn in PP; lia.
  - pose proof (downcast_holds _ _ _ _ _ _ Upper _ Hok He (H _ false (or_introl eq_refl))) as PP0; cbn in PP0.
    split; [|lia]. destruct (is_signed_int (typeof e1)) eqn:Ss; [|specialize (Uns eq_refl); lia].
    pose proof (downcast_holds _ _ _ _ _ _ Lower _ Hok He (H _ false (or_intror (or_introl eq_refl)))) as PP; cbn in PP; lia.
Qed.

Lemma ptrdown_holds : forall fl en m e n b o, eval fl en m e = Ok (VPtr b o) ->
  holds q_verified fl en m (AOverflow OPointerDowncast e n Upper) -> ptr_int m b o <= n.
Proof.
  intros fl en m e n b o He H. unfold holds in H; cbn [create_pred bound_rel eval_pred eval_term obind] in H.
  rewrite He in H; cbn [obind eval_rel] in H; injection H as H; apply Z.leb_le; exact H.
Qed.

Lemma ptr_int_range : forall m b o, 0 <= ptr_int m b o.
Proof. intros; unfold ptr_int; apply Z.mod_pos_bound; reflexivity. Qed.

Lemma downcast_ptr_sound : forall fl en m rt t e1 b o s w lo hi, mem_ok m -> bf_ok t ->
  eval fl en m e1 = Ok (VPtr b o) -> is_ptr (typeof e1) = true -> is_bool_ty t = false ->
  is_narrowing (TPtr TVoid) t && negb (is_intptr_name t) = true ->
  dst_range t = Some (s, w, lo, hi) ->
  all_hold q_verified fl en m (downcast rt t e1) -> lo <= ptr_int m b o <= hi.
Proof.
  intros fl en m rt t e1 b o s w lo hi Hm Hbf He P B N D H.
  destruct (dst_bounds _ _ _ _ _ D B Hbf) as (Elo & Ehi & Bd & Es & Ew).
  pose proof (ptr_int_range m b o).
  unfold downcast in H. rewrite B, (is_narrowing_ptr _ _ P), P in H.
  cbn [andb negb orb] in H. rewrite N in H. cbn [andb negb orb] in H.
  rewrite <- Es, <- Ew, <- Elo, <- Ehi in H.
  assert (Sp : is_signed_int (typeof e1) = false)
    by (unfold is_signed_int, ty_int_kind; unfold is_ptr in P; destruct (unroll (typeof e1)); try discriminate; reflexivity).
  rewrite Sp in H.
  destruct rt; [destruct (cfold e1) as [c|] eqn:Hc|].
  - destruct (cfold_sound _ _ _ _ _ _ Hm Hc He) as [HH|[HH _]]; [discriminate|].
    injection HH as -> ->. rewrite (mem_ok_null _ Hm). lia.
  - pose proof (ptrdown_holds _ _ _ _ _ _ _ He (H _ false (or_introl eq_refl))). lia.
  - pose proof (ptrdown_holds _ _ _ _ _ _ _ He (H _ false (or_introl eq_refl))). lia.
Qed.

Lemma f2i_sound : forall fl en m rt t e1 v1 s w lo hi zo, mem_ok m -> bf_ok t ->
  eval fl en m e1 = Ok v1 -> fzofb v1 = zo ->
  (match v1 with VF64 _ | VF32 _ => True | _ => False end) ->
  is_bool_ty t = false -> dst_range t = Some (s, w, lo, hi) ->
  all_hold q_verified fl en m (f2i q_verified rt t e1) ->
  exists z, zo = Some z /\ lo <= z <= hi.
Proof.
  intros fl en m rt t e1 v1 s w lo hi zo Hm Hbf He Hz Hv B D H.
  destruct (dst_bounds _ _ _ _ _ D B Hbf) as (Elo & Ehi & Bd & Es & Ew).
  unfold f2i in H. rewrite B in H. cbn [q_f2i_raw_dst q_f2i_no_enum q_verified negb] in H.
  assert (K : exists kk, match unroll t with
                         | TInt k | TBitfield k _ => Some k | TEnum k => if false then None else Some k
                         | _ => None end = Some kk /\ ik_signed kk = s).
  { unfold dst_range in D; unfold is_signed_int, ty_int_kind in Es.
    destruct (unroll t); inversion D; subst; eauto. }
  destruct K as (kk & Kk & Ks). rewrite Kk in H.
  rewrite Ks, <- Ew, <- Elo, <- Ehi in H. cbv zeta in H.
  assert (Both : all_hold q_verified fl en m [(AFloatToInt e1 hi Upper, false); (AFloatToInt e1 lo Lower, false)] ->
                 exists z, zo = Some z /\ lo <= z <= hi).
  { intros HH. subst zo. destruct v1 as [|x|x| |]; try contradiction.
    - destruct (proj1 (f2i_pred_exact32 fl en m e1 x lo hi Bd He)
                  (conj (HH _ false (or_intror (or_introl eq_refl))) (HH _ false (or_introl eq_refl))))
        as (z & Hz & Rz); eauto.
    - destruct (proj1 (f2i_pred_exact fl en m e1 x lo hi Bd He)
                  (conj (HH _ false (or_intror (or_introl eq_refl))) (HH _ false (or_introl eq_refl))))
        as (z & Hz & Rz); eauto. }
  destruct rt; [|apply Both; exact H].
  destruct (flit e1) as [[i|]|] eqn:Fl; try (apply Both; exact H).
  destruct (flit_sound _ _ _ _ _ _ Fl He) as [(x & -> & Hx)|(x & -> & Hx)];
    cbn [fzofb] in Hz; rewrite Hx in Hz; subst zo; exists i; split; auto.
  all: destruct (i <? lo) eqn:E1;
    [apply Z.ltb_lt in E1;
     pose proof (f2i_one_bound _ _ _ _ _ _ Lower i He ltac:(cbn [fzofb]; exact Hx)
                   (H _ true (or_introl eq_refl))) as PP; cbn in PP; lia|].
  all: destruct (hi <? i) eqn:E2;
    [apply Z.ltb_lt in E2;
     pose proof (f2i_one_bound _ _ _ _ _ _ Upper i He ltac:(cbn [fzofb]; exact Hx)
                   (H _ true (or_introl eq_refl))) as PP; cbn in PP; lia|].
  all: apply Z.ltb_ge in E1, E2; lia.
Qed.

Lemma pointee_tptr : forall t u, unroll t = TPtr u -> pointee t = u.
Proof. intros t u U; unfold pointee; rewrite U; reflexivity. Qed.

Theorem cast_node_sound : forall fl en m t e1 v1 k, mem_ok m -> bf_ok t ->
  vars_ok en m (vars_exp e1) -> eval fl en m e1 = Ok v1 ->
  all_hold q_verified fl en m (cast_node q_verified fl (ECast t e1) t e1) ->
  cast_sem fl m (typeof e1) t v1 = Ub k -> ub_enabled fl k = false.
Proof.
  intros fl en m t e1 v1 k Hm Hbf Hv He H Hc.
  pose proof (fits_shape _ _ (eval_fits _ _ _ _ _ He)) as F1.
  unfold cast_sem in Hc. unfold cast_node in H.
  destruct (unroll t) as [| kk | kk w | kk | fk | u | | | | ] eqn:U;
    try (destruct v1; discriminate).
  (* integer-like destinations *)
  1-3: assert (IL : intlike q_verified t = true) by (unfold intlike; rewrite U; reflexivity);
    rewrite IL in H;
    destruct v1 as [a|x|x|b o|f]; try discriminate.
  (* from an integer: [cast_int] *)
  1,5,9: destruct F1 as (ks & Hks & Us);
    assert (P : is_ptr (typeof e1) = false)
      by (unfold is_ptr; destruct (unroll (typeof e1)); try contradiction; reflexivity);
    assert (Hsrc : match unroll (typeof e1) with TPtr _ => False | TFloat _ => False | _ => True end)
      by (destruct (unroll (typeof e1)); try contradiction; exact I);
    assert (ILs : intlike q_verified (typeof e1) = true)
      by (unfold intlike; destruct (unroll (typeof e1)); try contradiction; reflexivity);
    unfold cast_int in Hc; destruct (is_bool_ty t) eqn:B; try discriminate;
    destruct (dst_range t) as [[[[s w0] lo] hi]|] eqn:D; try discriminate;
    destruct (in_range lo hi a) eqn:R; try discriminate;
    destruct (is_narrowing (typeof e1) t) eqn:N; try discriminate;
    destruct (dst_bounds _ _ _ _ _ D B Hbf) as (Elo & Ehi & Bd & Es & Ew);
    apply raise_ub in Hc as [Hk [C|C]]; [destruct s; subst k; discriminate|];
    subst k; exfalso;
    apply in_range_iff_false in R; apply R;
    refine (downcast_int_sound _ _ _ _ t e1 a ks s w0 lo hi Hm Hbf He Hks P B N D _);
    destruct (unroll (typeof e1)); try contradiction;
    rewrite ILs in H; rewrite <- Es in H; destruct s; cbn [ub_enabled] in C; rewrite C in H;
    cbn [gate andb orb negb] in H; destruct (f_signed_downcast fl), (f_unsigned_downcast fl);
    exact H.
  (* from a double / float: [cast_f2i] *)
  1,2,4,5,7,8: (rewrite F1 in H || idtac);
    unfold cast_f2i in Hc; destruct (is_bool_ty t) eqn:B; try discriminate;
    destruct (dst_range t) as [[[[s w0] lo] hi]|] eqn:D; try discriminate;
    match type of Hc with context [match ?z with Some _ => _ | None => _ end] =>
      destruct z as [n|] eqn:Z end;
    try (destruct (in_range lo hi n) eqn:R; [discriminate|]);
    injection Hc as <-; cbn [ub_enabled]; destruct (f_float_to_int fl) eqn:Ff; auto; exfalso;
    first [rewrite F1 in H | idtac]; cbn [gate] in H;
    (destruct (f2i_sound _ _ _ _ _ _ _ _ _ _ _ _ Hm Hbf He eq_refl I B D H) as (z & Hz & Rz));
    cbn [fzofb] in Hz; rewrite Z in Hz; try discriminate; injection Hz as <-;
    apply in_range_iff in Rz; congruence.
  (* from a pointer *)
  1-3: destruct F1 as (pu & Us);
    assert (P : is_ptr (typeof e1) = true) by (unfold is_ptr; rewrite Us; reflexivity);
    rewrite Us in H;
    destruct (is_bool_ty t) eqn:B; try discriminate;
    destruct (dst_range t) as [[[[s w0] lo] hi]|] eqn:D; try discriminate;
    destruct (in_range lo hi (ptr_int m b o)) eqn:R; try discriminate;
    destruct (is_narrowing (TPtr TVoid) t && negb (is_intptr_name t)) eqn:N; try discriminate;
    apply raise_ub in Hc as [-> [C|C]]; [discriminate|]; cbn [ub_enabled] in *;
    exfalso; rewrite C in H; cbn [gate] in H;
    apply in_range_iff_false in R; apply R;
    exact (downcast_ptr_sound _ _ _ _ _ _ _ _ _ _ _ _ Hm Hbf He P B N D H).
  (* float destinations *)
  - destruct v1 as [a|x|x| |]; try discriminate; destruct fk; try discriminate.
    unfold fres32 in Hc. destruct (special32 fl (Float.to_single x)) eqn:Sp; [|discriminate].
    apply raise_ub in Hc as [-> [C|C]]; [discriminate|]; cbn [ub_enabled] in *; exfalso.
    assert (NI : intlike q_verified t = false) by (unfold intlike; rewrite U; reflexivity).
    rewrite NI, F1 in H. cbn [fk_rank Z.ltb Z.compare] in H. rewrite C in H; cbn [gate andb] in H.
    assert (Hr : eval_raw fl en m (ECast t e1) = Some (VF32 (Float.to_single x)))
      by (cbn [eval_raw]; rewrite U, He; reflexivity).
    pose proof (finite_alarm_raw_ok _ _ _ _ _ _ H Hr) as P; cbn in P; congruence.
  (* pointer destinations *)
  - destruct v1 as [a| | |b o|f]; try discriminate.
    + destruct a; discriminate.
    + destruct (aligned m b o u) eqn:A; [discriminate|]. injection Hc as <-.
      cbn [ub_enabled]. destruct (f_pointer_alignment fl) eqn:Fa; auto; exfalso.
      destruct F1 as (pu & Us).
      assert (NI : intlike q_verified t = false) by (unfold intlike; rewrite U; reflexivity).
      rewrite NI, Us in H. cbn [gate] in H.
      pose proof (pointer_alignment_sound _ _ _ _ _ _ _ _ _ Hm Hv He H) as Al.
      rewrite (pointee_tptr _ _ U) in Al. congruence.
Qed.

(* ========================================================================= *)
(* 11. Reads of lvalues                                                       *)
(* ========================================================================= *)

Lemma pointer_alignment_cast : forall rt t x ty,
  pointer_alignment rt (ECast t x) ty = pointer_alignment rt x ty.
Proof. intros; unfold pointer_alignment, trivially_aligned; cbn [strip_casts]; reflexivity. Qed.

(** A dereferenced pointer read or pointer cast carries the alignment
    guard of the access itself ([aligned_access] does not repeat it). *)
Lemma host_alignment_incl : forall fl en m e b o,
  host_emits_alignment e = true -> eval fl en m e = Ok (VPtr b o) ->
  forall a inv, In (a, inv) (gate (f_pointer_alignment fl) (pointer_alignment (f_remove_trivial fl) e (typeof e))) ->
  In (a, inv) (rte_exp q_verified fl e).
Proof.
  intros fl en m e b o Hh He a inv Hin.
  destruct (fits_shape _ _ (eval_fits _ _ _ _ _ He)) as (u & Hu).
  destruct e; cbn [host_emits_alignment] in Hh; try discriminate.
  - cbn [rte_exp]; apply in_or_app; right. unfold lval_node. cbn [typeof] in Hu, Hin.
    rewrite Hu. apply in_or_app; left. apply in_or_app; right. exact Hin.
  - cbn [rte_exp]; apply in_or_app; right. cbn [typeof] in Hu, Hin.
    unfold cast_node, intlike. rewrite Hu. rewrite Hu in Hh.
    destruct (unroll (typeof e)); try discriminate.
    + apply in_or_app; right; exact Hin.
    + apply in_or_app; right; exact Hin.
    + apply in_or_app; right; exact Hin.
    + rewrite <- pointer_alignment_cast with (t := t). exact Hin.
Qed.

Lemma load_ub : forall m t b o k, load m t (b, o) = Ub k ->
  is_scalar t = true /\
  ((k = UB_mem /\ valid_access m b o t = false) \/
   (k = UB_uninit /\ valid_access m b o t = true /\ m_cont m b o = None) \/
   (k = UB_bool /\ valid_access m b o t = true /\ is_bool_ty t = true /\
    exists x, m_cont m b o = Some x /\ x <> VInt 0 /\ x <> VInt 1)).
Proof.
  intros m t b o k H; unfold load in H.
  destruct (is_scalar t) eqn:S; cbn [negb] in H; [|discriminate]. split; auto.
  destruct (valid_access m b o t) eqn:V; cbn [negb] in H; [|injection H as <-; left; auto].
  right. destruct (m_cont m b o) as [x|] eqn:C; [|injection H as <-; left; auto].
  right. destruct (is_bool_ty t) eqn:B; [|discriminate].
  destruct x as [[|[p|p|]|p]| | | |]; try discriminate; injection H as <-;
    repeat split; auto; eexists; split; eauto; split; discriminate.
Qed.

Lemma is_scalar_not_fun : forall t, is_scalar t = true -> is_fun t = false.
Proof. intros t H; unfold is_scalar, is_fun in *; destruct (unroll t); try discriminate; reflexivity. Qed.

Lemma is_scalar_not_comp : forall t, is_scalar t = true -> is_comp t = false.
Proof. intros t H; unfold is_scalar, is_comp in *; destruct (unroll t); try discriminate; reflexivity. Qed.

Lemma init_holds : forall fl en m lv b o, eval_lval fl en m lv = Ok (b, o) ->
  holds q_verified fl en m (AUninitialized lv) -> m_cont m b o <> None.
Proof.
  intros fl en m lv b o He H. unfold holds in H; cbn [create_pred eval_pred] in H. rewrite He in H.
  injection H as H. apply andb_true_iff in H as [_ H]. destruct (m_cont m b o); congruence.
Qed.

Theorem lval_read_sound : forall fl en m lv b o k, mem_ok m -> wf_lval lv ->
  vars_ok en m (vars_lval lv) -> eval_lval fl en m lv = Ok (b, o) ->
  all_hold q_verified fl en m (rte_lchildren q_verified fl lv) ->
  all_hold q_verified fl en m (lval_node q_verified fl lv) ->
  (eval_align fl en m lv = Ub k \/
   (eval_align fl en m lv = Ok tt /\ load m (typeof_lval lv) (b, o) = Ub k)) ->
  ub_enabled fl k = false.
Proof.
  intros fl en m lv b o k Hm Hw Hv He Hc H [Ha|[Ha Hl]].
  - (* alignment of the dereferenced pointer *)
    destruct lv as [[v|e] off]; cbn [eval_align] in Ha; [discriminate|].
    pose proof He as He'. cbn [eval_lval eval_lhost] in He'. apply bind_ok in He' as ((bb & oo) & Hh & _).
    apply bind_ok in Hh as (pv & Hp & Hh). destruct pv as [| | |pb po|]; try discriminate.
    rewrite Hp in Ha; cbn [bind] in Ha.
    destruct (aligned m pb po (pointee (typeof e))) eqn:A; [discriminate|]. injection Ha as <-.
    cbn [ub_enabled]. destruct (f_pointer_alignment fl) eqn:F; auto. exfalso.
    assert (Hve : vars_ok en m (vars_exp e)) by (intros x Hx; apply Hv; cbn; apply in_or_app; auto).
    assert (All : all_hold q_verified fl en m (pointer_alignment (f_remove_trivial fl) e (typeof e))).
    { unfold lval_node, aligned_access in H. apply all_hold_app in H as [_ H].
      apply all_hold_app in H as [H _].
      destruct (host_emits_alignment e) eqn:Hem.
      - cbn [rte_lchildren rte_lhost] in Hc. apply all_hold_app in Hc as [Hc _].
        assert (I := host_alignment_incl _ _ _ _ _ _ Hem Hp). rewrite F in I; cbn [gate] in I.
        exact (all_hold_incl _ _ _ _ _ _ I Hc).
      - rewrite F in H; exact H. }
    pose proof (pointer_alignment_sound _ _ _ _ _ _ _ _ _ Hm Hve Hp All). congruence.
  - (* the load *)
    apply load_ub in Hl as (Sc & [(-> & V)|[(-> & V & C)|(-> & V & B & x & C & N0 & N1)]]); cbn [ub_enabled].
    + destruct (f_mem_access fl) eqn:F; auto. exfalso.
      unfold lval_node in H. apply all_hold_app in H as [_ H]. apply all_hold_app in H as [_ H].
      apply all_hold_app in H as [H _]. rewrite F in H; cbn [gate] in H.
      pose proof (lval_assertion_sound _ _ _ _ _ _ _ _ Hm Hv Hw He (is_scalar_not_fun _ Sc) H). congruence.
    + destruct (f_initialized fl) eqn:F; auto. exfalso.
      unfold lval_node in H. apply all_hold_app in H as [_ H]. apply all_hold_app in H as [_ H].
      apply all_hold_app in H as [_ H]. rewrite F in H; cbn [gate] in H.
      unfold init_assertion in H. rewrite (is_scalar_not_comp _ Sc), (is_scalar_not_fun _ Sc) in H.
      destruct lv as [[v|e] [|fty foff o'|i o']]; cbn [negb orb andb] in H;
        try (exact (init_holds _ _ _ _ _ _ He (H _ false (or_introl eq_refl)) C)).
      destruct (vglob v || vformal v || vtemp v) eqn:G; cbn [negb andb] in H;
        [|exact (init_holds _ _ _ _ _ _ He (H _ false (or_introl eq_refl)) C)].
      destruct (Hv v (or_introl eq_refl)) as (_ & Hi & _).
      cbn [eval_lval eval_lhost eval_offset bind typeof_lhost] in He. injection He as <- <-.
      apply (Hi G Sc C).
    + destruct (f_bool_value fl) eqn:F; auto. exfalso.
      unfold lval_node in H. apply all_hold_app in H as [H _].
      assert (NP : match unroll (typeof_lval lv) with TPtr _ => False | _ => True end)
        by (unfold is_bool_ty in B; destruct (unroll (typeof_lval lv)); try discriminate; exact I).
      destruct (unroll (typeof_lval lv)) eqn:U; try contradiction;
        rewrite B, F in H; cbn [gate andb] in H; unfold bool_value in H;
        (destruct (f_remove_trivial fl &&
                   match lv with LV (LVar v) ONo => negb (vglob v) && negb (vaddrof v) | _ => false end) eqn:E;
         [|destruct (proj1 (bool_pred_exact q_verified fl en m lv b o x He Ha Sc V B C)
                       (H _ false (or_introl eq_refl))) as [-> | ->]; congruence]);
        destruct lv as [[v|e] [|fty foff o'|i o']]; cbn [andb] in E; try (rewrite andb_false_r in E; discriminate);
        apply andb_true_iff in E as [_ E]; apply andb_true_iff in E as [E1 E2];
        apply negb_true_iff in E1, E2;
        destruct (Hv v (or_introl eq_refl)) as (_ & _ & Hb & _);
        cbn [eval_lval eval_lhost eval_offset bind typeof_lhost typeof_lval offset_type] in He, B;
        injection He as <- <-;
        destruct (Hb E1 E2 B x C) as [->| ->]; congruence.
Qed.

(* ========================================================================= *)
(* 12. Main theorem                                                           *)
(* ========================================================================= *)

Lemma is_finite_not_nan : forall prec emax (x : Binary.binary_float prec emax),
  Binary.is_finite _ _ x = true -> Binary.is_nan _ _ x = false.
Proof. intros prec emax x H; destruct x; simpl in *; congruence. Qed.

Combined Scheme exp_lval_ind from exp_mut, lval_mut, lhost_mut, offset_mut.

Definition vars_lhost (h : lhost) : list var :=
  match h with LVar v => [v] | LMem e => vars_exp e end.

Lemma vars_lval_split : forall h o, vars_lval (LV h o) = vars_lhost h ++ vars_off o.
Proof. destruct h; reflexivity. Qed.

(** Soundness of the verified RTE generator, for expressions, lvalues
    (their subexpressions), hosts and offsets at once. *)
Theorem rte_sound_mut : forall fl en m, mem_ok m ->
  (forall e, wf_exp e -> vars_ok en m (vars_exp e) ->
     all_hold q_verified fl en m (rte_exp q_verified fl e) ->
     forall k, eval fl en m e = Ub k -> ub_enabled fl k = false) /\
  (forall lv, wf_lval lv -> vars_ok en m (vars_lval lv) ->
     all_hold q_verified fl en m (rte_lchildren q_verified fl lv) ->
     forall k, eval_lval fl en m lv = Ub k -> ub_enabled fl k = false) /\
  (forall h, wf_lhost h -> vars_ok en m (vars_lhost h) ->
     all_hold q_verified fl en m (rte_lhost q_verified fl h) ->
     forall k, eval_lhost fl en m h = Ub k -> ub_enabled fl k = false) /\
  (forall o, wf_off o -> vars_ok en m (vars_off o) ->
     all_hold q_verified fl en m (rte_off q_verified fl o) ->
     forall t a k, eval_offset fl en m t o a = Ub k -> ub_enabled fl k = false).
Proof.
  intros fl en m Hm.
  apply exp_lval_ind;
    [ intros z ik | intros f | intros f | intros lv IHlv | intros ty | intros e1 IHe1 | intros ty
    | intros op e1 IHe1 t | intros op e1 IHe1 e2 IHe2 t | intros t e1 IHe1 | intros lv IHlv
    | intros lv IHlv | intros h IHh o IHo | intros v | intros e1 IHe1 | idtac
    | intros fty foff o IHo | intros i IHi o IHo ];
    intros Hw Hv H.
  - (* EConst *)
    intros kk He; cbn [eval] in He; apply tc_ub in He; discriminate.
  - (* EFConst32 *)
    intros kk He. cbn [eval] in He; apply tc_ub in He.
    unfold fres32 in He. destruct (special32 fl f) eqn:Sp; [|discriminate].
    apply raise_ub in He as [-> [C|C]]; [discriminate|]. cbn [ub_enabled] in *. exfalso.
    cbn [rte_exp] in H; unfold fconst_node in H.
    destruct (Binary.is_finite _ _ f) eqn:Fin.
    + unfold special32 in Sp. rewrite Fin, is_finite_not_nan in Sp by exact Fin.
      destruct (f_nan_only fl); discriminate.
    + rewrite C in H; cbn [gate andb negb] in H.
      pose proof (finite_alarm_raw_ok fl en m (EFConst32 f) FFloat (VF32 f) H eq_refl) as P; cbn in P; congruence.
  - (* EFConst64 *)
    intros kk He. cbn [eval] in He; apply tc_ub in He.
    unfold fres64 in He. destruct (special64 fl f) eqn:Sp; [|discriminate].
    apply raise_ub in He as [-> [C|C]]; [discriminate|]. cbn [ub_enabled] in *. exfalso.
    cbn [rte_exp] in H; unfold fconst_node in H.
    destruct (Binary.is_finite _ _ f) eqn:Fin.
    + unfold special64 in Sp. rewrite Fin, is_finite_not_nan in Sp by exact Fin.
      destruct (f_nan_only fl); discriminate.
    + rewrite C in H; cbn [gate andb negb] in H.
      pose proof (finite_alarm_raw_ok fl en m (EFConst64 f) FDouble (VF64 f) H eq_refl) as P; cbn in P; congruence.
  - (* ELval *)
    intros kk He. cbn [wf_exp vars_exp rte_exp] in Hw, Hv, H.
    apply all_hold_app in H as [Hc Hn].
    cbn [eval] in He; apply tc_ub in He. apply bind_ub in He as [He|([b o] & Hl & He)].
    + exact (IHlv Hw Hv Hc kk He).
    + apply bind_ub in He as [Ha|([] & Ha & Hld)].
      * exact (lval_read_sound _ _ _ _ _ _ _ Hm Hw Hv Hl Hc Hn (or_introl Ha)).
      * exact (lval_read_sound _ _ _ _ _ _ _ Hm Hw Hv Hl Hc Hn (or_intror (conj Ha Hld))).
  - intros kk He; cbn [eval] in He; apply tc_ub in He; discriminate.
  - intros kk He; cbn [eval] in He; apply tc_ub in He; discriminate.
  - intros kk He; cbn [eval] in He; apply tc_ub in He; discriminate.
  - (* EUnOp *)
    cbn [wf_exp vars_exp rte_exp] in Hw, Hv, H. destruct Hw as [Hwt Hw1].
    apply all_hold_app in H as [H1 Hn].
    intros kk He. apply eval_unop_ub in He as [He|(v1 & E1 & Hu)].
    + exact (IHe1 Hw1 Hv H1 kk He).
    + exact (unop_node_sound _ _ _ _ _ _ _ _ Hm Hwt E1 H1 Hn Hu).
  - (* EBinOp *)
    cbn [wf_exp vars_exp rte_exp] in Hw, Hv, H. destruct Hw as (Hwt & Hw1 & Hw2).
    apply vars_ok_app in Hv as [Hv1 Hv2].
    apply all_hold_app in H as [H1 H]. apply all_hold_app in H as [H2 Hn].
    intros kk He. apply eval_binop_ub in He as [He|[He|(v1 & v2 & E1 & E2 & Hb)]].
    + exact (IHe1 Hw1 Hv1 H1 kk He).
    + exact (IHe2 Hw2 Hv2 H2 kk He).
    + exact (binop_node_sound _ _ _ _ _ _ _ _ _ _ Hm Hwt E1 E2 Hn Hb).
  - (* ECast *)
    cbn [wf_exp vars_exp rte_exp] in Hw, Hv, H. destruct Hw as [Hbf Hw1].
    apply all_hold_app in H as [H1 Hn].
    intros kk He. apply eval_cast_ub in He as [He|(v1 & E1 & Hc)].
    + exact (IHe1 Hw1 Hv H1 kk He).
    + exact (cast_node_sound _ _ _ _ _ _ _ Hm Hbf Hv E1 Hn Hc).
  (* EAddrOf, EStartOf *)
  - cbn [wf_exp vars_exp rte_exp] in Hw, Hv, H; apply all_hold_app in H as [Hc Hn];
    intros kk He; cbn [eval] in He; apply tc_ub in He;
    apply bind_ub in He as [He|([b o] & Hl & He)];
    [ exact (IHlv Hw Hv Hc kk He)
    | destruct lv as [lh [|fty foff o'|i o']]; try discriminate;
      unfold obj_check in He; cbn [fst snd] in He;
      (destruct (is_null b o || object_pointer m b o) eqn:Obj; [discriminate|]);
      injection He as <-; cbn [ub_enabled]; destruct (f_pointer_value fl) eqn:F; auto; exfalso;
      cbn [gate] in Hn;
      pose proof (pointer_value_raw_ok _ _ _ _ _ _ _ Hn eq_refl
                    ltac:(cbn [eval_raw]; rewrite Hl; reflexivity)) as P; congruence ].
  - cbn [wf_exp vars_exp rte_exp] in Hw, Hv, H; apply all_hold_app in H as [Hc Hn];
    intros kk He; cbn [eval] in He; apply tc_ub in He;
    apply bind_ub in He as [He|([b o] & Hl & He)];
    [ exact (IHlv Hw Hv Hc kk He)
    | destruct lv as [lh [|fty foff o'|i o']]; try discriminate;
      unfold obj_check in He; cbn [fst snd] in He;
      (destruct (is_null b o || object_pointer m b o) eqn:Obj; [discriminate|]);
      injection He as <-; cbn [ub_enabled]; destruct (f_pointer_value fl) eqn:F; auto; exfalso;
      cbn [gate] in Hn;
      pose proof (pointer_value_raw_ok _ _ _ _ _ _ _ Hn eq_refl
                    ltac:(cbn [eval_raw]; rewrite Hl; reflexivity)) as P; congruence ].
  - (* LV *)
    cbn [wf_lval rte_lchildren] in Hw, H. destruct Hw as (Hwh & Hwo & _).
    rewrite vars_lval_split in Hv. apply vars_ok_app in Hv as [Hvh Hvo].
    apply all_hold_app in H as [Hh Ho].
    intros kk He. cbn [eval_lval] in He. apply bind_ub in He as [He|(a & Ha & He)].
    + exact (IHh Hwh Hvh Hh kk He).
    + exact (IHo Hwo Hvo Ho _ _ kk He).
  - (* LVar *)
    intros kk He; cbn [eval_lhost] in He; discriminate.
  - (* LMem *)
    cbn [wf_lhost vars_lhost rte_lhost] in Hw, Hv, H.
    intros kk He. cbn [eval_lhost] in He. apply bind_ub in He as [He|(vv & Ev & He)].
    + exact (IHe1 Hw Hv H kk He).
    + destruct vv; discriminate.
  - (* ONo *)
    intros tt a kk He; cbn [eval_offset] in He; discriminate.
  - (* OField *)
    cbn [wf_off vars_off rte_off] in Hw, Hv, H.
    intros tt a kk He. cbn [eval_offset] in He. exact (IHo Hw Hv H _ _ kk He).
  - (* OIndex *)
    cbn [wf_off vars_off rte_off] in Hw, Hv, H. destruct Hw as [Hwi Hwo].
    apply vars_ok_app in Hv as [Hvi Hvo]. apply all_hold_app in H as [Hi Ho].
    intros tt a kk He. cbn [eval_offset] in He. apply bind_ub in He as [He|(vv & Ev & He)].
    + exact (IHi Hwi Hvi Hi kk He).
    + destruct vv; try discriminate. destruct (unroll tt); try discriminate.
      exact (IHo Hwo Hvo Ho _ _ kk He).
Qed.

(** Soundness of the verified RTE generator: when every emitted guard
    holds, evaluation raises no enabled undefined behavior. *)
Theorem rte_exp_sound : forall fl en m e, mem_ok m -> wf_exp e -> vars_ok en m (vars_exp e) ->
  all_hold q_verified fl en m (rte_exp q_verified fl e) ->
  forall k, eval fl en m e = Ub k -> ub_enabled fl k = false.
Proof. intros fl en m e Hm; exact (proj1 (rte_sound_mut fl en m Hm) e). Qed.

(** The same for the address computation of an lvalue. *)
Theorem rte_lval_sound : forall fl en m lv, mem_ok m -> wf_lval lv -> vars_ok en m (vars_lval lv) ->
  all_hold q_verified fl en m (rte_lchildren q_verified fl lv) ->
  forall k, eval_lval fl en m lv = Ub k -> ub_enabled fl k = false.
Proof. intros fl en m lv Hm; exact (proj1 (proj2 (rte_sound_mut fl en m Hm)) lv). Qed.

(** With every check enabled, the guards rule out every undefined behavior. *)
Theorem rte_exp_sound_all : forall en m e, mem_ok m -> wf_exp e -> vars_ok en m (vars_exp e) ->
  all_hold q_verified flags_all en m (rte_exp q_verified flags_all e) ->
  forall k, eval flags_all en m e <> Ub k.
Proof.
  intros en m e Hm Hw Hv H k He. pose proof (rte_exp_sound _ _ _ _ Hm Hw Hv H k He) as E.
  destruct k; discriminate E.
Qed.

(** The name used by the issue tracker ([RteGen.rte_expr] is [rte_exp]). *)
Theorem rte_expr_sound : forall fl en m e, mem_ok m -> wf_exp e -> vars_ok en m (vars_exp e) ->
  all_hold q_verified fl en m (rte_expr q_verified fl e) ->
  forall k, eval fl en m e = Ub k -> ub_enabled fl k = false.
Proof. exact rte_exp_sound. Qed.

(** Reads of an lvalue: the guards of [RteGen.rte_lval] (the children and
    the read node, e.g. the [\valid_read] of a zero-length array access,
    issue #195) rule out every enabled undefined behavior of the read. *)
Theorem rte_lval_read_sound : forall fl en m lv, mem_ok m -> wf_exp (ELval lv) ->
  vars_ok en m (vars_exp (ELval lv)) ->
  all_hold q_verified fl en m (rte_lval q_verified fl lv) ->
  forall k, eval fl en m (ELval lv) = Ub k -> ub_enabled fl k = false.
Proof. intros fl en m lv; exact (rte_exp_sound fl en m (ELval lv)). Qed.
