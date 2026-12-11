(** * CertifiedEvaExprSound: Direct CompCert 3.18 `Clight.eval_expr` soundness
      proofs for the full multi-width C99 integer, bitwise, cast, and
      pointer-arithmetic abstract evaluator in `CertifiedEvaDomain`. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Values AST Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CertifiedEvaFloat CertifiedEvaDomain CertifiedEvaFloatCast.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Signed i32 binary operations                                           *)
(* ========================================================================= *)

Lemma z_rem_nonneg_bounds : forall x y h1 h2,
  0 <= x <= h1 -> 0 < y <= h2 ->
  0 <= Z.rem x y <= Z.min h1 (h2 - 1).
Proof.
  intros x y h1 h2 [Hx0 Hx1] [Hy0 Hy2].
  pose proof (Z.rem_nonneg x y ltac:(lia) ltac:(lia)) as Hr0.
  pose proof (Z.rem_bound_pos x y ltac:(lia) ltac:(lia)) as [_ Hr1].
  pose proof (Z.quot_rem x y) as Hqr.
  pose proof (Z.quot_pos x y ltac:(lia) ltac:(lia)) as Hq0.
  assert (Hle : Z.rem x y <= x) by nia.
  lia.
Qed.

Lemma int_signed_add_exact : forall n1 n2,
  i32_min <= Int.signed n1 + Int.signed n2 <= i32_max ->
  Int.signed (Int.add n1 n2) = Int.signed n1 + Int.signed n2.
Proof.
  intros n1 n2 Hr. unfold i32_min, i32_max in Hr.
  assert (Heq : Int.add n1 n2 = Int.repr (Int.signed n1 + Int.signed n2)).
  { unfold Int.add. apply Int.eqm_samerepr.
    apply Int.eqm_add; apply Int.eqm_sym; apply Int.eqm_signed_unsigned. }
  rewrite Heq. rewrite Int.signed_repr; [reflexivity |].
  change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia.
Qed.

Lemma int_signed_sub_exact : forall n1 n2,
  i32_min <= Int.signed n1 - Int.signed n2 <= i32_max ->
  Int.signed (Int.sub n1 n2) = Int.signed n1 - Int.signed n2.
Proof.
  intros n1 n2 Hr. unfold i32_min, i32_max in Hr.
  assert (Heq : Int.sub n1 n2 = Int.repr (Int.signed n1 - Int.signed n2)).
  { unfold Int.sub. apply Int.eqm_samerepr.
    apply Int.eqm_sub; apply Int.eqm_sym; apply Int.eqm_signed_unsigned. }
  rewrite Heq. rewrite Int.signed_repr; [reflexivity |].
  change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia.
Qed.

Lemma int_signed_mul_exact : forall n1 n2,
  i32_min <= Int.signed n1 * Int.signed n2 <= i32_max ->
  Int.signed (Int.mul n1 n2) = Int.signed n1 * Int.signed n2.
Proof.
  intros n1 n2 Hr. unfold i32_min, i32_max in Hr.
  assert (Heq : Int.mul n1 n2 = Int.repr (Int.signed n1 * Int.signed n2)).
  { unfold Int.mul. apply Int.eqm_samerepr.
    apply Int.eqm_mult; apply Int.eqm_sym; apply Int.eqm_signed_unsigned. }
  rewrite Heq. rewrite Int.signed_repr; [reflexivity |].
  change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia.
Qed.

Lemma int_unsigned_eq_signed_nonneg : forall n,
  0 <= Int.signed n -> Int.unsigned n = Int.signed n.
Proof.
  intros n H. unfold Int.signed in *.
  destruct (zlt (Int.unsigned n) Int.half_modulus); [reflexivity |].
  pose proof (Int.unsigned_range n). change Int.modulus with 4294967296 in *.
  change Int.half_modulus with 2147483648 in *. lia.
Qed.

Theorem abs_eval_binop_i32s_sound : forall cenv op n1 n2 l1 h1 l2 h2 v m mb bs,
  i32_min <= l1 /\ l1 <= h1 /\ h1 <= i32_max ->
  i32_min <= l2 /\ l2 <= h2 /\ h2 <= i32_max ->
  l1 <= Int.signed n1 <= h1 ->
  l2 <= Int.signed n2 <= h2 ->
  abs_binop_ub_free_i32s op l1 h1 l2 h2 = true ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    (Vint n1) (to_ctype (BTint BI32 BSigned false))
    (Vint n2) (to_ctype (BTint BI32 BSigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop_itv op l1 h1 l2 h2) v.
Proof.
  intros cenv op n1 n2 l1 h1 l2 h2 v m mb bs [Hm1 [Hr1 Hrm1]] [Hm2 [Hr2 Hrm2]] Hn1 Hn2 Hub Hsem.
  unfold abs_binop_ub_free_i32s in Hub.
  replace (Z.leb l1 h1 && Z.leb l2 h2 &&
           Z.leb i32_min l1 && Z.leb h1 i32_max &&
           Z.leb i32_min l2 && Z.leb h2 i32_max) with true in Hub
    by (symmetry; repeat rewrite andb_true_iff; repeat split; apply Z.leb_le; lia).
  simpl in Hub.
  destruct op;
    unfold Cop.sem_binary_operation, to_clight_binop in Hsem;
    unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod,
      Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr,
      Cop.sem_cmp, Cop.sem_binarith, Cop.sem_shift in Hsem;
    simpl in Hsem;
    rewrite ?sem_cast_i32s_id in Hsem;
    try (injection Hsem as <-);
    simpl;
    try (destruct (Int.eq n2 Int.zero || Int.eq n1 (Int.repr Int.min_signed) && Int.eq n2 Int.mone); [discriminate | injection Hsem as <-]);
    try (destruct (Int.ltu n2 Int.iwordsize) eqn:Elt; [injection Hsem as <- | discriminate]).
  - (* BAdd *)
    apply andb_true_iff in Hub; destruct Hub as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
    exists (Int.add n1 n2). split; [reflexivity |].
    rewrite int_signed_add_exact by (unfold i32_min, i32_max in *; lia). lia.
  - (* BSub *)
    apply andb_true_iff in Hub; destruct Hub as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
    exists (Int.sub n1 n2). split; [reflexivity |].
    rewrite int_signed_sub_exact by (unfold i32_min, i32_max in *; lia). lia.
  - (* BMul *)
    unfold av_is_i32_safe in Hub; simpl in Hub.
    repeat rewrite andb_true_iff in Hub. destruct Hub as [[_ Ha] Hb].
    apply Z.leb_le in Ha; apply Z.leb_le in Hb.
    pose proof (z_mul_bounds (Int.signed n1) (Int.signed n2) l1 h1 l2 h2 Hn1 Hn2) as Hmb.
    exists (Int.mul n1 n2). split; [reflexivity |].
    rewrite int_signed_mul_exact by (unfold i32_min, i32_max in *; lia). exact Hmb.
  - (* BDiv *)
    destruct (Z.ltb 0 l2) eqn:Epos; [|exact I].
    apply Z.ltb_lt in Epos. simpl.
    exists (Int.divs n1 n2). split; [reflexivity |].
    unfold Int.divs.
    pose proof (z_quot_bounds (Int.signed n1) (Int.signed n2) l1 h1 l2 h2 Hn1 Epos Hn2) as Hqb.
    assert (Hq_rng : Int.min_signed <= Z.quot (Int.signed n1) (Int.signed n2) <= Int.max_signed).
    { assert (Habs : Z.abs (Z.quot (Int.signed n1) (Int.signed n2)) <= Z.abs (Int.signed n1)).
      { rewrite <- Z.quot_abs by lia. apply Z.quot_le_upper_bound; [lia | nia]. }
      unfold i32_min, i32_max in *.
      change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647.
      destruct (Z_le_gt_dec 0 (Int.signed n1)).
      - pose proof (Z.quot_pos (Int.signed n1) (Int.signed n2) ltac:(lia) ltac:(lia)). lia.
      - pose proof (Z.quot_le_mono (Int.signed n1) 0 (Int.signed n2) ltac:(lia) ltac:(lia)).
        rewrite Z.quot_0_l in H by lia. lia. }
    rewrite Int.signed_repr by exact Hq_rng. exact Hqb.
  - (* BMod *)
    destruct (Z.ltb 0 l2) eqn:Epos; [|exact I].
    apply Z.ltb_lt in Epos.
    destruct (Z.leb 0 l1) eqn:El1; simpl.
    + apply Z.leb_le in El1.
      exists (Int.mods n1 n2). split; [reflexivity |].
      unfold Int.mods.
      pose proof (z_rem_nonneg_bounds (Int.signed n1) (Int.signed n2) h1 h2 ltac:(lia) ltac:(lia)) as Hrb.
      rewrite Int.signed_repr; [exact Hrb |].
      unfold i32_min, i32_max in *.
      change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia.
    + exists (Int.mods n1 n2). split; [reflexivity |].
      unfold Int.mods.
      pose proof (z_rem_bounds (Int.signed n1) (Int.signed n2) h2 ltac:(lia)) as Hrb.
      rewrite Int.signed_repr; [exact Hrb |].
      unfold i32_min, i32_max in *.
      change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647. lia.
  - (* BAnd *)
    destruct (Z.leb 0 l1 && Z.leb 0 l2) eqn:Eb1; simpl.
    + apply andb_true_iff in Eb1; destruct Eb1 as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
      exists (Int.and n1 n2). split; [reflexivity |]. unfold Int.and.
      rewrite !int_unsigned_eq_signed_nonneg by lia.
      pose proof (z_land_nonneg_le_r (Int.signed n1) (Int.signed n2) ltac:(lia)) as [Ha1 Ha2].
      pose proof (z_land_nonneg_le_r (Int.signed n2) (Int.signed n1) ltac:(lia)) as [_ Ha3].
      rewrite Z.land_comm in Ha3.
      rewrite Int.signed_repr by (unfold i32_min, i32_max in *; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
      lia.
    + destruct (Z.leb 0 l2) eqn:Eb2; simpl.
      * apply Z.leb_le in Eb2. exists (Int.and n1 n2). split; [reflexivity |]. unfold Int.and.
        rewrite (int_unsigned_eq_signed_nonneg n2) by lia.
        pose proof (z_land_nonneg_le_r (Int.unsigned n1) (Int.signed n2) ltac:(lia)) as [Ha1 Ha2].
        rewrite Int.signed_repr by (unfold i32_min, i32_max in *; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
        lia.
      * destruct (Z.leb 0 l1) eqn:Eb3; simpl.
        -- apply Z.leb_le in Eb3. exists (Int.and n1 n2). split; [reflexivity |]. unfold Int.and.
           rewrite (int_unsigned_eq_signed_nonneg n1) by lia.
           rewrite Z.land_comm.
           pose proof (z_land_nonneg_le_r (Int.unsigned n2) (Int.signed n1) ltac:(lia)) as [Ha1 Ha2].
           rewrite Int.signed_repr by (unfold i32_min, i32_max in *; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
           lia.
        -- exists (Int.and n1 n2). split; [reflexivity |].
           pose proof (Int.signed_range (Int.and n1 n2)).
           unfold i32_min, i32_max; change Int.min_signed with (-2147483648) in H; change Int.max_signed with 2147483647 in H; lia.
  - (* BOr *)
    destruct (Z.leb 0 l1 && Z.leb 0 l2) eqn:Eb1; simpl.
    + apply andb_true_iff in Eb1; destruct Eb1 as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
      exists (Int.or n1 n2). split; [reflexivity |]. unfold Int.or.
      rewrite !int_unsigned_eq_signed_nonneg by lia.
      pose proof (z_lor_lxor_nonneg_upper (Int.signed n1) (Int.signed n2) ltac:(lia) ltac:(lia)) as [[Ho1 Ho2] _].
      assert (Hle_max : Z.lor (Int.signed n1) (Int.signed n2) <= i32_max).
      { unfold i32_max in *.
        pose proof (z_lor_lxor_upper_aux 31 (Int.signed n1) (Int.signed n2) ltac:(simpl; lia) ltac:(simpl; lia)) as [[_ Hlt] _].
        simpl in Hlt. lia. }
      rewrite Int.signed_repr by (unfold i32_min, i32_max in *; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
      lia.
    + exists (Int.or n1 n2). split; [reflexivity |].
      pose proof (Int.signed_range (Int.or n1 n2)).
      unfold i32_min, i32_max; change Int.min_signed with (-2147483648) in H; change Int.max_signed with 2147483647 in H; lia.
  - (* BXor *)
    destruct (Z.leb 0 l1 && Z.leb 0 l2) eqn:Eb1; simpl.
    + apply andb_true_iff in Eb1; destruct Eb1 as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
      exists (Int.xor n1 n2). split; [reflexivity |]. unfold Int.xor.
      rewrite !int_unsigned_eq_signed_nonneg by lia.
      pose proof (z_lor_lxor_nonneg_upper (Int.signed n1) (Int.signed n2) ltac:(lia) ltac:(lia)) as [_ [Hx1 Hx2]].
      assert (Hle_max : Z.lxor (Int.signed n1) (Int.signed n2) <= i32_max).
      { unfold i32_max in *.
        pose proof (z_lor_lxor_upper_aux 31 (Int.signed n1) (Int.signed n2) ltac:(simpl; lia) ltac:(simpl; lia)) as [_ [_ Hlt]].
        simpl in Hlt. lia. }
      rewrite Int.signed_repr by (unfold i32_min, i32_max in *; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
      lia.
    + exists (Int.xor n1 n2). split; [reflexivity |].
      pose proof (Int.signed_range (Int.xor n1 n2)).
      unfold i32_min, i32_max; change Int.min_signed with (-2147483648) in H; change Int.max_signed with 2147483647 in H; lia.
  - (* BShl *)
    repeat rewrite andb_true_iff in Hub. destruct Hub as [[[Ha Hb] Hc] Hd].
    apply Z.leb_le in Ha; apply Z.leb_le in Hb; apply Z.ltb_lt in Hc; apply Z.leb_le in Hd.
    replace (Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 31) with true
      by (symmetry; repeat rewrite andb_true_iff; repeat split; [apply Z.leb_le | apply Z.leb_le | apply Z.ltb_lt]; lia).
    simpl. exists (Int.shl n1 n2). split; [reflexivity |]. unfold Int.shl.
    rewrite !int_unsigned_eq_signed_nonneg by lia.
    pose proof (z_shiftl_mono l1 (Int.signed n1) h1 l2 (Int.signed n2) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftl l1 l2) by (rewrite Z.shiftl_mul_pow2 by lia; pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); nia).
    rewrite Int.signed_repr by (unfold i32_min, i32_max in *; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    lia.
  - (* BShr *)
    repeat rewrite andb_true_iff in Hub. destruct Hub as [[Ha Hb] Hc].
    apply Z.leb_le in Ha; apply Z.leb_le in Hb; apply Z.ltb_lt in Hc.
    replace (Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 32) with true
      by (symmetry; repeat rewrite andb_true_iff; repeat split; [apply Z.leb_le | apply Z.leb_le | apply Z.ltb_lt]; lia).
    simpl. exists (Int.shr n1 n2). split; [reflexivity |]. unfold Int.shr.
    rewrite (int_unsigned_eq_signed_nonneg n2) by lia.
    pose proof (z_shiftr_mono l1 (Int.signed n1) h1 l2 (Int.signed n2) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftr l1 h2) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
    assert (Hsm : Z.shiftr h1 l2 <= i32_max).
    { rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with (m := h1 / 1);
      [apply Z.div_le_compat_l; [lia | split; [lia | pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); lia]] | rewrite Z.div_1_r; lia]. }
    rewrite Int.signed_repr by (unfold i32_min, i32_max in *; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    lia.
  - (* BEq *) destruct (Int.eq n1 n2); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BNe *) destruct (negb (Int.eq n1 n2)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BLt *) destruct (Int.lt n1 n2); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BGt *) destruct (Int.lt n2 n1); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BLe *) destruct (negb (Int.lt n2 n1)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BGe *) destruct (negb (Int.lt n1 n2)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
Qed.

(* ========================================================================= *)
(* 2. Signed & unsigned i64 binary operations                                *)
(* ========================================================================= *)

Lemma int64_signed_add_exact : forall n1 n2,
  i64_min <= Int64.signed n1 + Int64.signed n2 <= i64_max ->
  Int64.signed (Int64.add n1 n2) = Int64.signed n1 + Int64.signed n2.
Proof.
  intros n1 n2 Hr. unfold i64_min, i64_max in Hr.
  assert (Heq : Int64.add n1 n2 = Int64.repr (Int64.signed n1 + Int64.signed n2)).
  { unfold Int64.add. apply Int64.eqm_samerepr.
    apply Int64.eqm_add; apply Int64.eqm_sym; apply Int64.eqm_signed_unsigned. }
  rewrite Heq. rewrite Int64.signed_repr; [reflexivity |].
  change Int64.min_signed with (-9223372036854775808).
  change Int64.max_signed with 9223372036854775807. lia.
Qed.

Lemma int64_signed_sub_exact : forall n1 n2,
  i64_min <= Int64.signed n1 - Int64.signed n2 <= i64_max ->
  Int64.signed (Int64.sub n1 n2) = Int64.signed n1 - Int64.signed n2.
Proof.
  intros n1 n2 Hr. unfold i64_min, i64_max in Hr.
  assert (Heq : Int64.sub n1 n2 = Int64.repr (Int64.signed n1 - Int64.signed n2)).
  { unfold Int64.sub. apply Int64.eqm_samerepr.
    apply Int64.eqm_sub; apply Int64.eqm_sym; apply Int64.eqm_signed_unsigned. }
  rewrite Heq. rewrite Int64.signed_repr; [reflexivity |].
  change Int64.min_signed with (-9223372036854775808).
  change Int64.max_signed with 9223372036854775807. lia.
Qed.

Lemma int64_signed_mul_exact : forall n1 n2,
  i64_min <= Int64.signed n1 * Int64.signed n2 <= i64_max ->
  Int64.signed (Int64.mul n1 n2) = Int64.signed n1 * Int64.signed n2.
Proof.
  intros n1 n2 Hr. unfold i64_min, i64_max in Hr.
  assert (Heq : Int64.mul n1 n2 = Int64.repr (Int64.signed n1 * Int64.signed n2)).
  { unfold Int64.mul. apply Int64.eqm_samerepr.
    apply Int64.eqm_mult; apply Int64.eqm_sym; apply Int64.eqm_signed_unsigned. }
  rewrite Heq. rewrite Int64.signed_repr; [reflexivity |].
  change Int64.min_signed with (-9223372036854775808).
  change Int64.max_signed with 9223372036854775807. lia.
Qed.

Lemma int64_unsigned_eq_signed_nonneg : forall n,
  0 <= Int64.signed n -> Int64.unsigned n = Int64.signed n.
Proof.
  intros n H. unfold Int64.signed in *.
  destruct (zlt (Int64.unsigned n) Int64.half_modulus); [reflexivity |].
  pose proof (Int64.unsigned_range n).
  change Int64.modulus with 18446744073709551616 in *.
  change Int64.half_modulus with 9223372036854775808 in *. lia.
Qed.

Theorem abs_eval_binop_i64s_sound : forall cenv op n1 n2 l1 h1 l2 h2 v m mb bs,
  i64_min <= l1 /\ l1 <= h1 /\ h1 <= i64_max ->
  i64_min <= l2 /\ l2 <= h2 /\ h2 <= i64_max ->
  l1 <= Int64.signed n1 <= h1 ->
  l2 <= Int64.signed n2 <= h2 ->
  abs_binop_ub_free_i64s op l1 h1 l2 h2 = true ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    (Vlong n1) (to_ctype (BTlong BSigned false))
    (Vlong n2) (to_ctype (BTlong BSigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop_i64 op l1 h1 l2 h2) v.
Proof.
  intros cenv op n1 n2 l1 h1 l2 h2 v m mb bs [Hm1 [Hr1 Hrm1]] [Hm2 [Hr2 Hrm2]] Hn1 Hn2 Hub Hsem.
  unfold abs_binop_ub_free_i64s in Hub.
  replace (Z.leb l1 h1 && Z.leb l2 h2 &&
           Z.leb i64_min l1 && Z.leb h1 i64_max &&
           Z.leb i64_min l2 && Z.leb h2 i64_max) with true in Hub
    by (symmetry; repeat rewrite andb_true_iff; repeat split; apply Z.leb_le; lia).
  simpl in Hub.
  destruct op;
    unfold Cop.sem_binary_operation, to_clight_binop in Hsem;
    unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod,
      Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr,
      Cop.sem_cmp, Cop.sem_binarith, Cop.sem_shift in Hsem;
    simpl in Hsem;
    rewrite ?sem_cast_i64s_id in Hsem;
    try (injection Hsem as <-);
    simpl;
    try (destruct (Int64.eq n2 Int64.zero || Int64.eq n1 (Int64.repr Int64.min_signed) && Int64.eq n2 Int64.mone); [discriminate | injection Hsem as <-]);
    try (destruct (Int64.ltu n2 Int64.iwordsize) eqn:Elt; [injection Hsem as <- | discriminate]).
  - (* BAdd *)
    apply andb_true_iff in Hub; destruct Hub as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
    exists (Int64.add n1 n2). split; [reflexivity |].
    rewrite int64_signed_add_exact by (unfold i64_min, i64_max in *; lia). lia.
  - (* BSub *)
    apply andb_true_iff in Hub; destruct Hub as [Ha Hb]; apply Z.leb_le in Ha; apply Z.leb_le in Hb.
    exists (Int64.sub n1 n2). split; [reflexivity |].
    rewrite int64_signed_sub_exact by (unfold i64_min, i64_max in *; lia). lia.
  - (* BMul *)
    unfold av_is_i64_safe in Hub; simpl in Hub.
    repeat rewrite andb_true_iff in Hub. destruct Hub as [[_ Ha] Hb].
    apply Z.leb_le in Ha; apply Z.leb_le in Hb.
    pose proof (z_mul_bounds (Int64.signed n1) (Int64.signed n2) l1 h1 l2 h2 Hn1 Hn2) as Hmb.
    exists (Int64.mul n1 n2). split; [reflexivity |].
    rewrite int64_signed_mul_exact by (unfold i64_min, i64_max in *; lia). exact Hmb.
  - (* BDiv *)
    destruct (Z.ltb 0 l2) eqn:Epos; [|exact I].
    apply Z.ltb_lt in Epos. simpl.
    exists (Int64.divs n1 n2). split; [reflexivity |].
    unfold Int64.divs.
    pose proof (z_quot_bounds (Int64.signed n1) (Int64.signed n2) l1 h1 l2 h2 Hn1 Epos Hn2) as Hqb.
    assert (Hq_rng : Int64.min_signed <= Z.quot (Int64.signed n1) (Int64.signed n2) <= Int64.max_signed).
    { assert (Habs : Z.abs (Z.quot (Int64.signed n1) (Int64.signed n2)) <= Z.abs (Int64.signed n1)).
      { rewrite <- Z.quot_abs by lia. apply Z.quot_le_upper_bound; [lia | nia]. }
      unfold i64_min, i64_max in *.
      change Int64.min_signed with (-9223372036854775808). change Int64.max_signed with 9223372036854775807.
      destruct (Z_le_gt_dec 0 (Int64.signed n1)).
      - pose proof (Z.quot_pos (Int64.signed n1) (Int64.signed n2) ltac:(lia) ltac:(lia)). lia.
      - pose proof (Z.quot_le_mono (Int64.signed n1) 0 (Int64.signed n2) ltac:(lia) ltac:(lia)).
        rewrite Z.quot_0_l in H by lia. lia. }
    rewrite Int64.signed_repr by exact Hq_rng. exact Hqb.
  - (* BMod *)
    destruct (Z.ltb 0 l2) eqn:Epos; [|exact I].
    apply Z.ltb_lt in Epos.
    destruct (Z.leb 0 l1) eqn:El1; simpl.
    + apply Z.leb_le in El1.
      exists (Int64.mods n1 n2). split; [reflexivity |].
      unfold Int64.mods.
      pose proof (z_rem_nonneg_bounds (Int64.signed n1) (Int64.signed n2) h1 h2 ltac:(lia) ltac:(lia)) as Hrb.
      rewrite Int64.signed_repr; [exact Hrb |].
      unfold i64_min, i64_max in *.
      change Int64.min_signed with (-9223372036854775808). change Int64.max_signed with 9223372036854775807. lia.
    + exists (Int64.mods n1 n2). split; [reflexivity |].
      unfold Int64.mods.
      pose proof (z_rem_bounds (Int64.signed n1) (Int64.signed n2) h2 ltac:(lia)) as Hrb.
      rewrite Int64.signed_repr; [exact Hrb |].
      unfold i64_min, i64_max in *.
      change Int64.min_signed with (-9223372036854775808). change Int64.max_signed with 9223372036854775807. lia.
  - (* BAnd *)
    destruct (Z.leb 0 l1 && Z.leb 0 l2) eqn:Eb1; simpl.
    + apply andb_true_iff in Eb1; destruct Eb1 as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
      exists (Int64.and n1 n2). split; [reflexivity |]. unfold Int64.and.
      rewrite !int64_unsigned_eq_signed_nonneg by lia.
      pose proof (z_land_nonneg_le_r (Int64.signed n1) (Int64.signed n2) ltac:(lia)) as [Ha1 Ha2].
      pose proof (z_land_nonneg_le_r (Int64.signed n2) (Int64.signed n1) ltac:(lia)) as [_ Ha3].
      rewrite Z.land_comm in Ha3.
      rewrite Int64.signed_repr by (unfold i64_min, i64_max in *; change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia).
      lia.
    + destruct (Z.leb 0 l2) eqn:Eb2; simpl.
      * apply Z.leb_le in Eb2. exists (Int64.and n1 n2). split; [reflexivity |]. unfold Int64.and.
        rewrite (int64_unsigned_eq_signed_nonneg n2) by lia.
        pose proof (z_land_nonneg_le_r (Int64.unsigned n1) (Int64.signed n2) ltac:(lia)) as [Ha1 Ha2].
        rewrite Int64.signed_repr by (unfold i64_min, i64_max in *; change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia).
        lia.
      * destruct (Z.leb 0 l1) eqn:Eb3; simpl.
        -- apply Z.leb_le in Eb3. exists (Int64.and n1 n2). split; [reflexivity |]. unfold Int64.and.
           rewrite (int64_unsigned_eq_signed_nonneg n1) by lia.
           rewrite Z.land_comm.
           pose proof (z_land_nonneg_le_r (Int64.unsigned n2) (Int64.signed n1) ltac:(lia)) as [Ha1 Ha2].
           rewrite Int64.signed_repr by (unfold i64_min, i64_max in *; change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia).
           lia.
        -- exists (Int64.and n1 n2). split; [reflexivity |].
           pose proof (Int64.signed_range (Int64.and n1 n2)).
           unfold i64_min, i64_max; change Int64.min_signed with (-9223372036854775808) in H; change Int64.max_signed with 9223372036854775807 in H; lia.
  - (* BOr *)
    destruct (Z.leb 0 l1 && Z.leb 0 l2) eqn:Eb1; simpl.
    + apply andb_true_iff in Eb1; destruct Eb1 as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
      exists (Int64.or n1 n2). split; [reflexivity |]. unfold Int64.or.
      rewrite !int64_unsigned_eq_signed_nonneg by lia.
      pose proof (z_lor_lxor_nonneg_upper (Int64.signed n1) (Int64.signed n2) ltac:(lia) ltac:(lia)) as [[Ho1 Ho2] _].
      assert (Hle_max : Z.lor (Int64.signed n1) (Int64.signed n2) <= i64_max).
      { unfold i64_max in *.
        pose proof (z_lor_lxor_upper_aux 63 (Int64.signed n1) (Int64.signed n2) ltac:(change (2 ^ Z.of_nat 63) with 9223372036854775808; lia) ltac:(change (2 ^ Z.of_nat 63) with 9223372036854775808; lia)) as [[_ Hlt] _].
        change (2 ^ Z.of_nat 63) with 9223372036854775808 in Hlt. lia. }
      rewrite Int64.signed_repr by (unfold i64_min, i64_max in *; change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia).
      lia.
    + exists (Int64.or n1 n2). split; [reflexivity |].
      pose proof (Int64.signed_range (Int64.or n1 n2)).
      unfold i64_min, i64_max; change Int64.min_signed with (-9223372036854775808) in H; change Int64.max_signed with 9223372036854775807 in H; lia.
  - (* BXor *)
    destruct (Z.leb 0 l1 && Z.leb 0 l2) eqn:Eb1; simpl.
    + apply andb_true_iff in Eb1; destruct Eb1 as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
      exists (Int64.xor n1 n2). split; [reflexivity |]. unfold Int64.xor.
      rewrite !int64_unsigned_eq_signed_nonneg by lia.
      pose proof (z_lor_lxor_nonneg_upper (Int64.signed n1) (Int64.signed n2) ltac:(lia) ltac:(lia)) as [_ [Hx1 Hx2]].
      assert (Hle_max : Z.lxor (Int64.signed n1) (Int64.signed n2) <= i64_max).
      { unfold i64_max in *.
        pose proof (z_lor_lxor_upper_aux 63 (Int64.signed n1) (Int64.signed n2) ltac:(change (2 ^ Z.of_nat 63) with 9223372036854775808; lia) ltac:(change (2 ^ Z.of_nat 63) with 9223372036854775808; lia)) as [_ [_ Hlt]].
        change (2 ^ Z.of_nat 63) with 9223372036854775808 in Hlt. lia. }
      rewrite Int64.signed_repr by (unfold i64_min, i64_max in *; change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia).
      lia.
    + exists (Int64.xor n1 n2). split; [reflexivity |].
      pose proof (Int64.signed_range (Int64.xor n1 n2)).
      unfold i64_min, i64_max; change Int64.min_signed with (-9223372036854775808) in H; change Int64.max_signed with 9223372036854775807 in H; lia.
  - (* BShl *)
    repeat rewrite andb_true_iff in Hub. destruct Hub as [[[Ha Hb] Hc] Hd].
    apply Z.leb_le in Ha; apply Z.leb_le in Hb; apply Z.ltb_lt in Hc; apply Z.leb_le in Hd.
    replace (Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 63) with true
      by (symmetry; repeat rewrite andb_true_iff; repeat split; [apply Z.leb_le | apply Z.leb_le | apply Z.ltb_lt]; lia).
    simpl. exists (Int64.shl n1 n2). split; [reflexivity |]. unfold Int64.shl.
    rewrite !int64_unsigned_eq_signed_nonneg by lia.
    pose proof (z_shiftl_mono l1 (Int64.signed n1) h1 l2 (Int64.signed n2) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftl l1 l2) by (rewrite Z.shiftl_mul_pow2 by lia; pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); nia).
    rewrite Int64.signed_repr by (unfold i64_min, i64_max in *; change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia).
    lia.
  - (* BShr *)
    repeat rewrite andb_true_iff in Hub. destruct Hub as [[Ha Hb] Hc].
    apply Z.leb_le in Ha; apply Z.leb_le in Hb; apply Z.ltb_lt in Hc.
    replace (Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 64) with true
      by (symmetry; repeat rewrite andb_true_iff; repeat split; [apply Z.leb_le | apply Z.leb_le | apply Z.ltb_lt]; lia).
    simpl. exists (Int64.shr n1 n2). split; [reflexivity |]. unfold Int64.shr.
    rewrite (int64_unsigned_eq_signed_nonneg n2) by lia.
    pose proof (z_shiftr_mono l1 (Int64.signed n1) h1 l2 (Int64.signed n2) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftr l1 h2) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
    assert (Hsm : Z.shiftr h1 l2 <= i64_max).
    { rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with (m := h1 / 1);
      [apply Z.div_le_compat_l; [lia | split; [lia | pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); lia]] | rewrite Z.div_1_r; lia]. }
    rewrite Int64.signed_repr by (unfold i64_min, i64_max in *; change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia).
    lia.
  - (* BEq *) destruct (Int64.eq n1 n2); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BNe *) destruct (negb (Int64.eq n1 n2)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BLt *) destruct (Int64.lt n1 n2); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BGt *) destruct (Int64.lt n2 n1); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BLe *) destruct (negb (Int64.lt n2 n1)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BGe *) destruct (negb (Int64.lt n1 n2)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
Qed.

Theorem abs_eval_binop_u64_sound : forall cenv op n1 n2 l1 h1 l2 h2 v m mb bs,
  0 <= l1 <= h1 /\ h1 <= u64_max ->
  0 <= l2 <= h2 /\ h2 <= u64_max ->
  l1 <= Int64.unsigned n1 <= h1 ->
  l2 <= Int64.unsigned n2 <= h2 ->
  abs_binop_ub_free_u64 op l1 h1 l2 h2 = true ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    (Vlong n1) (to_ctype (BTlong BUnsigned false))
    (Vlong n2) (to_ctype (BTlong BUnsigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop_u64 op l1 h1 l2 h2) v.
Proof.
  intros cenv op n1 n2 l1 h1 l2 h2 v m mb bs [Hr1 Hrm1] [Hr2 Hrm2] Hn1 Hn2 Hub Hsem.
  unfold abs_binop_ub_free_u64 in Hub.
  replace (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u64_max &&
           Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u64_max) with true in Hub
    by (symmetry; repeat rewrite andb_true_iff; repeat split; apply Z.leb_le; lia).
  simpl in Hub.
  destruct op;
    unfold Cop.sem_binary_operation, to_clight_binop in Hsem;
    unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod,
      Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr,
      Cop.sem_cmp, Cop.sem_binarith, Cop.sem_shift in Hsem;
    simpl in Hsem;
    rewrite ?sem_cast_i64u_id in Hsem;
    try (injection Hsem as <-);
    simpl;
    unfold u64_max in *;
    try (destruct (Int64.eq n2 Int64.zero) eqn:Ez; [discriminate | injection Hsem as <-]);
    try (destruct (Int64.ltu n2 Int64.iwordsize) eqn:Elt; [injection Hsem as <- | discriminate]).
  - (* BAdd *)
    destruct (Z.leb (h1 + h2) 18446744073709551615) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int64.add n1 n2). split; [reflexivity |].
      unfold Int64.add. rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). lia.
    + exists (Int64.add n1 n2). split; [reflexivity |].
      pose proof (Int64.unsigned_range (Int64.add n1 n2)). change Int64.modulus with 18446744073709551616 in H. lia.
  - (* BSub *)
    destruct (Z.leb h2 l1) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int64.sub n1 n2). split; [reflexivity |].
      unfold Int64.sub. rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). lia.
    + exists (Int64.sub n1 n2). split; [reflexivity |].
      pose proof (Int64.unsigned_range (Int64.sub n1 n2)). change Int64.modulus with 18446744073709551616 in H. lia.
  - (* BMul *)
    destruct (Z.leb (h1 * h2) 18446744073709551615) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int64.mul n1 n2). split; [reflexivity |].
      unfold Int64.mul. rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; nia). nia.
    + exists (Int64.mul n1 n2). split; [reflexivity |].
      pose proof (Int64.unsigned_range (Int64.mul n1 n2)). change Int64.modulus with 18446744073709551616 in H. lia.
  - (* BDiv *)
    apply Z.ltb_lt in Hub. rewrite (proj2 (Z.ltb_lt 0 l2) Hub). simpl.
    exists (Int64.divu n1 n2). split; [reflexivity |]. unfold Int64.divu.
    assert (Hd1 : l1 / h2 <= Int64.unsigned n1 / Int64.unsigned n2)
      by (apply Z.le_trans with (m := l1 / Int64.unsigned n2); [apply Z.div_le_compat_l; lia | apply Z.div_le_mono; lia]).
    assert (Hd2 : Int64.unsigned n1 / Int64.unsigned n2 <= h1 / l2)
      by (apply Z.le_trans with (m := h1 / Int64.unsigned n2); [apply Z.div_le_mono; lia | apply Z.div_le_compat_l; lia]).
    assert (Hdm : h1 / l2 <= 18446744073709551615)
      by (apply Z.le_trans with (m := h1 / 1); [apply Z.div_le_compat_l; lia | rewrite Z.div_1_r; lia]).
    rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; split; [apply Z.div_pos; lia | lia]). lia.
  - (* BMod *)
    apply Z.ltb_lt in Hub. rewrite (proj2 (Z.ltb_lt 0 l2) Hub). simpl.
    exists (Int64.modu n1 n2). split; [reflexivity |]. unfold Int64.modu.
    pose proof (Z.mod_pos_bound (Int64.unsigned n1) (Int64.unsigned n2) ltac:(lia)) as [Hm1 Hm2].
    assert (Hle1 : Int64.unsigned n1 mod Int64.unsigned n2 <= Int64.unsigned n1)
      by (destruct (Z_lt_ge_dec (Int64.unsigned n1) (Int64.unsigned n2)); [rewrite Z.mod_small; lia | lia]).
    rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). lia.
  - (* BAnd *)
    exists (Int64.and n1 n2). split; [reflexivity |]. unfold Int64.and.
    pose proof (z_land_nonneg_le_r (Int64.unsigned n1) (Int64.unsigned n2) ltac:(lia)) as [Ha1 Ha2].
    pose proof (z_land_nonneg_le_r (Int64.unsigned n2) (Int64.unsigned n1) ltac:(lia)) as [_ Ha3].
    rewrite Z.land_comm in Ha3.
    rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). lia.
  - (* BOr *)
    exists (Int64.or n1 n2). split; [reflexivity |]. unfold Int64.or.
    pose proof (z_lor_lxor_nonneg_upper (Int64.unsigned n1) (Int64.unsigned n2) ltac:(lia) ltac:(lia)) as [[Ho1 Ho2] _].
    pose proof (Int64.unsigned_range (Int64.repr (Z.lor (Int64.unsigned n1) (Int64.unsigned n2)))) as [Hr0 Hrm].
    change Int64.modulus with 18446744073709551616 in Hrm.
    destruct (Z_le_gt_dec (Z.max h1 h2 * 2 + 1) 18446744073709551615);
      [rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia); lia | lia].
  - (* BXor *)
    exists (Int64.xor n1 n2). split; [reflexivity |]. unfold Int64.xor.
    pose proof (z_lor_lxor_nonneg_upper (Int64.unsigned n1) (Int64.unsigned n2) ltac:(lia) ltac:(lia)) as [_ [Hx1 Hx2]].
    pose proof (Int64.unsigned_range (Int64.repr (Z.lxor (Int64.unsigned n1) (Int64.unsigned n2)))) as [Hr0 Hrm].
    change Int64.modulus with 18446744073709551616 in Hrm.
    destruct (Z_le_gt_dec (Z.max h1 h2 * 2 + 1) 18446744073709551615);
      [rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia); lia | lia].
  - (* BShl *)
    apply Z.ltb_lt in Hub. rewrite (proj2 (Z.ltb_lt h2 64) Hub).
    destruct (Z.leb (Z.shiftl h1 h2) 18446744073709551615) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int64.shl n1 n2). split; [reflexivity |]. unfold Int64.shl.
      pose proof (z_shiftl_mono l1 (Int64.unsigned n1) h1 l2 (Int64.unsigned n2) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
      assert (Hs0 : 0 <= Z.shiftl l1 l2) by (rewrite Z.shiftl_mul_pow2 by lia; pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); nia).
      rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). lia.
    + exists (Int64.shl n1 n2). split; [reflexivity |].
      pose proof (Int64.unsigned_range (Int64.shl n1 n2)). change Int64.modulus with 18446744073709551616 in H. lia.
  - (* BShr *)
    apply Z.ltb_lt in Hub. rewrite (proj2 (Z.ltb_lt h2 64) Hub). simpl.
    exists (Int64.shru n1 n2). split; [reflexivity |]. unfold Int64.shru.
    pose proof (z_shiftr_mono l1 (Int64.unsigned n1) h1 l2 (Int64.unsigned n2) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftr l1 h2) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
    assert (Hsm : Z.shiftr h1 l2 <= 18446744073709551615).
    { rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with (m := h1 / 1);
      [apply Z.div_le_compat_l; [lia | split; [lia | pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); lia]] | rewrite Z.div_1_r; lia]. }
    rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). lia.
  - (* BEq *) destruct (Int64.eq n1 n2); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BNe *) destruct (negb (Int64.eq n1 n2)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BLt *) destruct (Int64.ltu n1 n2); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BGt *) destruct (Int64.ltu n2 n1); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BLe *) destruct (negb (Int64.ltu n2 n1)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BGe *) destruct (negb (Int64.ltu n1 n2)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
Qed.

(* ========================================================================= *)
(* 3. Integer cast soundness (Cop.sem_cast across all C99 integer widths)    *)
(* ========================================================================= *)

Lemma int_zero_ext_small : forall nb n,
  0 < nb < Int.zwordsize ->
  0 <= Int.unsigned n < 2 ^ nb ->
  Int.unsigned (Int.zero_ext nb n) = Int.unsigned n.
Proof.
  intros nb n Hnb [H0 Hhi].
  rewrite Int.zero_ext_mod by lia.
  rewrite two_p_equiv by lia.
  rewrite Z.mod_small by lia.
  reflexivity.
Qed.

Lemma int_zero_ext_range : forall nb n,
  0 < nb < Int.zwordsize ->
  0 <= Int.unsigned (Int.zero_ext nb n) <= 2 ^ nb - 1.
Proof.
  intros nb n Hnb.
  rewrite Int.zero_ext_mod by lia.
  rewrite two_p_equiv by lia.
  pose proof (Z.mod_pos_bound (Int.unsigned n) (2 ^ nb) (Z.pow_pos_nonneg 2 nb ltac:(lia) ltac:(lia))) as [H1 H2].
  lia.
Qed.

Lemma int_sign_ext_exact : forall nb n,
  0 < nb < Int.zwordsize ->
  -(2 ^ (nb - 1)) <= Int.signed n <= 2 ^ (nb - 1) - 1 ->
  Int.signed (Int.sign_ext nb n) = Int.signed n.
Proof.
  intros nb n Hnb Hr.
  pose proof (Int.eqmod_sign_ext nb n Hnb) as [k Hk].
  pose proof (Int.sign_ext_range nb n Hnb) as [Hr1 Hr2].
  rewrite two_p_equiv in Hk, Hr1, Hr2 by lia.
  assert (Hpow : 2 ^ nb = 2 * 2 ^ (nb - 1)).
  { replace nb with (Z.succ (nb - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (Hmod : exists q, Int.unsigned n = Int.signed n + q * 2 ^ nb).
  { unfold Int.signed. destruct (zlt (Int.unsigned n) Int.half_modulus).
    - exists 0. lia.
    - exists (2 ^ (Int.zwordsize - nb)).
      change Int.modulus with (2 ^ Int.zwordsize).
      rewrite <- Z.pow_add_r by lia.
      replace (Int.zwordsize - nb + nb) with Int.zwordsize by lia. lia. }
  destruct Hmod as [q Hq].
  assert (Hdiff : Int.signed (Int.sign_ext nb n) - Int.signed n = (k + q) * (2 ^ nb)) by nia.
  assert (Hpos : 0 < 2 ^ nb) by (apply Z.pow_pos_nonneg; lia).
  assert (Hkq : k + q = 0) by nia.
  nia.
Qed.

Lemma sem_cast_int_to_int : forall n ssz sg a1 dsz dsg a2 m,
  Cop.sem_cast (Vint n) (Ctypes.Tint ssz sg a1) (Ctypes.Tint dsz dsg a2) m =
  Cop.sem_cast (Vint n) (Ctypes.Tint Ctypes.I32 sg Ctypes.noattr) (Ctypes.Tint dsz dsg a2) m.
Proof. intros; destruct ssz, sg, dsz, dsg; reflexivity. Qed.

Lemma sem_cast_int_to_long : forall n ssz sg a1 dsg a2 m,
  Cop.sem_cast (Vint n) (Ctypes.Tint ssz sg a1) (Ctypes.Tlong dsg a2) m =
  Cop.sem_cast (Vint n) (Ctypes.Tint Ctypes.I32 sg Ctypes.noattr) (Ctypes.Tlong dsg a2) m.
Proof. intros; destruct ssz, sg, dsg; reflexivity. Qed.

Lemma int_repr_i64_unsigned_eq_signed : forall n,
  Int.repr (Int64.unsigned n) = Int.repr (Int64.signed n).
Proof.
  intro n. apply Int.eqm_samerepr.
  pose proof (Int64.eqm_sym _ _ (Int64.eqm_signed_unsigned n)) as [k Hk].
  exists (k * 4294967296).
  change Int64.modulus with 18446744073709551616 in Hk.
  change Int.modulus with 4294967296. lia.
Qed.

Local Transparent
  Float.of_int Float.of_intu Float.of_long Float.of_longu
  Float32.of_int Float32.of_intu Float32.of_long Float32.of_longu.

Theorem abs_eval_cast_sound : forall src_ty dst_ty av v v' m mb bs,
  abs_cast_ub_free src_ty dst_ty av = true ->
  gamma_val mb bs av v ->
  Cop.sem_cast v (to_ctype src_ty) (to_ctype dst_ty) m = Some v' ->
  gamma_val mb bs (abs_eval_cast src_ty dst_ty av) v'.
Proof.
  intros src_ty dst_ty av v v' m mb bs Hub Hg Hcast.
  destruct av as [|lo hi|lo hi|lo hi|lo hi|bid ol oh sz|ol oh rem al| |ol oh rem al| |lo hi| |lo hi|];
    [cbn [gamma_val] in Hg; contradiction | | | | | | | | | | | | |].
  - (* AVInt lo hi *)
    destruct src_ty as [|ssz ssg svol|lsg lvol|fsz fvol|pet pvol| | | |];
      try (destruct lsg, lvol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct fsz, fvol; destruct dst_ty as [| | |dfsz dvol| | | | |]; try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct pvol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct ssg; [| destruct svol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate].
    destruct svol; [destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    destruct dst_ty as [|dsz dsg dvol|dsg dvol|dfsz dvol|det dvol| | | |];
      try (cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub; cbv zeta in Hub; destruct (Z.leb lo hi && Z.leb i32_min lo && Z.leb hi i32_max); discriminate).
    3: { destruct dvol; [destruct dfsz; cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub; cbv zeta in Hub; destruct (Z.leb lo hi && Z.leb i32_min lo && Z.leb hi i32_max); discriminate |].
         destruct dfsz; cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub |- *; cbv zeta in Hub |- *;
         (destruct (Z.leb lo hi && Z.leb i32_min lo && Z.leb hi i32_max); [|discriminate]);
         destruct Hg as [n [-> Hn]]; destruct ssz; cbn [to_ctype to_intsize to_signedness to_attr to_floatsize] in Hcast;
         unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-;
         (apply gamma_int_to_f32_sound || apply gamma_int_to_f64_sound); exact Hn. }
    3: { destruct dvol; cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub |- *; cbv zeta in Hub |- *;
         [destruct (Z.leb lo hi && Z.leb i32_min lo && Z.leb hi i32_max); discriminate |].
         apply andb_true_iff in Hub; destruct Hub as [Hz1 Hz2]; apply Z.eqb_eq in Hz1; apply Z.eqb_eq in Hz2; subst.
         destruct Hg as [n [-> Hn]].
         assert (Hn0 : n = Int.zero) by (rewrite <- (Int.repr_signed n); assert (Int.signed n = 0) by lia; rewrite H; reflexivity); subst.
         destruct ssz; cbn [to_ctype to_intsize to_signedness to_attr] in Hcast;
         unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-; reflexivity. }
    all: cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub |- *; cbv zeta in Hub |- *;
         destruct (Z.leb lo hi && Z.leb i32_min lo && Z.leb hi i32_max) eqn:Hwf;
         try (destruct dsz, dsg, dvol; discriminate);
         try (destruct dsg, dvol; discriminate);
         repeat rewrite andb_true_iff in Hwf; destruct Hwf as [[Hlh Hlo] Hhi];
         apply Z.leb_le in Hlh; apply Z.leb_le in Hlo; apply Z.leb_le in Hhi;
         destruct Hg as [n [-> Hn]];
         unfold i32_min, i32_max in Hlo, Hhi.
    + (* BTint dsz dsg dvol *)
      destruct dsz, dsg, dvol; cbn in Hub; try discriminate;
      cbn [to_ctype to_intsize to_signedness to_attr] in Hcast;
      cbn [int_bounds_of_btype];
      rewrite sem_cast_int_to_int in Hcast;
        unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast;
        try (injection Hcast as <-).
      * (* BI8 BSigned *)
        destruct (Z.leb i8_min lo && Z.leb hi i8_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold i8_min, i8_max in *. exists (Int.sign_ext 8 n). split; [reflexivity |].
           rewrite int_sign_ext_exact by (change Int.zwordsize with 32; change (2 ^ (8 - 1)) with 128; lia). lia.
        -- exists (Int.sign_ext 8 n). split; [reflexivity |].
           pose proof (Int.sign_ext_range 8 n ltac:(change Int.zwordsize with 32; lia)) as [Hs1 Hs2].
           rewrite two_p_equiv in Hs1, Hs2 by lia. change (2 ^ (8 - 1)) with 128 in Hs1, Hs2.
           unfold i8_min, i8_max. lia.
      * (* BI8 BUnsigned *)
        destruct (Z.leb 0 lo && Z.leb hi u8_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold u8_max in *. exists (Int.zero_ext 8 n). split; [reflexivity |].
           rewrite int_zero_ext_small; rewrite ?int_unsigned_eq_signed_nonneg by lia;
             try (change Int.zwordsize with 32; change (2 ^ 8) with 256; lia).
        -- exists (Int.zero_ext 8 n). split; [reflexivity |].
           pose proof (int_zero_ext_range 8 n ltac:(change Int.zwordsize with 32; lia)).
           unfold u8_max; change (2 ^ 8) with 256 in H; lia.
      * (* BI16 BSigned *)
        destruct (Z.leb i16_min lo && Z.leb hi i16_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold i16_min, i16_max in *. exists (Int.sign_ext 16 n). split; [reflexivity |].
           rewrite int_sign_ext_exact by (change Int.zwordsize with 32; change (2 ^ (16 - 1)) with 32768; lia). lia.
        -- exists (Int.sign_ext 16 n). split; [reflexivity |].
           pose proof (Int.sign_ext_range 16 n ltac:(change Int.zwordsize with 32; lia)) as [Hs1 Hs2].
           rewrite two_p_equiv in Hs1, Hs2 by lia. change (2 ^ (16 - 1)) with 32768 in Hs1, Hs2.
           unfold i16_min, i16_max. lia.
      * (* BI16 BUnsigned *)
        destruct (Z.leb 0 lo && Z.leb hi u16_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold u16_max in *. exists (Int.zero_ext 16 n). split; [reflexivity |].
           rewrite int_zero_ext_small; rewrite ?int_unsigned_eq_signed_nonneg by lia;
             try (change Int.zwordsize with 32; change (2 ^ 16) with 65536; lia).
        -- exists (Int.zero_ext 16 n). split; [reflexivity |].
           pose proof (int_zero_ext_range 16 n ltac:(change Int.zwordsize with 32; lia)).
           unfold u16_max; change (2 ^ 16) with 65536 in H; lia.
      * (* BI32 BSigned *)
        replace (Z.leb i32_min lo && Z.leb hi i32_max) with true
          by (symmetry; rewrite andb_true_iff, !Z.leb_le; unfold i32_min, i32_max; lia).
        simpl. exists n. split; [reflexivity | lia].
      * (* BI32 BUnsigned *)
        destruct (Z.leb 0 lo && Z.leb hi u32_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           exists n. split; [reflexivity |]. rewrite int_unsigned_eq_signed_nonneg by lia. lia.
        -- exists n. split; [reflexivity |].
           pose proof (Int.unsigned_range n). unfold u32_max; change Int.modulus with 4294967296 in H; lia.
      * (* BIBool BSigned *)
        try (unfold Cop.bool_val in Hcast; simpl in Hcast; injection Hcast as <-).
        destruct (Z.eqb lo 0 && Z.eqb hi 0) eqn:Ez; simpl.
        -- apply andb_true_iff in Ez; destruct Ez as [E1 E2]; apply Z.eqb_eq in E1; apply Z.eqb_eq in E2.
           assert (Hn0 : n = Int.zero) by (rewrite <- (Int.repr_signed n); assert (Int.signed n = 0) by lia; rewrite H; reflexivity).
           subst. change (Int.eq Int.zero Int.zero) with true. simpl.
           exists Int.zero. split; [reflexivity | change (Int.unsigned Int.zero) with 0; lia].
        -- destruct (Z.ltb 0 lo || Z.ltb hi 0) eqn:Enz; simpl.
           ++ assert (Hnz : Int.eq n Int.zero = false).
              { destruct (Int.eq n Int.zero) eqn:Eeq; [|reflexivity].
                pose proof (Int.eq_spec n Int.zero) as Hsp. rewrite Eeq in Hsp. subst.
                change (Int.signed Int.zero) with 0 in Hn.
                apply orb_true_iff in Enz; destruct Enz as [E1|E2]; [apply Z.ltb_lt in E1 | apply Z.ltb_lt in E2]; lia. }
              rewrite Hnz. simpl. exists Int.one. split; [reflexivity | change (Int.unsigned Int.one) with 1; lia].
           ++ destruct (Int.eq n Int.zero); simpl; [exists Int.zero | exists Int.one];
              (split; [reflexivity | change (Int.unsigned Int.zero) with 0; change (Int.unsigned Int.one) with 1; lia]).
      * (* BIBool BUnsigned *)
        try (unfold Cop.bool_val in Hcast; simpl in Hcast; injection Hcast as <-).
        destruct (Z.eqb lo 0 && Z.eqb hi 0) eqn:Ez; simpl.
        -- apply andb_true_iff in Ez; destruct Ez as [E1 E2]; apply Z.eqb_eq in E1; apply Z.eqb_eq in E2.
           assert (Hn0 : n = Int.zero) by (rewrite <- (Int.repr_signed n); assert (Int.signed n = 0) by lia; rewrite H; reflexivity).
           subst. change (Int.eq Int.zero Int.zero) with true. simpl.
           exists Int.zero. split; [reflexivity | change (Int.unsigned Int.zero) with 0; lia].
        -- destruct (Z.ltb 0 lo || Z.ltb hi 0) eqn:Enz; simpl.
           ++ assert (Hnz : Int.eq n Int.zero = false).
              { destruct (Int.eq n Int.zero) eqn:Eeq; [|reflexivity].
                pose proof (Int.eq_spec n Int.zero) as Hsp. rewrite Eeq in Hsp. subst.
                change (Int.signed Int.zero) with 0 in Hn.
                apply orb_true_iff in Enz; destruct Enz as [E1|E2]; [apply Z.ltb_lt in E1 | apply Z.ltb_lt in E2]; lia. }
              rewrite Hnz. simpl. exists Int.one. split; [reflexivity | change (Int.unsigned Int.one) with 1; lia].
           ++ destruct (Int.eq n Int.zero); simpl; [exists Int.zero | exists Int.one];
              (split; [reflexivity | change (Int.unsigned Int.zero) with 0; change (Int.unsigned Int.one) with 1; lia]).
    + (* BTlong dsg dvol *)
      destruct dsg, dvol; cbn in Hub; try discriminate;
      cbn [to_ctype to_intsize to_signedness to_attr] in Hcast;
      cbn [int_bounds_of_btype];
      rewrite sem_cast_int_to_long in Hcast;
        unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast;
        injection Hcast as <-.
      * (* BTlong BSigned *)
        replace (Z.leb i64_min lo && Z.leb hi i64_max) with true
          by (symmetry; rewrite andb_true_iff, !Z.leb_le; unfold i64_min, i64_max; lia).
        simpl. exists (Int64.repr (Int.signed n)). split; [reflexivity |].
        rewrite Int64.signed_repr by (change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia). lia.
      * (* BTlong BUnsigned *)
        destruct (Z.leb 0 lo && Z.leb hi u64_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           exists (Int64.repr (Int.signed n)). split; [reflexivity |].
           rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). lia.
        -- exists (Int64.repr (Int.signed n)). split; [reflexivity |].
           pose proof (Int64.unsigned_range (Int64.repr (Int.signed n))).
           unfold u64_max; change Int64.modulus with 18446744073709551616 in H; lia.
  - (* AVUInt lo hi *)
    destruct src_ty as [|ssz ssg svol|lsg lvol|fsz fvol|pet pvol| | | |];
      try (destruct lsg, lvol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct fsz, fvol; destruct dst_ty as [| | |dfsz dvol| | | | |]; try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct pvol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct ssg; [destruct svol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    destruct svol; [destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    destruct dst_ty as [|dsz dsg dvol|dsg dvol|dfsz dvol|det dvol| | | |];
      try (cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub; cbv zeta in Hub; destruct (Z.leb 0 lo && Z.leb lo hi && Z.leb hi u32_max); discriminate).
    3: { destruct dvol; [destruct dfsz; cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub; cbv zeta in Hub; destruct (Z.leb 0 lo && Z.leb lo hi && Z.leb hi u32_max); discriminate |].
         destruct dfsz; cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub |- *; cbv zeta in Hub |- *;
         (destruct (Z.leb 0 lo && Z.leb lo hi && Z.leb hi u32_max); [|discriminate]);
         destruct Hg as [n [-> Hn]]; destruct ssz; cbn [to_ctype to_intsize to_signedness to_attr to_floatsize] in Hcast;
         unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-;
         (apply gamma_int_to_f32_sound || apply gamma_int_to_f64_sound); exact Hn. }
    3: { destruct dvol; cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub |- *; cbv zeta in Hub |- *;
         [destruct (Z.leb 0 lo && Z.leb lo hi && Z.leb hi u32_max); discriminate |].
         apply andb_true_iff in Hub; destruct Hub as [Hz1 Hz2]; apply Z.eqb_eq in Hz1; apply Z.eqb_eq in Hz2; subst.
         destruct Hg as [n [-> Hn]].
         assert (Hn0 : n = Int.zero) by (rewrite <- (Int.repr_unsigned n); assert (Int.unsigned n = 0) by lia; rewrite H; reflexivity); subst.
         destruct ssz; cbn [to_ctype to_intsize to_signedness to_attr] in Hcast;
         unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-; reflexivity. }
    all: cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub |- *; cbv zeta in Hub |- *;
         destruct (Z.leb 0 lo && Z.leb lo hi && Z.leb hi u32_max) eqn:Hwf;
         try (destruct dsz, dsg, dvol; discriminate);
         try (destruct dsg, dvol; discriminate);
         repeat rewrite andb_true_iff in Hwf; destruct Hwf as [[Hz Hlh] Hhi];
         apply Z.leb_le in Hz; apply Z.leb_le in Hlh; apply Z.leb_le in Hhi;
         destruct Hg as [n [-> Hn]];
         unfold u32_max in Hhi.
    + destruct dsz, dsg, dvol; cbn in Hub; try discriminate;
      cbn [to_ctype to_intsize to_signedness to_attr] in Hcast;
      cbn [int_bounds_of_btype];
      rewrite sem_cast_int_to_int in Hcast;
        unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast;
        try (injection Hcast as <-).
      * (* BI8 BSigned *)
        destruct (Z.leb i8_min lo && Z.leb hi i8_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold i8_min, i8_max in *.
           assert (Hsg : Int.signed n = Int.unsigned n)
             by (unfold Int.signed; destruct (zlt (Int.unsigned n) Int.half_modulus); [reflexivity | change Int.half_modulus with 2147483648 in *; lia]).
           exists (Int.sign_ext 8 n). split; [reflexivity |].
           rewrite int_sign_ext_exact by (change Int.zwordsize with 32; change (2 ^ (8 - 1)) with 128; lia). lia.
        -- exists (Int.sign_ext 8 n). split; [reflexivity |].
           pose proof (Int.sign_ext_range 8 n ltac:(change Int.zwordsize with 32; lia)) as [Hs1 Hs2].
           rewrite two_p_equiv in Hs1, Hs2 by lia. change (2 ^ (8 - 1)) with 128 in Hs1, Hs2.
           unfold i8_min, i8_max. lia.
      * (* BI8 BUnsigned *)
        destruct (Z.leb 0 lo && Z.leb hi u8_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold u8_max in *. exists (Int.zero_ext 8 n). split; [reflexivity |].
           rewrite int_zero_ext_small by (change Int.zwordsize with 32; change (2 ^ 8) with 256; lia). lia.
        -- exists (Int.zero_ext 8 n). split; [reflexivity |].
           pose proof (int_zero_ext_range 8 n ltac:(change Int.zwordsize with 32; lia)).
           unfold u8_max; change (2 ^ 8) with 256 in H; lia.
      * (* BI16 BSigned *)
        destruct (Z.leb i16_min lo && Z.leb hi i16_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold i16_min, i16_max in *.
           assert (Hsg : Int.signed n = Int.unsigned n)
             by (unfold Int.signed; destruct (zlt (Int.unsigned n) Int.half_modulus); [reflexivity | change Int.half_modulus with 2147483648 in *; lia]).
           exists (Int.sign_ext 16 n). split; [reflexivity |].
           rewrite int_sign_ext_exact by (change Int.zwordsize with 32; change (2 ^ (16 - 1)) with 32768; lia). lia.
        -- exists (Int.sign_ext 16 n). split; [reflexivity |].
           pose proof (Int.sign_ext_range 16 n ltac:(change Int.zwordsize with 32; lia)) as [Hs1 Hs2].
           rewrite two_p_equiv in Hs1, Hs2 by lia. change (2 ^ (16 - 1)) with 32768 in Hs1, Hs2.
           unfold i16_min, i16_max. lia.
      * (* BI16 BUnsigned *)
        destruct (Z.leb 0 lo && Z.leb hi u16_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold u16_max in *. exists (Int.zero_ext 16 n). split; [reflexivity |].
           rewrite int_zero_ext_small by (change Int.zwordsize with 32; change (2 ^ 16) with 65536; lia). lia.
        -- exists (Int.zero_ext 16 n). split; [reflexivity |].
           pose proof (int_zero_ext_range 16 n ltac:(change Int.zwordsize with 32; lia)).
           unfold u16_max; change (2 ^ 16) with 65536 in H; lia.
      * (* BI32 BSigned *)
        destruct (Z.leb i32_min lo && Z.leb hi i32_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold i32_min, i32_max in *. exists n. split; [reflexivity |].
           unfold Int.signed. destruct (zlt (Int.unsigned n) Int.half_modulus);
             [lia | change Int.half_modulus with 2147483648 in *; lia].
        -- exists n. split; [reflexivity |].
           pose proof (Int.signed_range n).
           unfold i32_min, i32_max; change Int.min_signed with (-2147483648) in H;
             change Int.max_signed with 2147483647 in H; lia.
      * (* BI32 BUnsigned *)
        replace (Z.leb 0 lo && Z.leb hi u32_max) with true
          by (symmetry; rewrite andb_true_iff, !Z.leb_le; unfold u32_max; lia).
        simpl. exists n. split; [reflexivity | lia].
      * (* BIBool BSigned *)
        try (unfold Cop.bool_val in Hcast; simpl in Hcast; injection Hcast as <-).
        destruct (Z.eqb lo 0 && Z.eqb hi 0) eqn:Ez; simpl.
        -- apply andb_true_iff in Ez; destruct Ez as [E1 E2]; apply Z.eqb_eq in E1; apply Z.eqb_eq in E2.
           assert (Hn0 : n = Int.zero) by (rewrite <- (Int.repr_unsigned n); assert (Int.unsigned n = 0) by lia; rewrite H; reflexivity).
           subst. change (Int.eq Int.zero Int.zero) with true. simpl.
           exists Int.zero. split; [reflexivity | change (Int.unsigned Int.zero) with 0; lia].
        -- destruct (Z.ltb 0 lo || Z.ltb hi 0) eqn:Enz; simpl.
           ++ assert (Hnz : Int.eq n Int.zero = false).
              { destruct (Int.eq n Int.zero) eqn:Eeq; [|reflexivity].
                pose proof (Int.eq_spec n Int.zero) as Hsp. rewrite Eeq in Hsp. subst.
                change (Int.unsigned Int.zero) with 0 in Hn.
                apply orb_true_iff in Enz; destruct Enz as [E1|E2]; [apply Z.ltb_lt in E1 | apply Z.ltb_lt in E2]; lia. }
              rewrite Hnz. simpl. exists Int.one. split; [reflexivity | change (Int.unsigned Int.one) with 1; lia].
           ++ destruct (Int.eq n Int.zero); simpl; [exists Int.zero | exists Int.one];
              (split; [reflexivity | change (Int.unsigned Int.zero) with 0; change (Int.unsigned Int.one) with 1; lia]).
      * (* BIBool BUnsigned *)
        try (unfold Cop.bool_val in Hcast; simpl in Hcast; injection Hcast as <-).
        destruct (Z.eqb lo 0 && Z.eqb hi 0) eqn:Ez; simpl.
        -- apply andb_true_iff in Ez; destruct Ez as [E1 E2]; apply Z.eqb_eq in E1; apply Z.eqb_eq in E2.
           assert (Hn0 : n = Int.zero) by (rewrite <- (Int.repr_unsigned n); assert (Int.unsigned n = 0) by lia; rewrite H; reflexivity).
           subst. change (Int.eq Int.zero Int.zero) with true. simpl.
           exists Int.zero. split; [reflexivity | change (Int.unsigned Int.zero) with 0; lia].
        -- destruct (Z.ltb 0 lo || Z.ltb hi 0) eqn:Enz; simpl.
           ++ assert (Hnz : Int.eq n Int.zero = false).
              { destruct (Int.eq n Int.zero) eqn:Eeq; [|reflexivity].
                pose proof (Int.eq_spec n Int.zero) as Hsp. rewrite Eeq in Hsp. subst.
                change (Int.unsigned Int.zero) with 0 in Hn.
                apply orb_true_iff in Enz; destruct Enz as [E1|E2]; [apply Z.ltb_lt in E1 | apply Z.ltb_lt in E2]; lia. }
              rewrite Hnz. simpl. exists Int.one. split; [reflexivity | change (Int.unsigned Int.one) with 1; lia].
           ++ destruct (Int.eq n Int.zero); simpl; [exists Int.zero | exists Int.one];
              (split; [reflexivity | change (Int.unsigned Int.zero) with 0; change (Int.unsigned Int.one) with 1; lia]).
    + (* BTlong dsg dvol *)
      destruct dsg, dvol; cbn in Hub; try discriminate;
      cbn [to_ctype to_intsize to_signedness to_attr] in Hcast;
      cbn [int_bounds_of_btype];
      rewrite sem_cast_int_to_long in Hcast;
        unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast;
        injection Hcast as <-.
      * replace (Z.leb i64_min lo && Z.leb hi i64_max) with true
          by (symmetry; rewrite andb_true_iff, !Z.leb_le; unfold i64_min, i64_max; lia).
        simpl. exists (Int64.repr (Int.unsigned n)). split; [reflexivity |].
        rewrite Int64.signed_repr by (change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia). lia.
      * replace (Z.leb 0 lo && Z.leb hi u64_max) with true
          by (symmetry; rewrite andb_true_iff, !Z.leb_le; unfold u64_max; lia).
        simpl. exists (Int64.repr (Int.unsigned n)). split; [reflexivity |].
        rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia). lia.
  - (* AVI64 lo hi *)
    destruct src_ty as [|isz isg ivol|ssg svol|fsz fvol|pet pvol| | | |];
      try (destruct isg, ivol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct fsz, fvol; destruct dst_ty as [| | |dfsz dvol| | | | |]; try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct pvol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct ssg; [| destruct svol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate].
    destruct svol; [destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    destruct dst_ty as [|dsz dsg dvol|dsg dvol|dfsz dvol|det dvol| | | |];
      try (cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub; cbv zeta in Hub; destruct (Z.leb lo hi && Z.leb i64_min lo && Z.leb hi i64_max); discriminate).
    3: { destruct dvol; [destruct dfsz; cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub; cbv zeta in Hub; destruct (Z.leb lo hi && Z.leb i64_min lo && Z.leb hi i64_max); discriminate |].
         destruct dfsz; cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub |- *; cbv zeta in Hub |- *;
         (destruct (Z.leb lo hi && Z.leb i64_min lo && Z.leb hi i64_max); [|discriminate]);
         destruct Hg as [n [-> Hn]]; cbn [to_ctype to_signedness to_attr to_floatsize] in Hcast;
         unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-;
         (apply gamma_int_to_f32_sound || apply gamma_int_to_f64_sound); exact Hn. }
    3: { destruct dvol; cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub |- *; cbv zeta in Hub |- *;
         [destruct (Z.leb lo hi && Z.leb i64_min lo && Z.leb hi i64_max); discriminate |].
         apply andb_true_iff in Hub; destruct Hub as [Hz1 Hz2]; apply Z.eqb_eq in Hz1; apply Z.eqb_eq in Hz2; subst.
         destruct Hg as [n [-> Hn]].
         assert (Hn0 : n = Int64.zero) by (rewrite <- (Int64.repr_signed n); assert (Int64.signed n = 0) by lia; rewrite H; reflexivity); subst.
         cbn [to_ctype to_signedness to_attr] in Hcast;
         unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-; reflexivity. }
    all: cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub |- *; cbv zeta in Hub |- *;
         destruct (Z.leb lo hi && Z.leb i64_min lo && Z.leb hi i64_max) eqn:Hwf;
         try (destruct dsz, dsg, dvol; discriminate);
         try (destruct dsg, dvol; discriminate);
         repeat rewrite andb_true_iff in Hwf; destruct Hwf as [[Hlh Hlo] Hhi];
         apply Z.leb_le in Hlh; apply Z.leb_le in Hlo; apply Z.leb_le in Hhi;
         destruct Hg as [n [-> Hn]];
         unfold i64_min, i64_max in Hlo, Hhi.
    + destruct dsz, dsg, dvol; cbn in Hub; try discriminate;
      cbn [to_ctype to_intsize to_signedness to_attr] in Hcast;
      cbn [int_bounds_of_btype];
        unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast;
        try (injection Hcast as <-).
      * destruct (Z.leb i8_min lo && Z.leb hi i8_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold i8_min, i8_max in *.
           exists (Int.sign_ext 8 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           rewrite int_repr_i64_unsigned_eq_signed, int_sign_ext_exact;
             rewrite ?Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
             try (change Int.zwordsize with 32; change (2 ^ (8 - 1)) with 128; lia).
        -- exists (Int.sign_ext 8 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           pose proof (Int.sign_ext_range 8 (Int.repr (Int64.unsigned n)) ltac:(change Int.zwordsize with 32; lia)) as [Hs1 Hs2].
           rewrite two_p_equiv in Hs1, Hs2 by lia. change (2 ^ (8 - 1)) with 128 in Hs1, Hs2.
           unfold i8_min, i8_max. lia.
      * destruct (Z.leb 0 lo && Z.leb hi u8_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold u8_max in *. exists (Int.zero_ext 8 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           rewrite int64_unsigned_eq_signed_nonneg by lia.
           rewrite int_zero_ext_small; rewrite ?Int.unsigned_repr;
             try (change Int.max_unsigned with 4294967295; change Int.zwordsize with 32; change (2 ^ 8) with 256; lia).
        -- exists (Int.zero_ext 8 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           pose proof (int_zero_ext_range 8 (Int.repr (Int64.unsigned n)) ltac:(change Int.zwordsize with 32; lia)).
           unfold u8_max; change (2 ^ 8) with 256 in H; lia.
      * destruct (Z.leb i16_min lo && Z.leb hi i16_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold i16_min, i16_max in *.
           exists (Int.sign_ext 16 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           rewrite int_repr_i64_unsigned_eq_signed, int_sign_ext_exact;
             rewrite ?Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
             try (change Int.zwordsize with 32; change (2 ^ (16 - 1)) with 32768; lia).
        -- exists (Int.sign_ext 16 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           pose proof (Int.sign_ext_range 16 (Int.repr (Int64.unsigned n)) ltac:(change Int.zwordsize with 32; lia)) as [Hs1 Hs2].
           rewrite two_p_equiv in Hs1, Hs2 by lia. change (2 ^ (16 - 1)) with 32768 in Hs1, Hs2.
           unfold i16_min, i16_max. lia.
      * destruct (Z.leb 0 lo && Z.leb hi u16_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold u16_max in *. exists (Int.zero_ext 16 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           rewrite int64_unsigned_eq_signed_nonneg by lia.
           rewrite int_zero_ext_small; rewrite ?Int.unsigned_repr;
             try (change Int.max_unsigned with 4294967295; change Int.zwordsize with 32; change (2 ^ 16) with 65536; lia).
        -- exists (Int.zero_ext 16 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           pose proof (int_zero_ext_range 16 (Int.repr (Int64.unsigned n)) ltac:(change Int.zwordsize with 32; lia)).
           unfold u16_max; change (2 ^ 16) with 65536 in H; lia.
      * destruct (Z.leb i32_min lo && Z.leb hi i32_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold i32_min, i32_max in *.
           exists (Int.repr (Int64.unsigned n)). split; [reflexivity |].
           rewrite int_repr_i64_unsigned_eq_signed, Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia). lia.
        -- exists (Int.repr (Int64.unsigned n)). split; [reflexivity |].
           pose proof (Int.signed_range (Int.repr (Int64.unsigned n))).
           unfold i32_min, i32_max; change Int.min_signed with (-2147483648) in H;
             change Int.max_signed with 2147483647 in H; lia.
      * destruct (Z.leb 0 lo && Z.leb hi u32_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold u32_max in *. exists (Int.repr (Int64.unsigned n)). split; [reflexivity |].
           rewrite int64_unsigned_eq_signed_nonneg by lia.
           rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
        -- exists (Int.repr (Int64.unsigned n)). split; [reflexivity |].
           pose proof (Int.unsigned_range (Int.repr (Int64.unsigned n))).
           unfold u32_max; change Int.modulus with 4294967296 in H; lia.
      * try (unfold Cop.bool_val in Hcast; simpl in Hcast; injection Hcast as <-).
        destruct (Z.eqb lo 0 && Z.eqb hi 0) eqn:Ez; simpl.
        -- apply andb_true_iff in Ez; destruct Ez as [E1 E2]; apply Z.eqb_eq in E1; apply Z.eqb_eq in E2.
           assert (Hn0 : n = Int64.zero) by (rewrite <- (Int64.repr_signed n); assert (Int64.signed n = 0) by lia; rewrite H; reflexivity).
           subst. change (Int64.eq Int64.zero Int64.zero) with true. simpl.
           exists Int.zero. split; [reflexivity | change (Int.unsigned Int.zero) with 0; lia].
        -- destruct (Z.ltb 0 lo || Z.ltb hi 0) eqn:Enz; simpl.
           ++ assert (Hnz : Int64.eq n Int64.zero = false).
              { destruct (Int64.eq n Int64.zero) eqn:Eeq; [|reflexivity].
                pose proof (Int64.eq_spec n Int64.zero) as Hsp. rewrite Eeq in Hsp. subst.
                change (Int64.signed Int64.zero) with 0 in Hn.
                apply orb_true_iff in Enz; destruct Enz as [E1|E2]; [apply Z.ltb_lt in E1 | apply Z.ltb_lt in E2]; lia. }
              rewrite Hnz. simpl. exists Int.one. split; [reflexivity | change (Int.unsigned Int.one) with 1; lia].
           ++ destruct (Int64.eq n Int64.zero); simpl; [exists Int.zero | exists Int.one];
              (split; [reflexivity | change (Int.unsigned Int.zero) with 0; change (Int.unsigned Int.one) with 1; lia]).
      * try (unfold Cop.bool_val in Hcast; simpl in Hcast; injection Hcast as <-).
        destruct (Z.eqb lo 0 && Z.eqb hi 0) eqn:Ez; simpl.
        -- apply andb_true_iff in Ez; destruct Ez as [E1 E2]; apply Z.eqb_eq in E1; apply Z.eqb_eq in E2.
           assert (Hn0 : n = Int64.zero) by (rewrite <- (Int64.repr_signed n); assert (Int64.signed n = 0) by lia; rewrite H; reflexivity).
           subst. change (Int64.eq Int64.zero Int64.zero) with true. simpl.
           exists Int.zero. split; [reflexivity | change (Int.unsigned Int.zero) with 0; lia].
        -- destruct (Z.ltb 0 lo || Z.ltb hi 0) eqn:Enz; simpl.
           ++ assert (Hnz : Int64.eq n Int64.zero = false).
              { destruct (Int64.eq n Int64.zero) eqn:Eeq; [|reflexivity].
                pose proof (Int64.eq_spec n Int64.zero) as Hsp. rewrite Eeq in Hsp. subst.
                change (Int64.signed Int64.zero) with 0 in Hn.
                apply orb_true_iff in Enz; destruct Enz as [E1|E2]; [apply Z.ltb_lt in E1 | apply Z.ltb_lt in E2]; lia. }
              rewrite Hnz. simpl. exists Int.one. split; [reflexivity | change (Int.unsigned Int.one) with 1; lia].
           ++ destruct (Int64.eq n Int64.zero); simpl; [exists Int.zero | exists Int.one];
              (split; [reflexivity | change (Int.unsigned Int.zero) with 0; change (Int.unsigned Int.one) with 1; lia]).
    + destruct dsg, dvol; cbn in Hub; try discriminate;
      cbn [to_ctype to_intsize to_signedness to_attr] in Hcast;
      cbn [int_bounds_of_btype];
        unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast;
        injection Hcast as <-.
      * replace (Z.leb i64_min lo && Z.leb hi i64_max) with true
          by (symmetry; rewrite andb_true_iff, !Z.leb_le; unfold i64_min, i64_max; lia).
        simpl. exists n. split; [reflexivity | lia].
      * destruct (Z.leb 0 lo && Z.leb hi u64_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           exists n. split; [reflexivity |]. rewrite int64_unsigned_eq_signed_nonneg by lia. lia.
        -- exists n. split; [reflexivity |].
           pose proof (Int64.unsigned_range n). unfold u64_max; change Int64.modulus with 18446744073709551616 in H; lia.
  - (* AVU64 lo hi *)
    destruct src_ty as [|isz isg ivol|ssg svol|fsz fvol|pet pvol| | | |];
      try (destruct isg, ivol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct fsz, fvol; destruct dst_ty as [| | |dfsz dvol| | | | |]; try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct pvol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct ssg; [destruct svol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    destruct svol; [destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    destruct dst_ty as [|dsz dsg dvol|dsg dvol|dfsz dvol|det dvol| | | |];
      try (cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub; cbv zeta in Hub; destruct (Z.leb 0 lo && Z.leb lo hi && Z.leb hi u64_max); discriminate).
    3: { destruct dvol; [destruct dfsz; cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub; cbv zeta in Hub; destruct (Z.leb 0 lo && Z.leb lo hi && Z.leb hi u64_max); discriminate |].
         destruct dfsz; cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub |- *; cbv zeta in Hub |- *;
         (destruct (Z.leb 0 lo && Z.leb lo hi && Z.leb hi u64_max); [|discriminate]);
         destruct Hg as [n [-> Hn]]; cbn [to_ctype to_signedness to_attr to_floatsize] in Hcast;
         unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-;
         (apply gamma_int_to_f32_sound || apply gamma_int_to_f64_sound); exact Hn. }
    3: { destruct dvol; cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub |- *; cbv zeta in Hub |- *;
         [destruct (Z.leb 0 lo && Z.leb lo hi && Z.leb hi u64_max); discriminate |].
         apply andb_true_iff in Hub; destruct Hub as [Hz1 Hz2]; apply Z.eqb_eq in Hz1; apply Z.eqb_eq in Hz2; subst.
         destruct Hg as [n [-> Hn]].
         assert (Hn0 : n = Int64.zero) by (rewrite <- (Int64.repr_unsigned n); assert (Int64.unsigned n = 0) by lia; rewrite H; reflexivity); subst.
         cbn [to_ctype to_signedness to_attr] in Hcast;
         unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-; reflexivity. }
    all: cbn [abs_cast_ub_free abs_eval_cast int_bounds_of_btype] in Hub |- *; cbv zeta in Hub |- *;
         destruct (Z.leb 0 lo && Z.leb lo hi && Z.leb hi u64_max) eqn:Hwf;
         try (destruct dsz, dsg, dvol; discriminate);
         try (destruct dsg, dvol; discriminate);
         repeat rewrite andb_true_iff in Hwf; destruct Hwf as [[Hz Hlh] Hhi];
         apply Z.leb_le in Hz; apply Z.leb_le in Hlh; apply Z.leb_le in Hhi;
         destruct Hg as [n [-> Hn]];
         unfold u64_max in Hhi.
    + destruct dsz, dsg, dvol; cbn in Hub; try discriminate;
      cbn [to_ctype to_intsize to_signedness to_attr] in Hcast;
      cbn [int_bounds_of_btype];
        unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast;
        try (injection Hcast as <-).
      * destruct (Z.leb i8_min lo && Z.leb hi i8_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold i8_min, i8_max in *.
           exists (Int.sign_ext 8 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           rewrite int_sign_ext_exact; rewrite ?Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
             try (change Int.zwordsize with 32; change (2 ^ (8 - 1)) with 128; lia).
        -- exists (Int.sign_ext 8 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           pose proof (Int.sign_ext_range 8 (Int.repr (Int64.unsigned n)) ltac:(change Int.zwordsize with 32; lia)) as [Hs1 Hs2].
           rewrite two_p_equiv in Hs1, Hs2 by lia. change (2 ^ (8 - 1)) with 128 in Hs1, Hs2.
           unfold i8_min, i8_max. lia.
      * destruct (Z.leb 0 lo && Z.leb hi u8_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold u8_max in *. exists (Int.zero_ext 8 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           rewrite int_zero_ext_small; rewrite ?Int.unsigned_repr;
             try (change Int.max_unsigned with 4294967295; change Int.zwordsize with 32; change (2 ^ 8) with 256; lia).
        -- exists (Int.zero_ext 8 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           pose proof (int_zero_ext_range 8 (Int.repr (Int64.unsigned n)) ltac:(change Int.zwordsize with 32; lia)).
           unfold u8_max; change (2 ^ 8) with 256 in H; lia.
      * destruct (Z.leb i16_min lo && Z.leb hi i16_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold i16_min, i16_max in *.
           exists (Int.sign_ext 16 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           rewrite int_sign_ext_exact; rewrite ?Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia);
             try (change Int.zwordsize with 32; change (2 ^ (16 - 1)) with 32768; lia).
        -- exists (Int.sign_ext 16 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           pose proof (Int.sign_ext_range 16 (Int.repr (Int64.unsigned n)) ltac:(change Int.zwordsize with 32; lia)) as [Hs1 Hs2].
           rewrite two_p_equiv in Hs1, Hs2 by lia. change (2 ^ (16 - 1)) with 32768 in Hs1, Hs2.
           unfold i16_min, i16_max. lia.
      * destruct (Z.leb 0 lo && Z.leb hi u16_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold u16_max in *. exists (Int.zero_ext 16 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           rewrite int_zero_ext_small; rewrite ?Int.unsigned_repr;
             try (change Int.max_unsigned with 4294967295; change Int.zwordsize with 32; change (2 ^ 16) with 65536; lia).
        -- exists (Int.zero_ext 16 (Int.repr (Int64.unsigned n))). split; [reflexivity |].
           pose proof (int_zero_ext_range 16 (Int.repr (Int64.unsigned n)) ltac:(change Int.zwordsize with 32; lia)).
           unfold u16_max; change (2 ^ 16) with 65536 in H; lia.
      * destruct (Z.leb i32_min lo && Z.leb hi i32_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold i32_min, i32_max in *.
           exists (Int.repr (Int64.unsigned n)). split; [reflexivity |].
           rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia). lia.
        -- exists (Int.repr (Int64.unsigned n)). split; [reflexivity |].
           pose proof (Int.signed_range (Int.repr (Int64.unsigned n))).
           unfold i32_min, i32_max; change Int.min_signed with (-2147483648) in H;
             change Int.max_signed with 2147483647 in H; lia.
      * destruct (Z.leb 0 lo && Z.leb hi u32_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold u32_max in *. exists (Int.repr (Int64.unsigned n)). split; [reflexivity |].
           rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
        -- exists (Int.repr (Int64.unsigned n)). split; [reflexivity |].
           pose proof (Int.unsigned_range (Int.repr (Int64.unsigned n))).
           unfold u32_max; change Int.modulus with 4294967296 in H; lia.
      * try (unfold Cop.bool_val in Hcast; simpl in Hcast; injection Hcast as <-).
        destruct (Z.eqb lo 0 && Z.eqb hi 0) eqn:Ez; simpl.
        -- apply andb_true_iff in Ez; destruct Ez as [E1 E2]; apply Z.eqb_eq in E1; apply Z.eqb_eq in E2.
           assert (Hn0 : n = Int64.zero) by (rewrite <- (Int64.repr_unsigned n); assert (Int64.unsigned n = 0) by lia; rewrite H; reflexivity).
           subst. change (Int64.eq Int64.zero Int64.zero) with true. simpl.
           exists Int.zero. split; [reflexivity | change (Int.unsigned Int.zero) with 0; lia].
        -- destruct (Z.ltb 0 lo || Z.ltb hi 0) eqn:Enz; simpl.
           ++ assert (Hnz : Int64.eq n Int64.zero = false).
              { destruct (Int64.eq n Int64.zero) eqn:Eeq; [|reflexivity].
                pose proof (Int64.eq_spec n Int64.zero) as Hsp. rewrite Eeq in Hsp. subst.
                change (Int64.unsigned Int64.zero) with 0 in Hn.
                apply orb_true_iff in Enz; destruct Enz as [E1|E2]; [apply Z.ltb_lt in E1 | apply Z.ltb_lt in E2]; lia. }
              rewrite Hnz. simpl. exists Int.one. split; [reflexivity | change (Int.unsigned Int.one) with 1; lia].
           ++ destruct (Int64.eq n Int64.zero); simpl; [exists Int.zero | exists Int.one];
              (split; [reflexivity | change (Int.unsigned Int.zero) with 0; change (Int.unsigned Int.one) with 1; lia]).
      * try (unfold Cop.bool_val in Hcast; simpl in Hcast; injection Hcast as <-).
        destruct (Z.eqb lo 0 && Z.eqb hi 0) eqn:Ez; simpl.
        -- apply andb_true_iff in Ez; destruct Ez as [E1 E2]; apply Z.eqb_eq in E1; apply Z.eqb_eq in E2.
           assert (Hn0 : n = Int64.zero) by (rewrite <- (Int64.repr_unsigned n); assert (Int64.unsigned n = 0) by lia; rewrite H; reflexivity).
           subst. change (Int64.eq Int64.zero Int64.zero) with true. simpl.
           exists Int.zero. split; [reflexivity | change (Int.unsigned Int.zero) with 0; lia].
        -- destruct (Z.ltb 0 lo || Z.ltb hi 0) eqn:Enz; simpl.
           ++ assert (Hnz : Int64.eq n Int64.zero = false).
              { destruct (Int64.eq n Int64.zero) eqn:Eeq; [|reflexivity].
                pose proof (Int64.eq_spec n Int64.zero) as Hsp. rewrite Eeq in Hsp. subst.
                change (Int64.unsigned Int64.zero) with 0 in Hn.
                apply orb_true_iff in Enz; destruct Enz as [E1|E2]; [apply Z.ltb_lt in E1 | apply Z.ltb_lt in E2]; lia. }
              rewrite Hnz. simpl. exists Int.one. split; [reflexivity | change (Int.unsigned Int.one) with 1; lia].
           ++ destruct (Int64.eq n Int64.zero); simpl; [exists Int.zero | exists Int.one];
              (split; [reflexivity | change (Int.unsigned Int.zero) with 0; change (Int.unsigned Int.one) with 1; lia]).
    + destruct dsg, dvol; cbn in Hub; try discriminate;
      cbn [to_ctype to_intsize to_signedness to_attr] in Hcast;
      cbn [int_bounds_of_btype];
        unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast;
        injection Hcast as <-.
      * destruct (Z.leb i64_min lo && Z.leb hi i64_max) eqn:Ef; simpl.
        -- apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
           unfold i64_min, i64_max in *. exists n. split; [reflexivity |].
           unfold Int64.signed. destruct (zlt (Int64.unsigned n) Int64.half_modulus);
             [lia | change Int64.half_modulus with 9223372036854775808 in *; lia].
        -- exists n. split; [reflexivity |].
           pose proof (Int64.signed_range n).
           unfold i64_min, i64_max; change Int64.min_signed with (-9223372036854775808) in H;
             change Int64.max_signed with 9223372036854775807 in H; lia.
      * replace (Z.leb 0 lo && Z.leb hi u64_max) with true
          by (symmetry; rewrite andb_true_iff, !Z.leb_le; unfold u64_max; lia).
        simpl. exists n. split; [reflexivity | lia].
  - (* AVPtr *)
    destruct src_ty as [|? sg v0|sg v0|fsz fvol|pet pvol| | | |];
      try (destruct sg, v0; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct fsz, fvol; destruct dst_ty as [| | |dfsz dvol| | | | |]; try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct pvol; [destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    destruct dst_ty as [| | | |det dvol| | | |];
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct dvol; [cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    cbn [abs_eval_cast].
    destruct Hg as [ofs [-> Hrest]].
    cbn [to_ctype] in Hcast. unfold Cop.sem_cast, Cop.classify_cast in Hcast.
    simpl in Hcast. injection Hcast as <-.
    exists ofs. split; [reflexivity | exact Hrest].
  - (* AVPtrBound *)
    destruct src_ty as [|? sg v0|sg v0|fsz fvol|pet pvol| | | |];
      try (destruct sg, v0; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct fsz, fvol; destruct dst_ty as [| | |dfsz dvol| | | | |]; try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct pvol; [destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    destruct dst_ty as [| | | |det dvol| | | |];
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct dvol; [cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    cbn [abs_eval_cast].
    destruct Hg as [b [ofs [-> Hrest]]].
    cbn [to_ctype] in Hcast. unfold Cop.sem_cast, Cop.classify_cast in Hcast.
    simpl in Hcast. injection Hcast as <-.
    exists b, ofs. split; [reflexivity | exact Hrest].
  - (* AVNull *)
    destruct src_ty as [|? sg v0|sg v0|fsz fvol|pet pvol| | | |];
      try (destruct sg, v0; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct fsz, fvol; destruct dst_ty as [| | |dfsz dvol| | | | |]; try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct pvol; [destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    destruct dst_ty as [| | | |det dvol| | | |]; try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct dvol; [cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    cbn [abs_eval_cast]. cbn [gamma_val] in Hg. subst v.
    cbn [to_ctype] in Hcast. unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-; reflexivity.
  - (* AVPtrOpt *)
    destruct src_ty as [|? sg v0|sg v0|fsz fvol|pet pvol| | | |];
      try (destruct sg, v0; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct fsz, fvol; destruct dst_ty as [| | |dfsz dvol| | | | |]; try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct pvol; [destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    destruct dst_ty as [| | | |det dvol| | | |]; try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct dvol; [cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    cbn [abs_eval_cast].
    destruct Hg as [-> | [b [ofs [-> Hrest]]]];
      cbn [to_ctype] in Hcast; unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-;
      [left; reflexivity | right; exists b, ofs; split; [reflexivity | exact Hrest]].
  - (* AVFloat32 *)
    destruct src_ty as [|? sg v0|sg v0|fsz fvol|pet pvol| | | |];
      try (destruct sg, v0; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct pvol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct fsz, fvol;
      try (destruct dst_ty as [|dsz dsg dvol| |dfsz dvol| | | | |]; try (destruct dsz, dsg, dvol); try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct Hg as [f ->].
    destruct dst_ty as [|dsz dsg dvol| |dfsz dvol| | | | |];
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    + destruct dsz, dsg, dvol; cbn [abs_cast_ub_free abs_eval_cast] in Hub |- *; try discriminate;
      cbn [to_ctype to_floatsize to_intsize to_signedness to_attr] in Hcast;
      unfold Cop.sem_cast, Cop.classify_cast in Hcast; destruct (intsize_eq IBool IBool); try congruence;
      simpl in Hcast; injection Hcast as <-;
      (destruct (Float32.cmp Ceq f Float32.zero); simpl; [exists Int.zero | exists Int.one];
       (split; [reflexivity | change (Int.unsigned Int.zero) with 0; change (Int.unsigned Int.one) with 1; lia])).
    + destruct dfsz, dvol; cbn [abs_cast_ub_free abs_eval_cast] in Hub |- *; try discriminate;
      cbn [to_ctype to_floatsize to_attr] in Hcast;
      unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-; eexists; reflexivity.
  - (* AVFloat32Fin *)
    destruct src_ty as [|? sg v0|sg v0|fsz fvol|pet pvol| | | |];
      try (destruct sg, v0; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct pvol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct fsz, fvol;
      try (destruct dst_ty as [|dsz dsg dvol|dsg dvol|dfsz dvol| | | | |]; try (destruct dsz, dsg, dvol); try (destruct dsg, dvol); try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct Hg as [f [-> Hf]]. eapply abs_eval_cast_f32_fin_sound; eassumption.
  - (* AVFloat64 *)
    destruct src_ty as [|? sg v0|sg v0|fsz fvol|pet pvol| | | |];
      try (destruct sg, v0; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct pvol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct fsz, fvol;
      try (destruct dst_ty as [|dsz dsg dvol| |dfsz dvol| | | | |]; try (destruct dsz, dsg, dvol); try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct Hg as [f ->].
    destruct dst_ty as [|dsz dsg dvol| |dfsz dvol| | | | |];
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    + destruct dsz, dsg, dvol; cbn [abs_cast_ub_free abs_eval_cast] in Hub |- *; try discriminate;
      cbn [to_ctype to_floatsize to_intsize to_signedness to_attr] in Hcast;
      unfold Cop.sem_cast, Cop.classify_cast in Hcast; destruct (intsize_eq IBool IBool); try congruence;
      simpl in Hcast; injection Hcast as <-;
      (destruct (Float.cmp Ceq f Float.zero); simpl; [exists Int.zero | exists Int.one];
       (split; [reflexivity | change (Int.unsigned Int.zero) with 0; change (Int.unsigned Int.one) with 1; lia])).
    + destruct dfsz, dvol; cbn [abs_cast_ub_free abs_eval_cast] in Hub |- *; try discriminate;
      cbn [to_ctype to_floatsize to_attr] in Hcast;
      unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-; eexists; reflexivity.
  - (* AVFloat64Fin *)
    destruct src_ty as [|? sg v0|sg v0|fsz fvol|pet pvol| | | |];
      try (destruct sg, v0; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct pvol; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct fsz, fvol;
      try (destruct dst_ty as [|dsz dsg dvol|dsg dvol|dfsz dvol| | | | |]; try (destruct dsz, dsg, dvol); try (destruct dsg, dvol); try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct Hg as [f [-> Hf]]. eapply abs_eval_cast_f64_fin_sound; eassumption.
  - (* AVTop *)
    destruct src_ty as [|? sg v0|sg v0|fsz fvol|pet pvol| | | |];
      try (destruct sg, v0; destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (destruct fsz, fvol; destruct dst_ty as [| | |dfsz dvol| | | | |]; try (destruct dfsz, dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate);
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct pvol; [destruct dst_ty as [| | | |det dvol| | | |]; try (destruct dvol); cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    destruct dst_ty as [| | | |det dvol| | | |];
      try (cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate).
    destruct dvol; [cbn [abs_cast_ub_free abs_eval_cast] in Hub; discriminate |].
    cbn [abs_eval_cast]. exact I.
Qed.

