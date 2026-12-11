(** * CertifiedEvaShiftSound: Direct CompCert 3.18 `Cop.sem_shift` and
      `Cop.sem_binarith` soundness proofs for mixed-width / mixed-signedness
      integer shifts, arithmetic, bitwise operations, and comparisons. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaFloat CertifiedEvaDomain CertifiedEvaBinopSound.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Type matching and unsigned 32-bit binary operation soundness           *)
(* ========================================================================= *)

Definition av_matches_btype (t : btype) (av : abs_val) : Prop :=
  match av, t with
  | AVBot, _ | AVTop, _ => True
  | AVUInt _ _, BTint BIBool _ false => True
  | AVInt _ _, BTint BIBool BSigned false => True
  | AVInt _ _, BTint BI8 BSigned false => True
  | AVInt _ _, BTint BI16 BSigned false => True
  | AVInt _ _, BTint BI32 BSigned false => True
  | AVUInt _ _, BTint BI8 BUnsigned false => True
  | AVUInt _ _, BTint BI16 BUnsigned false => True
  | AVUInt _ _, BTint BI32 BUnsigned false => True
  | AVI64 _ _, BTlong BSigned false => True
  | AVU64 _ _, BTlong BUnsigned false => True
  | AVPtr _ _ _ _, BTpointer _ false => True
  | AVPtrBound _ _ _ _, BTpointer _ false => True
  | AVNull, BTpointer _ false => True
  | AVPtrOpt _ _ _ _, BTpointer _ false => True
  | AVFloat32, BTfloat BF32 false => True
  | AVFloat32Fin _ _, BTfloat BF32 false => True
  | AVFloat64, BTfloat BF64 false => True
  | AVFloat64Fin _ _, BTfloat BF64 false => True
  | _, _ => False
  end.

Lemma abs_eval_binop_u32_sound : forall cenv op n1 n2 l1 h1 l2 h2 v m mb bs,
  0 <= l1 <= h1 /\ h1 <= u32_max ->
  0 <= l2 <= h2 /\ h2 <= u32_max ->
  l1 <= Int.unsigned n1 <= h1 ->
  l2 <= Int.unsigned n2 <= h2 ->
  abs_binop_ub_free_u32 op l1 h1 l2 h2 = true ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    (Vint n1) (to_ctype (BTint BI32 BUnsigned false))
    (Vint n2) (to_ctype (BTint BI32 BUnsigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop_u32 op l1 h1 l2 h2) v.
Proof.
  intros cenv op n1 n2 l1 h1 l2 h2 v m mb bs [Hr1 Hrm1] [Hr2 Hrm2] Hn1 Hn2 Hub Hsem.
  unfold abs_binop_ub_free_u32 in Hub.
  replace (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u32_max &&
           Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max) with true in Hub
    by (symmetry; repeat rewrite andb_true_iff; repeat split; apply Z.leb_le; lia).
  simpl in Hub.
  destruct op;
    unfold Cop.sem_binary_operation, to_clight_binop in Hsem;
    unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod,
      Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr,
      Cop.sem_cmp, Cop.sem_binarith, Cop.sem_shift in Hsem;
    simpl in Hsem;
    rewrite ?sem_cast_i32u_id in Hsem;
    try (injection Hsem as <-);
    simpl;
    unfold u32_max in *;
    try (destruct (Int.eq n2 Int.zero) eqn:Ez; [discriminate | injection Hsem as <-]);
    try (destruct (Int.ltu n2 Int.iwordsize) eqn:Elt; [injection Hsem as <- | discriminate]).
  - (* BAdd *)
    destruct (Z.leb (h1 + h2) 4294967295) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int.add n1 n2). split; [reflexivity |].
      unfold Int.add. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
    + exists (Int.add n1 n2). split; [reflexivity |].
      pose proof (Int.unsigned_range (Int.add n1 n2)). change Int.modulus with 4294967296 in H. lia.
  - (* BSub *)
    destruct (Z.leb h2 l1) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int.sub n1 n2). split; [reflexivity |].
      unfold Int.sub. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
    + exists (Int.sub n1 n2). split; [reflexivity |].
      pose proof (Int.unsigned_range (Int.sub n1 n2)). change Int.modulus with 4294967296 in H. lia.
  - (* BMul *)
    destruct (Z.leb (h1 * h2) 4294967295) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int.mul n1 n2). split; [reflexivity |].
      unfold Int.mul. rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; nia). nia.
    + exists (Int.mul n1 n2). split; [reflexivity |].
      pose proof (Int.unsigned_range (Int.mul n1 n2)). change Int.modulus with 4294967296 in H. lia.
  - (* BDiv *)
    apply Z.ltb_lt in Hub. rewrite (proj2 (Z.ltb_lt 0 l2) Hub). simpl.
    exists (Int.divu n1 n2). split; [reflexivity |].
    unfold Int.divu.
    assert (Hd1 : l1 / h2 <= Int.unsigned n1 / Int.unsigned n2).
    { apply Z.le_trans with (m := l1 / Int.unsigned n2).
      - apply Z.div_le_compat_l; lia.
      - apply Z.div_le_mono; lia. }
    assert (Hd2 : Int.unsigned n1 / Int.unsigned n2 <= h1 / l2).
    { apply Z.le_trans with (m := h1 / Int.unsigned n2).
      - apply Z.div_le_mono; lia.
      - apply Z.div_le_compat_l; lia. }
    assert (Hdm : h1 / l2 <= 4294967295) by (apply Z.le_trans with (m := h1 / 1); [apply Z.div_le_compat_l; lia | rewrite Z.div_1_r; lia]).
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; split; [apply Z.div_pos; lia | lia]).
    lia.
  - (* BMod *)
    apply Z.ltb_lt in Hub. rewrite (proj2 (Z.ltb_lt 0 l2) Hub). simpl.
    exists (Int.modu n1 n2). split; [reflexivity |].
    unfold Int.modu.
    pose proof (Z.mod_pos_bound (Int.unsigned n1) (Int.unsigned n2) ltac:(lia)) as [Hm1 Hm2].
    assert (Hle1 : Int.unsigned n1 mod Int.unsigned n2 <= Int.unsigned n1).
    { destruct (Z_lt_ge_dec (Int.unsigned n1) (Int.unsigned n2)).
      - rewrite Z.mod_small; lia.
      - lia. }
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
    lia.
  - (* BAnd *)
    exists (Int.and n1 n2). split; [reflexivity |].
    unfold Int.and.
    pose proof (z_land_nonneg_le_r (Int.unsigned n1) (Int.unsigned n2) ltac:(lia)) as [Ha1 Ha2].
    pose proof (z_land_nonneg_le_r (Int.unsigned n2) (Int.unsigned n1) ltac:(lia)) as [_ Ha3].
    rewrite Z.land_comm in Ha3.
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
    lia.
  - (* BOr *)
    exists (Int.or n1 n2). split; [reflexivity |].
    unfold Int.or.
    pose proof (z_lor_lxor_nonneg_upper (Int.unsigned n1) (Int.unsigned n2) ltac:(lia) ltac:(lia)) as [[Ho1 Ho2] _].
    pose proof (Int.unsigned_range (Int.repr (Z.lor (Int.unsigned n1) (Int.unsigned n2)))) as [Hr0 Hrm].
    change Int.modulus with 4294967296 in Hrm.
    destruct (Z_le_gt_dec (Z.max h1 h2 * 2 + 1) 4294967295).
    + rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
    + lia.
  - (* BXor *)
    exists (Int.xor n1 n2). split; [reflexivity |].
    unfold Int.xor.
    pose proof (z_lor_lxor_nonneg_upper (Int.unsigned n1) (Int.unsigned n2) ltac:(lia) ltac:(lia)) as [_ [Hx1 Hx2]].
    pose proof (Int.unsigned_range (Int.repr (Z.lxor (Int.unsigned n1) (Int.unsigned n2)))) as [Hr0 Hrm].
    change Int.modulus with 4294967296 in Hrm.
    destruct (Z_le_gt_dec (Z.max h1 h2 * 2 + 1) 4294967295).
    + rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
    + lia.
  - (* BShl *)
    apply Z.ltb_lt in Hub. rewrite (proj2 (Z.ltb_lt h2 32) Hub).
    destruct (Z.leb (Z.shiftl h1 h2) 4294967295) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int.shl n1 n2). split; [reflexivity |].
      unfold Int.shl.
      pose proof (z_shiftl_mono l1 (Int.unsigned n1) h1 l2 (Int.unsigned n2) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
      assert (Hs0 : 0 <= Z.shiftl l1 l2) by (rewrite Z.shiftl_mul_pow2 by lia; pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); nia).
      rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
    + exists (Int.shl n1 n2). split; [reflexivity |].
      pose proof (Int.unsigned_range (Int.shl n1 n2)). change Int.modulus with 4294967296 in H. lia.
  - (* BShr *)
    apply Z.ltb_lt in Hub. rewrite (proj2 (Z.ltb_lt h2 32) Hub). simpl.
    exists (Int.shru n1 n2). split; [reflexivity |].
    unfold Int.shru.
    pose proof (z_shiftr_mono l1 (Int.unsigned n1) h1 l2 (Int.unsigned n2) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftr l1 h2) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
    assert (Hsm : Z.shiftr h1 l2 <= 4294967295).
    { rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with (m := h1 / 1);
      [apply Z.div_le_compat_l; [lia | split; [lia | pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); lia]] | rewrite Z.div_1_r; lia]. }
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia). lia.
  - (* BEq *) destruct (Int.eq n1 n2); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BNe *) destruct (negb (Int.eq n1 n2)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BLt *) destruct (Int.ltu n1 n2); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BGt *) destruct (Int.ltu n2 n1); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BLe *) destruct (negb (Int.ltu n2 n1)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
  - (* BGe *) destruct (negb (Int.ltu n1 n2)); [exists Int.one | exists Int.zero]; (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
Qed.

Lemma abs_eval_binop_i32s_wrap : forall cenv op v1 v2 l1 h1 l2 h2 v m mb bs,
  is_shift_binop op = false ->
  abs_binop_ub_free_i32s op l1 h1 l2 h2 = true ->
  gamma_val mb bs (AVInt l1 h1) v1 ->
  gamma_val mb bs (AVInt l2 h2) v2 ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    v1 (to_ctype (BTint BI32 BSigned false))
    v2 (to_ctype (BTint BI32 BSigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop op (AVInt l1 h1) (AVInt l2 h2)) v.
Proof.
  intros cenv op v1 v2 l1 h1 l2 h2 v m mb bs Hns Hbo [n1 [-> Hn1]] [n2 [-> Hn2]] Hsem.
  pose proof Hbo as Hbo0. unfold abs_binop_ub_free_i32s in Hbo0.
  destruct (Z.leb l1 h1 && Z.leb l2 h2 && Z.leb i32_min l1 && Z.leb h1 i32_max &&
            Z.leb i32_min l2 && Z.leb h2 i32_max) eqn:Hw; [|discriminate].
  repeat rewrite andb_true_iff in Hw. destruct Hw as [[[[[H1 H2] H3] H4] H5] H6].
  unfold abs_eval_binop; rewrite Hns, H1, H2; cbv [andb]; cbv iota.
  apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3;
  apply Z.leb_le in H4; apply Z.leb_le in H5; apply Z.leb_le in H6.
  eapply abs_eval_binop_i32s_sound; eauto; lia.
Qed.

Lemma abs_eval_binop_u32_wrap : forall cenv op v1 v2 l1 h1 l2 h2 v m mb bs,
  is_shift_binop op = false ->
  abs_binop_ub_free_u32 op l1 h1 l2 h2 = true ->
  gamma_val mb bs (AVUInt l1 h1) v1 ->
  gamma_val mb bs (AVUInt l2 h2) v2 ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    v1 (to_ctype (BTint BI32 BUnsigned false))
    v2 (to_ctype (BTint BI32 BUnsigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop op (AVUInt l1 h1) (AVUInt l2 h2)) v.
Proof.
  intros cenv op v1 v2 l1 h1 l2 h2 v m mb bs Hns Hbo [n1 [-> Hn1]] [n2 [-> Hn2]] Hsem.
  pose proof Hbo as Hbo0. unfold abs_binop_ub_free_u32 in Hbo0.
  destruct (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u32_max &&
            Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max) eqn:Hw; [|discriminate].
  unfold abs_eval_binop; rewrite Hns, Hw.
  repeat rewrite andb_true_iff in Hw. destruct Hw as [[[[[H1 H2] H3] H4] H5] H6].
  apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3;
  apply Z.leb_le in H4; apply Z.leb_le in H5; apply Z.leb_le in H6.
  eapply abs_eval_binop_u32_sound; eauto; lia.
Qed.

Lemma abs_eval_binop_i64s_wrap : forall cenv op v1 v2 l1 h1 l2 h2 v m mb bs,
  is_shift_binop op = false ->
  abs_binop_ub_free_i64s op l1 h1 l2 h2 = true ->
  gamma_val mb bs (AVI64 l1 h1) v1 ->
  gamma_val mb bs (AVI64 l2 h2) v2 ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    v1 (to_ctype (BTlong BSigned false))
    v2 (to_ctype (BTlong BSigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop op (AVI64 l1 h1) (AVI64 l2 h2)) v.
Proof.
  intros cenv op v1 v2 l1 h1 l2 h2 v m mb bs Hns Hbo [n1 [-> Hn1]] [n2 [-> Hn2]] Hsem.
  pose proof Hbo as Hbo0. unfold abs_binop_ub_free_i64s in Hbo0.
  destruct (Z.leb l1 h1 && Z.leb l2 h2 && Z.leb i64_min l1 && Z.leb h1 i64_max &&
            Z.leb i64_min l2 && Z.leb h2 i64_max) eqn:Hw; [|discriminate].
  repeat rewrite andb_true_iff in Hw. destruct Hw as [[[[[H1 H2] H3] H4] H5] H6].
  unfold abs_eval_binop; rewrite Hns, H1, H2; cbv [andb]; cbv iota.
  apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3;
  apply Z.leb_le in H4; apply Z.leb_le in H5; apply Z.leb_le in H6.
  eapply abs_eval_binop_i64s_sound; eauto; lia.
Qed.

Lemma abs_eval_binop_u64_wrap : forall cenv op v1 v2 l1 h1 l2 h2 v m mb bs,
  is_shift_binop op = false ->
  abs_binop_ub_free_u64 op l1 h1 l2 h2 = true ->
  gamma_val mb bs (AVU64 l1 h1) v1 ->
  gamma_val mb bs (AVU64 l2 h2) v2 ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    v1 (to_ctype (BTlong BUnsigned false))
    v2 (to_ctype (BTlong BUnsigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop op (AVU64 l1 h1) (AVU64 l2 h2)) v.
Proof.
  intros cenv op v1 v2 l1 h1 l2 h2 v m mb bs Hns Hbo [n1 [-> Hn1]] [n2 [-> Hn2]] Hsem.
  pose proof Hbo as Hbo0. unfold abs_binop_ub_free_u64 in Hbo0.
  destruct (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u64_max &&
            Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u64_max) eqn:Hw; [|discriminate].
  unfold abs_eval_binop; rewrite Hns, Hw.
  repeat rewrite andb_true_iff in Hw. destruct Hw as [[[[[H1 H2] H3] H4] H5] H6].
  apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3;
  apply Z.leb_le in H4; apply Z.leb_le in H5; apply Z.leb_le in H6.
  eapply abs_eval_binop_u64_sound; eauto; lia.
Qed.

(* ========================================================================= *)
(* 2. Mixed-width / mixed-signedness shift soundness (Cop.sem_shift)         *)
(* ========================================================================= *)

Lemma shift_amt_bounds_int : forall t2 av2 l2 h2 v2 mb bs,
  (exists sz sg, t2 = BTint sz sg false) ->
  av_matches_btype t2 av2 ->
  av_shift_amt av2 = Some (l2, h2) ->
  gamma_val mb bs av2 v2 ->
  exists n2, v2 = Vint n2 /\ 0 <= l2 <= h2 /\ l2 <= Int.unsigned n2 <= h2.
Proof.
  intros t2 av2 l2 h2 v2 mb bs [sz [sg ->]] Hmt Hsa Hg.
  destruct av2 as [|la ha|la ha| | | | | | | | | | |]; simpl in Hmt, Hsa, Hg; try contradiction; try discriminate.
  - destruct (Z.leb 0 la && Z.leb la ha && Z.leb ha i32_max) eqn:Hw; [|discriminate].
    injection Hsa as <- <-. repeat rewrite andb_true_iff in Hw. destruct Hw as [[H0 H1] H2].
    apply Z.leb_le in H0; apply Z.leb_le in H1; apply Z.leb_le in H2.
    destruct Hg as [n2 [-> Hn2]]. exists n2; split; [reflexivity |].
    rewrite int_unsigned_eq_signed_nonneg by lia. lia.
  - destruct (Z.leb 0 la && Z.leb la ha && Z.leb ha u32_max) eqn:Hw; [|discriminate].
    injection Hsa as <- <-. repeat rewrite andb_true_iff in Hw. destruct Hw as [[H0 H1] H2].
    apply Z.leb_le in H0; apply Z.leb_le in H1; apply Z.leb_le in H2.
    destruct Hg as [n2 [-> Hn2]]. exists n2; split; [reflexivity | lia].
Qed.

Lemma shift_amt_bounds_long : forall t2 av2 l2 h2 v2 mb bs,
  (exists sg, t2 = BTlong sg false) ->
  av_matches_btype t2 av2 ->
  av_shift_amt av2 = Some (l2, h2) ->
  gamma_val mb bs av2 v2 ->
  exists n2, v2 = Vlong n2 /\ 0 <= l2 <= h2 /\ l2 <= Int64.unsigned n2 <= h2.
Proof.
  intros t2 av2 l2 h2 v2 mb bs [sg ->] Hmt Hsa Hg.
  destruct av2 as [| | |la ha|la ha| | | | | | | | |]; simpl in Hmt, Hsa, Hg; try contradiction; try discriminate.
  - destruct (Z.leb 0 la && Z.leb la ha && Z.leb ha i64_max) eqn:Hw; [|discriminate].
    injection Hsa as <- <-. repeat rewrite andb_true_iff in Hw. destruct Hw as [[H0 H1] H2].
    apply Z.leb_le in H0; apply Z.leb_le in H1; apply Z.leb_le in H2.
    destruct Hg as [n2 [-> Hn2]]. exists n2; split; [reflexivity |].
    rewrite int64_unsigned_eq_signed_nonneg by lia. lia.
  - destruct (Z.leb 0 la && Z.leb la ha && Z.leb ha u64_max) eqn:Hw; [|discriminate].
    injection Hsa as <- <-. repeat rewrite andb_true_iff in Hw. destruct Hw as [[H0 H1] H2].
    apply Z.leb_le in H0; apply Z.leb_le in H1; apply Z.leb_le in H2.
    destruct Hg as [n2 [-> Hn2]]. exists n2; split; [reflexivity | lia].
Qed.

Lemma sem_cast_shift_lhs_id : forall t1 ty v1 m,
  shift_lhs_btype t1 = Some ty ->
  (match t1, v1 with
   | BTint _ _ false, Vint _ => True
   | BTlong _ false, Vlong _ => True
   | _, _ => False
   end) ->
  Cop.sem_cast v1 (to_ctype t1) (to_ctype ty) m = Some v1.
Proof.
  intros t1 ty v1 m Hsl Hv.
  destruct t1 as [|sz sg vol|sg vol| | | | | |]; simpl in Hsl, Hv; try discriminate.
  - destruct sz, sg, vol; simpl in Hsl, Hv; try discriminate;
      destruct v1; try contradiction; injection Hsl as <-;
      unfold Cop.sem_cast, Cop.classify_cast; simpl; reflexivity.
  - destruct sg, vol; simpl in Hsl, Hv; try discriminate;
      destruct v1; try contradiction; injection Hsl as <-;
      unfold Cop.sem_cast, Cop.classify_cast; simpl; reflexivity.
Qed.

Lemma shift_i32s_result_sound : forall op n1 l1 h1 sh l2 h2 mb bs,
  0 <= l1 <= Int.signed n1 /\ Int.signed n1 <= h1 /\ h1 <= i32_max ->
  0 <= l2 <= Int.unsigned sh /\ Int.unsigned sh <= h2 ->
  (match op with
   | BShl => h2 < 31 /\ Z.shiftl h1 h2 <= i32_max
   | BShr => h2 < 32
   | _ => False
   end) ->
  gamma_val mb bs (abs_eval_binop_itv op l1 h1 l2 h2)
    (Vint (match op with BShl => Int.shl n1 sh | _ => Int.shr n1 sh end)).
Proof.
  intros op n1 l1 h1 sh l2 h2 mb bs [Hl0 [Hn1 Hh1]] [Hl2 Hsh] Hop.
  destruct op; try contradiction; simpl.
  - destruct Hop as [Hh2 Hfit].
    replace (Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 31) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt; lia).
    exists (Int.shl n1 sh); split; [reflexivity |]. unfold Int.shl.
    rewrite (int_unsigned_eq_signed_nonneg n1) by lia.
    pose proof (z_shiftl_mono l1 (Int.signed n1) h1 l2 (Int.unsigned sh) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftl l1 l2)
      by (rewrite Z.shiftl_mul_pow2 by lia; pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); nia).
    rewrite Int.signed_repr by (unfold i32_min, i32_max in *; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    lia.
  - replace (Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 32) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt; lia).
    exists (Int.shr n1 sh); split; [reflexivity |]. unfold Int.shr.
    pose proof (z_shiftr_mono l1 (Int.signed n1) h1 l2 (Int.unsigned sh) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftr l1 h2)
      by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
    assert (Hsm : Z.shiftr h1 l2 <= i32_max).
    { rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with (m := h1 / 1);
      [apply Z.div_le_compat_l; [lia | split; [lia | pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); lia]] | rewrite Z.div_1_r; lia]. }
    rewrite Int.signed_repr by (unfold i32_min, i32_max in *; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    lia.
Qed.

Lemma shift_u32_result_sound : forall op n1 l1 h1 sh l2 h2 mb bs,
  0 <= l1 <= Int.unsigned n1 /\ Int.unsigned n1 <= h1 /\ h1 <= u32_max ->
  0 <= l2 <= Int.unsigned sh /\ Int.unsigned sh <= h2 /\ h2 < 32 ->
  (op = BShl \/ op = BShr) ->
  gamma_val mb bs (abs_eval_binop_u32 op l1 h1 l2 h2)
    (Vint (match op with BShl => Int.shl n1 sh | _ => Int.shru n1 sh end)).
Proof.
  intros op n1 l1 h1 sh l2 h2 mb bs [Hl0 [Hn1 Hh1]] [Hl2 [Hsh Hh2]] [-> | ->]; simpl;
    rewrite (proj2 (Z.ltb_lt h2 32) Hh2).
  - destruct (Z.leb (Z.shiftl h1 h2) u32_max) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int.shl n1 sh); split; [reflexivity |]. unfold Int.shl.
      pose proof (z_shiftl_mono l1 (Int.unsigned n1) h1 l2 (Int.unsigned sh) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
      assert (Hs0 : 0 <= Z.shiftl l1 l2)
        by (rewrite Z.shiftl_mul_pow2 by lia; pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); nia).
      rewrite Int.unsigned_repr by (unfold u32_max in *; change Int.max_unsigned with 4294967295; lia). lia.
    + exists (Int.shl n1 sh); split; [reflexivity |].
      pose proof (Int.unsigned_range (Int.shl n1 sh)); unfold u32_max; change Int.modulus with 4294967296 in H; lia.
  - exists (Int.shru n1 sh); split; [reflexivity |]. unfold Int.shru.
    pose proof (z_shiftr_mono l1 (Int.unsigned n1) h1 l2 (Int.unsigned sh) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftr l1 h2)
      by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
    assert (Hsm : Z.shiftr h1 l2 <= u32_max).
    { rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with (m := h1 / 1);
      [apply Z.div_le_compat_l; [lia | split; [lia | pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); lia]] | rewrite Z.div_1_r; lia]. }
    rewrite Int.unsigned_repr by (unfold u32_max in *; change Int.max_unsigned with 4294967295; lia). lia.
Qed.

Lemma shift_i64s_result_sound : forall op n1 l1 h1 sh l2 h2 mb bs,
  0 <= l1 <= Int64.signed n1 /\ Int64.signed n1 <= h1 /\ h1 <= i64_max ->
  0 <= l2 <= Int64.unsigned sh /\ Int64.unsigned sh <= h2 ->
  (match op with
   | BShl => h2 < 63 /\ Z.shiftl h1 h2 <= i64_max
   | BShr => h2 < 64
   | _ => False
   end) ->
  gamma_val mb bs (abs_eval_binop_i64 op l1 h1 l2 h2)
    (Vlong (match op with BShl => Int64.shl n1 sh | _ => Int64.shr n1 sh end)).
Proof.
  intros op n1 l1 h1 sh l2 h2 mb bs [Hl0 [Hn1 Hh1]] [Hl2 Hsh] Hop.
  destruct op; try contradiction; simpl.
  - destruct Hop as [Hh2 Hfit].
    replace (Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 63) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt; lia).
    exists (Int64.shl n1 sh); split; [reflexivity |]. unfold Int64.shl.
    rewrite (int64_unsigned_eq_signed_nonneg n1) by lia.
    pose proof (z_shiftl_mono l1 (Int64.signed n1) h1 l2 (Int64.unsigned sh) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftl l1 l2)
      by (rewrite Z.shiftl_mul_pow2 by lia; pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); nia).
    rewrite Int64.signed_repr by (unfold i64_min, i64_max in *; change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia).
    lia.
  - replace (Z.leb 0 l1 && Z.leb 0 l2 && Z.ltb h2 64) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt; lia).
    exists (Int64.shr n1 sh); split; [reflexivity |]. unfold Int64.shr.
    pose proof (z_shiftr_mono l1 (Int64.signed n1) h1 l2 (Int64.unsigned sh) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftr l1 h2)
      by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
    assert (Hsm : Z.shiftr h1 l2 <= i64_max).
    { rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with (m := h1 / 1);
      [apply Z.div_le_compat_l; [lia | split; [lia | pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); lia]] | rewrite Z.div_1_r; lia]. }
    rewrite Int64.signed_repr by (unfold i64_min, i64_max in *; change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia).
    lia.
Qed.

Lemma shift_u64_result_sound : forall op n1 l1 h1 sh l2 h2 mb bs,
  0 <= l1 <= Int64.unsigned n1 /\ Int64.unsigned n1 <= h1 /\ h1 <= u64_max ->
  0 <= l2 <= Int64.unsigned sh /\ Int64.unsigned sh <= h2 /\ h2 < 64 ->
  (op = BShl \/ op = BShr) ->
  gamma_val mb bs (abs_eval_binop_u64 op l1 h1 l2 h2)
    (Vlong (match op with BShl => Int64.shl n1 sh | _ => Int64.shru n1 sh end)).
Proof.
  intros op n1 l1 h1 sh l2 h2 mb bs [Hl0 [Hn1 Hh1]] [Hl2 [Hsh Hh2]] [-> | ->]; simpl;
    rewrite (proj2 (Z.ltb_lt h2 64) Hh2).
  - destruct (Z.leb (Z.shiftl h1 h2) u64_max) eqn:Efit; simpl.
    + apply Z.leb_le in Efit. exists (Int64.shl n1 sh); split; [reflexivity |]. unfold Int64.shl.
      pose proof (z_shiftl_mono l1 (Int64.unsigned n1) h1 l2 (Int64.unsigned sh) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
      assert (Hs0 : 0 <= Z.shiftl l1 l2)
        by (rewrite Z.shiftl_mul_pow2 by lia; pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); nia).
      rewrite Int64.unsigned_repr by (unfold u64_max in *; change Int64.max_unsigned with 18446744073709551615; lia). lia.
    + exists (Int64.shl n1 sh); split; [reflexivity |].
      pose proof (Int64.unsigned_range (Int64.shl n1 sh)); unfold u64_max; change Int64.modulus with 18446744073709551616 in H; lia.
  - exists (Int64.shru n1 sh); split; [reflexivity |]. unfold Int64.shru.
    pose proof (z_shiftr_mono l1 (Int64.unsigned n1) h1 l2 (Int64.unsigned sh) h2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hs1 Hs2].
    assert (Hs0 : 0 <= Z.shiftr l1 h2)
      by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia]).
    assert (Hsm : Z.shiftr h1 l2 <= u64_max).
    { rewrite Z.shiftr_div_pow2 by lia. apply Z.le_trans with (m := h1 / 1);
      [apply Z.div_le_compat_l; [lia | split; [lia | pose proof (Z.pow_pos_nonneg 2 l2 ltac:(lia) ltac:(lia)); lia]] | rewrite Z.div_1_r; lia]. }
    rewrite Int64.unsigned_repr by (unfold u64_max in *; change Int64.max_unsigned with 18446744073709551615; lia). lia.
Qed.

Lemma abs_eval_cast_homog_matches : forall t1 tc av1,
  (tc = BTint BI32 BSigned false \/ tc = BTint BI32 BUnsigned false \/
   tc = BTlong BSigned false \/ tc = BTlong BUnsigned false) ->
  av_matches_btype t1 av1 ->
  av_matches_btype tc (if btype_eqb t1 tc then av1 else abs_eval_cast t1 tc av1).
Proof.
  intros t1 tc av1 Htc Hm1.
  destruct (btype_eqb t1 tc) eqn:Eeq.
  - apply btype_eqb_eq in Eeq; subst; exact Hm1.
  - unfold abs_eval_cast, abs_eval_float_to_int; cbv zeta.
    destruct av1; try exact I;
    destruct Htc as [->|[->|[->| ->]]];
    destruct t1 as [|? sg1 v1|sg1 v1|f1 v1|? v1| | | |]; try (destruct sg1, v1); try (destruct f1, v1); try (destruct v1);
    cbv [int_bounds_of_btype]; cbv iota; try exact I;
    repeat match goal with
    | |- context [match f_fin_to_int_bounds ?a ?b ?c ?d with _ => _ end] =>
        destruct (f_fin_to_int_bounds a b c d) as [[? ?]|]; cbv iota; try exact I
    | |- context [if ?c then _ else _] => destruct c; cbv iota; try exact I
    end.
Qed.

Theorem abs_eval_shift_sound : forall cenv op t1 t2 ty av1 av2 v1 v2 v m mb bs,
  is_shift_binop op = true ->
  shift_lhs_btype t1 = Some ty ->
  is_int_btype t2 = true ->
  av_matches_btype t1 av1 ->
  av_matches_btype t2 av2 ->
  (btype_eqb t1 ty || abs_cast_ub_free t1 ty av1) = true ->
  let av1' := if btype_eqb t1 ty then av1 else abs_eval_cast t1 ty av1 in
  abs_shift_ub_free op av1' av2 = true ->
  gamma_val mb bs av1 v1 ->
  gamma_val mb bs av2 v2 ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    v1 (to_ctype t1) v2 (to_ctype t2) m = Some v ->
  gamma_val mb bs (abs_eval_shift op av1' av2) v.
Proof.
  intros cenv op t1 t2 ty av1 av2 v1 v2 v m mb bs Hsh Hsl Ht2 Hm1 Hm2 Hc1 av1' Hub Hg1 Hg2 Hsem.
  unfold av1' in *; clear av1'.
  assert (Hav2_nb : av2 <> AVBot) by (intro H; subst; exact Hg2).
  assert (Hv1_shape : match t1, v1 with BTint _ _ false, Vint _ => True | BTlong _ false, Vlong _ => True | _, _ => False end /\
                      gamma_val mb bs (if btype_eqb t1 ty then av1 else abs_eval_cast t1 ty av1) v1).
  { destruct av1 as [|l1 h1|l1 h1|l1 h1|l1 h1| | | | | | | | |]; simpl in Hm1, Hg1; try contradiction;
      try (destruct t1 as [| | | |? vf| | | |]; simpl in Hm1, Hsl; try contradiction; discriminate);
      try (destruct t1 as [| | |f1 vf| | | | |]; simpl in Hm1, Hsl; try contradiction; discriminate).
    - destruct t1 as [|sz1 sg1 v1f| | | | | | |]; simpl in Hm1; try contradiction;
        destruct sz1, sg1, v1f; simpl in Hsl, Hm1; try contradiction; try discriminate;
        injection Hsl as <-; destruct Hg1 as [n1 [-> Hn1]];
        (split; [exact I |
          cbn [btype_eqb bintsize_eqb bsignedness_eqb Bool.eqb andb orb] in *;
          first [ exists n1; split; [reflexivity | exact Hn1]
                | eapply abs_eval_cast_sound with (m := m); [exact Hc1 | exists n1; split; [reflexivity | exact Hn1] | eapply sem_cast_shift_lhs_id; [reflexivity | exact I]] ]]).
    - destruct t1 as [|sz1 sg1 v1f| | | | | | |]; simpl in Hm1; try contradiction;
        destruct sz1, sg1, v1f; simpl in Hsl, Hm1; try contradiction; try discriminate;
        injection Hsl as <-; destruct Hg1 as [n1 [-> Hn1]];
        (split; [exact I |
          cbn [btype_eqb bintsize_eqb bsignedness_eqb Bool.eqb andb orb] in *;
          first [ exists n1; split; [reflexivity | exact Hn1]
                | eapply abs_eval_cast_sound with (m := m); [exact Hc1 | exists n1; split; [reflexivity | exact Hn1] | eapply sem_cast_shift_lhs_id; [reflexivity | exact I]] ]]).
    - destruct t1 as [| |sg1 v1f| | | | | |]; simpl in Hm1; try contradiction;
        destruct sg1, v1f; simpl in Hsl, Hm1; try contradiction; try discriminate;
        injection Hsl as <-; destruct Hg1 as [n1 [-> Hn1]];
        (split; [exact I | simpl; exists n1; split; [reflexivity | exact Hn1]]).
    - destruct t1 as [| |sg1 v1f| | | | | |]; simpl in Hm1; try contradiction;
        destruct sg1, v1f; simpl in Hsl, Hm1; try contradiction; try discriminate;
        injection Hsl as <-; destruct Hg1 as [n1 [-> Hn1]];
        (split; [exact I | simpl; exists n1; split; [reflexivity | exact Hn1]]).
    - destruct t1 as [|sz1 sg1 v1f|sg1 v1f| | | | | |];
        try (destruct sz1, sg1, v1f); try (destruct sg1, v1f);
        simpl in Hsl; try discriminate; injection Hsl as <-;
        cbn [btype_eqb bintsize_eqb bsignedness_eqb Bool.eqb andb orb] in Hc1, Hub;
        try (simpl in Hc1; discriminate);
        unfold abs_shift_ub_free in Hub;
        destruct (av_shift_amt av2) as [[? ?]|];
        (destruct av2; [simpl in Hg2; contradiction | discriminate ..]). }
  destruct Hv1_shape as [Hv1s Hg1'].
  assert (Hty_hom : ty = BTint BI32 BSigned false \/ ty = BTint BI32 BUnsigned false \/
                    ty = BTlong BSigned false \/ ty = BTlong BUnsigned false).
  { destruct t1 as [|sz0 sg0 vf|sg0 vf| | | | | |]; try (destruct sz0, sg0, vf); try (destruct sg0, vf);
      simpl in Hsl; try discriminate; injection Hsl as <-; auto. }
  assert (Hm1' : av_matches_btype ty (if btype_eqb t1 ty then av1 else abs_eval_cast t1 ty av1))
    by (apply abs_eval_cast_homog_matches; assumption).
  set (av1' := if btype_eqb t1 ty then av1 else abs_eval_cast t1 ty av1) in *.
  destruct (av_shift_amt av2) as [[l2 h2]|] eqn:Hsa;
    [| unfold abs_shift_ub_free in Hub; rewrite Hsa in Hub;
       destruct av1'; destruct av2; simpl in Hg1', Hg2, Hub; try contradiction; discriminate].
  destruct av1' as [|l1 h1|l1 h1|l1 h1|l1 h1| | | | | | | | |]; simpl in Hg1'; try contradiction;
    (destruct av2; [simpl in Hg2; contradiction | ..]);
    try (simpl in Hsa; discriminate);
    unfold abs_shift_ub_free in Hub; rewrite Hsa in Hub; try discriminate;
    unfold abs_eval_shift; rewrite Hsa.
  all: destruct Hg1' as [n1 [-> Hn1]].
  all: assert (Ht1_ok : match t1 with BTint _ _ false => True | BTlong _ false => True | _ => False end)
         by (destruct t1 as [|sz0 sg0 vf|sg0 vf| | | | | |]; try (destruct sz0, sg0, vf); try (destruct sg0, vf); simpl in Hsl; try discriminate; exact I).
  all: destruct t2 as [|sz2 sg2 v2f|sg2 v2f| | | | | |]; simpl in Ht2; try discriminate; destruct v2f; try discriminate;
       [ destruct (shift_amt_bounds_int (BTint sz2 sg2 false) _ l2 h2 v2 mb bs (ex_intro _ sz2 (ex_intro _ sg2 eq_refl)) Hm2 Hsa Hg2) as [n2 [-> [Hl2h Hn2]]]
       | destruct (shift_amt_bounds_long (BTlong sg2 false) _ l2 h2 v2 mb bs (ex_intro _ sg2 eq_refl) Hm2 Hsa Hg2) as [n2 [-> [Hl2h Hn2]]] ].
  all: destruct op; try discriminate;
       cbn [to_clight_binop] in Hsem;
       destruct t1 as [|sz1 sg1 v1f|sg1 v1f| | | | | |]; try contradiction;
       try (destruct sz1, sg1, v1f; simpl in Hsl; try discriminate; injection Hsl as <-; simpl in Hv1s, Hm1'; try contradiction);
       try (destruct sg1, v1f; simpl in Hsl; try discriminate; injection Hsl as <-; simpl in Hv1s, Hm1'; try contradiction);
       try (destruct sz2);
       cbn [to_ctype to_intsize to_signedness to_attr] in Hsem;
       unfold Cop.sem_binary_operation, Cop.sem_shl, Cop.sem_shr, Cop.sem_shift, Cop.classify_shift,
              Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes in Hsem;
       cbv beta iota in Hsem;
       repeat match goal with
       | H : (if ?c then _ else None) = Some _ |- _ => destruct c; [injection H as <- | discriminate]
       end;
       repeat rewrite andb_true_iff in Hub;
       repeat match goal with H : _ /\ _ |- _ => destruct H end;
       repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end;
       repeat match goal with H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H end;
       repeat match goal with
       | |- context [if Z.leb ?a ?b then _ else _] =>
           replace (Z.leb a b) with true by (symmetry; apply Z.leb_le; lia)
       | |- context [if (0 <=? ?a) && (?a <=? ?b) && (?b <=? ?m) then _ else _] =>
           replace ((0 <=? a) && (a <=? b) && (b <=? m)) with true
             by (symmetry; rewrite !andb_true_iff, !Z.leb_le; unfold u32_max, u64_max in *; lia)
       end;
       try (apply (shift_i32s_result_sound BShl n1 l1 h1 n2 l2 h2 mb bs); lia);
       try (apply (shift_i32s_result_sound BShr n1 l1 h1 n2 l2 h2 mb bs); lia);
       try (apply (shift_i32s_result_sound BShl n1 l1 h1 (Int64.loword n2) l2 h2 mb bs);
            [lia | unfold Int64.loword; rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); lia | lia]);
       try (apply (shift_i32s_result_sound BShr n1 l1 h1 (Int64.loword n2) l2 h2 mb bs);
            [lia | unfold Int64.loword; rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); lia | lia]);
       try (apply (shift_u32_result_sound BShl n1 l1 h1 n2 l2 h2 mb bs); auto; lia);
       try (apply (shift_u32_result_sound BShr n1 l1 h1 n2 l2 h2 mb bs); auto; lia);
       try (apply (shift_u32_result_sound BShl n1 l1 h1 (Int64.loword n2) l2 h2 mb bs);
            [lia | unfold Int64.loword; rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); lia | left; reflexivity]);
       try (apply (shift_u32_result_sound BShr n1 l1 h1 (Int64.loword n2) l2 h2 mb bs);
            [lia | unfold Int64.loword; rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); lia | right; reflexivity]);
       try (apply (shift_i64s_result_sound BShl n1 l1 h1 n2 l2 h2 mb bs); lia);
       try (apply (shift_i64s_result_sound BShr n1 l1 h1 n2 l2 h2 mb bs); lia);
       try (apply (shift_i64s_result_sound BShl n1 l1 h1 (Int64.repr (Int.unsigned n2)) l2 h2 mb bs);
            [lia | rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia); lia | lia]);
       try (apply (shift_i64s_result_sound BShr n1 l1 h1 (Int64.repr (Int.unsigned n2)) l2 h2 mb bs);
            [lia | rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia); lia | lia]);
       try (apply (shift_u64_result_sound BShl n1 l1 h1 n2 l2 h2 mb bs); auto; lia);
       try (apply (shift_u64_result_sound BShr n1 l1 h1 n2 l2 h2 mb bs); auto; lia);
       try (apply (shift_u64_result_sound BShl n1 l1 h1 (Int64.repr (Int.unsigned n2)) l2 h2 mb bs);
            [lia | rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia); lia | left; reflexivity]);
       try (apply (shift_u64_result_sound BShr n1 l1 h1 (Int64.repr (Int.unsigned n2)) l2 h2 mb bs);
            [lia | rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia); lia | right; reflexivity]).
Qed.

(* ========================================================================= *)
(* 3. Mixed-width / mixed-signedness Cop.sem_binarith reduction              *)
(* ========================================================================= *)

Lemma binarith_btype_classify : forall t1 t2 tc,
  binarith_btype t1 t2 = Some tc ->
  Cop.binarith_type (Cop.classify_binarith (to_ctype t1) (to_ctype t2)) = to_ctype tc /\
  Cop.classify_binarith (to_ctype tc) (to_ctype tc) = Cop.classify_binarith (to_ctype t1) (to_ctype t2) /\
  (tc = BTint BI32 BSigned false \/ tc = BTint BI32 BUnsigned false \/
   tc = BTlong BSigned false \/ tc = BTlong BUnsigned false).
Proof.
  intros t1 t2 tc Hb.
  destruct t1 as [|sz1 sg1 v1|sg1 v1| | | | | |];
    destruct t2 as [|sz2 sg2 v2|sg2 v2| | | | | |];
    try (destruct sz1, sg1, v1); try (destruct sg1, v1);
    try (destruct sz2, sg2, v2); try (destruct sg2, v2);
    simpl in Hb; try discriminate; injection Hb as <-;
    repeat split; try reflexivity; auto.
Qed.

Lemma sem_cast_homog_id : forall tc v m,
  (tc = BTint BI32 BSigned false \/ tc = BTint BI32 BUnsigned false \/
   tc = BTlong BSigned false \/ tc = BTlong BUnsigned false) ->
  (match tc, v with
   | BTint BI32 _ false, Vint _ => True
   | BTlong _ false, (Vlong _ | Vptr _ _) => True
   | _, _ => False
   end) ->
  Cop.sem_cast v (to_ctype tc) (to_ctype tc) m = Some v.
Proof.
  intros tc v m Htc Hv.
  destruct Htc as [-> | [-> | [-> | ->]]]; destruct v; try contradiction;
    unfold Cop.sem_cast, Cop.classify_cast; simpl; reflexivity.
Qed.

Lemma sem_cast_int_result_shape : forall t1 tc v1 v1' m,
  is_int_btype t1 = true ->
  (tc = BTint BI32 BSigned false \/ tc = BTint BI32 BUnsigned false \/
   tc = BTlong BSigned false \/ tc = BTlong BUnsigned false) ->
  Cop.sem_cast v1 (to_ctype t1) (to_ctype tc) m = Some v1' ->
  match tc, v1' with
  | BTint BI32 _ false, Vint _ => True
  | BTlong _ false, (Vlong _ | Vptr _ _) => True
  | _, _ => False
  end.
Proof.
  intros t1 tc v1 v1' m Ht1 Htc Hc.
  destruct t1 as [|sz1 sg1 vf1|sg1 vf1| | | | | |]; simpl in Ht1; try discriminate;
    destruct vf1; try discriminate;
    destruct Htc as [-> | [-> | [-> | ->]]];
    unfold Cop.sem_cast, Cop.classify_cast in Hc;
    try (destruct sz1, sg1); try (destruct sg1);
    cbn [to_ctype to_intsize to_signedness to_attr] in Hc;
    change Archi.ptr64 with true in Hc; cbv beta iota in Hc;
    destruct v1; try discriminate; injection Hc as <-; exact I.
Qed.

Lemma binarith_btype_int_args : forall t1 t2 tc,
  binarith_btype t1 t2 = Some tc ->
  is_int_btype t1 = true /\ is_int_btype t2 = true.
Proof.
  intros t1 t2 tc Hb.
  destruct t1 as [|sz1 sg1 v1|sg1 v1| | | | | |];
    destruct t2 as [|sz2 sg2 v2|sg2 v2| | | | | |];
    try (destruct sz1, sg1, v1); try (destruct sg1, v1);
    try (destruct sz2, sg2, v2); try (destruct sg2, v2);
    simpl in Hb; try discriminate;
    split; reflexivity.
Qed.

Lemma sem_binarith_generic_reduce : forall f_i f_l f_f f_s t1 t2 tc v1 v2 v m,
  binarith_btype t1 t2 = Some tc ->
  Cop.sem_binarith f_i f_l f_f f_s v1 (to_ctype t1) v2 (to_ctype t2) m = Some v ->
  exists v1' v2',
    Cop.sem_cast v1 (to_ctype t1) (to_ctype tc) m = Some v1' /\
    Cop.sem_cast v2 (to_ctype t2) (to_ctype tc) m = Some v2' /\
    Cop.sem_binarith f_i f_l f_f f_s v1' (to_ctype tc) v2' (to_ctype tc) m = Some v.
Proof.
  intros f_i f_l f_f f_s t1 t2 tc v1 v2 v m Hb Hsem.
  pose proof (binarith_btype_classify t1 t2 tc Hb) as [Hbt [Hcl Htc]].
  pose proof (binarith_btype_int_args t1 t2 tc Hb) as [Hi1 Hi2].
  unfold Cop.sem_binarith in Hsem.
  rewrite Hbt in Hsem.
  destruct (Cop.sem_cast v1 (to_ctype t1) (to_ctype tc) m) as [v1'|] eqn:Hc1; [|discriminate].
  destruct (Cop.sem_cast v2 (to_ctype t2) (to_ctype tc) m) as [v2'|] eqn:Hc2; [|discriminate].
  exists v1', v2'. split; [reflexivity | split; [reflexivity |]].
  unfold Cop.sem_binarith. rewrite Hcl, Hbt.
  pose proof (sem_cast_int_result_shape t1 tc v1 v1' m Hi1 Htc Hc1) as Hs1.
  pose proof (sem_cast_int_result_shape t2 tc v2 v2' m Hi2 Htc Hc2) as Hs2.
  rewrite (sem_cast_homog_id tc v1' m Htc Hs1).
  rewrite (sem_cast_homog_id tc v2' m Htc Hs2).
  exact Hsem.
Qed.

Theorem sem_binarith_reduce_homog : forall cenv op t1 t2 tc v1 v2 v m,
  is_shift_binop op = false ->
  binarith_btype t1 t2 = Some tc ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    v1 (to_ctype t1) v2 (to_ctype t2) m = Some v ->
  exists v1' v2',
    Cop.sem_cast v1 (to_ctype t1) (to_ctype tc) m = Some v1' /\
    Cop.sem_cast v2 (to_ctype t2) (to_ctype tc) m = Some v2' /\
    Cop.sem_binary_operation cenv (to_clight_binop op)
      v1' (to_ctype tc) v2' (to_ctype tc) m = Some v.
Proof.
  intros cenv op t1 t2 tc v1 v2 v m Hns Hb Hsem.
  pose proof (binarith_btype_int_args t1 t2 tc Hb) as [Hi1 Hi2].
  pose proof (binarith_btype_classify t1 t2 tc Hb) as [_ [_ Htc]].
  assert (Hadd : Cop.classify_add (to_ctype t1) (to_ctype t2) = Cop.add_default /\
                 Cop.classify_add (to_ctype tc) (to_ctype tc) = Cop.add_default).
  { split;
    [ destruct t1 as [|sz1 sg1 vf1|sg1 vf1| | | | | |]; simpl in Hi1; try discriminate; destruct vf1; try discriminate;
      destruct t2 as [|sz2 sg2 vf2|sg2 vf2| | | | | |]; simpl in Hi2; try discriminate; destruct vf2; try discriminate;
      unfold Cop.classify_add, Ctypes.typeconv; simpl;
      try (destruct sz1, sg1); try (destruct sz2, sg2); try (destruct sg1); try (destruct sg2); reflexivity
    | destruct Htc as [->|[->|[->| ->]]]; reflexivity ]. }
  assert (Hsub : Cop.classify_sub (to_ctype t1) (to_ctype t2) = Cop.sub_default /\
                 Cop.classify_sub (to_ctype tc) (to_ctype tc) = Cop.sub_default).
  { split;
    [ destruct t1 as [|sz1 sg1 vf1|sg1 vf1| | | | | |]; simpl in Hi1; try discriminate; destruct vf1; try discriminate;
      destruct t2 as [|sz2 sg2 vf2|sg2 vf2| | | | | |]; simpl in Hi2; try discriminate; destruct vf2; try discriminate;
      unfold Cop.classify_sub, Ctypes.typeconv; simpl;
      try (destruct sz1, sg1); try (destruct sz2, sg2); try (destruct sg1); try (destruct sg2); reflexivity
    | destruct Htc as [->|[->|[->| ->]]]; reflexivity ]. }
  assert (Hcmp : Cop.classify_cmp (to_ctype t1) (to_ctype t2) = Cop.cmp_default /\
                 Cop.classify_cmp (to_ctype tc) (to_ctype tc) = Cop.cmp_default).
  { split;
    [ destruct t1 as [|sz1 sg1 vf1|sg1 vf1| | | | | |]; simpl in Hi1; try discriminate; destruct vf1; try discriminate;
      destruct t2 as [|sz2 sg2 vf2|sg2 vf2| | | | | |]; simpl in Hi2; try discriminate; destruct vf2; try discriminate;
      unfold Cop.classify_cmp, Ctypes.typeconv; simpl;
      try (destruct sz1, sg1); try (destruct sz2, sg2); try (destruct sg1); try (destruct sg2); reflexivity
    | destruct Htc as [->|[->|[->| ->]]]; reflexivity ]. }
  destruct op; try discriminate;
    unfold Cop.sem_binary_operation, to_clight_binop in *;
    unfold Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod,
      Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_cmp in *;
    rewrite ?(proj1 Hadd), ?(proj2 Hadd), ?(proj1 Hsub), ?(proj2 Hsub), ?(proj1 Hcmp), ?(proj2 Hcmp) in *;
    eapply sem_binarith_generic_reduce; eassumption.
Qed.

(* ========================================================================= *)
(* 4. Unified soundness of abs_eval_int_binop                                *)
(* ========================================================================= *)

Lemma abs_eval_homog_binop_sound : forall cenv op tc av1 av2 v1 v2 v m mb bs,
  is_shift_binop op = false ->
  (tc = BTint BI32 BSigned false \/ tc = BTint BI32 BUnsigned false \/
   tc = BTlong BSigned false \/ tc = BTlong BUnsigned false) ->
  av_matches_btype tc av1 ->
  av_matches_btype tc av2 ->
  abs_binop_ub_free op av1 av2 = true ->
  gamma_val mb bs av1 v1 ->
  gamma_val mb bs av2 v2 ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    v1 (to_ctype tc) v2 (to_ctype tc) m = Some v ->
  gamma_val mb bs (abs_eval_binop op av1 av2) v.
Proof.
  intros cenv op tc av1 av2 v1 v2 v m mb bs Hns Htc Hm1 Hm2 Hbo Hg1 Hg2 Hsem.
  unfold abs_binop_ub_free in Hbo; rewrite Hns in Hbo.
  destruct Htc as [->|[->|[->| ->]]];
    destruct av1; destruct av2;
    simpl in Hm1, Hm2, Hbo, Hg1, Hg2; try contradiction; try discriminate.
  - eapply abs_eval_binop_i32s_wrap; eauto.
  - eapply abs_eval_binop_u32_wrap; eauto.
  - eapply abs_eval_binop_i64s_wrap; eauto.
  - eapply abs_eval_binop_u64_wrap; eauto.
Qed.

Lemma gamma_cast_or_id : forall t tc av v v' m mb bs,
  (tc = BTint BI32 BSigned false \/ tc = BTint BI32 BUnsigned false \/
   tc = BTlong BSigned false \/ tc = BTlong BUnsigned false) ->
  av_matches_btype t av ->
  (btype_eqb t tc || abs_cast_ub_free t tc av) = true ->
  gamma_val mb bs av v ->
  Cop.sem_cast v (to_ctype t) (to_ctype tc) m = Some v' ->
  gamma_val mb bs (if btype_eqb t tc then av else abs_eval_cast t tc av) v'.
Proof.
  intros t tc av v v' m mb bs Htc Hm Hc Hg Hsc.
  destruct (btype_eqb t tc) eqn:Ee.
  - apply btype_eqb_eq in Ee; subst t.
    destruct Htc as [->|[->|[->| ->]]];
      destruct av; simpl in Hm, Hg; try contradiction; try exact I;
      destruct Hg as [n [-> Hn]];
      unfold Cop.sem_cast, Cop.classify_cast in Hsc; simpl in Hsc;
      injection Hsc as <-; (exists n; split; [reflexivity | exact Hn]).
  - simpl in Hc. eapply abs_eval_cast_sound; eauto.
Qed.

Theorem abs_eval_int_binop_sound : forall cenv op t1 t2 ty av1 av2 v1 v2 v m mb bs,
  (ty = BTint BI32 BSigned false \/ ty = BTint BI32 BUnsigned false \/
   ty = BTlong BSigned false \/ ty = BTlong BUnsigned false \/
   ty = BTfloat BF64 false \/ ty = BTfloat BF32 false) ->
  av_matches_btype t1 av1 ->
  av_matches_btype t2 av2 ->
  abs_int_binop_ub_free op t1 t2 ty av1 av2 = true ->
  gamma_val mb bs av1 v1 ->
  gamma_val mb bs av2 v2 ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    v1 (to_ctype t1) v2 (to_ctype t2) m = Some v ->
  gamma_val mb bs (abs_eval_int_binop op t1 t2 ty av1 av2) v.
Proof.
  intros cenv op t1 t2 ty av1 av2 v1 v2 v m mb bs Hty Hm1 Hm2 Hub Hg1 Hg2 Hsem.
  unfold abs_int_binop_ub_free in Hub; unfold abs_eval_int_binop.
  destruct (is_cmp_binop op) eqn:Ecmp.
  - assert (Hns : is_shift_binop op = false) by (destruct op; simpl in *; try discriminate; reflexivity).
    destruct ty as [|sz sg vol| | | | | | |]; try discriminate.
    destruct sz, sg, vol; try discriminate.
    destruct (binarith_btype t1 t2) as [tc|] eqn:Hba.
    + cbv zeta in Hub. repeat rewrite andb_true_iff in Hub; destruct Hub as [[Hc1 Hc2] Hbo].
      pose proof (binarith_btype_classify t1 t2 tc Hba) as [_ [_ Htc]].
      destruct (sem_binarith_reduce_homog cenv op t1 t2 tc v1 v2 v m Hns Hba Hsem) as [v1' [v2' [Hsc1 [Hsc2 Hsem']]]].
      eapply abs_eval_homog_binop_sound; [exact Hns | exact Htc | | | exact Hbo | | | exact Hsem'].
      * apply abs_eval_cast_homog_matches; assumption.
      * apply abs_eval_cast_homog_matches; assumption.
      * eapply gamma_cast_or_id; eauto.
      * eapply gamma_cast_or_id; eauto.
    + (* Pointer BEq / BNe or Float32/Float64 comparison *)
      destruct t1 as [| | |f1 v1f|et1 v1f| | | |]; try (destruct op; discriminate).
      * destruct f1, v1f; try (destruct op; discriminate);
        destruct t2 as [| | |f2 v2f| | | | |]; try (destruct op; discriminate);
        destruct f2, v2f; try (destruct op; discriminate);
        destruct av1; destruct av2; simpl in Hm1, Hm2, Hg1, Hg2, Hub; try contradiction; try (destruct op; discriminate);
        repeat match goal with
        | H : exists f, _ = _ /\ _ |- _ => destruct H as [? [-> _]]
        | H : exists f, _ = _ |- _ => destruct H as [? ->]
        end;
        destruct op; try discriminate;
        cbn [to_ctype to_floatsize to_attr to_clight_binop] in Hsem;
        unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Cop.sem_binarith,
               Cop.classify_binarith, Cop.binarith_type, Cop.sem_cast, Cop.classify_cast,
               Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes in Hsem;
        cbv beta iota in Hsem; injection Hsem as <-;
        match goal with |- gamma_val _ _ _ (Val.of_bool ?b) =>
          destruct b; simpl; [exists Int.one | exists Int.zero];
          (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia])
        end.
      * destruct op; try discriminate;
        destruct v1f; try discriminate;
        destruct t2 as [| | | |et2 v2f| | | |]; try discriminate; destruct v2f; try discriminate;
        destruct av1; simpl in Hm1, Hg1; try contradiction;
        destruct av2; simpl in Hm2, Hg2; try contradiction;
        cbn [to_ctype to_clight_binop] in Hsem;
        unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.classify_cmp, Ctypes.typeconv,
               Ctypes.remove_attributes, Ctypes.change_attributes, Cop.cmp_ptr in Hsem;
        change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem;
        unfold option_map in Hsem;
        match goal with H : match ?x with Some _ => _ | None => _ end = Some _ |- _ => destruct x as [b|]; [injection H as <- | discriminate] end;
        (destruct b; simpl; [exists Int.one | exists Int.zero];
         (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia])).
  - destruct (is_shift_binop op) eqn:Esh.
    + destruct (shift_lhs_btype t1) as [lhs_ty|] eqn:Hsl; [|discriminate].
      cbv zeta in Hub. repeat rewrite andb_true_iff in Hub; destruct Hub as [[[Hteq Ht2] Hc1] Hsh].
      rewrite Hteq, Ht2; cbv [andb]; cbv iota.
      apply btype_eqb_eq in Hteq; subst lhs_ty.
      eapply abs_eval_shift_sound; eauto.
    + destruct (binarith_btype t1 t2) as [tc|] eqn:Hba.
      * cbv zeta in Hub. repeat rewrite andb_true_iff in Hub; destruct Hub as [[[Hteq Hc1] Hc2] Hbo].
        rewrite Hteq; cbv iota.
        apply btype_eqb_eq in Hteq; subst tc.
        pose proof (binarith_btype_classify t1 t2 ty Hba) as [_ [_ Htc]].
        destruct (sem_binarith_reduce_homog cenv op t1 t2 ty v1 v2 v m Esh Hba Hsem) as [v1' [v2' [Hsc1 [Hsc2 Hsem']]]].
        eapply abs_eval_homog_binop_sound; [exact Esh | exact Htc | | | exact Hbo | | | exact Hsem'].
        -- apply abs_eval_cast_homog_matches; assumption.
        -- apply abs_eval_cast_homog_matches; assumption.
        -- eapply gamma_cast_or_id; eauto.
        -- eapply gamma_cast_or_id; eauto.
      * (* Float32 / Float64 arithmetic: BAdd, BSub, BMul, BDiv *)
        destruct op; try discriminate;
        destruct t1 as [| | |f1 v1f| | | | |]; try discriminate; destruct f1, v1f; try discriminate;
        destruct t2 as [| | |f2 v2f| | | | |]; try discriminate; destruct f2, v2f; try discriminate;
        destruct ty as [| | |ft vf| | | | |]; try discriminate; destruct ft, vf; try discriminate;
        destruct av1 as [| | | | | | | | | |l1 h1| |l1 h1|]; simpl in Hm1, Hg1, Hub; try contradiction; try discriminate;
        destruct av2 as [| | | | | | | | | |l2 h2| |l2 h2|]; simpl in Hm2, Hg2, Hub; try contradiction; try discriminate;
        cbn [to_ctype to_floatsize to_attr to_clight_binop] in Hsem;
        unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div,
               Cop.classify_add, Cop.classify_sub, Cop.sem_binarith, Cop.classify_binarith,
               Cop.binarith_type, Cop.sem_cast, Cop.classify_cast,
               Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes in Hsem;
        (match goal with
         | H1 : exists f, v1 = Vsingle f /\ _, H2 : exists f, v2 = Vsingle f /\ _ |- _ =>
             destruct H1 as [fl1 [-> Hf1]]; destruct H2 as [fl2 [-> Hf2]];
             cbv beta iota in Hsem; injection Hsem as <-;
             destruct (f_fin_binop f32_fin_max _ l1 h1 l2 h2) as [[lo hi]|] eqn:Hfb;
             [ eexists; split; [reflexivity | eapply (f32_fin_binop_sound _ l1 h1 l2 h2 lo hi fl1 fl2 Hfb Hf1 Hf2)]
             | eexists; reflexivity ]
         | H1 : exists f, v1 = Vfloat f /\ _, H2 : exists f, v2 = Vfloat f /\ _ |- _ =>
             destruct H1 as [fl1 [-> Hf1]]; destruct H2 as [fl2 [-> Hf2]];
             cbv beta iota in Hsem; injection Hsem as <-;
             destruct (f_fin_binop f64_fin_max _ l1 h1 l2 h2) as [[lo hi]|] eqn:Hfb;
             [ eexists; split; [reflexivity | eapply (f64_fin_binop_sound _ l1 h1 l2 h2 lo hi fl1 fl2 Hfb Hf1 Hf2)]
             | eexists; reflexivity ]
         | _ =>
             repeat match goal with
             | H : exists f, _ = _ /\ _ |- _ => destruct H as [? [-> _]]
             | H : exists f, _ = _ |- _ => destruct H as [? ->]
             end;
             cbv beta iota in Hsem; injection Hsem as <-; eexists; reflexivity
         end).
Qed.
