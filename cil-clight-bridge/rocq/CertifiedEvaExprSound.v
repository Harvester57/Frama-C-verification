(** * CertifiedEvaExprSound: Direct CompCert 3.18 `Clight.eval_expr` soundness
      proofs for pointer arithmetic and full multi-width C99 expressions. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaFloat CertifiedEvaDomain CertifiedEvaBinopSound CertifiedEvaShiftSound.

Import ListNotations.
Open Scope Z_scope.

(* Unary integer negation / bitwise-not helper lemmas *)

Lemma int_signed_neg_exact : forall n,
  Int.min_signed < Int.signed n ->
  Int.signed (Int.neg n) = - Int.signed n.
Proof.
  intros n H.
  assert (Heq : Int.neg n = Int.repr (- Int.signed n)).
  { unfold Int.neg. apply Int.eqm_samerepr.
    apply Int.eqm_neg. apply Int.eqm_sym. apply Int.eqm_signed_unsigned. }
  rewrite Heq.
  pose proof (Int.signed_range n) as [Hlo Hhi].
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *.
  rewrite Int.signed_repr; [reflexivity |].
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *. lia.
Qed.

Lemma int_not_signed_exact : forall n,
  Int.signed (Int.not n) = - Int.signed n - 1.
Proof.
  intro n.
  assert (Heq : Int.not n = Int.repr (- Int.signed n - 1)).
  { apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_not by exact Hi.
    rewrite <- (Int.repr_signed n) at 1.
    rewrite !Int.testbit_repr by exact Hi.
    rewrite <- Z.lnot_spec by lia. unfold Z.lnot. f_equal; lia. }
  rewrite Heq.
  pose proof (Int.signed_range n) as [Hlo Hhi].
  rewrite Int.signed_repr; [reflexivity |].
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *.
  lia.
Qed.

Lemma int_not_unsigned_exact : forall n,
  Int.unsigned (Int.not n) = u32_max - Int.unsigned n.
Proof.
  intro n.
  assert (Heq : Int.not n = Int.repr (u32_max - Int.unsigned n)).
  { apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_not by exact Hi.
    rewrite Int.testbit_repr by exact Hi.
    replace (u32_max - Int.unsigned n) with (Z.lnot (Int.unsigned n) + Int.modulus)
      by (unfold Z.lnot, u32_max; change Int.modulus with 4294967296; lia).
    assert (Hmod : (Z.lnot (Int.unsigned n) + Int.modulus) mod 2 ^ Int.zwordsize =
                   Z.lnot (Int.unsigned n) mod 2 ^ Int.zwordsize)
      by (change (2 ^ Int.zwordsize) with Int.modulus;
          replace (Z.lnot (Int.unsigned n) + Int.modulus) with (Z.lnot (Int.unsigned n) + 1 * Int.modulus) by lia;
          apply Z_mod_plus_full).
    pose proof (Z.testbit_mod_pow2 (Z.lnot (Int.unsigned n) + Int.modulus) Int.zwordsize i ltac:(lia)) as H1.
    pose proof (Z.testbit_mod_pow2 (Z.lnot (Int.unsigned n)) Int.zwordsize i ltac:(lia)) as H2.
    rewrite Hmod in H1. rewrite (proj2 (Z.ltb_lt i Int.zwordsize) (proj2 Hi)) in H1, H2.
    simpl in H1, H2. rewrite <- H1, H2. rewrite Z.lnot_spec by lia. reflexivity. }
  rewrite Heq.
  pose proof (Int.unsigned_range n) as [Hlo Hhi].
  change Int.modulus with 4294967296 in Hhi. unfold u32_max in *.
  rewrite Int.unsigned_repr; [reflexivity |].
  change Int.max_unsigned with 4294967295. lia.
Qed.

Lemma int64_signed_neg_exact : forall n,
  Int64.min_signed < Int64.signed n ->
  Int64.signed (Int64.neg n) = - Int64.signed n.
Proof.
  intros n H.
  assert (Heq : Int64.neg n = Int64.repr (- Int64.signed n)).
  { unfold Int64.neg. apply Int64.eqm_samerepr.
    apply Int64.eqm_neg. apply Int64.eqm_sym. apply Int64.eqm_signed_unsigned. }
  rewrite Heq.
  pose proof (Int64.signed_range n) as [Hlo Hhi].
  change Int64.min_signed with (-9223372036854775808) in *.
  change Int64.max_signed with 9223372036854775807 in *.
  rewrite Int64.signed_repr; [reflexivity |].
  change Int64.min_signed with (-9223372036854775808) in *.
  change Int64.max_signed with 9223372036854775807 in *. lia.
Qed.

Lemma int64_not_signed_exact : forall n,
  Int64.signed (Int64.not n) = - Int64.signed n - 1.
Proof.
  intro n.
  assert (Heq : Int64.not n = Int64.repr (- Int64.signed n - 1)).
  { apply Int64.same_bits_eq. intros i Hi.
    rewrite Int64.bits_not by exact Hi.
    rewrite <- (Int64.repr_signed n) at 1.
    rewrite !Int64.testbit_repr by exact Hi.
    rewrite <- Z.lnot_spec by lia. unfold Z.lnot. f_equal; lia. }
  rewrite Heq.
  pose proof (Int64.signed_range n) as [Hlo Hhi].
  rewrite Int64.signed_repr; [reflexivity |].
  change Int64.min_signed with (-9223372036854775808) in *.
  change Int64.max_signed with 9223372036854775807 in *.
  lia.
Qed.

Lemma int64_not_unsigned_exact : forall n,
  Int64.unsigned (Int64.not n) = u64_max - Int64.unsigned n.
Proof.
  intro n.
  assert (Heq : Int64.not n = Int64.repr (u64_max - Int64.unsigned n)).
  { apply Int64.same_bits_eq. intros i Hi.
    rewrite Int64.bits_not by exact Hi.
    rewrite Int64.testbit_repr by exact Hi.
    replace (u64_max - Int64.unsigned n) with (Z.lnot (Int64.unsigned n) + Int64.modulus)
      by (unfold Z.lnot, u64_max; change Int64.modulus with 18446744073709551616; lia).
    assert (Hmod : (Z.lnot (Int64.unsigned n) + Int64.modulus) mod 2 ^ Int64.zwordsize =
                   Z.lnot (Int64.unsigned n) mod 2 ^ Int64.zwordsize)
      by (change (2 ^ Int64.zwordsize) with Int64.modulus;
          replace (Z.lnot (Int64.unsigned n) + Int64.modulus) with (Z.lnot (Int64.unsigned n) + 1 * Int64.modulus) by lia;
          apply Z_mod_plus_full).
    pose proof (Z.testbit_mod_pow2 (Z.lnot (Int64.unsigned n) + Int64.modulus) Int64.zwordsize i ltac:(lia)) as H1.
    pose proof (Z.testbit_mod_pow2 (Z.lnot (Int64.unsigned n)) Int64.zwordsize i ltac:(lia)) as H2.
    rewrite Hmod in H1. rewrite (proj2 (Z.ltb_lt i Int64.zwordsize) (proj2 Hi)) in H1, H2.
    simpl in H1, H2. rewrite <- H1, H2. rewrite Z.lnot_spec by lia. reflexivity. }
  rewrite Heq.
  pose proof (Int64.unsigned_range n) as [Hlo Hhi].
  change Int64.modulus with 18446744073709551616 in Hhi. unfold u64_max in *.
  rewrite Int64.unsigned_repr; [reflexivity |].
  change Int64.max_unsigned with 18446744073709551615. lia.
Qed.

(* ========================================================================= *)
(* 4. Pointer arithmetic + full Clight.eval_expr soundness                   *)
(* ========================================================================= *)

Lemma ctype_sizeof_elem_eq : forall cenv et,
  0 < btype_elem_size et ->
  Ctypes.sizeof cenv (to_ctype et) = btype_elem_size et.
Proof.
  intros cenv et Hpos.
  destruct et; simpl in *; try lia;
    try (destruct sz; reflexivity);
    try (destruct fsz; reflexivity);
    try (change Archi.ptr64 with true; reflexivity).
Qed.

Lemma ptrofs_mul_eqm : forall esz x p,
  Ptrofs.eqm (Ptrofs.unsigned p) x ->
  Ptrofs.eqm (Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr esz) p)) (x * esz).
Proof.
  intros esz x p Hp. unfold Ptrofs.mul.
  eapply Ptrofs.eqm_trans; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr |].
  replace (x * esz) with (esz * x) by lia.
  apply Ptrofs.eqm_mult; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr | exact Hp].
Qed.

Lemma ptrofs_add_eqm_exact : forall ofs esz x p,
  Ptrofs.eqm (Ptrofs.unsigned p) x ->
  0 <= Ptrofs.unsigned ofs + x * esz <= u64_max ->
  Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr esz) p)) =
    Ptrofs.unsigned ofs + x * esz.
Proof.
  intros ofs esz x p Hp Hr. unfold u64_max in Hr.
  assert (Heq : Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr esz) p) =
                Ptrofs.repr (Ptrofs.unsigned ofs + x * esz)).
  { unfold Ptrofs.add. apply Ptrofs.eqm_samerepr.
    apply Ptrofs.eqm_add; [apply Ptrofs.eqm_refl | apply ptrofs_mul_eqm; exact Hp]. }
  rewrite Heq, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 18446744073709551615; lia).
  reflexivity.
Qed.

Lemma ptrofs_sub_eqm_exact : forall ofs esz x p,
  Ptrofs.eqm (Ptrofs.unsigned p) x ->
  0 <= Ptrofs.unsigned ofs - x * esz <= u64_max ->
  Ptrofs.unsigned (Ptrofs.sub ofs (Ptrofs.mul (Ptrofs.repr esz) p)) =
    Ptrofs.unsigned ofs - x * esz.
Proof.
  intros ofs esz x p Hp Hr. unfold u64_max in Hr.
  assert (Heq : Ptrofs.sub ofs (Ptrofs.mul (Ptrofs.repr esz) p) =
                Ptrofs.repr (Ptrofs.unsigned ofs - x * esz)).
  { unfold Ptrofs.sub. apply Ptrofs.eqm_samerepr.
    apply Ptrofs.eqm_sub; [apply Ptrofs.eqm_refl | apply ptrofs_mul_eqm; exact Hp]. }
  rewrite Heq, Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 18446744073709551615; lia).
  reflexivity.
Qed.

Lemma ptrofs_of_int64_eqm_signed : forall n,
  Ptrofs.eqm (Ptrofs.unsigned (Ptrofs.of_int64 n)) (Int64.signed n).
Proof.
  intro n. unfold Ptrofs.of_int64.
  eapply Ptrofs.eqm_trans; [apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr |].
  unfold Int64.signed. destruct (zlt (Int64.unsigned n) Int64.half_modulus).
  - apply Ptrofs.eqm_refl.
  - exists 1. change Int64.modulus with Ptrofs.modulus. lia.
Qed.

Lemma ptrofs_add_signed_exact : forall ofs esz n,
  0 <= Ptrofs.unsigned ofs + Int.signed n * esz <= u64_max ->
  Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr esz) (Ptrofs.of_ints n))) =
    Ptrofs.unsigned ofs + Int.signed n * esz.
Proof. intros; apply ptrofs_add_eqm_exact; [unfold Ptrofs.of_ints; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr | exact H]. Qed.

Lemma ptrofs_add_unsigned_exact : forall ofs esz n,
  0 <= Ptrofs.unsigned ofs + Int.unsigned n * esz <= u64_max ->
  Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr esz) (Ptrofs.of_intu n))) =
    Ptrofs.unsigned ofs + Int.unsigned n * esz.
Proof. intros; apply ptrofs_add_eqm_exact; [unfold Ptrofs.of_intu; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr | exact H]. Qed.

Lemma ptrofs_sub_signed_exact : forall ofs esz n,
  0 <= Ptrofs.unsigned ofs - Int.signed n * esz <= u64_max ->
  Ptrofs.unsigned (Ptrofs.sub ofs (Ptrofs.mul (Ptrofs.repr esz) (Ptrofs.of_ints n))) =
    Ptrofs.unsigned ofs - Int.signed n * esz.
Proof. intros; apply ptrofs_sub_eqm_exact; [unfold Ptrofs.of_ints; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr | exact H]. Qed.

Lemma ptrofs_sub_unsigned_exact : forall ofs esz n,
  0 <= Ptrofs.unsigned ofs - Int.unsigned n * esz <= u64_max ->
  Ptrofs.unsigned (Ptrofs.sub ofs (Ptrofs.mul (Ptrofs.repr esz) (Ptrofs.of_intu n))) =
    Ptrofs.unsigned ofs - Int.unsigned n * esz.
Proof. intros; apply ptrofs_sub_eqm_exact; [unfold Ptrofs.of_intu; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr | exact H]. Qed.

Lemma ptrofs_add_i64_exact : forall ofs esz n,
  0 <= Ptrofs.unsigned ofs + Int64.signed n * esz <= u64_max ->
  Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr esz) (Ptrofs.of_int64 n))) =
    Ptrofs.unsigned ofs + Int64.signed n * esz.
Proof. intros; apply ptrofs_add_eqm_exact; [apply ptrofs_of_int64_eqm_signed | exact H]. Qed.

Lemma ptrofs_add_u64_exact : forall ofs esz n,
  0 <= Ptrofs.unsigned ofs + Int64.unsigned n * esz <= u64_max ->
  Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.mul (Ptrofs.repr esz) (Ptrofs.of_int64 n))) =
    Ptrofs.unsigned ofs + Int64.unsigned n * esz.
Proof. intros; apply ptrofs_add_eqm_exact; [unfold Ptrofs.of_int64; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr | exact H]. Qed.

Lemma ptrofs_sub_i64_exact : forall ofs esz n,
  0 <= Ptrofs.unsigned ofs - Int64.signed n * esz <= u64_max ->
  Ptrofs.unsigned (Ptrofs.sub ofs (Ptrofs.mul (Ptrofs.repr esz) (Ptrofs.of_int64 n))) =
    Ptrofs.unsigned ofs - Int64.signed n * esz.
Proof. intros; apply ptrofs_sub_eqm_exact; [apply ptrofs_of_int64_eqm_signed | exact H]. Qed.

Lemma ptrofs_sub_u64_exact : forall ofs esz n,
  0 <= Ptrofs.unsigned ofs - Int64.unsigned n * esz <= u64_max ->
  Ptrofs.unsigned (Ptrofs.sub ofs (Ptrofs.mul (Ptrofs.repr esz) (Ptrofs.of_int64 n))) =
    Ptrofs.unsigned ofs - Int64.unsigned n * esz.
Proof. intros; apply ptrofs_sub_eqm_exact; [unfold Ptrofs.of_int64; apply Ptrofs.eqm_sym, Ptrofs.eqm_unsigned_repr | exact H]. Qed.

Lemma abs_eval_binop_itv_matches : forall op l1 h1 l2 h2,
  av_matches_btype (BTint BI32 BSigned false) (abs_eval_binop_itv op l1 h1 l2 h2).
Proof.
  intros op l1 h1 l2 h2. destruct op; simpl;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; exact I.
Qed.

Lemma abs_eval_binop_u32_matches : forall op l1 h1 l2 h2,
  av_matches_btype (if is_cmp_binop op then BTint BI32 BSigned false else BTint BI32 BUnsigned false)
                   (abs_eval_binop_u32 op l1 h1 l2 h2).
Proof.
  intros op l1 h1 l2 h2. destruct op; simpl;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; exact I.
Qed.

Lemma abs_eval_binop_i64_matches : forall op l1 h1 l2 h2,
  av_matches_btype (if is_cmp_binop op then BTint BI32 BSigned false else BTlong BSigned false)
                   (abs_eval_binop_i64 op l1 h1 l2 h2).
Proof.
  intros op l1 h1 l2 h2. destruct op; simpl;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; exact I.
Qed.

Lemma abs_eval_binop_u64_matches : forall op l1 h1 l2 h2,
  av_matches_btype (if is_cmp_binop op then BTint BI32 BSigned false else BTlong BUnsigned false)
                   (abs_eval_binop_u64 op l1 h1 l2 h2).
Proof.
  intros op l1 h1 l2 h2. destruct op; simpl;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; exact I.
Qed.

Lemma abs_eval_ptr_arith_matches : forall op et esz vp vi,
  av_matches_btype (BTpointer et false) (abs_eval_ptr_arith op esz vp vi).
Proof.
  intros op et esz vp vi.
  unfold abs_eval_ptr_arith.
  set (idx_opt := match vi with
                  | AVInt l2 h2 => if Z.leb l2 h2 then Some (l2, h2) else None
                  | AVUInt l2 h2 => if Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max then Some (l2, h2) else None
                  | AVI64 l2 h2 => if Z.leb l2 h2 then Some (l2, h2) else None
                  | AVU64 l2 h2 => if Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u64_max then Some (l2, h2) else None
                  | _ => None
                  end).
  destruct vp; try (destruct vi; exact I);
  destruct vi; try exact I;
  destruct idx_opt as [[l2 h2]|]; try exact I;
  match goal with
  | |- context [if ?b then match op with _ => _ end else AVTop] => destruct b; [|exact I]
  end;
  destruct op; try exact I;
  match goal with
  | |- context [if ?b then AVPtrBound _ _ _ _ else AVTop] => destruct b; exact I
  end.
Qed.

Lemma abs_eval_cast_matches : forall src_ty dst_ty av,
  av_matches_btype dst_ty (abs_eval_cast src_ty dst_ty av).
Proof.
  intros src_ty dst_ty av. unfold abs_eval_cast, abs_eval_float_to_int. cbv zeta.
  destruct av as [|lo hi|lo hi|lo hi|lo hi| | | | | |lo hi| |lo hi|]; cbv iota; try exact I;
    destruct src_ty as [|? sg v|sg v|fsz fvol|? pvol| | | |]; cbv iota; try exact I;
    try (destruct pvol; destruct dst_ty as [| | | |? dvol| | | |]; try (destruct dvol); cbv iota; exact I);
    try (destruct fsz, fvol; destruct dst_ty as [|dsz dsg dvol|dsg dvol|dfsz dvol| | | | |];
         try (destruct dsz, dsg, dvol); try (destruct dsg, dvol); try (destruct dfsz, dvol);
         cbv [int_bounds_of_btype]; cbv iota; try exact I;
         repeat match goal with
         | |- context [match f_fin_to_int_bounds ?a ?b ?c ?d with _ => _ end] =>
             destruct (f_fin_to_int_bounds a b c d) as [[? ?]|]; cbv iota; try exact I
         | |- context [if ?b then _ else _] => destruct b; cbv iota; try exact I
         end; exact I);
    destruct sg, v; cbv iota; try exact I;
    match goal with
    | |- context [if ?b then Some _ else None] => destruct b; cbv iota; try exact I
    end;
    destruct dst_ty as [|dsz dsg dvol|dsg dvol|dfsz dvol|? dvol| | | |]; cbv [int_bounds_of_btype]; cbv iota; try exact I;
    try (destruct dsz, dsg, dvol; cbv iota; try exact I;
         try (destruct (Z.eqb lo 0 && Z.eqb hi 0); try exact I; destruct (Z.ltb 0 lo || Z.ltb hi 0); exact I);
         match goal with |- context [if ?b then _ else _] => destruct b; exact I end);
    try (destruct dsg, dvol; cbv iota; try exact I;
         match goal with |- context [if ?b then _ else _] => destruct b; exact I end);
    try (destruct dfsz, dvol; cbv iota; try exact I;
         match goal with |- context [match int_to_f_fin_bounds ?m ?a ?b with _ => _ end] =>
           destruct (int_to_f_fin_bounds m a b) as [[? ?]|]; exact I end);
    destruct dvol; cbv iota; try exact I;
    destruct (Z.eqb lo 0 && Z.eqb hi 0); exact I.
Qed.

Lemma abs_eval_shift_matches : forall op ty v1 v2,
  (ty = BTint BI32 BSigned false \/ ty = BTint BI32 BUnsigned false \/
   ty = BTlong BSigned false \/ ty = BTlong BUnsigned false) ->
  av_matches_btype ty v1 ->
  is_shift_binop op = true ->
  av_matches_btype ty (abs_eval_shift op v1 v2).
Proof.
  intros op ty v1 v2 Hty Hm1 Hsh.
  unfold abs_eval_shift.
  destruct v1; destruct v2; simpl in Hm1; try contradiction; try exact I;
    destruct (av_shift_amt _) as [[l2 h2]|]; try exact I;
    destruct Hty as [->|[->|[->| ->]]]; simpl in Hm1; try contradiction; try exact I;
    destruct op; simpl in Hsh; try discriminate;
    match goal with |- context [if ?c then _ else AVTop] => destruct c; [|exact I] end;
    try apply abs_eval_binop_itv_matches;
    try (pose proof (abs_eval_binop_u32_matches BShl lo hi l2 h2) as H; exact H);
    try (pose proof (abs_eval_binop_u32_matches BShr lo hi l2 h2) as H; exact H);
    try (pose proof (abs_eval_binop_i64_matches BShl lo hi l2 h2) as H; exact H);
    try (pose proof (abs_eval_binop_i64_matches BShr lo hi l2 h2) as H; exact H);
    try (pose proof (abs_eval_binop_u64_matches BShl lo hi l2 h2) as H; exact H);
    try (pose proof (abs_eval_binop_u64_matches BShr lo hi l2 h2) as H; exact H).
Qed.

Lemma abs_eval_int_binop_matches : forall op t1 t2 ty v1 v2,
  (ty = BTint BI32 BSigned false \/ ty = BTint BI32 BUnsigned false \/
   ty = BTlong BSigned false \/ ty = BTlong BUnsigned false \/
   ty = BTfloat BF64 false \/ ty = BTfloat BF32 false) ->
  av_matches_btype t1 v1 ->
  av_matches_btype t2 v2 ->
  av_matches_btype ty (abs_eval_int_binop op t1 t2 ty v1 v2).
Proof.
  intros op t1 t2 ty v1 v2 Hty Hm1 Hm2.
  unfold abs_eval_int_binop.
  destruct (is_cmp_binop op) eqn:Ecmp.
  - assert (Hns : is_shift_binop op = false) by (destruct op; simpl in *; try discriminate; reflexivity).
    destruct ty as [|sz sg vol| | | | | | |]; try exact I.
    destruct sz, sg, vol; try exact I.
    destruct (binarith_btype t1 t2) as [tc|] eqn:Hba.
    + pose proof (binarith_btype_classify t1 t2 tc Hba) as [_ [_ Htc]].
      pose proof (abs_eval_cast_homog_matches t1 tc v1 Htc Hm1) as M1.
      pose proof (abs_eval_cast_homog_matches t2 tc v2 Htc Hm2) as M2.
      unfold abs_eval_binop; rewrite Hns.
      destruct (if btype_eqb t1 tc then v1 else abs_eval_cast t1 tc v1) as [|l1 h1|l1 h1|l1 h1|l1 h1| | | | | | | | |];
      destruct (if btype_eqb t2 tc then v2 else abs_eval_cast t2 tc v2) as [|l2 h2|l2 h2|l2 h2|l2 h2| | | | | | | | |];
      try exact I; destruct Htc as [->|[->|[->| ->]]]; simpl in M1, M2; try contradiction;
        match goal with |- context [if ?c then _ else AVTop] => destruct c; [|exact I] end.
      * apply abs_eval_binop_itv_matches.
      * pose proof (abs_eval_binop_u32_matches op l1 h1 l2 h2) as H; rewrite Ecmp in H; exact H.
      * pose proof (abs_eval_binop_i64_matches op l1 h1 l2 h2) as H; rewrite Ecmp in H; exact H.
      * pose proof (abs_eval_binop_u64_matches op l1 h1 l2 h2) as H; rewrite Ecmp in H; exact H.
    + destruct op; try exact I;
      destruct t1 as [| | |f1 v1f|? v1f| | | |]; try exact I;
      try (destruct f1, v1f; try exact I; destruct t2 as [| | |f2 v2f| | | | |]; try exact I; destruct f2, v2f; try exact I; destruct v1; destruct v2; exact I);
      destruct v1f; try exact I;
      destruct t2 as [| | | |? v2f| | | |]; try exact I; destruct v2f; try exact I;
      destruct v1; destruct v2; exact I.
  - destruct (is_shift_binop op) eqn:Esh.
    + destruct (shift_lhs_btype t1) as [lhs_ty|] eqn:Hsl; [|exact I].
      destruct (btype_eqb lhs_ty ty && is_int_btype t2) eqn:Eb; [|exact I].
      apply andb_true_iff in Eb; destruct Eb as [Heq _]; apply btype_eqb_eq in Heq; subst lhs_ty.
      assert (Hty_int : ty = BTint BI32 BSigned false \/ ty = BTint BI32 BUnsigned false \/
                        ty = BTlong BSigned false \/ ty = BTlong BUnsigned false).
      { destruct t1 as [|sz0 sg0 vf|sg0 vf| | | | | |]; try (destruct sz0, sg0, vf); try (destruct sg0, vf);
          simpl in Hsl; try discriminate; injection Hsl as <-; auto. }
      apply abs_eval_shift_matches; [exact Hty_int | apply abs_eval_cast_homog_matches; assumption | exact Esh].
    + destruct (binarith_btype t1 t2) as [tc|] eqn:Hba.
      * destruct (btype_eqb tc ty) eqn:Heq; [|exact I].
        apply btype_eqb_eq in Heq; subst tc.
        pose proof (binarith_btype_classify t1 t2 ty Hba) as [_ [_ Htc]].
        pose proof (abs_eval_cast_homog_matches t1 ty v1 Htc Hm1) as M1.
        pose proof (abs_eval_cast_homog_matches t2 ty v2 Htc Hm2) as M2.
        unfold abs_eval_binop; rewrite Esh.
        destruct (if btype_eqb t1 ty then v1 else abs_eval_cast t1 ty v1) as [|l1 h1|l1 h1|l1 h1|l1 h1| | | | | | | | |];
        destruct (if btype_eqb t2 ty then v2 else abs_eval_cast t2 ty v2) as [|l2 h2|l2 h2|l2 h2|l2 h2| | | | | | | | |];
        try exact I; destruct Htc as [->|[->|[->| ->]]]; simpl in M1, M2; try contradiction;
          match goal with |- context [if ?c then _ else AVTop] => destruct c; [|exact I] end.
        -- apply abs_eval_binop_itv_matches.
        -- pose proof (abs_eval_binop_u32_matches op l1 h1 l2 h2) as H; rewrite Ecmp in H; exact H.
        -- pose proof (abs_eval_binop_i64_matches op l1 h1 l2 h2) as H; rewrite Ecmp in H; exact H.
        -- pose proof (abs_eval_binop_u64_matches op l1 h1 l2 h2) as H; rewrite Ecmp in H; exact H.
      * destruct op; try exact I;
        destruct t1 as [| | |f1 v1f| | | | |]; try exact I; destruct f1, v1f; try exact I;
        destruct t2 as [| | |f2 v2f| | | | |]; try exact I; destruct f2, v2f; try exact I;
        destruct ty as [| | |ft vf| | | | |]; try exact I; destruct ft, vf; try exact I;
        destruct v1; destruct v2; try exact I;
        match goal with
        | |- context [match f_fin_binop ?m ?o ?a ?b ?c ?d with _ => _ end] =>
            destruct (f_fin_binop m o a b c d) as [[? ?]|]; exact I
        end.
Qed.

Lemma abs_expr_ub_free_matches_btype : forall ae e,
  abs_expr_ub_free ae e = true ->
  av_matches_btype (clight_typeof e) (abs_eval_expr ae e).
Proof.
  intros ae e. induction e; intro Hub; cbn [abs_expr_ub_free] in Hub; try discriminate;
    cbn [clight_typeof abs_eval_expr].
  - (* KEConstInt *)
    destruct ty as [|sz sg vol| | |et vol| | | |]; try discriminate;
      [ destruct sz, sg, vol; try discriminate; rewrite Hub; exact I
      | destruct vol; try discriminate; exact I ].
  - (* KEConstLong *)
    destruct ty as [| |sg vol| |et vol| | | |]; try discriminate;
      [ destruct sg, vol; try discriminate; rewrite Hub; exact I
      | destruct vol; try discriminate; rewrite Hub; exact I ].
  - (* KEConstFloat32 *)
    destruct ty as [| | |fsz vol| | | | |]; try discriminate.
    destruct fsz, vol; try discriminate.
    destruct (f32_bits_to_fin_bounds bits) as [[? ?]|]; exact I.
  - (* KEConstFloat64 *)
    destruct ty as [| | |fsz vol| | | | |]; try discriminate.
    destruct fsz, vol; try discriminate.
    destruct (f64_bits_to_fin_bounds bits) as [[? ?]|]; exact I.
  - (* KETemp *)
    destruct ty as [|sz sg vol|sg vol|fsz vol|et vol| | | |]; try discriminate.
    + destruct sz, sg, vol; try discriminate;
        apply andb_true_iff in Hub; destruct Hub as [Hp Hs]; rewrite Hp;
        destruct (ae_get ae tid); simpl in *; try exact I; discriminate.
    + destruct sg, vol; try discriminate;
        apply andb_true_iff in Hub; destruct Hub as [Hp Hs]; rewrite Hp;
        destruct (ae_get ae tid); simpl in *; try exact I; discriminate.
    + destruct fsz, vol; try discriminate;
        apply andb_true_iff in Hub; destruct Hub as [Hp Hs]; rewrite Hp;
        destruct (ae_get ae tid); simpl in *; try exact I; discriminate.
    + destruct vol; try discriminate;
        apply andb_true_iff in Hub; destruct Hub as [Hp Hs]; rewrite Hp;
        destruct (ae_get ae tid); simpl in *; try exact I; discriminate.
  - (* KEUnop *)
    destruct op; try discriminate;
    destruct ty as [|sz sg vol|sg vol|fsz vol| | | | |]; try discriminate;
    try (destruct sz, sg, vol; try discriminate);
    try (destruct sg, vol; try discriminate);
    try (destruct fsz, vol; try discriminate);
      destruct (abs_eval_expr ae e); try exact I;
      try (match goal with
           | |- context [if ?c then AVInt _ _ else _] => destruct c; exact I
           | |- context [if ?c then AVI64 _ _ else _] => destruct c; exact I
           | |- context [if ?c then AVUInt _ _ else if ?d then AVUInt _ _ else AVUInt _ _] =>
               destruct c; [exact I | destruct d; exact I]
           | |- context [if ?c then AVUInt _ _ else _] => destruct c; exact I
           | |- context [if ?c then AVU64 _ _ else _] => destruct c; exact I
           | |- context [if ?c then AVFloat64Fin _ _ else _] => destruct c; exact I
           | |- context [if ?c then AVFloat32Fin _ _ else _] => destruct c; exact I
           end).
  - (* KEBinop *)
    destruct ty as [|sz sg vol|sg vol|fsz vol|et vol| | | |]; try discriminate.
    + (* BTint *)
      destruct sz, sg, vol; try discriminate;
        repeat rewrite andb_true_iff in Hub; destruct Hub as [[Hu1 Hu2] _];
        apply abs_eval_int_binop_matches; auto.
    + (* BTlong *)
      destruct sg, vol; try discriminate;
        repeat rewrite andb_true_iff in Hub; destruct Hub as [[Hu1 Hu2] _];
        apply abs_eval_int_binop_matches; auto.
    + (* BTfloat *)
      destruct fsz, vol; try discriminate;
        repeat rewrite andb_true_iff in Hub; destruct Hub as [[Hu1 Hu2] _];
        apply abs_eval_int_binop_matches; auto 6.
    + (* BTpointer *)
      destruct vol; try discriminate.
      destruct (Z.ltb 0 (btype_elem_size et)); [apply abs_eval_ptr_arith_matches | exact I].
  - (* KECast *)
    apply abs_eval_cast_matches.
Qed.

Lemma z_div_add_mul : forall al ofs idx esz,
  0 < al -> (al | ofs) -> Z.modulo esz al = 0 ->
  (al | ofs + idx * esz) /\ (al | ofs - idx * esz).
Proof.
  intros al ofs idx esz Hal Hofs Hmod.
  assert (Hdiv_e : (al | esz)) by (apply Z.mod_divide; [lia | exact Hmod]).
  split.
  - apply Z.divide_add_r; [exact Hofs | apply Z.divide_mul_r; exact Hdiv_e].
  - apply Z.divide_sub_r; [exact Hofs | apply Z.divide_mul_r; exact Hdiv_e].
Qed.

Lemma mul_pos_bounds : forall l x h c,
  l <= x <= h -> 0 < c -> l * c <= x * c <= h * c.
Proof. intros; split; apply Z.mul_le_mono_pos_r; lia. Qed.

Lemma abs_eval_ptr_arith_sound : forall cenv op et ity vp vi avp avi v m mb bs,
  is_int_btype ity = true ->
  (match ity, avi with
   | BTint (BI8 | BI16 | BIBool) _ false, AVUInt _ h2 => h2 <= i32_max
   | _, _ => True
   end) ->
  av_matches_btype ity avi ->
  abs_ptr_arith_ub_free op (btype_elem_size et) avp avi = true ->
  gamma_val mb bs avp vp ->
  gamma_val mb bs avi vi ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    vp (to_ctype (BTpointer et false))
    vi (to_ctype ity) m = Some v ->
  (forall b, bs b <= u64_max) ->
  gamma_val mb bs (abs_eval_ptr_arith op (btype_elem_size et) avp avi) v.
Proof.
  intros cenv op et ity vp vi avp avi v m mb bs Hity Hsmall Hmt Hub Hgp Hgi Hsem Hbsmax.
  unfold abs_ptr_arith_ub_free in Hub.
  destruct (Z.ltb 0 (btype_elem_size et)) eqn:Hesz; [|discriminate].
  simpl in Hub. apply Z.ltb_lt in Hesz.
  pose proof (ctype_sizeof_elem_eq cenv et Hesz) as Hsz_eq.
  set (esz := btype_elem_size et) in *.
  destruct avp as [| | | | |bid ol oh sz|ol oh rem al| | | | | | |];
    destruct avi as [|l2 h2|l2 h2|l2 h2|l2 h2| | | | | | | | |];
    simpl in Hub, Hgp, Hgi; try contradiction; try discriminate;
    destruct ity as [|isz isg ivol|isg ivol| | | | | |]; simpl in Hity; try discriminate;
    try (destruct isz, isg, ivol; simpl in Hmt; try contradiction; try discriminate);
    try (destruct isg, ivol; simpl in Hmt; try contradiction; try discriminate);
    destruct op; repeat rewrite andb_false_r in Hub; try discriminate;
    repeat rewrite andb_true_iff in Hub;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat match goal with H : Z.leb _ _ = true |- _ => apply Z.leb_le in H end;
    repeat match goal with H : Z.ltb _ _ = true |- _ => apply Z.ltb_lt in H end;
    unfold abs_eval_ptr_arith;
    replace (Z.ltb 0 esz) with true by (symmetry; apply Z.ltb_lt; lia);
    repeat match goal with
    | |- context [if (0 <=? l2) && (l2 <=? h2) && (h2 <=? ?m) then Some _ else None] =>
        replace ((0 <=? l2) && (l2 <=? h2) && (h2 <=? m)) with true
          by (symmetry; rewrite !andb_true_iff, !Z.leb_le; unfold u32_max, u64_max in *; lia)
    | |- context [if l2 <=? h2 then Some _ else None] =>
        replace (l2 <=? h2) with true by (symmetry; apply Z.leb_le; lia)
    end;
    cbv beta iota zeta;
    repeat match goal with
    | |- context [Z.leb ?a ?b] =>
        replace (Z.leb a b) with true by (symmetry; apply Z.leb_le; unfold u32_max, i64_min, i64_max, u64_max in *; lia)
    | |- context [Z.ltb ?a ?b] =>
        replace (Z.ltb a b) with true by (symmetry; apply Z.ltb_lt; lia)
    end;
    cbv [andb]; cbv beta iota zeta; unfold gamma_val;
    destruct Hgi as [n [-> Hrn]];
    try (assert (Hsg_u : Int.signed n = Int.unsigned n)
           by (unfold Int.signed; destruct (zlt (Int.unsigned n) Int.half_modulus);
               [reflexivity | unfold i32_max in Hsmall; change Int.half_modulus with 2147483648 in *; lia]));
    pose proof (mul_pos_bounds l2 _ h2 esz Hrn Hesz) as Hmul;
    lazymatch type of Hgp with
    | exists _ : ptrofs, _ =>
         destruct Hgp as [ofs [-> [Hsz [Hbs Hro]]]];
         cbn [to_ctype to_intsize to_signedness to_attr] in Hsem;
         cbv [Cop.sem_binary_operation to_clight_binop Cop.sem_add Cop.sem_sub
              Cop.classify_add Cop.classify_sub Ctypes.typeconv Ctypes.remove_attributes
              Ctypes.change_attributes Cop.sem_add_ptr_int Cop.sem_add_ptr_long Cop.ptrofs_of_int] in Hsem;
         change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem;
         rewrite Hsz_eq in Hsem; injection Hsem as <-;
         specialize (Hbsmax (fst (mb bid)));
         eexists; repeat split; try reflexivity; try assumption;
         first [ rewrite ptrofs_add_signed_exact by (unfold u64_max in *; lia)
               | rewrite ptrofs_sub_signed_exact by (unfold u64_max in *; lia)
               | rewrite ptrofs_add_unsigned_exact by (unfold u64_max in *; lia)
               | rewrite ptrofs_sub_unsigned_exact by (unfold u64_max in *; lia)
               | rewrite ptrofs_add_i64_exact by (unfold u64_max in *; lia)
               | rewrite ptrofs_sub_i64_exact by (unfold u64_max in *; lia)
               | rewrite ptrofs_add_u64_exact by (unfold u64_max in *; lia)
               | rewrite ptrofs_sub_u64_exact by (unfold u64_max in *; lia) ]; lia
    | exists _ : block, _ =>
         destruct Hgp as [b [ofs [-> [Hz0 [Hro [Hrem [Hal Hdiv]]]]]]];
         cbn [to_ctype to_intsize to_signedness to_attr] in Hsem;
         cbv [Cop.sem_binary_operation to_clight_binop Cop.sem_add Cop.sem_sub
              Cop.classify_add Cop.classify_sub Ctypes.typeconv Ctypes.remove_attributes
              Ctypes.change_attributes Cop.sem_add_ptr_int Cop.sem_add_ptr_long Cop.ptrofs_of_int] in Hsem;
         change Archi.ptr64 with true in Hsem; cbv beta iota in Hsem;
         rewrite Hsz_eq in Hsem; injection Hsem as <-;
         eexists b, _; repeat split; try reflexivity; try assumption;
         try (first [ rewrite ptrofs_add_signed_exact by (unfold u64_max in *; lia)
                    | rewrite ptrofs_sub_signed_exact by (unfold u64_max in *; lia)
                    | rewrite ptrofs_add_unsigned_exact by (unfold u64_max in *; lia)
                    | rewrite ptrofs_sub_unsigned_exact by (unfold u64_max in *; lia)
                    | rewrite ptrofs_add_i64_exact by (unfold u64_max in *; lia)
                    | rewrite ptrofs_sub_i64_exact by (unfold u64_max in *; lia)
                    | rewrite ptrofs_add_u64_exact by (unfold u64_max in *; lia)
                    | rewrite ptrofs_sub_u64_exact by (unfold u64_max in *; lia) ]);
         try lia;
         destruct (Z.eqb (Z.modulo esz al) 0) eqn:Em; try lia;
           try (apply Z.eqb_eq in Em;
                first [ apply (proj1 (z_div_add_mul al _ _ _ ltac:(lia) Hdiv Em))
                      | apply (proj2 (z_div_add_mul al _ _ _ ltac:(lia) Hdiv Em)) ]);
           apply Z.divide_1_l
    end.
Qed.

Theorem abs_eval_expr_sound : forall ge e le m mb bs ae expr v,
  (forall b, bs b <= u64_max) ->
  gamma_env mb bs ae le ->
  abs_expr_ub_free ae expr = true ->
  Clight.eval_expr ge e le m (to_clight_expr expr) v ->
  gamma_val mb bs (abs_eval_expr ae expr) v.
Proof.
  intros ge e le m mb bs ae expr. induction expr; intros val0 Hbsmax Hge Hub Heval;
    cbn [abs_expr_ub_free] in Hub; try discriminate;
    cbn [to_clight_expr abs_eval_expr] in *.
  - (* KEConstInt *)
    inversion Heval; subst; try (inversion H).
    destruct ty as [|sz sg vol| | |et vol| | | |]; try discriminate;
      [ destruct sz, sg, vol; try discriminate;
        rewrite Hub; unfold gamma_val;
        apply andb_true_iff in Hub; destruct Hub as [H1 H2];
        apply Z.leb_le in H1; apply Z.leb_le in H2;
        unfold i32_min, i32_max, i16_min, i16_max, i8_min, i8_max, u32_max, u16_max, u8_max in *;
        exists (Int.repr v); split; try reflexivity;
        first [ rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); lia
              | rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); lia ]
      | destruct vol; try discriminate; exact I ].
  - (* KEConstLong *)
    inversion Heval; subst; try (inversion H).
    destruct ty as [| |sg vol| |et vol| | | |]; try discriminate;
      [ destruct sg, vol; try discriminate;
        rewrite Hub; unfold gamma_val;
        apply andb_true_iff in Hub; destruct Hub as [H1 H2];
        apply Z.leb_le in H1; apply Z.leb_le in H2;
        unfold i64_min, i64_max, u64_max in *;
        exists (Int64.repr v); split; try reflexivity;
        first [ rewrite Int64.signed_repr by (change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia); lia
              | rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia); lia ]
      | destruct vol; try discriminate; rewrite Hub; apply Z.eqb_eq in Hub; subst v; reflexivity ].
  - (* KEConstFloat32 *)
    inversion Heval; subst; try (inversion H).
    destruct ty as [| | |fsz vol| | | | |]; try discriminate.
    destruct fsz, vol; try discriminate.
    destruct (f32_bits_to_fin_bounds bits) as [[lo hi]|] eqn:Hdec.
    + eexists; split; [reflexivity | apply f32_bits_to_fin_bounds_sound; exact Hdec].
    + eexists; reflexivity.
  - (* KEConstFloat64 *)
    inversion Heval; subst; try (inversion H).
    destruct ty as [| | |fsz vol| | | | |]; try discriminate.
    destruct fsz, vol; try discriminate.
    destruct (f64_bits_to_fin_bounds bits) as [[lo hi]|] eqn:Hdec.
    + eexists; split; [reflexivity | apply f64_bits_to_fin_bounds_sound; exact Hdec].
    + eexists; reflexivity.
  - (* KETemp *)
    inversion Heval; subst; try (inversion H).
    destruct ty as [|sz sg vol|sg vol|fsz vol|et vol| | | |]; try discriminate;
      [ destruct sz, sg, vol; try discriminate
      | destruct sg, vol; try discriminate
      | destruct fsz, vol; try discriminate
      | destruct vol; try discriminate ];
      apply andb_true_iff in Hub; destruct Hub as [Hp Hs];
      rewrite Hp;
      destruct (ae_get ae tid) eqn:Eget; simpl in Hs; try discriminate;
      try exact I;
      apply Z.gtb_gt in Hp;
      destruct (gamma_env_get mb bs ae le tid Hge ltac:(lia) ltac:(rewrite Eget; discriminate)) as [v0 [Hget0 Hgv0]];
      rewrite Eget in Hgv0;
      match goal with Hget : Maps.PTree.get _ le = Some _ |- _ => rewrite Hget0 in Hget; injection Hget as <- end;
      exact Hgv0.
  - (* KEUnop *)
    inversion Heval; subst;
      try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr expr) ?vv,
      Hsem : Cop.sem_unary_operation _ _ _ _ = Some _ |- _ =>
        rename Hev1 into Hev_u; rename Hsem into Hsem_u
    end.
    rewrite to_clight_expr_typeof in Hsem_u.
    destruct op; try discriminate;
    destruct ty as [|sz sg vol|sg vol|fsz vol| | | | |]; try discriminate.
    + (* BNotbool *)
      destruct sz, sg, vol; try discriminate.
      apply andb_true_iff in Hub; destruct Hub as [Hub1 Hm].
      specialize (IHexpr _ Hbsmax Hge Hub1 Hev_u).
      unfold Cop.sem_unary_operation, Cop.sem_notbool, to_clight_unop in Hsem_u.
      unfold option_map in Hsem_u.
      destruct (Cop.bool_val _ (to_ctype (clight_typeof expr)) m) as [b|] eqn:Eb; [injection Hsem_u as <- | discriminate].
      destruct (abs_eval_expr ae expr); try (simpl in IHexpr; contradiction);
        (destruct b; simpl; [exists Int.zero | exists Int.one];
         (split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia])).
    + (* BNotint BTint *)
      destruct sz, sg, vol; try discriminate;
      repeat rewrite andb_true_iff in Hub; destruct Hub as [[Ht Hub1] Hs];
      apply btype_eqb_eq in Ht; rewrite Ht in Hsem_u;
      specialize (IHexpr _ Hbsmax Hge Hub1 Hev_u);
      destruct (abs_eval_expr ae expr) as [|lo hi|lo hi| | | | | | | | | | |];
        cbn [gamma_val av_is_i32_safe av_is_u32_safe] in Hs, IHexpr; try contradiction; try discriminate;
        repeat rewrite andb_true_iff in Hs; destruct Hs as [[H1 H2s] H3s];
        try rewrite H1; try rewrite H2s; try rewrite H3s; cbv [andb]; cbv iota; unfold gamma_val;
        apply Z.leb_le in H1; apply Z.leb_le in H2s; apply Z.leb_le in H3s;
        destruct IHexpr as [n [-> Hn]];
        cbv [Cop.sem_unary_operation Cop.sem_notint Cop.classify_notint
             to_ctype to_intsize to_signedness to_clight_unop] in Hsem_u;
        cbv beta iota in Hsem_u; injection Hsem_u as <-;
        exists (Int.not n); split; try reflexivity;
        first [ rewrite int_not_signed_exact; lia | rewrite int_not_unsigned_exact; unfold u32_max in *; lia ].
    + (* BNotint BTlong *)
      destruct sg, vol; try discriminate;
      repeat rewrite andb_true_iff in Hub; destruct Hub as [[Ht Hub1] Hs];
      apply btype_eqb_eq in Ht; rewrite Ht in Hsem_u;
      specialize (IHexpr _ Hbsmax Hge Hub1 Hev_u);
      destruct (abs_eval_expr ae expr) as [| | |lo hi|lo hi| | | | | | | | |];
        cbn [gamma_val av_is_i64_safe av_is_u64_safe] in Hs, IHexpr; try contradiction; try discriminate;
        repeat rewrite andb_true_iff in Hs; destruct Hs as [[H1 H2s] H3s];
        try rewrite H1; try rewrite H2s; try rewrite H3s; cbv [andb]; cbv iota; unfold gamma_val;
        apply Z.leb_le in H1; apply Z.leb_le in H2s; apply Z.leb_le in H3s;
        destruct IHexpr as [n [-> Hn]];
        cbv [Cop.sem_unary_operation Cop.sem_notint Cop.classify_notint
             to_ctype to_intsize to_signedness to_clight_unop] in Hsem_u;
        cbv beta iota in Hsem_u; injection Hsem_u as <-;
        exists (Int64.not n); split; try reflexivity;
        first [ rewrite int64_not_signed_exact; lia | rewrite int64_not_unsigned_exact; unfold u64_max in *; lia ].
    + (* BNeg BTint *)
      destruct sz, sg, vol; try discriminate;
      repeat rewrite andb_true_iff in Hub; destruct Hub as [[Ht Hub1] Hs];
      apply btype_eqb_eq in Ht; rewrite Ht in Hsem_u;
      specialize (IHexpr _ Hbsmax Hge Hub1 Hev_u);
      destruct (abs_eval_expr ae expr) as [|lo hi|lo hi| | | | | | | | | | |];
        cbn [gamma_val av_is_i32_safe av_is_u32_safe] in Hs, IHexpr; try contradiction; try discriminate;
        destruct IHexpr as [n [-> Hn]];
        cbv [Cop.sem_unary_operation Cop.sem_neg Cop.classify_neg
             to_ctype to_intsize to_signedness to_clight_unop] in Hsem_u;
        cbv beta iota in Hsem_u; injection Hsem_u as <-.
      * repeat rewrite andb_true_iff in Hs; destruct Hs as [[H1 H2s] H3s].
        rewrite H1; cbv iota; unfold gamma_val; apply Z.leb_le in H1; apply Z.ltb_lt in H2s; apply Z.leb_le in H3s.
        exists (Int.neg n); split; [reflexivity |].
        rewrite int_signed_neg_exact by (change Int.min_signed with (-2147483648); unfold i32_min, i32_max in *; lia); lia.
      * destruct (Z.eqb lo 0 && Z.eqb hi 0) eqn:Ez; cbv iota; unfold gamma_val;
          try (exists (Int.neg n); split; [reflexivity |]).
        -- apply andb_true_iff in Ez; destruct Ez as [E1 E2]; apply Z.eqb_eq in E1; apply Z.eqb_eq in E2.
           assert (Hn0 : n = Int.zero) by (rewrite <- (Int.repr_unsigned n); assert (Int.unsigned n = 0) by lia; rewrite H; reflexivity).
           subst; change (Int.unsigned (Int.neg Int.zero)) with 0; lia.
        -- destruct (Z.ltb 0 lo && Z.leb lo hi && Z.leb hi u32_max) eqn:Ep; cbv iota; unfold gamma_val;
             exists (Int.neg n); split; [reflexivity | | reflexivity |].
           ++ repeat rewrite andb_true_iff in Ep; destruct Ep as [[E1 E2] E3].
              apply Z.ltb_lt in E1; apply Z.leb_le in E2; apply Z.leb_le in E3.
              unfold Int.neg. rewrite Int.unsigned_repr_eq.
              assert (Hmod : (- Int.unsigned n) mod Int.modulus = Int.modulus - Int.unsigned n).
              { replace (- Int.unsigned n) with ((Int.modulus - Int.unsigned n) + (-1) * Int.modulus) by lia.
                rewrite Z_mod_plus_full, Z.mod_small by (change Int.modulus with 4294967296; unfold u32_max in *; lia). reflexivity. }
              rewrite Hmod. change Int.modulus with 4294967296. unfold u32_max in *. lia.
           ++ pose proof (Int.unsigned_range (Int.neg n)); change Int.modulus with 4294967296 in H; unfold u32_max; lia.
    + (* BNeg BTlong *)
      destruct sg, vol; try discriminate;
      repeat rewrite andb_true_iff in Hub; destruct Hub as [[Ht Hub1] Hs];
      apply btype_eqb_eq in Ht; rewrite Ht in Hsem_u;
      specialize (IHexpr _ Hbsmax Hge Hub1 Hev_u);
      destruct (abs_eval_expr ae expr) as [| | |lo hi|lo hi| | | | | | | | |];
        cbn [gamma_val av_is_i64_safe av_is_u64_safe] in Hs, IHexpr; try contradiction; try discriminate;
        destruct IHexpr as [n [-> Hn]];
        cbv [Cop.sem_unary_operation Cop.sem_neg Cop.classify_neg
             to_ctype to_intsize to_signedness to_clight_unop] in Hsem_u;
        cbv beta iota in Hsem_u; injection Hsem_u as <-.
      * repeat rewrite andb_true_iff in Hs; destruct Hs as [[H1 H2s] H3s].
        rewrite H1; cbv iota; unfold gamma_val; apply Z.leb_le in H1; apply Z.ltb_lt in H2s; apply Z.leb_le in H3s.
        exists (Int64.neg n); split; [reflexivity |].
        rewrite int64_signed_neg_exact by (change Int64.min_signed with (-9223372036854775808); unfold i64_min, i64_max in *; lia); lia.
      * unfold gamma_val; exists (Int64.neg n); split; [reflexivity |].
        pose proof (Int64.unsigned_range (Int64.neg n)); change Int64.modulus with 18446744073709551616 in H; unfold u64_max; lia.
    + (* BNeg BTfloat *)
      destruct fsz, vol; try discriminate;
      repeat rewrite andb_true_iff in Hub; destruct Hub as [[Ht Hub1] Hs];
      apply btype_eqb_eq in Ht; rewrite Ht in Hsem_u;
      specialize (IHexpr _ Hbsmax Hge Hub1 Hev_u);
      destruct (abs_eval_expr ae expr) as [| | | | | | | | | |lo hi| |lo hi|];
        cbn [gamma_val] in Hs, IHexpr; try contradiction; try discriminate;
        cbv [Cop.sem_unary_operation Cop.sem_neg Cop.classify_neg
             to_ctype to_floatsize to_attr to_clight_unop] in Hsem_u;
        cbv beta iota in Hsem_u.
      * destruct IHexpr as [fl ->]; injection Hsem_u as <-; eexists; reflexivity.
      * destruct IHexpr as [fl [-> Hfl]]; injection Hsem_u as <-.
        destruct (Z.leb lo hi); [eexists; split; [reflexivity | apply f32_fin_neg_sound; exact Hfl] | eexists; reflexivity].
      * destruct IHexpr as [fl ->]; injection Hsem_u as <-; eexists; reflexivity.
      * destruct IHexpr as [fl [-> Hfl]]; injection Hsem_u as <-.
        destruct (Z.leb lo hi); [eexists; split; [reflexivity | apply f64_fin_neg_sound; exact Hfl] | eexists; reflexivity].
  - (* KEBinop *)
    inversion Heval; subst;
      try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr expr1) _,
      Hev2 : Clight.eval_expr _ _ _ _ (to_clight_expr expr2) _,
      Hsem : Cop.sem_binary_operation _ _ _ _ _ _ _ = Some _ |- _ =>
        rename Hev1 into Hev_l; rename Hev2 into Hev_r; rename Hsem into Hsem_b
    end.
    rewrite !to_clight_expr_typeof in Hsem_b.
    destruct ty as [|sz sg vol|sg vol|fsz vol|et vol| | | |]; try discriminate.
    + destruct sz, sg, vol; try discriminate;
        repeat rewrite andb_true_iff in Hub; destruct Hub as [[Hu1 Hu2] Hbo];
        (eapply abs_eval_int_binop_sound;
         [ auto
         | apply abs_expr_ub_free_matches_btype; exact Hu1
         | apply abs_expr_ub_free_matches_btype; exact Hu2
         | exact Hbo
         | eapply IHexpr1; eauto
         | eapply IHexpr2; eauto
         | exact Hsem_b ]).
    + (* BTlong *)
      destruct sg, vol; try discriminate;
        repeat rewrite andb_true_iff in Hub; destruct Hub as [[Hu1 Hu2] Hbo];
        (eapply abs_eval_int_binop_sound;
         [ auto
         | apply abs_expr_ub_free_matches_btype; exact Hu1
         | apply abs_expr_ub_free_matches_btype; exact Hu2
         | exact Hbo
         | eapply IHexpr1; eauto
         | eapply IHexpr2; eauto
         | exact Hsem_b ]).
    + (* BTfloat *)
      destruct fsz, vol; try discriminate;
        repeat rewrite andb_true_iff in Hub; destruct Hub as [[Hu1 Hu2] Hbo];
        (eapply abs_eval_int_binop_sound;
         [ auto 6
         | apply abs_expr_ub_free_matches_btype; exact Hu1
         | apply abs_expr_ub_free_matches_btype; exact Hu2
         | exact Hbo
         | eapply IHexpr1; eauto
         | eapply IHexpr2; eauto
         | exact Hsem_b ]).
    + (* BTpointer *)
      destruct vol; try discriminate.
      repeat rewrite andb_true_iff in Hub; destruct Hub as [[[[[Ht1 Ht2] Hsm] Hu1] Hu2] Hbo].
      apply btype_eqb_eq in Ht1.
      pose proof (abs_expr_ub_free_matches_btype ae expr2 Hu2) as Hm2.
      specialize (IHexpr1 _ Hbsmax Hge Hu1 Hev_l). specialize (IHexpr2 _ Hbsmax Hge Hu2 Hev_r).
      rewrite Ht1 in Hsem_b.
      assert (Hesz : Z.ltb 0 (btype_elem_size et) = true)
        by (unfold abs_ptr_arith_ub_free in Hbo; destruct (Z.ltb 0 (btype_elem_size et)); [reflexivity | discriminate]).
      rewrite Hesz.
      assert (Hsmall : match clight_typeof expr2, abs_eval_expr ae expr2 with
                       | BTint (BI8 | BI16 | BIBool) _ false, AVUInt _ h2 => h2 <= i32_max
                       | _, _ => True
                       end).
      { destruct (clight_typeof expr2) as [|sz2 sg2 v2f| | | | | | |]; try exact I;
        destruct sz2, v2f; try exact I;
        destruct (abs_eval_expr ae expr2); try exact I;
        apply Z.leb_le; exact Hsm. }
      eapply abs_eval_ptr_arith_sound; eauto.
  - (* KECast *)
    inversion Heval; subst;
      try (match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end).
    lazymatch goal with
    | Hev1 : Clight.eval_expr _ _ _ _ (to_clight_expr expr) ?v1,
      Hsem : Cop.sem_cast _ _ _ _ = Some _ |- _ =>
        rewrite to_clight_expr_typeof in Hsem;
        apply andb_true_iff in Hub; destruct Hub as [Hu1 Hc];
        specialize (IHexpr v1 Hbsmax Hge Hu1 Hev1);
        eapply abs_eval_cast_sound; eauto
    end.
Qed.
