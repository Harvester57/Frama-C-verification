(** * CertifiedEvaExprSound: Direct CompCert 3.18 `Clight.eval_expr` soundness
      proofs for pointer arithmetic and full multi-width C99 expressions. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaDomain CertifiedEvaBinopSound.

Import ListNotations.
Open Scope Z_scope.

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
  | _, _ => False
  end.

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
  intros src_ty dst_ty av. unfold abs_eval_cast. cbv zeta.
  destruct av as [|lo hi|lo hi|lo hi|lo hi| | |]; cbv iota; try exact I;
    destruct src_ty as [|? sg v|sg v| | | | | |]; cbv iota; try exact I;
    destruct sg, v; cbv iota; try exact I;
    match goal with
    | |- context [if ?b then Some _ else None] => destruct b; cbv iota; try exact I
    end;
    destruct dst_ty as [|dsz dsg dvol|dsg dvol| | | | | |]; cbv [int_bounds_of_btype]; cbv iota; try exact I;
    try (destruct dsz, dsg, dvol; cbv iota; try exact I;
         try (destruct (Z.eqb lo 0 && Z.eqb hi 0); try exact I; destruct (Z.ltb 0 lo || Z.ltb hi 0); exact I);
         match goal with |- context [if ?b then _ else _] => destruct b; exact I end);
    destruct dsg, dvol; cbv iota; try exact I;
      match goal with |- context [if ?b then _ else _] => destruct b; exact I end.
Qed.

Lemma abs_expr_ub_free_matches_btype : forall ae e,
  abs_expr_ub_free ae e = true ->
  av_matches_btype (clight_typeof e) (abs_eval_expr ae e).
Proof.
  intros ae e. induction e; intro Hub; cbn [abs_expr_ub_free] in Hub; try discriminate;
    cbn [clight_typeof abs_eval_expr].
  - (* KEConstInt *)
    destruct ty as [|sz sg vol| | | | | | |]; try discriminate;
    destruct sz, sg, vol; try discriminate;
      rewrite Hub; exact I.
  - (* KEConstLong *)
    destruct ty as [| |sg vol| | | | | |]; try discriminate;
    destruct sg, vol; try discriminate;
      rewrite Hub; exact I.
  - (* KETemp *)
    destruct ty as [|sz sg vol|sg vol| |et vol| | | |]; try discriminate.
    + destruct sz, sg, vol; try discriminate;
        apply andb_true_iff in Hub; destruct Hub as [Hp Hs]; rewrite Hp;
        destruct (ae_get ae tid); simpl in *; try exact I; discriminate.
    + destruct sg, vol; try discriminate;
        apply andb_true_iff in Hub; destruct Hub as [Hp Hs]; rewrite Hp;
        destruct (ae_get ae tid); simpl in *; try exact I; discriminate.
    + destruct vol; try discriminate;
        apply andb_true_iff in Hub; destruct Hub as [Hp Hs]; rewrite Hp;
        destruct (ae_get ae tid); simpl in *; try exact I; discriminate.
  - (* KEUnop *)
    destruct op; try discriminate;
    destruct ty as [|sz sg vol|sg vol| | | | | |]; try discriminate;
    try (destruct sz, sg, vol; try discriminate);
    try (destruct sg, vol; try discriminate);
      destruct (abs_eval_expr ae e); try exact I;
      try (match goal with
           | |- context [if ?c then AVInt _ _ else _] => destruct c; exact I
           | |- context [if ?c then AVI64 _ _ else _] => destruct c; exact I
           | |- context [if ?c then AVUInt _ _ else if ?d then AVUInt _ _ else AVUInt _ _] =>
               destruct c; [exact I | destruct d; exact I]
           | |- context [if ?c then AVUInt _ _ else _] => destruct c; exact I
           | |- context [if ?c then AVU64 _ _ else _] => destruct c; exact I
           end).
  - (* KEBinop *)
    destruct ty as [|sz sg vol|sg vol| |et vol| | | |]; try discriminate.
    + (* BTint *)
      destruct sz, sg, vol; try discriminate.
      * (* BI32 BSigned *)
        destruct (is_cmp_binop op) eqn:Ecmp.
        -- repeat rewrite andb_true_iff in Hub; destruct Hub as [[[Hu1 Hu2] Hteq] Hbo].
           apply btype_eqb_eq in Hteq. specialize (IHe1 Hu1). specialize (IHe2 Hu2).
           rewrite <- Hteq in IHe2.
           destruct (clight_typeof e1) as [|sz1 sg1 v1|sg1 v1| | | | | |]; try discriminate;
           [ destruct sz1, sg1, v1; try discriminate
           | destruct sg1, v1; try discriminate ];
             destruct (abs_eval_expr ae e1) as [|l1 h1|l1 h1|l1 h1|l1 h1| | |];
             destruct (abs_eval_expr ae e2) as [|l2 h2|l2 h2|l2 h2|l2 h2| | |];
             simpl in *; try contradiction; try exact I; try discriminate.
           ++ destruct (Z.leb l1 h1 && Z.leb l2 h2); [apply abs_eval_binop_itv_matches | exact I].
           ++ destruct (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u32_max &&
                        Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max);
                [pose proof (abs_eval_binop_u32_matches op l1 h1 l2 h2) as Hm; rewrite Ecmp in Hm; exact Hm | exact I].
           ++ destruct (Z.leb l1 h1 && Z.leb l2 h2);
                [pose proof (abs_eval_binop_i64_matches op l1 h1 l2 h2) as Hm; rewrite Ecmp in Hm; exact Hm | exact I].
           ++ destruct (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u64_max &&
                        Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u64_max);
                [pose proof (abs_eval_binop_u64_matches op l1 h1 l2 h2) as Hm; rewrite Ecmp in Hm; exact Hm | exact I].
        -- repeat rewrite andb_true_iff in Hub; destruct Hub as [[[[Ht1 Ht2] Hu1] Hu2] Hbo].
           apply btype_eqb_eq in Ht1; apply btype_eqb_eq in Ht2.
           specialize (IHe1 Hu1); specialize (IHe2 Hu2); rewrite Ht1 in IHe1; rewrite Ht2 in IHe2.
           destruct (abs_eval_expr ae e1) as [|l1 h1| | | | | |];
           destruct (abs_eval_expr ae e2) as [|l2 h2| | | | | |];
             simpl in *; try contradiction; try exact I; try discriminate.
           destruct (Z.leb l1 h1 && Z.leb l2 h2); [apply abs_eval_binop_itv_matches | exact I].
      * (* BI32 BUnsigned *)
        repeat rewrite andb_true_iff in Hub; destruct Hub as [[[[[Hnc Ht1] Ht2] Hu1] Hu2] Hbo].
        apply negb_true_iff in Hnc. apply btype_eqb_eq in Ht1; apply btype_eqb_eq in Ht2.
        specialize (IHe1 Hu1); specialize (IHe2 Hu2); rewrite Ht1 in IHe1; rewrite Ht2 in IHe2.
        destruct (abs_eval_expr ae e1) as [| |l1 h1| | | | |];
        destruct (abs_eval_expr ae e2) as [| |l2 h2| | | | |];
          simpl in *; try contradiction; try exact I; try discriminate.
        destruct (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u32_max &&
                  Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max);
          [pose proof (abs_eval_binop_u32_matches op l1 h1 l2 h2) as Hm; rewrite Hnc in Hm; exact Hm | exact I].
    + (* BTlong *)
      destruct sg, vol; try discriminate;
      repeat rewrite andb_true_iff in Hub; destruct Hub as [[[[[Hnc Ht1] Ht2] Hu1] Hu2] Hbo];
      apply negb_true_iff in Hnc; apply btype_eqb_eq in Ht1; apply btype_eqb_eq in Ht2;
      specialize (IHe1 Hu1); specialize (IHe2 Hu2); rewrite Ht1 in IHe1; rewrite Ht2 in IHe2.
      * destruct (abs_eval_expr ae e1) as [| | |l1 h1| | | |];
        destruct (abs_eval_expr ae e2) as [| | |l2 h2| | | |];
          simpl in *; try contradiction; try exact I; try discriminate.
        destruct (Z.leb l1 h1 && Z.leb l2 h2);
          [pose proof (abs_eval_binop_i64_matches op l1 h1 l2 h2) as Hm; rewrite Hnc in Hm; exact Hm | exact I].
      * destruct (abs_eval_expr ae e1) as [| | | |l1 h1| | |];
        destruct (abs_eval_expr ae e2) as [| | | |l2 h2| | |];
          simpl in *; try contradiction; try exact I; try discriminate.
        destruct (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u64_max &&
                  Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u64_max);
          [pose proof (abs_eval_binop_u64_matches op l1 h1 l2 h2) as Hm; rewrite Hnc in Hm; exact Hm | exact I].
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
  (ity = BTint BI32 BSigned false \/ ity = BTint BI32 BUnsigned false \/
   ity = BTlong BSigned false \/ ity = BTlong BUnsigned false) ->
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
  intros cenv op et ity vp vi avp avi v m mb bs Hity Hmt Hub Hgp Hgi Hsem Hbsmax.
  unfold abs_ptr_arith_ub_free in Hub.
  destruct (Z.ltb 0 (btype_elem_size et)) eqn:Hesz; [|discriminate].
  simpl in Hub. apply Z.ltb_lt in Hesz.
  pose proof (ctype_sizeof_elem_eq cenv et Hesz) as Hsz_eq.
  set (esz := btype_elem_size et) in *.
  destruct avp as [| | | | |bid ol oh sz|ol oh rem al|];
    destruct avi as [|l2 h2|l2 h2|l2 h2|l2 h2| | |];
    simpl in Hub, Hgp, Hgi; try contradiction; try discriminate;
    destruct Hity as [-> | [-> | [-> | ->]]]; simpl in Hmt; try contradiction;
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

Lemma abs_eval_binop_i32s_wrap : forall cenv op v1 v2 l1 h1 l2 h2 v m mb bs,
  abs_binop_ub_free_i32s op l1 h1 l2 h2 = true ->
  gamma_val mb bs (AVInt l1 h1) v1 ->
  gamma_val mb bs (AVInt l2 h2) v2 ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    v1 (to_ctype (BTint BI32 BSigned false))
    v2 (to_ctype (BTint BI32 BSigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop op (AVInt l1 h1) (AVInt l2 h2)) v.
Proof.
  intros cenv op v1 v2 l1 h1 l2 h2 v m mb bs Hbo [n1 [-> Hn1]] [n2 [-> Hn2]] Hsem.
  pose proof Hbo as Hbo0. unfold abs_binop_ub_free_i32s in Hbo0.
  destruct (Z.leb l1 h1 && Z.leb l2 h2 && Z.leb i32_min l1 && Z.leb h1 i32_max &&
            Z.leb i32_min l2 && Z.leb h2 i32_max) eqn:Hw; [|discriminate].
  repeat rewrite andb_true_iff in Hw. destruct Hw as [[[[[H1 H2] H3] H4] H5] H6].
  cbn [abs_eval_binop]; rewrite H1, H2; cbv [andb]; cbv iota.
  apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3;
  apply Z.leb_le in H4; apply Z.leb_le in H5; apply Z.leb_le in H6.
  eapply abs_eval_binop_i32s_sound; eauto; lia.
Qed.

Lemma abs_eval_binop_u32_wrap : forall cenv op v1 v2 l1 h1 l2 h2 v m mb bs,
  abs_binop_ub_free_u32 op l1 h1 l2 h2 = true ->
  gamma_val mb bs (AVUInt l1 h1) v1 ->
  gamma_val mb bs (AVUInt l2 h2) v2 ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    v1 (to_ctype (BTint BI32 BUnsigned false))
    v2 (to_ctype (BTint BI32 BUnsigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop op (AVUInt l1 h1) (AVUInt l2 h2)) v.
Proof.
  intros cenv op v1 v2 l1 h1 l2 h2 v m mb bs Hbo [n1 [-> Hn1]] [n2 [-> Hn2]] Hsem.
  pose proof Hbo as Hbo0. unfold abs_binop_ub_free_u32 in Hbo0.
  destruct (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u32_max &&
            Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u32_max) eqn:Hw; [|discriminate].
  cbn [abs_eval_binop]; rewrite Hw.
  repeat rewrite andb_true_iff in Hw. destruct Hw as [[[[[H1 H2] H3] H4] H5] H6].
  apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3;
  apply Z.leb_le in H4; apply Z.leb_le in H5; apply Z.leb_le in H6.
  eapply abs_eval_binop_u32_sound; eauto; lia.
Qed.

Lemma abs_eval_binop_i64s_wrap : forall cenv op v1 v2 l1 h1 l2 h2 v m mb bs,
  abs_binop_ub_free_i64s op l1 h1 l2 h2 = true ->
  gamma_val mb bs (AVI64 l1 h1) v1 ->
  gamma_val mb bs (AVI64 l2 h2) v2 ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    v1 (to_ctype (BTlong BSigned false))
    v2 (to_ctype (BTlong BSigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop op (AVI64 l1 h1) (AVI64 l2 h2)) v.
Proof.
  intros cenv op v1 v2 l1 h1 l2 h2 v m mb bs Hbo [n1 [-> Hn1]] [n2 [-> Hn2]] Hsem.
  pose proof Hbo as Hbo0. unfold abs_binop_ub_free_i64s in Hbo0.
  destruct (Z.leb l1 h1 && Z.leb l2 h2 && Z.leb i64_min l1 && Z.leb h1 i64_max &&
            Z.leb i64_min l2 && Z.leb h2 i64_max) eqn:Hw; [|discriminate].
  repeat rewrite andb_true_iff in Hw. destruct Hw as [[[[[H1 H2] H3] H4] H5] H6].
  cbn [abs_eval_binop]; rewrite H1, H2; cbv [andb]; cbv iota.
  apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3;
  apply Z.leb_le in H4; apply Z.leb_le in H5; apply Z.leb_le in H6.
  eapply abs_eval_binop_i64s_sound; eauto; lia.
Qed.

Lemma abs_eval_binop_u64_wrap : forall cenv op v1 v2 l1 h1 l2 h2 v m mb bs,
  abs_binop_ub_free_u64 op l1 h1 l2 h2 = true ->
  gamma_val mb bs (AVU64 l1 h1) v1 ->
  gamma_val mb bs (AVU64 l2 h2) v2 ->
  Cop.sem_binary_operation cenv (to_clight_binop op)
    v1 (to_ctype (BTlong BUnsigned false))
    v2 (to_ctype (BTlong BUnsigned false)) m = Some v ->
  gamma_val mb bs (abs_eval_binop op (AVU64 l1 h1) (AVU64 l2 h2)) v.
Proof.
  intros cenv op v1 v2 l1 h1 l2 h2 v m mb bs Hbo [n1 [-> Hn1]] [n2 [-> Hn2]] Hsem.
  pose proof Hbo as Hbo0. unfold abs_binop_ub_free_u64 in Hbo0.
  destruct (Z.leb 0 l1 && Z.leb l1 h1 && Z.leb h1 u64_max &&
            Z.leb 0 l2 && Z.leb l2 h2 && Z.leb h2 u64_max) eqn:Hw; [|discriminate].
  cbn [abs_eval_binop]; rewrite Hw.
  repeat rewrite andb_true_iff in Hw. destruct Hw as [[[[[H1 H2] H3] H4] H5] H6].
  apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.leb_le in H3;
  apply Z.leb_le in H4; apply Z.leb_le in H5; apply Z.leb_le in H6.
  eapply abs_eval_binop_u64_sound; eauto; lia.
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
    destruct ty as [|sz sg vol| | | | | | |]; try discriminate;
    destruct sz, sg, vol; try discriminate;
      rewrite Hub; unfold gamma_val;
      apply andb_true_iff in Hub; destruct Hub as [H1 H2];
      apply Z.leb_le in H1; apply Z.leb_le in H2;
      unfold i32_min, i32_max, i16_min, i16_max, i8_min, i8_max, u32_max, u16_max, u8_max in *;
      exists (Int.repr v); split; try reflexivity;
      first [ rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); lia
            | rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); lia ].
  - (* KEConstLong *)
    inversion Heval; subst; try (inversion H).
    destruct ty as [| |sg vol| | | | | |]; try discriminate;
    destruct sg, vol; try discriminate;
      rewrite Hub; unfold gamma_val;
      apply andb_true_iff in Hub; destruct Hub as [H1 H2];
      apply Z.leb_le in H1; apply Z.leb_le in H2;
      unfold i64_min, i64_max, u64_max in *;
      exists (Int64.repr v); split; try reflexivity;
      first [ rewrite Int64.signed_repr by (change Int64.min_signed with (-9223372036854775808); change Int64.max_signed with 9223372036854775807; lia); lia
            | rewrite Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia); lia ].
  - (* KETemp *)
    inversion Heval; subst; try (inversion H).
    destruct ty as [|sz sg vol|sg vol| |et vol| | | |]; try discriminate;
      [ destruct sz, sg, vol; try discriminate
      | destruct sg, vol; try discriminate
      | destruct vol; try discriminate ];
      apply andb_true_iff in Hub; destruct Hub as [Hp Hs];
      rewrite Hp;
      assert (Hnt : ae_get ae tid <> AVTop) by (destruct (ae_get ae tid); simpl in Hs; try discriminate; intro; discriminate);
      apply Z.gtb_gt in Hp;
      destruct (gamma_env_get mb bs ae le tid Hge ltac:(lia) Hnt) as [v0 [Hget0 Hgv0]];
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
    destruct ty as [|sz sg vol|sg vol| | | | | |]; try discriminate.
    + (* BNotbool *)
      destruct sz, sg, vol; try discriminate.
      apply andb_true_iff in Hub; destruct Hub as [Hub1 Hm].
      specialize (IHexpr _ Hbsmax Hge Hub1 Hev_u).
      destruct (clight_typeof expr) as [|sz1 sg1 v1t|sg1 v1t| | | | | |]; try discriminate;
      [ destruct sz1, sg1, v1t; try discriminate
      | destruct sg1, v1t; try discriminate ];
      destruct (abs_eval_expr ae expr); cbn [gamma_val av_is_i32_safe av_is_u32_safe av_is_i64_safe av_is_u64_safe] in Hm, IHexpr; try contradiction; try discriminate;
      destruct IHexpr as [n [-> _]];
      cbv [Cop.sem_unary_operation Cop.sem_notbool Cop.bool_val Cop.classify_bool
           to_ctype to_intsize to_signedness to_clight_unop] in Hsem_u;
      change Archi.ptr64 with true in Hsem_u; cbv beta iota in Hsem_u;
      injection Hsem_u as <-;
      first [ destruct (Int.eq n Int.zero) | destruct (Int64.eq n Int64.zero) ];
      simpl; (eexists; split; [reflexivity | change (Int.signed Int.one) with 1; change (Int.signed Int.zero) with 0; lia]).
    + (* BNotint BTint *)
      destruct sz, sg, vol; try discriminate;
      repeat rewrite andb_true_iff in Hub; destruct Hub as [[Ht Hub1] Hs];
      apply btype_eqb_eq in Ht; rewrite Ht in Hsem_u;
      specialize (IHexpr _ Hbsmax Hge Hub1 Hev_u);
      destruct (abs_eval_expr ae expr) as [|lo hi|lo hi| | | | |];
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
      destruct (abs_eval_expr ae expr) as [| | |lo hi|lo hi| | |];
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
      destruct (abs_eval_expr ae expr) as [|lo hi|lo hi| | | | |];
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
      destruct (abs_eval_expr ae expr) as [| | |lo hi|lo hi| | |];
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
    destruct ty as [|sz sg vol|sg vol| |et vol| | | |]; try discriminate.
    + destruct sz, sg, vol; try discriminate.
      * (* BI32 BSigned *)
        destruct (is_cmp_binop op) eqn:Ecmp.
        -- repeat rewrite andb_true_iff in Hub; destruct Hub as [[[Hu1 Hu2] Hteq] Hbo].
           apply btype_eqb_eq in Hteq.
           pose proof (abs_expr_ub_free_matches_btype ae expr1 Hu1) as Hm1.
           pose proof (abs_expr_ub_free_matches_btype ae expr2 Hu2) as Hm2.
           specialize (IHexpr1 _ Hbsmax Hge Hu1 Hev_l). specialize (IHexpr2 _ Hbsmax Hge Hu2 Hev_r).
           rewrite <- Hteq in Hsem_b, Hm2.
           destruct (clight_typeof expr1) as [|sz1 sg1 v1t|sg1 v1t| | | | | |]; try discriminate;
           [ destruct sz1, sg1, v1t; try discriminate
           | destruct sg1, v1t; try discriminate ];
             destruct (abs_eval_expr ae expr1) as [|l1 h1|l1 h1|l1 h1|l1 h1| | |];
             destruct (abs_eval_expr ae expr2) as [|l2 h2|l2 h2|l2 h2|l2 h2| | |];
             simpl in Hbo, Hm1, Hm2, IHexpr1, IHexpr2; try contradiction; try discriminate.
           ++ eapply abs_eval_binop_i32s_wrap; eauto.
           ++ eapply abs_eval_binop_u32_wrap; eauto.
           ++ eapply abs_eval_binop_i64s_wrap; eauto.
           ++ eapply abs_eval_binop_u64_wrap; eauto.
        -- repeat rewrite andb_true_iff in Hub; destruct Hub as [[[[Ht1 Ht2] Hu1] Hu2] Hbo].
           apply btype_eqb_eq in Ht1; apply btype_eqb_eq in Ht2.
           pose proof (abs_expr_ub_free_matches_btype ae expr1 Hu1) as Hm1.
           pose proof (abs_expr_ub_free_matches_btype ae expr2 Hu2) as Hm2.
           specialize (IHexpr1 _ Hbsmax Hge Hu1 Hev_l). specialize (IHexpr2 _ Hbsmax Hge Hu2 Hev_r).
           rewrite Ht1 in Hsem_b, Hm1; rewrite Ht2 in Hsem_b, Hm2.
           destruct (abs_eval_expr ae expr1) as [|l1 h1| | | | | |];
           destruct (abs_eval_expr ae expr2) as [|l2 h2| | | | | |];
             simpl in Hbo, Hm1, Hm2, IHexpr1, IHexpr2; try contradiction; try discriminate.
           eapply abs_eval_binop_i32s_wrap; eauto.
      * (* BI32 BUnsigned *)
        repeat rewrite andb_true_iff in Hub; destruct Hub as [[[[[_ Ht1] Ht2] Hu1] Hu2] Hbo].
        apply btype_eqb_eq in Ht1; apply btype_eqb_eq in Ht2.
        pose proof (abs_expr_ub_free_matches_btype ae expr1 Hu1) as Hm1.
        pose proof (abs_expr_ub_free_matches_btype ae expr2 Hu2) as Hm2.
        specialize (IHexpr1 _ Hbsmax Hge Hu1 Hev_l). specialize (IHexpr2 _ Hbsmax Hge Hu2 Hev_r).
        rewrite Ht1 in Hsem_b, Hm1; rewrite Ht2 in Hsem_b, Hm2.
        destruct (abs_eval_expr ae expr1) as [| |l1 h1| | | | |];
        destruct (abs_eval_expr ae expr2) as [| |l2 h2| | | | |];
          simpl in Hbo, Hm1, Hm2, IHexpr1, IHexpr2; try contradiction; try discriminate.
        eapply abs_eval_binop_u32_wrap; eauto.
    + (* BTlong *)
      destruct sg, vol; try discriminate;
      repeat rewrite andb_true_iff in Hub; destruct Hub as [[[[[_ Ht1] Ht2] Hu1] Hu2] Hbo];
      apply btype_eqb_eq in Ht1; apply btype_eqb_eq in Ht2;
      pose proof (abs_expr_ub_free_matches_btype ae expr1 Hu1) as Hm1;
      pose proof (abs_expr_ub_free_matches_btype ae expr2 Hu2) as Hm2;
      specialize (IHexpr1 _ Hbsmax Hge Hu1 Hev_l); specialize (IHexpr2 _ Hbsmax Hge Hu2 Hev_r);
      rewrite Ht1 in Hsem_b, Hm1; rewrite Ht2 in Hsem_b, Hm2.
      * destruct (abs_eval_expr ae expr1) as [| | |l1 h1| | | |];
        destruct (abs_eval_expr ae expr2) as [| | |l2 h2| | | |];
          simpl in Hbo, Hm1, Hm2, IHexpr1, IHexpr2; try contradiction; try discriminate.
        eapply abs_eval_binop_i64s_wrap; eauto.
      * destruct (abs_eval_expr ae expr1) as [| | | |l1 h1| | |];
        destruct (abs_eval_expr ae expr2) as [| | | |l2 h2| | |];
          simpl in Hbo, Hm1, Hm2, IHexpr1, IHexpr2; try contradiction; try discriminate.
        eapply abs_eval_binop_u64_wrap; eauto.
    + (* BTpointer *)
      destruct vol; try discriminate.
      repeat rewrite andb_true_iff in Hub; destruct Hub as [[[[Ht1 Ht2] Hu1] Hu2] Hbo].
      apply btype_eqb_eq in Ht1.
      pose proof (abs_expr_ub_free_matches_btype ae expr2 Hu2) as Hm2.
      specialize (IHexpr1 _ Hbsmax Hge Hu1 Hev_l). specialize (IHexpr2 _ Hbsmax Hge Hu2 Hev_r).
      rewrite Ht1 in Hsem_b.
      assert (Hesz : Z.ltb 0 (btype_elem_size et) = true)
        by (unfold abs_ptr_arith_ub_free in Hbo; destruct (Z.ltb 0 (btype_elem_size et)); [reflexivity | discriminate]).
      rewrite Hesz.
      assert (Hity : clight_typeof expr2 = BTint BI32 BSigned false \/
                     clight_typeof expr2 = BTint BI32 BUnsigned false \/
                     clight_typeof expr2 = BTlong BSigned false \/
                     clight_typeof expr2 = BTlong BUnsigned false).
      { repeat rewrite orb_true_iff in Ht2.
        destruct Ht2 as [[[E|E]|E]|E]; apply btype_eqb_eq in E; auto. }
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
