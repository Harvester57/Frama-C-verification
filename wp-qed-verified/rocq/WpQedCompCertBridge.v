(** * WpQedCompCertBridge: Direct Upstream CompCert 3.18 Clight Bridge for WP / Qed

    Bridges all four verified WP/Qed subsystems directly against upstream
    [coq-compcert.3.18] and [coq-flocq.4.2.2] with zero manual CompCert
    mirrors, zero admitted proofs, and zero custom axioms:
    - Section 1: Arithmetic & Qed Core -> CompCert [Integers] / [Cop] / [Clight].
    - Section 2: Bitwise & Shifts -> CompCert [Integers] ([Int]/[Int64]) / [Cop] / [Clight].
    - Section 3: Floating-Point -> CompCert [Floats] / [Cop] / [Clight].
    - Section 4: Memory Models ([Typed], [Typed+ref], [Typed+cast]) ->
      CompCert [Values] / [Memdata] / [Memory] / [ClightBigstep]. *)

From Stdlib Require Import ZArith Reals Lra Lia Bool List Eqdep_dec.
From Flocq Require Import Core IEEE754.Binary IEEE754.BinarySingleNaN IEEE754.Bits.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Values Memdata Memory AST Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From WpQedVerified Require Import QedCore WpArith WpBitwise WpFloat WpMemory.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: Arithmetic & Qed Core -> CompCert Integers / Cop / Clight      *)
(* ========================================================================= *)

Local Definition tint : type := Tint I32 Signed noattr.

Lemma z_signed_wrap_mod : forall n x y,
  1 <= n -> -(2 ^ (n - 1)) <= y < 2 ^ (n - 1) ->
  y mod 2 ^ n = x mod 2 ^ n ->
  y = (x + 2 ^ (n - 1)) mod 2 ^ n - 2 ^ (n - 1).
Proof.
  intros n x y Hn Hy Hmod.
  assert (Hpow : 2 ^ n = 2 * 2 ^ (n - 1)) by (apply Z_pow2_split; lia).
  assert (Hp : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  assert (Hsum : (y + 2 ^ (n - 1)) mod 2 ^ n = (x + 2 ^ (n - 1)) mod 2 ^ n)
    by (rewrite Zplus_mod, Hmod, <- Zplus_mod; reflexivity).
  rewrite Z.mod_small in Hsum by lia; lia.
Qed.

Lemma z_mod_pow2_divides : forall m n x,
  0 <= n -> n <= m -> (x mod 2 ^ m) mod 2 ^ n = x mod 2 ^ n.
Proof.
  intros m n x Hn Hnm.
  assert (Hm : 0 < 2 ^ m) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpn : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.div_mod x (2 ^ m) ltac:(lia)) as Hdm.
  assert (Hsplit : 2 ^ m = 2 ^ (m - n) * 2 ^ n)
    by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  replace x with (x mod 2 ^ m + (x / 2 ^ m * 2 ^ (m - n)) * 2 ^ n) at 2 by lia.
  rewrite Z.mod_add by lia; reflexivity.
Qed.

Theorem bridge_to_cint_uint32 : forall x, to_cint UInt32 x = Int.unsigned (Int.repr x).
Proof. intro x; rewrite Int.unsigned_repr_eq; reflexivity. Qed.

Theorem bridge_to_cint_sint32 : forall x, to_cint SInt32 x = Int.signed (Int.repr x).
Proof.
  intro x; symmetry; apply (z_signed_wrap_mod 32 x (Int.signed (Int.repr x)) ltac:(lia)).
  - pose proof (Int.signed_range (Int.repr x)).
    change Int.min_signed with (-(2 ^ (32 - 1))) in H.
    change Int.max_signed with (2 ^ (32 - 1) - 1) in H; lia.
  - change (2 ^ 32) with Int.modulus.
    rewrite <- !Int.unsigned_repr_eq, Int.repr_signed; reflexivity.
Qed.

Theorem bridge_to_cint_uint64 : forall x, to_cint UInt64 x = Int64.unsigned (Int64.repr x).
Proof. intro x; rewrite Int64.unsigned_repr_eq; reflexivity. Qed.

Theorem bridge_to_cint_sint64 : forall x, to_cint SInt64 x = Int64.signed (Int64.repr x).
Proof.
  intro x; symmetry; apply (z_signed_wrap_mod 64 x (Int64.signed (Int64.repr x)) ltac:(lia)).
  - pose proof (Int64.signed_range (Int64.repr x)).
    change Int64.min_signed with (-(2 ^ (64 - 1))) in H.
    change Int64.max_signed with (2 ^ (64 - 1) - 1) in H; lia.
  - change (2 ^ 64) with Int64.modulus.
    rewrite <- !Int64.unsigned_repr_eq, Int64.repr_signed; reflexivity.
Qed.

Lemma bridge_to_cint_sub32_unsigned : forall n x,
  0 < n < 32 -> x mod 2 ^ n = Int.unsigned (Int.zero_ext n (Int.repr x)).
Proof.
  intros n x Hn; rewrite Int.zero_ext_mod by (change Int.zwordsize with 32; lia).
  rewrite two_p_equiv, Int.unsigned_repr_eq; change Int.modulus with (2 ^ 32).
  symmetry; apply z_mod_pow2_divides; lia.
Qed.

Lemma bridge_to_cint_sub32_signed : forall n x,
  1 <= n < 32 ->
  (x + 2 ^ (n - 1)) mod 2 ^ n - 2 ^ (n - 1) = Int.signed (Int.sign_ext n (Int.repr x)).
Proof.
  intros n x Hn; symmetry; apply (z_signed_wrap_mod n x _ ltac:(lia)).
  - pose proof (Int.sign_ext_range n (Int.repr x) ltac:(change Int.zwordsize with 32; lia)).
    rewrite two_p_equiv in H; lia.
  - apply Z.bits_inj'; intros k Hk; destruct (Z_lt_ge_dec k n) as [Hkn | Hkn].
    + rewrite !Z.mod_pow2_bits_low by lia.
      assert (Hkl : 0 <= k < Int.zwordsize) by (change Int.zwordsize with 32; lia).
      rewrite <- (Int.testbit_repr (Int.signed (Int.sign_ext n (Int.repr x))) k Hkl).
      rewrite Int.repr_signed, Int.bits_sign_ext, zlt_true, Int.testbit_repr by lia; reflexivity.
    + rewrite !Z.mod_pow2_bits_high by lia; reflexivity.
Qed.

Theorem bridge_to_cint_uint8 : forall x,
  to_cint UInt8 x = Int.unsigned (Int.zero_ext 8 (Int.repr x)).
Proof. intro x; apply bridge_to_cint_sub32_unsigned; lia. Qed.

Theorem bridge_to_cint_sint8 : forall x,
  to_cint SInt8 x = Int.signed (Int.sign_ext 8 (Int.repr x)).
Proof. intro x; apply bridge_to_cint_sub32_signed; lia. Qed.

Lemma bridge_to_cint_uint16 : forall x,
  to_cint UInt16 x = Int.unsigned (Int.zero_ext 16 (Int.repr x)).
Proof. intro x; apply bridge_to_cint_sub32_unsigned; lia. Qed.

Lemma bridge_to_cint_sint16 : forall x,
  to_cint SInt16 x = Int.signed (Int.sign_ext 16 (Int.repr x)).
Proof. intro x; apply bridge_to_cint_sub32_signed; lia. Qed.

Lemma int_eq_zero_iff_signed : forall x,
  Int.min_signed <= x <= Int.max_signed -> Int.eq (Int.repr x) Int.zero = Z.eqb x 0.
Proof.
  intros x Hx; generalize (Int.eq_spec (Int.repr x) Int.zero).
  destruct (Int.eq (Int.repr x) Int.zero).
  - intro H; apply (f_equal Int.signed) in H.
    rewrite Int.signed_repr, Int.signed_zero in H by exact Hx; subst; reflexivity.
  - intro Hneq; symmetry; apply Z.eqb_neq; intro Hx0; subst; apply Hneq; reflexivity.
Qed.

Theorem bridge_sem_cast_cbool : forall m x,
  Int.min_signed <= x <= Int.max_signed ->
  Cop.sem_cast (Vint (Int.repr x)) tint (Tint IBool Unsigned noattr) m =
    Some (Vint (Int.repr (to_cint CBool x))).
Proof.
  intros m x Hx; unfold Cop.sem_cast, Cop.classify_cast, to_cint.
  rewrite int_eq_zero_iff_signed by exact Hx; destruct (Z.eqb x 0); reflexivity.
Qed.

Theorem bridge_cint_downcast_cbool : forall m warn_unsigned x,
  Int.min_signed <= x <= Int.max_signed ->
  Cop.sem_cast (Vint (Int.repr x)) tint (Tint IBool Unsigned noattr) m =
    Some (Vint (Int.repr (cint_downcast warn_unsigned CBool x))).
Proof.
  intros m warn_unsigned x Hx; rewrite cint_downcast_bool_sound; apply bridge_sem_cast_cbool; exact Hx.
Qed.

Theorem bridge_cint_cdiv_cmod_signed : forall m x y,
  Int.min_signed <= x <= Int.max_signed -> Int.min_signed <= y <= Int.max_signed ->
  y <> 0 -> ~ (x = Int.min_signed /\ y = -1) ->
  Int.divs (Int.repr x) (Int.repr y) = Int.repr (cint_cdiv x y) /\
  Int.mods (Int.repr x) (Int.repr y) = Int.repr (cint_cmod x y) /\
  Cop.sem_div (Vint (Int.repr x)) tint (Vint (Int.repr y)) tint m =
    Some (Vint (Int.repr (cint_cdiv x y))) /\
  Cop.sem_mod (Vint (Int.repr x)) tint (Vint (Int.repr y)) tint m =
    Some (Vint (Int.repr (cint_cmod x y))).
Proof.
  intros m x y Hx Hy Hynz Hnoov.
  assert (Hdivs : Int.divs (Int.repr x) (Int.repr y) = Int.repr (cint_cdiv x y))
    by (unfold Int.divs, cint_cdiv; rewrite !Int.signed_repr by assumption; reflexivity).
  assert (Hmods : Int.mods (Int.repr x) (Int.repr y) = Int.repr (cint_cmod x y))
    by (unfold Int.mods, cint_cmod; rewrite !Int.signed_repr by assumption; reflexivity).
  assert (Hye : Int.eq (Int.repr y) Int.zero = false)
    by (rewrite int_eq_zero_iff_signed by exact Hy; apply Z.eqb_neq; exact Hynz).
  assert (Hov : (Int.eq (Int.repr x) (Int.repr Int.min_signed) &&
                 Int.eq (Int.repr y) Int.mone) = false).
  { generalize (Int.eq_spec (Int.repr x) (Int.repr Int.min_signed)).
    destruct (Int.eq (Int.repr x) (Int.repr Int.min_signed)); [| reflexivity].
    intro Hx0; generalize (Int.eq_spec (Int.repr y) Int.mone).
    destruct (Int.eq (Int.repr y) Int.mone); [| reflexivity].
    intro Hy0; exfalso; apply Hnoov; split.
    - apply (f_equal Int.signed) in Hx0;
      rewrite !Int.signed_repr in Hx0 by (unfold Int.min_signed, Int.max_signed in *; lia); exact Hx0.
    - apply (f_equal Int.signed) in Hy0; rewrite Int.signed_repr, Int.signed_mone in Hy0 by exact Hy; exact Hy0. }
  repeat split; try assumption;
  unfold tint, Cop.sem_div, Cop.sem_mod, Cop.sem_binarith, Cop.classify_binarith,
         Ctypes.typeconv, Cop.binarith_type, Cop.sem_cast, Cop.classify_cast, Cop.cast_int_int;
  destruct Archi.ptr64; cbv zeta beta iota; rewrite Hye, Hov; cbv [orb]; cbv beta iota;
  rewrite ?Hdivs, ?Hmods; reflexivity.
Qed.

Theorem bridge_cint_cdiv_cmod_unsigned : forall m x y,
  0 <= x <= Int.max_unsigned -> 0 <= y <= Int.max_unsigned -> y <> 0 ->
  Int.divu (Int.repr x) (Int.repr y) = Int.repr (cint_cdiv x y) /\
  Int.modu (Int.repr x) (Int.repr y) = Int.repr (cint_cmod x y) /\
  Cop.sem_div (Vint (Int.repr x)) (Tint I32 Unsigned noattr)
              (Vint (Int.repr y)) (Tint I32 Unsigned noattr) m =
    Some (Vint (Int.repr (cint_cdiv x y))) /\
  Cop.sem_mod (Vint (Int.repr x)) (Tint I32 Unsigned noattr)
              (Vint (Int.repr y)) (Tint I32 Unsigned noattr) m =
    Some (Vint (Int.repr (cint_cmod x y))).
Proof.
  intros m x y Hx Hy Hynz.
  assert (Hdivu : Int.divu (Int.repr x) (Int.repr y) = Int.repr (cint_cdiv x y))
    by (unfold Int.divu, cint_cdiv; rewrite !Int.unsigned_repr, Z.quot_div_nonneg by lia; reflexivity).
  assert (Hmodu : Int.modu (Int.repr x) (Int.repr y) = Int.repr (cint_cmod x y))
    by (unfold Int.modu, cint_cmod; rewrite !Int.unsigned_repr, Z.rem_mod_nonneg by lia; reflexivity).
  assert (Hye : Int.eq (Int.repr y) Int.zero = false).
  { generalize (Int.eq_spec (Int.repr y) Int.zero); destruct (Int.eq (Int.repr y) Int.zero); [| reflexivity].
    intro H; exfalso; apply Hynz; apply (f_equal Int.unsigned) in H;
    rewrite Int.unsigned_repr, Int.unsigned_zero in H by exact Hy; exact H. }
  repeat split; try assumption;
  unfold tint, Cop.sem_div, Cop.sem_mod, Cop.sem_binarith, Cop.classify_binarith,
         Ctypes.typeconv, Cop.binarith_type, Cop.sem_cast, Cop.classify_cast, Cop.cast_int_int;
  destruct Archi.ptr64; cbv zeta beta iota; rewrite Hye; cbv beta iota;
  rewrite ?Hdivu, ?Hmodu; reflexivity.
Qed.

Definition cint32_ctype (iota : cint) : option type :=
  match iota with
  | CBool => Some (Tint IBool Unsigned noattr)
  | UInt8 => Some (Tint I8 Unsigned noattr) | SInt8 => Some (Tint I8 Signed noattr)
  | UInt16 => Some (Tint I16 Unsigned noattr) | SInt16 => Some (Tint I16 Signed noattr)
  | UInt32 => Some (Tint I32 Unsigned noattr) | SInt32 => Some (Tint I32 Signed noattr)
  | _ => None
  end.

Lemma sem_cast_cint32_step : forall m iota t_src t_dst x,
  cint32_ctype iota = Some t_dst ->
  (exists sz sg, t_src = Tint sz sg noattr) ->
  (iota = CBool -> Int.min_signed <= x <= Int.max_signed \/ 0 <= x <= Int.max_unsigned) ->
  Cop.sem_cast (Vint (Int.repr x)) t_src t_dst m = Some (Vint (Int.repr (to_cint iota x))).
Proof.
  intros m iota t_src t_dst x Hty [sz [sg ->]] Hrng.
  destruct iota; simpl in Hty; try discriminate; inversion Hty; subst;
  unfold Cop.sem_cast, Cop.classify_cast, Cop.cast_int_int.
  - unfold to_cint; destruct (Hrng eq_refl) as [Hs | Hu].
    + rewrite int_eq_zero_iff_signed by exact Hs; destruct (Z.eqb x 0); reflexivity.
    + assert (Heq : Int.eq (Int.repr x) Int.zero = Z.eqb x 0).
      { generalize (Int.eq_spec (Int.repr x) Int.zero); destruct (Int.eq (Int.repr x) Int.zero); intro H.
        - apply (f_equal Int.unsigned) in H; rewrite Int.unsigned_repr, Int.unsigned_zero in H by exact Hu; subst; reflexivity.
        - symmetry; apply Z.eqb_neq; intro Hx0; subst; apply H; reflexivity. }
      rewrite Heq; destruct (Z.eqb x 0); reflexivity.
  - rewrite bridge_to_cint_uint8, Int.repr_unsigned; reflexivity.
  - rewrite bridge_to_cint_sint8, Int.repr_signed; reflexivity.
  - rewrite bridge_to_cint_uint16, Int.repr_unsigned; reflexivity.
  - rewrite bridge_to_cint_sint16, Int.repr_signed; reflexivity.
  - rewrite bridge_to_cint_uint32, Int.repr_unsigned; reflexivity.
  - rewrite bridge_to_cint_sint32, Int.repr_signed; reflexivity.
Qed.

Theorem bridge_simplify_range_comp_sem_cast : forall m iota iota' ty ty' x,
  cint32_ctype iota = Some ty -> cint32_ctype iota' = Some ty' ->
  Int.min_signed <= x <= Int.max_signed ->
  exists v1,
    Cop.sem_cast (Vint (Int.repr x)) tint ty' m = Some v1 /\
    Cop.sem_cast v1 ty' ty m = Some (Vint (Int.repr (simplify_range_comp iota iota' x))).
Proof.
  intros m iota iota' ty ty' x Hty Hty' Hx.
  exists (Vint (Int.repr (to_cint iota' x))); split.
  - apply sem_cast_cint32_step; [exact Hty' | exists I32, Signed; reflexivity | intro; left; exact Hx].
  - rewrite simplify_range_comp_sound; apply sem_cast_cint32_step; [exact Hty | |].
    + destruct iota'; simpl in Hty'; try discriminate; inversion Hty'; eauto.
    + intros _; pose proof (to_cint_in_range iota' x) as Hr.
      destruct iota'; simpl in Hty'; try discriminate;
      unfold cint_min, cint_max, cint_signed, cint_bits in Hr; simpl in Hr;
      unfold Int.min_signed, Int.max_signed, Int.max_unsigned, Int.modulus, Int.half_modulus;
      simpl; lia.
Qed.

Theorem bridge_clight_eval_add : forall ge e le m env e1 e2 t1 t2,
  typeof e1 = tint -> typeof e2 = tint ->
  Clight.eval_expr ge e le m e1 (Vint (Int.repr (eval_qint env t1))) ->
  Clight.eval_expr ge e le m e2 (Vint (Int.repr (eval_qint env t2))) ->
  Clight.eval_expr ge e le m (Ebinop Oadd e1 e2 tint)
    (Vint (Int.repr (eval_qint env (QIAdd t1 t2)))).
Proof.
  intros ge e le m env e1 e2 t1 t2 Ht1 Ht2 He1 He2.
  eapply eval_Ebinop; [exact He1 | exact He2 |]; rewrite Ht1, Ht2.
  unfold tint, Cop.sem_binary_operation, Cop.sem_add, Cop.classify_add, Cop.sem_binarith,
         Cop.classify_binarith, Ctypes.typeconv, Cop.binarith_type, Cop.sem_cast,
         Cop.classify_cast, Cop.cast_int_int.
  destruct Archi.ptr64; simpl; f_equal; f_equal; unfold Int.add;
  apply Int.eqm_samerepr; apply Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Theorem bridge_clight_eval_div_mod : forall ge e le m env e1 e2 t1 t2,
  typeof e1 = tint -> typeof e2 = tint ->
  Clight.eval_expr ge e le m e1 (Vint (Int.repr (eval_qint env t1))) ->
  Clight.eval_expr ge e le m e2 (Vint (Int.repr (eval_qint env t2))) ->
  Int.min_signed <= eval_qint env t1 <= Int.max_signed ->
  Int.min_signed <= eval_qint env t2 <= Int.max_signed ->
  eval_qint env t2 <> 0 ->
  ~ (eval_qint env t1 = Int.min_signed /\ eval_qint env t2 = -1) ->
  Clight.eval_expr ge e le m (Ebinop Odiv e1 e2 tint)
    (Vint (Int.repr (eval_qint env (QIDiv t1 t2)))) /\
  Clight.eval_expr ge e le m (Ebinop Omod e1 e2 tint)
    (Vint (Int.repr (eval_qint env (QIMod t1 t2)))).
Proof.
  intros ge e le m env e1 e2 t1 t2 Ht1 Ht2 He1 He2 Hr1 Hr2 Hnz Hnoov.
  pose proof (bridge_cint_cdiv_cmod_signed m _ _ Hr1 Hr2 Hnz Hnoov) as [_ [_ [Hdiv Hmod]]].
  split; eapply eval_Ebinop; try exact He1; try exact He2; rewrite Ht1, Ht2; simpl;
  [exact Hdiv | exact Hmod].
Qed.

Theorem bridge_clight_eval_cast_bool : forall ge e le m warn_unsigned e1 x,
  typeof e1 = tint -> Int.min_signed <= x <= Int.max_signed ->
  Clight.eval_expr ge e le m e1 (Vint (Int.repr x)) ->
  Clight.eval_expr ge e le m (Ecast e1 (Tint IBool Unsigned noattr))
    (Vint (Int.repr (to_cint CBool x))) /\
  Clight.eval_expr ge e le m (Ecast e1 (Tint IBool Unsigned noattr))
    (Vint (Int.repr (cint_downcast warn_unsigned CBool x))).
Proof.
  intros ge e le m warn_unsigned e1 x Ht1 Hx He1.
  split; eapply eval_Ecast; try exact He1; rewrite Ht1;
  [apply bridge_sem_cast_cbool | apply bridge_cint_downcast_cbool]; exact Hx.
Qed.

(* ========================================================================= *)
(* Section 2: Bitwise & Shifts -> CompCert Integers / Cop / Clight           *)
(* ========================================================================= *)

Lemma int_and_repr : forall x y, Int.and (Int.repr x) (Int.repr y) = Int.repr (z_land x y).
Proof.
  intros x y; apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_and, !Int.testbit_repr by exact Hi; unfold z_land; rewrite Z.land_spec; reflexivity.
Qed.

Lemma int_or_repr : forall x y, Int.or (Int.repr x) (Int.repr y) = Int.repr (z_lor x y).
Proof.
  intros x y; apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_or, !Int.testbit_repr by exact Hi; unfold z_lor; rewrite Z.lor_spec; reflexivity.
Qed.

Lemma int_xor_repr : forall x y, Int.xor (Int.repr x) (Int.repr y) = Int.repr (z_lxor x y).
Proof.
  intros x y; apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_xor, !Int.testbit_repr by exact Hi; unfold z_lxor; rewrite Z.lxor_spec; reflexivity.
Qed.

Theorem bridge_bitwise_int32_unsigned : forall x y,
  0 <= x < 2 ^ 32 -> 0 <= y < 2 ^ 32 ->
  Int.unsigned (Int.and (Int.repr x) (Int.repr y)) = z_land x y /\
  Int.unsigned (Int.or (Int.repr x) (Int.repr y)) = z_lor x y /\
  Int.unsigned (Int.xor (Int.repr x) (Int.repr y)) = z_lxor x y.
Proof.
  intros x y Hx Hy.
  assert (Hand : is_uint 32 (z_land x y)) by (apply is_uint_land_sound; [lia | exact Hx]).
  assert (Hor : is_uint 32 (z_lor x y)).
  { apply is_uint_from_testbit; [lia | intros k Hk]; unfold z_lor.
    rewrite Z.lor_spec, (is_uint_testbit_above 32 x k ltac:(lia) Hx Hk),
      (is_uint_testbit_above 32 y k ltac:(lia) Hy Hk); reflexivity. }
  assert (Hxor : is_uint 32 (z_lxor x y)).
  { apply is_uint_from_testbit; [lia | intros k Hk]; unfold z_lxor.
    rewrite Z.lxor_spec, (is_uint_testbit_above 32 x k ltac:(lia) Hx Hk),
      (is_uint_testbit_above 32 y k ltac:(lia) Hy Hk); reflexivity. }
  repeat split; [rewrite int_and_repr | rewrite int_or_repr | rewrite int_xor_repr];
  apply Int.unsigned_repr; unfold is_uint in *; change Int.max_unsigned with (2 ^ 32 - 1); lia.
Qed.

Lemma signed32_iff_signbit : forall z,
  Int.min_signed <= z <= Int.max_signed <->
  (forall k, 31 <= k -> Z.testbit z k = Z.testbit z 31).
Proof.
  intro z; change Int.min_signed with (-(2 ^ 31)); change Int.max_signed with (2 ^ 31 - 1); split.
  - intros Hz k Hk; destruct (Z_le_gt_dec 0 z) as [Hpos | Hneg].
    + assert (Hu : is_uint 31 z) by (unfold is_uint; lia).
      rewrite (is_uint_testbit_above 31 z k ltac:(lia) Hu Hk),
              (is_uint_testbit_above 31 z 31 ltac:(lia) Hu ltac:(lia)); reflexivity.
    + assert (Hu : is_uint 31 (Z.lnot z)) by (unfold is_uint, Z.lnot; lia).
      pose proof (is_uint_testbit_above 31 (Z.lnot z) k ltac:(lia) Hu Hk) as H1.
      pose proof (is_uint_testbit_above 31 (Z.lnot z) 31 ltac:(lia) Hu ltac:(lia)) as H2.
      rewrite Z.lnot_spec in H1, H2 by lia.
      destruct (Z.testbit z k), (Z.testbit z 31); simpl in *; try reflexivity; discriminate.
  - intro Hbits; destruct (Z.testbit z 31) eqn:Hs.
    + assert (Hu : is_uint 31 (Z.lnot z))
        by (apply is_uint_from_testbit; [lia | intros k Hk]; rewrite Z.lnot_spec by lia; rewrite (Hbits k Hk); reflexivity).
      unfold is_uint, Z.lnot in Hu; lia.
    + assert (Hu : is_uint 31 z)
        by (apply is_uint_from_testbit; [lia | intros k Hk]; apply Hbits; exact Hk).
      unfold is_uint in Hu; lia.
Qed.

Theorem bridge_bitwise_int32_signed : forall x y,
  Int.min_signed <= x <= Int.max_signed -> Int.min_signed <= y <= Int.max_signed ->
  Int.signed (Int.and (Int.repr x) (Int.repr y)) = z_land x y /\
  Int.signed (Int.or (Int.repr x) (Int.repr y)) = z_lor x y /\
  Int.signed (Int.xor (Int.repr x) (Int.repr y)) = z_lxor x y.
Proof.
  intros x y Hx Hy; rewrite signed32_iff_signbit in Hx, Hy.
  repeat split; [rewrite int_and_repr | rewrite int_or_repr | rewrite int_xor_repr];
  apply Int.signed_repr; apply signed32_iff_signbit; intros k Hk;
  unfold z_land, z_lor, z_lxor;
  rewrite ?Z.land_spec, ?Z.lor_spec, ?Z.lxor_spec, (Hx k Hk), (Hy k Hk); reflexivity.
Qed.

Theorem bridge_to_uint32_lnot : forall x,
  to_uint 32 (z_lnot x) = Int.unsigned (Int.not (Int.repr x)).
Proof.
  intro x; rewrite to_uint_lnot_rewrite_sound, Int.unsigned_not.
  unfold to_uint_lnot_rewrite; simpl (32 <=? 0).
  rewrite to_uint_eq_mod by lia; rewrite Int.unsigned_repr_eq.
  change Int.max_unsigned with (2 ^ 32 - 1); change Int.modulus with (2 ^ 32); reflexivity.
Qed.

Theorem bridge_shift_int32 : forall undef x n,
  0 <= n < 32 ->
  Int.unsigned (Int.shl (Int.repr x) (Int.repr n)) = to_uint 32 (lsl_sem undef x n) /\
  (0 <= x < 2 ^ 32 -> Int.unsigned (Int.shru (Int.repr x) (Int.repr n)) = lsr_sem undef x n) /\
  (Int.min_signed <= x <= Int.max_signed ->
   Int.signed (Int.shr (Int.repr x) (Int.repr n)) = lsr_sem undef x n).
Proof.
  intros undef x n Hn.
  assert (Hn0 : (0 <=? n) = true) by (apply Z.leb_le; lia).
  assert (Hnr : Int.unsigned (Int.repr n) = n)
    by (apply Int.unsigned_repr; change Int.max_unsigned with (2 ^ 32 - 1); lia).
  repeat split.
  - unfold lsl_sem; rewrite Hn0, to_uint_eq_mod by lia; change (2 ^ 32) with Int.modulus.
    rewrite <- Int.unsigned_repr_eq; f_equal; apply Int.same_bits_eq; intros i Hi.
    rewrite Int.bits_shl, Hnr by exact Hi; destruct (zlt i n).
    + rewrite Int.testbit_repr by exact Hi; rewrite Z.shiftl_spec by lia; symmetry; apply Z.testbit_neg_r; lia.
    + rewrite !Int.testbit_repr by (change Int.zwordsize with 32 in *; lia); rewrite Z.shiftl_spec by lia; reflexivity.
  - intro Hx; unfold lsr_sem, Int.shru; rewrite Hn0, Hnr.
    rewrite (Int.unsigned_repr x) by (change Int.max_unsigned with (2 ^ 32 - 1); lia).
    apply Int.unsigned_repr; rewrite Z.shiftr_div_pow2 by lia.
    assert (Hp : 1 <= 2 ^ n) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
    assert (Hlo : 0 <= x / 2 ^ n) by (apply Z.div_pos; lia).
    assert (Hhi : x / 2 ^ n <= x) by (apply Z.div_le_upper_bound; nia).
    change Int.max_unsigned with (2 ^ 32 - 1); lia.
  - intro Hx; unfold lsr_sem, Int.shr; rewrite Hn0, Hnr, (Int.signed_repr x) by exact Hx.
    apply Int.signed_repr; rewrite Z.shiftr_div_pow2 by lia.
    assert (Hp : 1 <= 2 ^ n) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
    pose proof (Z.div_mod x (2 ^ n) ltac:(lia)); pose proof (Z.mod_pos_bound x (2 ^ n) ltac:(lia)).
    unfold Int.min_signed, Int.max_signed, Int.half_modulus in *; simpl in *; nia.
Qed.

Theorem bridge_shift_int64 : forall undef x n,
  0 <= n < 64 ->
  Int64.unsigned (Int64.shl (Int64.repr x) (Int64.repr n)) = to_uint 64 (lsl_sem undef x n) /\
  (0 <= x < 2 ^ 64 -> Int64.unsigned (Int64.shru (Int64.repr x) (Int64.repr n)) = lsr_sem undef x n) /\
  (Int64.min_signed <= x <= Int64.max_signed ->
   Int64.signed (Int64.shr (Int64.repr x) (Int64.repr n)) = lsr_sem undef x n).
Proof.
  intros undef x n Hn.
  assert (Hn0 : (0 <=? n) = true) by (apply Z.leb_le; lia).
  assert (Hnr : Int64.unsigned (Int64.repr n) = n)
    by (apply Int64.unsigned_repr; change Int64.max_unsigned with (2 ^ 64 - 1); lia).
  repeat split.
  - unfold lsl_sem; rewrite Hn0, to_uint_eq_mod by lia; change (2 ^ 64) with Int64.modulus.
    rewrite <- Int64.unsigned_repr_eq; f_equal; apply Int64.same_bits_eq; intros i Hi.
    rewrite Int64.bits_shl, Hnr by exact Hi; destruct (zlt i n).
    + rewrite Int64.testbit_repr by exact Hi; rewrite Z.shiftl_spec by lia; symmetry; apply Z.testbit_neg_r; lia.
    + rewrite !Int64.testbit_repr by (change Int64.zwordsize with 64 in *; lia); rewrite Z.shiftl_spec by lia; reflexivity.
  - intro Hx; unfold lsr_sem, Int64.shru; rewrite Hn0, Hnr.
    rewrite (Int64.unsigned_repr x) by (change Int64.max_unsigned with (2 ^ 64 - 1); lia).
    apply Int64.unsigned_repr; rewrite Z.shiftr_div_pow2 by lia.
    assert (Hp : 1 <= 2 ^ n) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
    assert (Hlo : 0 <= x / 2 ^ n) by (apply Z.div_pos; lia).
    assert (Hhi : x / 2 ^ n <= x) by (apply Z.div_le_upper_bound; nia).
    change Int64.max_unsigned with (2 ^ 64 - 1); lia.
  - intro Hx; unfold lsr_sem, Int64.shr; rewrite Hn0, Hnr, (Int64.signed_repr x) by exact Hx.
    apply Int64.signed_repr; rewrite Z.shiftr_div_pow2 by lia.
    assert (Hp : 1 <= 2 ^ n) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
    pose proof (Z.div_mod x (2 ^ n) ltac:(lia)); pose proof (Z.mod_pos_bound x (2 ^ n) ltac:(lia)).
    unfold Int64.min_signed, Int64.max_signed, Int64.half_modulus in *; simpl in *; nia.
Qed.

Lemma int_ltu_iwordsize : forall n,
  0 <= n < 32 -> Int.ltu (Int.repr n) Int.iwordsize = true.
Proof.
  intros n Hn; unfold Int.ltu; rewrite Int.unsigned_repr by (change Int.max_unsigned with (2 ^ 32 - 1); lia).
  change (Int.unsigned Int.iwordsize) with 32; apply zlt_true; lia.
Qed.

Theorem bridge_cop_sem_shift : forall undef x n,
  0 <= n < 32 ->
  Cop.sem_shl (Vint (Int.repr x)) (Tint I32 Unsigned noattr)
              (Vint (Int.repr n)) (Tint I32 Unsigned noattr) =
    Some (Vint (Int.repr (to_uint 32 (lsl_sem undef x n)))) /\
  Cop.sem_shl (Vint (Int.repr x)) tint (Vint (Int.repr n)) tint =
    Some (Vint (Int.repr (to_uint 32 (lsl_sem undef x n)))) /\
  (0 <= x < 2 ^ 32 ->
   Cop.sem_shr (Vint (Int.repr x)) (Tint I32 Unsigned noattr)
               (Vint (Int.repr n)) (Tint I32 Unsigned noattr) =
     Some (Vint (Int.repr (lsr_sem undef x n)))) /\
  (Int.min_signed <= x <= Int.max_signed ->
   Cop.sem_shr (Vint (Int.repr x)) tint (Vint (Int.repr n)) tint =
     Some (Vint (Int.repr (lsr_sem undef x n)))).
Proof.
  intros undef x n Hn.
  pose proof (bridge_shift_int32 undef x n Hn) as [Hshl [Hshru Hshr]].
  pose proof (int_ltu_iwordsize n Hn) as Hlt.
  repeat split.
  - unfold Cop.sem_shl, Cop.sem_shift, Cop.classify_shift, Ctypes.typeconv; rewrite Hlt, <- Hshl, Int.repr_unsigned; reflexivity.
  - unfold tint, Cop.sem_shl, Cop.sem_shift, Cop.classify_shift, Ctypes.typeconv; rewrite Hlt, <- Hshl, Int.repr_unsigned; reflexivity.
  - intro Hx; unfold Cop.sem_shr, Cop.sem_shift, Cop.classify_shift, Ctypes.typeconv; rewrite Hlt, <- (Hshru Hx), Int.repr_unsigned; reflexivity.
  - intro Hx; unfold tint, Cop.sem_shr, Cop.sem_shift, Cop.classify_shift, Ctypes.typeconv; rewrite Hlt, <- (Hshr Hx), Int.repr_signed; reflexivity.
Qed.

Theorem bridge_smp_cmp_with_lsl : forall sa a p q b,
  sign_gamma sa a -> 0 <= p < 32 -> 0 <= q < 32 ->
  Int.min_signed <= Z.shiftl a p <= Int.max_signed ->
  Int.min_signed <= Z.shiftl a q <= Int.max_signed ->
  smp_cmp_with_lsl sa p q = Some b ->
  (Int.signed (Int.shl (Int.repr a) (Int.repr p)) <=?
   Int.signed (Int.shl (Int.repr a) (Int.repr q))) = b.
Proof.
  intros sa a p q b Hgamma Hp Hq Hbp Hbq Hsmp.
  assert (Hshl_s : forall k, 0 <= k < 32 ->
    Int.min_signed <= Z.shiftl a k <= Int.max_signed ->
    Int.signed (Int.shl (Int.repr a) (Int.repr k)) = lsl_sem (fun _ _ => 0) a k).
  { intros k Hk Hbk; pose proof (proj1 (bridge_shift_int32 (fun _ _ => 0) a k Hk)) as Hsk.
    assert (Hk0 : (0 <=? k) = true) by (apply Z.leb_le; lia); unfold lsl_sem in *; rewrite Hk0 in *.
    rewrite <- (Int.repr_unsigned (Int.shl (Int.repr a) (Int.repr k))), Hsk, to_uint_eq_mod by lia.
    change (2 ^ 32) with Int.modulus; rewrite <- Int.unsigned_repr_eq, Int.repr_unsigned, Int.signed_repr by exact Hbk; reflexivity. }
  rewrite (Hshl_s p Hp Hbp), (Hshl_s q Hq Hbq); eapply smp_cmp_with_lsl_sound; eassumption.
Qed.

Theorem bridge_smp_leq_with_lsr : forall x a y p,
  0 <= p < 32 ->
  (Int.min_signed <= x <= Int.max_signed ->
   (a <=? Int.signed (Int.shr (Int.repr x) (Int.repr p))) = smp_leq_with_lsr_lo x a p) /\
  (Int.min_signed <= a <= Int.max_signed ->
   (Int.signed (Int.shr (Int.repr a) (Int.repr p)) <=? y) = smp_leq_with_lsr_hi a y p).
Proof.
  intros x a y p Hp; split; intro Hr.
  - rewrite (proj2 (proj2 (bridge_shift_int32 (fun _ _ => 0) x p Hp)) Hr); apply smp_leq_with_lsr_lo_sound; lia.
  - rewrite (proj2 (proj2 (bridge_shift_int32 (fun _ _ => 0) a p Hp)) Hr); apply smp_leq_with_lsr_hi_sound; lia.
Qed.

Theorem bridge_clight_eval_bitwise : forall ge e le m e1 e2 x y,
  typeof e1 = Tint I32 Unsigned noattr -> typeof e2 = Tint I32 Unsigned noattr ->
  0 <= x < 2 ^ 32 -> 0 <= y < 2 ^ 32 ->
  Clight.eval_expr ge e le m e1 (Vint (Int.repr x)) ->
  Clight.eval_expr ge e le m e2 (Vint (Int.repr y)) ->
  Clight.eval_expr ge e le m (Ebinop Oand e1 e2 (Tint I32 Unsigned noattr)) (Vint (Int.repr (z_land x y))) /\
  Clight.eval_expr ge e le m (Ebinop Oor e1 e2 (Tint I32 Unsigned noattr)) (Vint (Int.repr (z_lor x y))) /\
  Clight.eval_expr ge e le m (Ebinop Oxor e1 e2 (Tint I32 Unsigned noattr)) (Vint (Int.repr (z_lxor x y))).
Proof.
  intros ge e le m e1 e2 x y Ht1 Ht2 Hx Hy He1 He2.
  repeat split; eapply eval_Ebinop; try exact He1; try exact He2; rewrite Ht1, Ht2;
  unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_or, Cop.sem_xor,
         Cop.sem_binarith, Cop.classify_binarith, Ctypes.typeconv, Cop.binarith_type,
         Cop.sem_cast, Cop.classify_cast, Cop.cast_int_int;
  destruct Archi.ptr64; simpl; rewrite ?int_and_repr, ?int_or_repr, ?int_xor_repr; reflexivity.
Qed.

Theorem bridge_clight_eval_shifts : forall ge e le m undef e1 e2 x n,
  0 <= n < 32 ->
  (typeof e1 = Tint I32 Unsigned noattr -> typeof e2 = Tint I32 Unsigned noattr ->
   0 <= x < 2 ^ 32 ->
   Clight.eval_expr ge e le m e1 (Vint (Int.repr x)) ->
   Clight.eval_expr ge e le m e2 (Vint (Int.repr n)) ->
   Clight.eval_expr ge e le m (Ebinop Oshl e1 e2 (Tint I32 Unsigned noattr))
     (Vint (Int.repr (to_uint 32 (lsl_sem undef x n)))) /\
   Clight.eval_expr ge e le m (Ebinop Oshr e1 e2 (Tint I32 Unsigned noattr))
     (Vint (Int.repr (lsr_sem undef x n)))) /\
  (typeof e1 = tint -> typeof e2 = tint -> Int.min_signed <= x <= Int.max_signed ->
   Clight.eval_expr ge e le m e1 (Vint (Int.repr x)) ->
   Clight.eval_expr ge e le m e2 (Vint (Int.repr n)) ->
   Clight.eval_expr ge e le m (Ebinop Oshr e1 e2 tint) (Vint (Int.repr (lsr_sem undef x n)))).
Proof.
  intros ge e le m undef e1 e2 x n Hn.
  pose proof (bridge_cop_sem_shift undef x n Hn) as [Hshlu [_ [Hshru Hshrs]]]; split.
  - intros Ht1 Ht2 Hx He1 He2; split; eapply eval_Ebinop; try exact He1; try exact He2;
    rewrite Ht1, Ht2; simpl; [exact Hshlu | exact (Hshru Hx)].
  - intros Ht1 Ht2 Hx He1 He2; eapply eval_Ebinop; try exact He1; try exact He2;
    rewrite Ht1, Ht2; simpl; exact (Hshrs Hx).
Qed.

(* ========================================================================= *)
(* Section 3: Floating-Point -> CompCert Floats / Cop / Clight               *)
(* ========================================================================= *)

Local Transparent Float32.cmp Float32.compare Float32.neg Float32.add Float32.sub
  Float32.mul Float32.div Float32.to_double Float.of_single Float.to_single
  Float32.to_bits Float32.of_bits Float.to_bits Float.of_bits Float32.zero Float32.of_int.

Lemma comparison_eq_dec : forall c1 c2 : Datatypes.comparison, {c1 = c2} + {c1 <> c2}.
Proof. decide equality. Qed.

Lemma f32_prec_gt_0_eq : f32_prec_gt_0 = eq_refl. Proof. apply (UIP_dec comparison_eq_dec). Qed.
Lemma f32_prec_lt_emax_eq : f32_prec_lt_emax = eq_refl. Proof. apply (UIP_dec comparison_eq_dec). Qed.
Lemma f64_prec_gt_0_eq : f64_prec_gt_0 = eq_refl. Proof. apply (UIP_dec comparison_eq_dec). Qed.
Lemma f64_prec_lt_emax_eq : f64_prec_lt_emax = eq_refl. Proof. apply (UIP_dec comparison_eq_dec). Qed.

Lemma B2BSN_build_nan : forall prec emax
  (n : {x : Binary.binary_float prec emax | Binary.is_nan prec emax x = true}),
  Binary.B2BSN prec emax (Binary.build_nan prec emax n) = B754_nan.
Proof. intros prec emax [x Hx]; destruct x; simpl in *; try discriminate; reflexivity. Qed.

Lemma B2BSN_binary_normalize : forall prec emax p1 p2 m z e s,
  Binary.B2BSN prec emax (Binary.binary_normalize prec emax p1 p2 m z e s) =
  BinarySingleNaN.binary_normalize prec emax p1 p2 m z e s.
Proof. intros; apply Binary.B2BSN_BSN2B'. Qed.

Lemma B2BSN_Bcompare : forall prec emax (x y : Binary.binary_float prec emax),
  Binary.Bcompare prec emax x y =
  @Bcompare prec emax (Binary.B2BSN prec emax x) (Binary.B2BSN prec emax y).
Proof. intros prec emax x y; destruct x, y; reflexivity. Qed.

Theorem bridge_f32_bool_val : forall m (x : float32),
  Cop.bool_val (Vsingle x) (Tfloat F32 noattr) m =
    Some (cfloat_f32_to_bool (Binary.B2BSN 24 128 x)).
Proof.
  intros m x; unfold Cop.bool_val, Cop.classify_bool, cfloat_f32_to_bool, f32_is_zero,
         Float32.cmp, Float32.compare, b32_compare, cmp_of_comparison.
  rewrite B2BSN_Bcompare; replace (Binary.B2BSN 24 128 Float32.zero) with f32_pos_zero by reflexivity.
  destruct (Bcompare (Binary.B2BSN 24 128 x) f32_pos_zero) as [[| |] |]; reflexivity.
Qed.

Theorem bridge_f32_bool_val_special : forall m (x : float32),
  Cop.bool_val (Vsingle (Float32.neg Float32.zero)) (Tfloat F32 noattr) m = Some false /\
  (Binary.is_nan 24 128 x = true ->
   Cop.bool_val (Vsingle x) (Tfloat F32 noattr) m = Some true).
Proof.
  intros m x; split; [rewrite bridge_f32_bool_val; reflexivity |].
  intro Hnan; rewrite bridge_f32_bool_val; destruct x; simpl in Hnan; try discriminate; reflexivity.
Qed.

Theorem bridge_f32_ops : forall (x y : float32),
  Binary.B2BSN 24 128 (Float32.neg x) = cfloat_f32_neg (Binary.B2BSN 24 128 x) /\
  Binary.B2BSN 24 128 (Float32.add x y) = cfloat_f32_add (Binary.B2BSN 24 128 x) (Binary.B2BSN 24 128 y) /\
  Binary.B2BSN 24 128 (Float32.sub x y) = cfloat_f32_sub (Binary.B2BSN 24 128 x) (Binary.B2BSN 24 128 y) /\
  Binary.B2BSN 24 128 (Float32.mul x y) = cfloat_f32_mul (Binary.B2BSN 24 128 x) (Binary.B2BSN 24 128 y) /\
  Binary.B2BSN 24 128 (Float32.div x y) = cfloat_f32_div (Binary.B2BSN 24 128 x) (Binary.B2BSN 24 128 y).
Proof.
  intros x y; repeat split.
  - unfold Float32.neg, Binary.Bopp, cfloat_f32_neg, b32_opp; destruct x; simpl; try reflexivity; apply B2BSN_build_nan.
  - unfold Float32.add, Binary.Bplus, cfloat_f32_add, b32_plus; rewrite Binary.B2BSN_BSN2B, f32_prec_gt_0_eq, f32_prec_lt_emax_eq; reflexivity.
  - unfold Float32.sub, Binary.Bminus, cfloat_f32_sub, b32_minus; rewrite Binary.B2BSN_BSN2B, f32_prec_gt_0_eq, f32_prec_lt_emax_eq; reflexivity.
  - unfold Float32.mul, Binary.Bmult, cfloat_f32_mul, b32_mult; rewrite Binary.B2BSN_BSN2B, f32_prec_gt_0_eq, f32_prec_lt_emax_eq; reflexivity.
  - unfold Float32.div, Binary.Bdiv, cfloat_f32_div, b32_div; rewrite Binary.B2BSN_BSN2B, f32_prec_gt_0_eq, f32_prec_lt_emax_eq; reflexivity.
Qed.

Theorem bridge_f32_f64_conv : forall (x : float32) (y : float),
  Binary.B2BSN 53 1024 (Float32.to_double x) = cfloat_f32_to_f64 (Binary.B2BSN 24 128 x) /\
  Binary.B2BSN 24 128 (Float.to_single y) = cfloat_f64_to_f32 (Binary.B2BSN 53 1024 y).
Proof.
  intros x y; split.
  - unfold Float32.to_double, Float.of_single, IEEE754_extra.Bconv, cfloat_f32_to_f64, cfloat_f32_to_f64_mode.
    destruct x; simpl; try reflexivity; rewrite B2BSN_binary_normalize, f64_prec_gt_0_eq, f64_prec_lt_emax_eq; reflexivity.
  - unfold Float.to_single, IEEE754_extra.Bconv, cfloat_f64_to_f32, cfloat_f64_to_f32_mode.
    destruct y; simpl; try reflexivity; rewrite B2BSN_binary_normalize, f32_prec_gt_0_eq, f32_prec_lt_emax_eq; reflexivity.
Qed.

Theorem bridge_membytes_f32_bits : forall (i : Z) (f : f32) (x : float32),
  (membytes_f32_of_int i = Some f -> Binary.B2BSN 24 128 (Float32.of_bits (Int.repr i)) = f) /\
  (Binary.is_nan 24 128 x = false ->
   Int.unsigned (Float32.to_bits x) = membytes_int_of_f32 (Binary.B2BSN 24 128 x)).
Proof.
  intros i f x; split.
  - intro Hsome; unfold membytes_f32_of_int in Hsome.
    destruct ((0 <=? i) && (i <? 2 ^ 32)) eqn:Hr; [| discriminate].
    apply andb_true_iff in Hr as [Hlo Hhi]; apply Z.leb_le in Hlo; apply Z.ltb_lt in Hhi; injection Hsome as <-.
    unfold Float32.of_bits, f32_of_bits; rewrite Int.unsigned_repr by (change Int.max_unsigned with (2 ^ 32 - 1); lia); reflexivity.
  - intro Hnn; unfold Float32.to_bits, membytes_int_of_f32, bits_of_f32.
    assert (Hbsn : Binary.BSN2B 24 128 f32_canonical_nan (Binary.B2BSN 24 128 x) = x)
      by (destruct x; simpl in *; try reflexivity; discriminate).
    rewrite Hbsn; apply Int.unsigned_repr.
    pose proof (bits_of_f32_range (Binary.B2BSN 24 128 x)) as Hr; unfold bits_of_f32 in Hr; rewrite Hbsn in Hr.
    change Int.max_unsigned with (2 ^ 32 - 1); lia.
Qed.

Theorem bridge_membytes_f64_bits : forall (i : Z) (f : f64) (x : float),
  (membytes_f64_of_int i = Some f -> Binary.B2BSN 53 1024 (Float.of_bits (Int64.repr i)) = f) /\
  (Binary.is_nan 53 1024 x = false ->
   Int64.unsigned (Float.to_bits x) = membytes_int_of_f64 (Binary.B2BSN 53 1024 x)).
Proof.
  intros i f x; split.
  - intro Hsome; unfold membytes_f64_of_int in Hsome.
    destruct ((0 <=? i) && (i <? 2 ^ 64)) eqn:Hr; [| discriminate].
    apply andb_true_iff in Hr as [Hlo Hhi]; apply Z.leb_le in Hlo; apply Z.ltb_lt in Hhi; injection Hsome as <-.
    unfold Float.of_bits, f64_of_bits; rewrite Int64.unsigned_repr by (change Int64.max_unsigned with (2 ^ 64 - 1); lia); reflexivity.
  - intro Hnn; unfold Float.to_bits, membytes_int_of_f64, bits_of_f64.
    assert (Hbsn : Binary.BSN2B 53 1024 f64_canonical_nan (Binary.B2BSN 53 1024 x) = x)
      by (destruct x; simpl in *; try reflexivity; discriminate).
    rewrite Hbsn; apply Int64.unsigned_repr.
    pose proof (bits_of_f64_range (Binary.B2BSN 53 1024 x)) as Hr; unfold bits_of_f64 in Hr; rewrite Hbsn in Hr.
    change Int64.max_unsigned with (2 ^ 64 - 1); lia.
Qed.

Theorem bridge_clight_eval_f32_add_div : forall ge e le m e1 e2 (x y : float32),
  typeof e1 = Tfloat F32 noattr -> typeof e2 = Tfloat F32 noattr ->
  Clight.eval_expr ge e le m e1 (Vsingle x) -> Clight.eval_expr ge e le m e2 (Vsingle y) ->
  (exists r, Clight.eval_expr ge e le m (Ebinop Oadd e1 e2 (Tfloat F32 noattr)) (Vsingle r) /\
             Binary.B2BSN 24 128 r = cfloat_f32_add (Binary.B2BSN 24 128 x) (Binary.B2BSN 24 128 y)) /\
  (exists r, Clight.eval_expr ge e le m (Ebinop Odiv e1 e2 (Tfloat F32 noattr)) (Vsingle r) /\
             Binary.B2BSN 24 128 r = cfloat_f32_div (Binary.B2BSN 24 128 x) (Binary.B2BSN 24 128 y)).
Proof.
  intros ge e le m e1 e2 x y Ht1 Ht2 He1 He2.
  pose proof (bridge_f32_ops x y) as [_ [Hadd [_ [_ Hdiv]]]]; split.
  - exists (Float32.add x y); split; [eapply eval_Ebinop; [exact He1 | exact He2 | rewrite Ht1, Ht2; reflexivity] | exact Hadd].
  - exists (Float32.div x y); split; [eapply eval_Ebinop; [exact He1 | exact He2 | rewrite Ht1, Ht2; reflexivity] | exact Hdiv].
Qed.

Theorem bridge_clight_eval_f32_div_one_neg_zero : forall ge e le m e1 e2,
  typeof e1 = Tfloat F32 noattr -> typeof e2 = Tfloat F32 noattr ->
  Clight.eval_expr ge e le m e1 (Vsingle (Float32.of_int Int.one)) ->
  Clight.eval_expr ge e le m e2 (Vsingle (Float32.neg Float32.zero)) ->
  exists r,
    Clight.eval_expr ge e le m (Ebinop Odiv e1 e2 (Tfloat F32 noattr)) (Vsingle r) /\
    Binary.B2BSN 24 128 r = f32_neg_inf /\
    Binary.B2BSN 24 128 r <> cfloat_f32_div f32_one (cfloat_f32_fold_upstream f32_neg_zero).
Proof.
  intros ge e le m e1 e2 Ht1 Ht2 He1 He2.
  destruct (bridge_clight_eval_f32_add_div ge e le m e1 e2
              (Float32.of_int Int.one) (Float32.neg Float32.zero) Ht1 Ht2 He1 He2)
    as [_ [r [Hev Hbsn]]]; exists r; split; [exact Hev |].
  assert (H1 : Binary.B2BSN 24 128 (Float32.of_int Int.one) = f32_one) by (apply B2SF_inj; vm_compute; reflexivity).
  assert (H0 : Binary.B2BSN 24 128 (Float32.neg Float32.zero) = f32_neg_zero) by reflexivity.
  rewrite H1, H0, cfloat_f32_div_one_neg_zero in Hbsn; split; [exact Hbsn |].
  rewrite Hbsn, cfloat_f32_div_one_neg_zero_upstream; discriminate.
Qed.

(* ========================================================================= *)
(* Section 4: Memory Models (Typed, Typed+ref, Typed+cast) -> CompCert       *)
(* ========================================================================= *)

Definition block_map : Type := Z -> option block.

Definition bmap_wf (bmap : block_map) : Prop :=
  bmap 0 = None /\ forall z1 z2 b, bmap z1 = Some b -> bmap z2 = Some b -> z1 = z2.

Definition wp_addr_to_val (bmap : block_map) (p : wp_addr) : option val :=
  match bmap (a_base p) with Some b => Some (Vptr b (Ptrofs.repr (4 * a_offset p))) | None => None end.

Definition typed_mem_rel (bmap : block_map) (alloc : alloc_table) (tm : typed_mem) (m : mem) : Prop :=
  bmap_wf bmap /\
  (forall z b, bmap z = Some b ->
     (0 < z -> Mem.range_perm m b 0 (4 * alloc z) Cur Writable) /\
     (z <> 0 -> Mem.range_perm m b 0 (4 * alloc z) Cur Readable)) /\
  (forall p b, bmap (a_base p) = Some b -> 0 <= a_offset p < alloc (a_base p) ->
     Mem.load Mint32 m b (4 * a_offset p) = Some (Vint (Int.repr (tm p)))).

Theorem bridge_valid_rw_compcert : forall bmap alloc tm m p n b,
  typed_mem_rel bmap alloc tm m -> valid_rw alloc p n = true -> 0 < n -> bmap (a_base p) = Some b ->
  Mem.range_perm m b (4 * a_offset p) (4 * (a_offset p + n)) Cur Writable /\
  (forall k, 0 <= k < n -> Mem.valid_access m Mint32 b (4 * (a_offset p + k)) Writable).
Proof.
  intros bmap alloc tm m p n b [_ [Hperm _]] Hrw Hn Hb.
  rewrite valid_rw_spec in Hrw; destruct Hrw as [| [Hpos [Hlo Hhi]]]; [lia |].
  destruct (Hperm (a_base p) b Hb) as [Hw _]; specialize (Hw Hpos); split.
  - intros ofs Hofs; apply Hw; lia.
  - intros k Hk; split; [intros ofs Hofs; unfold size_chunk in Hofs; apply Hw; lia
                        |unfold align_chunk; exists (a_offset p + k); lia].
Qed.

Theorem bridge_r_separated_disjoint : forall bmap p a q b_len bp bq,
  bmap_wf bmap -> r_separated p a q b_len = true -> 0 < a -> 0 < b_len ->
  bmap (a_base p) = Some bp -> bmap (a_base q) = Some bq ->
  bp <> bq \/ 4 * (a_offset p + a) <= 4 * a_offset q \/ 4 * (a_offset q + b_len) <= 4 * a_offset p.
Proof.
  intros bmap p a q b_len bp bq [_ Hinj] Hsep Ha Hb Hbp Hbq.
  unfold r_separated in Hsep; rewrite !orb_true_iff, negb_true_iff, Z.eqb_neq, !Z.leb_le in Hsep.
  destruct Hsep as [[[[H1 | H2] | Hbase] | Hlo] | Hhi]; try lia.
  left; intro Heq; subst bq; apply Hbase; eapply Hinj; eassumption.
Qed.

Theorem bridge_r_separated_load_store_other : forall bmap p q bp bq m m' v,
  bmap_wf bmap -> r_separated p 1 q 1 = true ->
  bmap (a_base p) = Some bp -> bmap (a_base q) = Some bq ->
  Mem.store Mint32 m bp (4 * a_offset p) v = Some m' ->
  Mem.load Mint32 m' bq (4 * a_offset q) = Mem.load Mint32 m bq (4 * a_offset q).
Proof.
  intros bmap p q bp bq m m' v Hwf Hsep Hbp Hbq Hst.
  pose proof (bridge_r_separated_disjoint bmap p 1 q 1 bp bq Hwf Hsep ltac:(lia) ltac:(lia) Hbp Hbq)
    as [Hneq | [H1 | H2]]; eapply Mem.load_store_other; try exact Hst;
    [left; congruence | right; right; unfold size_chunk; lia | right; left; unfold size_chunk; lia].
Qed.

Theorem bridge_tm_write_compcert : forall bmap alloc tm m p bp v,
  typed_mem_rel bmap alloc tm m -> valid_rw alloc p 1 = true -> bmap (a_base p) = Some bp ->
  exists m',
    Mem.store Mint32 m bp (4 * a_offset p) (Vint (Int.repr v)) = Some m' /\
    Mem.load Mint32 m' bp (4 * a_offset p) = Some (Vint (Int.repr (tm_write tm p v p))) /\
    (forall q bq, r_separated p 1 q 1 = true -> bmap (a_base q) = Some bq ->
       0 <= a_offset q < alloc (a_base q) ->
       Mem.load Mint32 m' bq (4 * a_offset q) = Some (Vint (Int.repr (tm_write tm p v q)))) /\
    typed_mem_rel bmap alloc (tm_write tm p v) m'.
Proof.
  intros bmap alloc tm m p bp v Hrel Hrw Hbp.
  pose proof (proj2 (bridge_valid_rw_compcert bmap alloc tm m p 1 bp Hrel Hrw ltac:(lia) Hbp) 0 ltac:(lia)) as Hva.
  replace (a_offset p + 0) with (a_offset p) in Hva by lia.
  destruct (Mem.valid_access_store m Mint32 bp (4 * a_offset p) (Vint (Int.repr v)) Hva) as [m' Hst].
  destruct Hrel as [Hwf [Hperm Hload]]; exists m'; split; [exact Hst | split; [| split]].
  - rewrite tm_read_write_same; eapply Mem.load_store_same in Hst; exact Hst.
  - intros q bq Hsep Hbq Hq_rng.
    rewrite (bridge_r_separated_load_store_other bmap p q bp bq m m' _ Hwf Hsep Hbp Hbq Hst), Hload by assumption.
    assert (Hneq : p <> q)
      by (intro Heq; subst q; rewrite r_separated_spec in Hsep; apply (Hsep p); unfold addr_in_range; lia).
    rewrite tm_read_write_other by exact Hneq; reflexivity.
  - split; [exact Hwf | split].
    + intros z b Hb; split; [intros Hpos ofs Hofs | intros Hnz ofs Hofs];
      eapply Mem.perm_store_1; try exact Hst;
      [apply (proj1 (Hperm z b Hb) Hpos); exact Hofs | apply (proj2 (Hperm z b Hb) Hnz); exact Hofs].
    + intros q bq Hbq Hq_rng; destruct (addr_eqb p q) eqn:Heq.
      * apply addr_eqb_spec in Heq; subst q; rewrite Hbp in Hbq; injection Hbq as <-.
        rewrite tm_read_write_same; eapply Mem.load_store_same in Hst; exact Hst.
      * apply addr_eqb_false_iff in Heq.
        assert (Hsep : r_separated p 1 q 1 = true).
        { unfold r_separated; rewrite !orb_true_iff, negb_true_iff, Z.eqb_neq, !Z.leb_le.
          destruct (Z.eq_dec (a_base p) (a_base q)) as [Hb | Hb]; [| left; left; right; exact Hb].
          destruct (Z_le_gt_dec (a_offset p + 1) (a_offset q)); [left; right; lia |].
          destruct (Z_le_gt_dec (a_offset q + 1) (a_offset p)); [right; lia |].
          exfalso; apply Heq; destruct p, q; simpl in *; f_equal; lia. }
        rewrite (bridge_r_separated_load_store_other bmap p q bp bq m m' _ Hwf Hsep Hbp Hbq Hst),
                Hload, tm_read_write_other by assumption; reflexivity.
Qed.

Theorem bridge_memloader_2d_get_compcert : forall bmap alloc tm m base_p b rows cols k1 k2,
  typed_mem_rel bmap alloc tm m -> valid_rd alloc base_p (rows * cols) = true ->
  bmap (a_base base_p) = Some b -> 0 <= k1 < rows -> 0 <= k2 < cols ->
  exists v,
    memloader_2d_get tm base_p rows cols k1 k2 = Some v /\
    Mem.load Mint32 m b (4 * (a_offset base_p + (k1 * cols + k2))) = Some (Vint (Int.repr v)).
Proof.
  intros bmap alloc tm m base_p b rows cols k1 k2 [_ [_ Hload]] Hrd Hb Hk1 Hk2.
  pose proof (memloader_2d_offset_bounds rows cols k1 k2 Hk1 Hk2) as Hlin.
  rewrite valid_rd_spec in Hrd; destruct Hrd as [Hle | [_ [Hlo Hhi]]]; [nia |].
  exists (tm (addr_shift base_p (k1 * cols + k2))); split;
    [apply memloader_2d_get_in_bounds; assumption
    |apply (Hload (addr_shift base_p (k1 * cols + k2)) b); simpl; [exact Hb | lia]].
Qed.

Definition chunk_to_memchunk (c : chunk_kind) : option memory_chunk :=
  match c with
  | CM_Bool | CM_U8 => Some Mint8unsigned | CM_S8 => Some Mint8signed
  | CM_U16 => Some Mint16unsigned | CM_S16 => Some Mint16signed
  | CM_U32 | CM_S32 => Some Mint32 | CM_U64 | CM_S64 => Some Mint64
  | CM_F32 => Some Mfloat32 | CM_F64 => Some Mfloat64 | _ => None
  end.

Theorem bridge_layout_fits_compcert : forall dst src i fd fs mc m b base_off,
  layout_fits dst src = true -> nth_error dst i = Some fd -> nth_error src i = Some fs ->
  chunk_to_memchunk (fl_chunk fs) = Some mc ->
  fl_byte_off fd = fl_byte_off fs /\ chunk_to_memchunk (fl_chunk fd) = Some mc /\
  Mem.load mc m b (base_off + fl_byte_off fd) = Mem.load mc m b (base_off + fl_byte_off fs) /\
  (forall v m', Mem.store mc m b (base_off + fl_byte_off fs) v = Some m' ->
     Mem.load mc m' b (base_off + fl_byte_off fd) = Some (Val.load_result mc v)).
Proof.
  intros dst src i fd fs mc m b base_off Hfits Hd Hs Hmc.
  apply layout_fits_sound in Hfits; subst dst; rewrite Hd in Hs; injection Hs as <-.
  repeat split; try assumption; intros v m' Hst; eapply Mem.load_store_same; exact Hst.
Qed.

Theorem bridge_typed_cast_u32_s32_alias_compcert : forall bh p m b ofs v m',
  0 <= v < 2147483648 -> Mem.store Mint32 m b ofs (Vint (Int.repr v)) = Some m' ->
  chunk_to_memchunk CM_U32 = Some Mint32 /\ chunk_to_memchunk CM_S32 = Some Mint32 /\
  Mem.load Mint32 m' b ofs = Some (Vint (Int.repr (bh_read_s32_le (bh_write_u32_le bh p v) p))) /\
  Mem.load Mint32 m' b ofs = Some (Vint (Int.repr v)).
Proof.
  intros bh p m b ofs v m' Hv Hst.
  pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hload; simpl in Hload.
  rewrite (bh_write_u32_read_s32_small bh p v Hv); repeat split; exact Hload.
Qed.

Theorem bridge_typed_ref_sassign_preserves_lifted :
  forall fe ge e le m bmap alloc tm p bp q bq e_ptr e_val v id_val v_lifted,
  typed_mem_rel bmap alloc tm m -> valid_rw alloc p 1 = true -> r_separated p 1 q 1 = true ->
  bmap (a_base p) = Some bp -> bmap (a_base q) = Some bq ->
  0 <= 4 * a_offset p /\ 4 * a_offset p + 4 <= Ptrofs.modulus ->
  typeof e_val = tint -> le ! id_val = Some v_lifted ->
  Clight.eval_expr ge e le m e_ptr (Vptr bp (Ptrofs.repr (4 * a_offset p))) ->
  Clight.eval_expr ge e le m e_val (Vint (Int.repr v)) ->
  exists le' m',
    ClightBigstep.exec_stmt fe ge e le m (Sassign (Ederef e_ptr tint) e_val) E0 le' m' Out_normal /\
    le' ! id_val = Some v_lifted /\
    Mem.load Mint32 m' bq (4 * a_offset q) = Mem.load Mint32 m bq (4 * a_offset q) /\
    typed_mem_rel bmap alloc (tm_write tm p v) m'.
Proof.
  intros fe ge e le m bmap alloc tm p bp q bq e_ptr e_val v id_val v_lifted
         Hrel Hrw Hsep Hbp Hbq Hofs Htv Hbyval Heptr Heval.
  destruct (bridge_tm_write_compcert bmap alloc tm m p bp v Hrel Hrw Hbp) as [m' [Hst [_ [_ Hrel']]]].
  exists le, m'; split; [| split; [| split]].
  - eapply exec_Sassign; [eapply eval_Ederef; exact Heptr | exact Heval | rewrite Htv; reflexivity |].
    eapply assign_loc_value; [reflexivity |].
    unfold Mem.storev; rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia);
    rewrite zle_true by (unfold size_chunk; lia); exact Hst.
  - exact Hbyval.
  - eapply bridge_r_separated_load_store_other; [exact (proj1 Hrel) | exact Hsep | exact Hbp | exact Hbq | exact Hst].
  - exact Hrel'.
Qed.

Theorem bridge_clight_sequence_assign_ifthenelse_qed_guard :
  forall fe ge e le m bmap alloc tm p bp q bq e_ptr e_val v id_val v_lifted
         a_cond s1 s2 t le' m'' out env g1 g2 v_cond,
  typed_mem_rel bmap alloc tm m -> valid_rw alloc p 1 = true -> r_separated p 1 q 1 = true ->
  bmap (a_base p) = Some bp -> bmap (a_base q) = Some bq ->
  0 <= 4 * a_offset p /\ 4 * a_offset p + 4 <= Ptrofs.modulus ->
  typeof e_val = tint -> le ! id_val = Some v_lifted ->
  Clight.eval_expr ge e le m e_ptr (Vptr bp (Ptrofs.repr (4 * a_offset p))) ->
  Clight.eval_expr ge e le m e_val (Vint (Int.repr v)) ->
  (forall m1, typed_mem_rel bmap alloc (tm_write tm p v) m1 ->
     Clight.eval_expr ge e le m1 a_cond v_cond /\
     Cop.bool_val v_cond (typeof a_cond) m1 = Some (eval_qbool env (QBAnd g1 g2)) /\
     ClightBigstep.exec_stmt fe ge e le m1
       (if eval_qbool env (qed_and g1 g2) then s1 else s2) t le' m'' out) ->
  exists m1,
    Mem.load Mint32 m1 bq (4 * a_offset q) = Mem.load Mint32 m bq (4 * a_offset q) /\
    ClightBigstep.exec_stmt fe ge e le m
      (Ssequence (Sassign (Ederef e_ptr tint) e_val) (Sifthenelse a_cond s1 s2)) t le' m'' out.
Proof.
  intros fe ge e le m bmap alloc tm p bp q bq e_ptr e_val v id_val v_lifted
         a_cond s1 s2 t le' m'' out env g1 g2 v_cond
         Hrel Hrw Hsep Hbp Hbq Hofs Htv Hbyval Heptr Heval Hcont.
  destruct (bridge_typed_ref_sassign_preserves_lifted fe ge e le m bmap alloc tm p bp q bq
              e_ptr e_val v id_val v_lifted Hrel Hrw Hsep Hbp Hbq Hofs Htv Hbyval Heptr Heval)
    as [le1 [m1 [Hass [_ [Hframe Hrel1]]]]].
  assert (Hle1 : le1 = le) by (inversion Hass; reflexivity); subst le1.
  destruct (Hcont m1 Hrel1) as [Hcond [Hbv Hbranch]]; rewrite qed_and_sound in Hbranch.
  exists m1; split; [exact Hframe | change t with (E0 ** t); eapply exec_Sseq_1; [exact Hass | eapply exec_Sifthenelse; eassumption]].
Qed.
