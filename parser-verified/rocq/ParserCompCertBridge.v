(* ParserCompCertBridge.v -- Stage 45 (Parser_core).

   Direct semantic bridge linking verified Parser_core theories
   (CLexerCore, CParserCore, LogicParserCore, LexerhackEnv) to upstream
   CompCert 3.18 (compcert.lib.Coqlib, Maps, Integers, Floats,
   compcert.common.AST, Values, compcert.cfrontend.Ctypes, Cop) and
   Flocq 4.2.2 (Core.Core, IEEE754.Binary):

   1. C99 integer literals (hex/oct/dec/bin) and CompCert machine
      integers (Int / Int64), plus C99 hex escape 64-bit wraparound
      (D2 #332) linked to Int64.unsigned (Int64.repr (2^64 + 65)) = 65;
   2. C99 decimal & hexadecimal float literals evaluated directly via
      CompCert Float.from_parsed / Float32.from_parsed with Flocq B2R
      exactness / inexactness theorems (0x1.8p+1 = 3, 0.5 = 1/2,
      0.1 <> 1/10);
   3. C99 expression evaluation and precedence linked to CompCert
      Int.add/sub/mul/divs/mods/and/xor/or and Cop binary semantics;
   4. C99 unary '+' integer promotion and sizeof(+c) (D11 #341) linked
      to Ctypes.sizeof, Ctypes.typeconv, and Cop.classify_binarith;
   5. ISO C99 6.7.5.3p11 parameter adjustment (D3 #333) linked to
      Ctypes.type and Ctypes.typeconv function-to-pointer decay. *)

From Stdlib Require Import ZArith QArith Reals Qreals Bool Eqdep_dec List Lia Lra.
From Flocq Require Import Core.Core IEEE754.Binary.
From compcert.lib Require Import Coqlib Maps Integers Floats.
From compcert.common Require Import AST Values Memory.
From compcert.cfrontend Require Import Ctypes Cop.
From ParserVerified Require Import ParserTypes CLexerCore LexerhackEnv
  CParserCore LogicParserCore.
Import ListNotations.
Open Scope Z_scope.

(* ================================================================== *)
(* 1. C99 integer literals & CompCert machine integers (Integers)      *)
(* ================================================================== *)

Lemma finish_c_int_le_u64 : forall base ds suf_bs lit,
  finish_c_int base ds suf_bs = Ok lit ->
  cil_val lit <= c_int_max_u64.
Proof.
  intros base ds suf_bs lit H.
  unfold finish_c_int in H.
  destruct (parse_int_suffix suf_bs) as [suf |]; [| discriminate].
  destruct (Z.leb (eval_digits (base_radix base) ds) c_int_max_u64) eqn:Hle;
    [| discriminate].
  inversion H; subst; simpl.
  apply Z.leb_le. exact Hle.
Qed.

Lemma lex_c_int_le_u64 : forall s lit,
  lex_c_int s = Ok lit ->
  cil_val lit <= c_int_max_u64.
Proof.
  intros s lit H. unfold lex_c_int in H.
  destruct s as [| b0 rest]; [discriminate |].
  destruct (Z.eqb b0 ch_0).
  - destruct rest as [| b1 rest2].
    + inversion H; simpl. unfold c_int_max_u64. lia.
    + destruct (Z.eqb b1 ch_x || Z.eqb b1 ch_X).
      * destruct (split_digits BaseHex rest2) as [ds suf_bs].
        destruct ds; [discriminate | eapply finish_c_int_le_u64; exact H].
      * destruct (Z.eqb b1 ch_b || Z.eqb b1 ch_B).
        -- destruct (split_digits BaseBin rest2) as [ds suf_bs].
           destruct ds; [discriminate | eapply finish_c_int_le_u64; exact H].
        -- destruct (split_digits BaseOct (b1 :: rest2)) as [ds suf_bs].
           eapply finish_c_int_le_u64; exact H.
  - destruct (is_dec_digit b0); [| discriminate].
    destruct (split_digits BaseDec (b0 :: rest)) as [ds suf_bs].
    destruct ds; [discriminate | eapply finish_c_int_le_u64; exact H].
Qed.

Theorem bridge_lex_c_int_u64_exact : forall s lit,
  lex_c_int s = Ok lit ->
  Int64.unsigned (Int64.repr (cil_val lit)) = cil_val lit.
Proof.
  intros s lit H.
  apply Int64.unsigned_repr.
  split.
  - eapply lex_c_int_nonneg; exact H.
  - change Int64.max_unsigned with c_int_max_u64.
    eapply lex_c_int_le_u64; exact H.
Qed.

Theorem bridge_lex_c_int_i32_exact : forall s lit,
  lex_c_int s = Ok lit ->
  cil_val lit <= Int.max_signed ->
  Int.signed (Int.repr (cil_val lit)) = cil_val lit /\
  Int.unsigned (Int.repr (cil_val lit)) = cil_val lit.
Proof.
  intros s lit H Hhi.
  assert (Hlo : 0 <= cil_val lit) by (eapply lex_c_int_nonneg; exact H).
  split.
  - apply Int.signed_repr.
    change Int.min_signed with (-2147483648).
    change Int.max_signed with 2147483647 in *.
    lia.
  - apply Int.unsigned_repr.
    change Int.max_unsigned with 4294967295.
    change Int.max_signed with 2147483647 in *.
    lia.
Qed.

(* Concrete witnesses for hex (0x1a), oct (077), dec (42), bin (0b1010). *)
Definition tok_lit_hex_0x1a : bstring := [48; 120; 49; 97].
Definition tok_lit_oct_077 : bstring := [48; 55; 55].
Definition tok_lit_dec_42 : bstring := [52; 50].
Definition tok_lit_bin_0b1010 : bstring := [48; 98; 49; 48; 49; 48].

Theorem bridge_lex_c_int_radices_compcert :
  (exists lit,
     lex_c_int tok_lit_hex_0x1a = Ok lit /\
     cil_base lit = BaseHex /\
     Int.unsigned (Int.repr (cil_val lit)) = 26 /\
     Int.signed (Int.repr (cil_val lit)) = 26 /\
     Int64.unsigned (Int64.repr (cil_val lit)) = 26) /\
  (exists lit,
     lex_c_int tok_lit_oct_077 = Ok lit /\
     cil_base lit = BaseOct /\
     Int.unsigned (Int.repr (cil_val lit)) = 63 /\
     Int.signed (Int.repr (cil_val lit)) = 63 /\
     Int64.unsigned (Int64.repr (cil_val lit)) = 63) /\
  (exists lit,
     lex_c_int tok_lit_dec_42 = Ok lit /\
     cil_base lit = BaseDec /\
     Int.unsigned (Int.repr (cil_val lit)) = 42 /\
     Int.signed (Int.repr (cil_val lit)) = 42 /\
     Int64.unsigned (Int64.repr (cil_val lit)) = 42) /\
  (exists lit,
     lex_c_int tok_lit_bin_0b1010 = Ok lit /\
     cil_base lit = BaseBin /\
     Int.unsigned (Int.repr (cil_val lit)) = 10 /\
     Int.signed (Int.repr (cil_val lit)) = 10 /\
     Int64.unsigned (Int64.repr (cil_val lit)) = 10).
Proof.
  repeat split.
  - exists (mkCIntLit BaseHex 26 SufNone). vm_compute. repeat split; reflexivity.
  - exists (mkCIntLit BaseOct 63 SufNone). vm_compute. repeat split; reflexivity.
  - exists (mkCIntLit BaseDec 42 SufNone). vm_compute. repeat split; reflexivity.
  - exists (mkCIntLit BaseBin 10 SufNone). vm_compute. repeat split; reflexivity.
Qed.

(* C99 hex escape 64-bit wraparound (D2, #332) linked to Int64.repr. *)
Lemma eval_hex_digits_u64_mod_aux : forall ds acc v,
  eval_hex_digits_res acc ds = Ok v ->
  eval_hex_digits_u64_res (Z.modulo acc Int64.modulus) ds =
    Ok (Z.modulo v Int64.modulus).
Proof.
  induction ds as [| b tl IH]; intros acc v H; simpl in *.
  - inversion H; subst. reflexivity.
  - destruct (hex_digit_val b) as [d |] eqn:Ed; [| discriminate].
    change u64_modulus with Int64.modulus.
    assert (Hmod : ((acc mod Int64.modulus) * 16 + d) mod Int64.modulus =
                   (acc * 16 + d) mod Int64.modulus).
    { assert (HM : Int64.modulus <> 0)
        by (change Int64.modulus with 18446744073709551616; lia).
      rewrite Zplus_mod, Zmult_mod, Zmod_mod, <- Zmult_mod, <- Zplus_mod.
      reflexivity. }
    rewrite Hmod.
    apply IH. exact H.
Qed.

Theorem bridge_eval_hex_u64_int64 : forall ds v,
  eval_hex_digits_res 0 ds = Ok v ->
  eval_hex_digits_u64_res 0 ds = Ok (Int64.unsigned (Int64.repr v)).
Proof.
  intros ds v H.
  rewrite Int64.unsigned_repr_eq.
  change 0 with (Z.modulo 0 Int64.modulus) at 1.
  apply eval_hex_digits_u64_mod_aux. exact H.
Qed.

Definition hex_escape_d2_digits : bstring :=
  [49; 48; 48; 48; 48; 48; 48; 48; 48; 48; 48; 48; 48; 48; 48; 52; 49].

Theorem bridge_hex_escape_u64_wraparound_compcert :
  eval_hex_digits_res 0 hex_escape_d2_digits = Ok (2 ^ 64 + 65) /\
  Int64.unsigned (Int64.repr (2 ^ 64 + 65)) = 65 /\
  decode_c_hex_escape_upstream ch_x hex_escape_d2_digits 255 =
    Ok (Int64.unsigned (Int64.repr (2 ^ 64 + 65))) /\
  decode_c_hex_escape ch_x hex_escape_d2_digits 255 = Err ErrHexOverflow.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(* ================================================================== *)
(* 2. C99 decimal & hex float literals (Floats + Flocq IEEE754.Binary) *)
(* ================================================================== *)

Inductive compcert_float_val : Type :=
  | CFVal32 (f : float32)
  | CFVal64 (f : float).

Definition c_float_lit_base (lit : c_float_lit) : positive :=
  if cfl_hex lit then 2%positive else 10%positive.

Definition eval_c_float64 (lit : c_float_lit) : float :=
  Float.from_parsed (c_float_lit_base lit) (cfl_mant lit) (cfl_exp lit).

Definition eval_c_float32 (lit : c_float_lit) : float32 :=
  Float32.from_parsed (c_float_lit_base lit) (cfl_mant lit) (cfl_exp lit).

Definition eval_c_float_lit (lit : c_float_lit) : compcert_float_val :=
  match cfl_prec lit with
  | FSingle => CFVal32 (eval_c_float32 lit)
  | FDouble => CFVal64 (eval_c_float64 lit)
  end.

Definition q_of_mant_exp (s : bool) (m : positive) (e : Z) : Q :=
  let n := if s then Z.neg m else Z.pos m in
  match e with
  | Z0 => Qmake n 1%positive
  | Zpos p => Qmake (n * Z.pow_pos 2 p) 1%positive
  | Zneg p => Qmake n (Pos.pow 2%positive p)
  end.

Definition q_of_binary {prec emax : Z} (f : binary_float prec emax) : option Q :=
  match f with
  | B754_zero _ _ _ => Some (0 # 1)%Q
  | B754_finite _ _ s m e _ => Some (q_of_mant_exp s m e)
  | _ => None
  end.

Lemma Q2R_mant_exp : forall s m e,
  Q2R (q_of_mant_exp s m e) = F2R (Float radix2 (cond_Zopp s (Z.pos m)) e).
Proof.
  intros s m e. unfold F2R, q_of_mant_exp, Q2R. simpl.
  assert (Hn : (if s then Z.neg m else Z.pos m) = cond_Zopp s (Z.pos m))
    by (destruct s; reflexivity).
  rewrite Hn. destruct e as [| p | p]; simpl.
  - rewrite Rinv_1. reflexivity.
  - rewrite Rinv_1, Rmult_1_r, mult_IZR. f_equal.
  - f_equal. rewrite Pos2Z.inj_pow_pos. reflexivity.
Qed.

Theorem bridge_q_of_binary_b2r : forall prec emax (f : binary_float prec emax) q,
  q_of_binary f = Some q ->
  Q2R q = @B2R prec emax f.
Proof.
  intros prec emax f q H.
  destruct f as [s | s | | s m e Hb]; simpl in H; try discriminate.
  - inversion H; subst. unfold Q2R. simpl. lra.
  - inversion H; subst. apply Q2R_mant_exp.
Qed.

(* Hex float 0x1.8p+1 = 0x18 * 2^(-4 + 1) = 24 * 2^(-3) = 3 * 2^0 = 3.0. *)
Definition cfl_hex_0x1_8p1_f64 : c_float_lit :=
  mkCFloatLit true 24%positive (-3) FDouble.

Definition cfl_hex_0x1_8p1_f32 : c_float_lit :=
  mkCFloatLit true 24%positive (-3) FSingle.

Definition cfl_dec_0_5_f64 : c_float_lit :=
  mkCFloatLit false 5%positive (-1) FDouble.

Definition cfl_dec_0_1_f64 : c_float_lit :=
  mkCFloatLit false 1%positive (-1) FDouble.

Lemma bridge_b2r_eq_q : forall prec emax (f : binary_float prec emax) q q0,
  q_of_binary f = Some q ->
  Qeq_bool q q0 = true ->
  @B2R prec emax f = Q2R q0.
Proof.
  intros prec emax f q q0 Hq Heq.
  rewrite <- (bridge_q_of_binary_b2r _ _ _ q Hq).
  apply Qeq_eqR. apply Qeq_bool_iff. exact Heq.
Qed.

Definition bf_parts {prec emax : Z} (f : binary_float prec emax)
  : option (bool * positive * Z) :=
  match f with
  | B754_finite _ _ s m e _ => Some (s, m, e)
  | _ => None
  end.

Lemma B754_finite_eq_of_parts : forall prec emax (f1 f2 : binary_float prec emax) s m e,
  bf_parts f1 = Some (s, m, e) ->
  bf_parts f2 = Some (s, m, e) ->
  f1 = f2.
Proof.
  intros prec emax f1 f2 s m e H1 H2.
  destruct f1 as [| | | s1 m1 e1 Hb1]; try discriminate.
  destruct f2 as [| | | s2 m2 e2 Hb2]; try discriminate.
  inversion H1; inversion H2; subst.
  f_equal. apply UIP_dec. exact bool_dec.
Qed.

Theorem bridge_hex_float_0x1_8p1_exact :
  @B2R 53 1024 (Float.from_parsed 2 3 0) = 3%R /\
  @B2R 53 1024 (eval_c_float64 cfl_hex_0x1_8p1_f64) = 3%R /\
  eval_c_float_lit cfl_hex_0x1_8p1_f64 = CFVal64 (Float.from_parsed 2 3 0) /\
  Float.to_bits (eval_c_float64 cfl_hex_0x1_8p1_f64) =
    Float.to_bits (Float.from_parsed 2 3 0) /\
  @B2R 24 128 (eval_c_float32 cfl_hex_0x1_8p1_f32) = 3%R.
Proof.
  assert (H2 : eval_c_float64 cfl_hex_0x1_8p1_f64 = Float.from_parsed 2 3 0).
  { eapply B754_finite_eq_of_parts with
      (s := false) (m := 6755399441055744%positive) (e := -51);
      vm_compute; reflexivity. }
  assert (Hr1 : @B2R 53 1024 (Float.from_parsed 2 3 0) = 3%R).
  { destruct (q_of_binary (Float.from_parsed 2 3 0)) as [q |] eqn:Hq.
    - rewrite (bridge_b2r_eq_q _ _ _ q (3 # 1) Hq).
      + unfold Q2R. simpl. lra.
      + vm_compute in Hq. inversion Hq; subst. vm_compute. reflexivity.
    - vm_compute in Hq. discriminate. }
  assert (Hr3 : @B2R 24 128 (eval_c_float32 cfl_hex_0x1_8p1_f32) = 3%R).
  { destruct (q_of_binary (eval_c_float32 cfl_hex_0x1_8p1_f32)) as [q |] eqn:Hq.
    - rewrite (bridge_b2r_eq_q _ _ _ q (3 # 1) Hq).
      + unfold Q2R. simpl. lra.
      + vm_compute in Hq. inversion Hq; subst. vm_compute. reflexivity.
    - vm_compute in Hq. discriminate. }
  split; [exact Hr1 |].
  split; [rewrite H2; exact Hr1 |].
  split; [unfold eval_c_float_lit; simpl; rewrite H2; reflexivity |].
  split; [rewrite H2; reflexivity | exact Hr3].
Qed.

Theorem bridge_dec_float_0_5_exact :
  eval_c_float_lit cfl_dec_0_5_f64 = CFVal64 (Float.from_parsed 10 5 (-1)) /\
  @B2R 53 1024 (Float.from_parsed 10 5 (-1)) = (1 / 2)%R.
Proof.
  split; [reflexivity |].
  destruct (q_of_binary (Float.from_parsed 10 5 (-1))) as [q |] eqn:Hq.
  - rewrite (bridge_b2r_eq_q _ _ _ q (1 # 2) Hq).
    + unfold Q2R. simpl. lra.
    + vm_compute in Hq. inversion Hq; subst. vm_compute. reflexivity.
  - vm_compute in Hq. discriminate.
Qed.

Theorem bridge_dec_float_0_1_inexact :
  eval_c_float_lit cfl_dec_0_1_f64 = CFVal64 (Float.from_parsed 10 1 (-1)) /\
  @B2R 53 1024 (Float.from_parsed 10 1 (-1)) <> (1 / 10)%R.
Proof.
  split; [reflexivity |].
  destruct (q_of_binary (Float.from_parsed 10 1 (-1))) as [q |] eqn:Hq.
  - rewrite <- (bridge_q_of_binary_b2r _ _ _ q Hq).
    replace (1 / 10)%R with (Q2R (1 # 10)) by (unfold Q2R; simpl; lra).
    intro Heq. apply eqR_Qeq in Heq. apply Qeq_bool_iff in Heq.
    vm_compute in Hq. inversion Hq; subst q.
    vm_compute in Heq. discriminate.
  - vm_compute in Hq. discriminate.
Qed.

(* ================================================================== *)
(* 3. C99 expression evaluation & CompCert Cop / Integers              *)
(* ================================================================== *)

Theorem bridge_eval_c_add_compcert : forall env a b,
  Int.min_signed <= a <= Int.max_signed ->
  Int.min_signed <= b <= Int.max_signed ->
  Int.min_signed <= a + b <= Int.max_signed ->
  eval_c_expr env (CEBinop CBAdd (CEConst a) (CEConst b)) =
    Some (Int.signed (Int.add (Int.repr a) (Int.repr b))).
Proof.
  intros env a b Ha Hb Hab. simpl. f_equal.
  rewrite Int.add_signed, (Int.signed_repr a Ha), (Int.signed_repr b Hb),
          (Int.signed_repr (a + b) Hab).
  reflexivity.
Qed.

Theorem bridge_eval_c_sub_compcert : forall env a b,
  Int.min_signed <= a <= Int.max_signed ->
  Int.min_signed <= b <= Int.max_signed ->
  Int.min_signed <= a - b <= Int.max_signed ->
  eval_c_expr env (CEBinop CBSub (CEConst a) (CEConst b)) =
    Some (Int.signed (Int.sub (Int.repr a) (Int.repr b))).
Proof.
  intros env a b Ha Hb Hab. simpl. f_equal.
  rewrite Int.sub_signed, (Int.signed_repr a Ha), (Int.signed_repr b Hb),
          (Int.signed_repr (a - b) Hab).
  reflexivity.
Qed.

Theorem bridge_eval_c_mul_compcert : forall env a b,
  Int.min_signed <= a <= Int.max_signed ->
  Int.min_signed <= b <= Int.max_signed ->
  Int.min_signed <= a * b <= Int.max_signed ->
  eval_c_expr env (CEBinop CBMul (CEConst a) (CEConst b)) =
    Some (Int.signed (Int.mul (Int.repr a) (Int.repr b))).
Proof.
  intros env a b Ha Hb Hab. simpl. f_equal.
  rewrite Int.mul_signed, (Int.signed_repr a Ha), (Int.signed_repr b Hb),
          (Int.signed_repr (a * b) Hab).
  reflexivity.
Qed.

Theorem bridge_eval_c_div_compcert : forall env a b,
  Int.min_signed <= a <= Int.max_signed ->
  Int.min_signed <= b <= Int.max_signed ->
  b <> 0 ->
  ~(a = Int.min_signed /\ b = -1) ->
  eval_c_expr env (CEBinop CBDiv (CEConst a) (CEConst b)) =
    Some (Int.signed (Int.divs (Int.repr a) (Int.repr b))).
Proof.
  intros env a b Ha Hb Hb0 Hnoovf. simpl.
  destruct (Z.eqb_spec b 0); [contradiction |].
  f_equal. unfold Int.divs.
  rewrite (Int.signed_repr a Ha), (Int.signed_repr b Hb).
  symmetry. apply Int.signed_repr.
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *.
  destruct (Z.eq_dec b 1) as [-> | Hb1].
  - rewrite Z.quot_1_r. lia.
  - destruct (Z.eq_dec b (-1)) as [-> | Hbm1].
    + change (-1) with (- (1)). rewrite Z.quot_opp_r, Z.quot_1_r by lia. lia.
    + assert (Habsq : Z.abs (Z.quot a b) = Z.quot (Z.abs a) (Z.abs b)).
      { rewrite <- Z.quot_abs by lia. reflexivity. }
      pose proof (Z.abs_nonneg a). pose proof (Z.abs_nonneg b).
      assert (Hb2 : 2 <= Z.abs b) by (destruct (Z.abs_spec b) as [[_ E] | [_ E]]; lia).
      assert (Ha2 : Z.abs a <= 2147483648) by (destruct (Z.abs_spec a) as [[_ E] | [_ E]]; lia).
      rewrite (Z.quot_div_nonneg (Z.abs a) (Z.abs b)) in Habsq by lia.
      assert (H1 : Z.abs a / Z.abs b <= Z.abs a / 2) by (apply Z.div_le_compat_l; lia).
      assert (H2 : Z.abs a / 2 <= 2147483648 / 2) by (apply Z.div_le_mono; lia).
      change (2147483648 / 2) with 1073741824 in H2.
      destruct (Z.abs_spec (Z.quot a b)) as [[_ Eq] | [_ Eq]]; lia.
Qed.

Theorem bridge_eval_c_mod_compcert : forall env a b,
  Int.min_signed <= a <= Int.max_signed ->
  Int.min_signed <= b <= Int.max_signed ->
  b <> 0 ->
  eval_c_expr env (CEBinop CBMod (CEConst a) (CEConst b)) =
    Some (Int.signed (Int.mods (Int.repr a) (Int.repr b))).
Proof.
  intros env a b Ha Hb Hb0. simpl.
  destruct (Z.eqb_spec b 0); [contradiction |].
  f_equal. unfold Int.mods.
  rewrite (Int.signed_repr a Ha), (Int.signed_repr b Hb).
  symmetry. apply Int.signed_repr.
  pose proof (Z.rem_bound_abs a b Hb0).
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *.
  pose proof (Z.abs_le (Z.rem a b) (Z.abs b - 1)).
  destruct (Z.abs_spec b) as [[_ E] | [_ E]]; rewrite E in *; lia.
Qed.

Theorem bridge_eval_c_and_compcert : forall env a b,
  Int.min_signed <= a <= Int.max_signed ->
  Int.min_signed <= b <= Int.max_signed ->
  eval_c_expr env (CEBinop CBAnd (CEConst a) (CEConst b)) =
    Some (Int.signed (Int.and (Int.repr a) (Int.repr b))).
Proof.
  intros env a b Ha Hb. simpl. f_equal.
  symmetry. apply Z.bits_inj'. intros i Hi.
  rewrite Int.bits_signed by lia.
  rewrite Int.bits_and by (destruct (zlt i Int.zwordsize); change Int.zwordsize with 32 in *; lia).
  rewrite <- !Int.bits_signed by lia.
  rewrite (Int.signed_repr a Ha), (Int.signed_repr b Hb).
  rewrite Z.land_spec. reflexivity.
Qed.

Theorem bridge_eval_c_xor_compcert : forall env a b,
  Int.min_signed <= a <= Int.max_signed ->
  Int.min_signed <= b <= Int.max_signed ->
  eval_c_expr env (CEBinop CBXor (CEConst a) (CEConst b)) =
    Some (Int.signed (Int.xor (Int.repr a) (Int.repr b))).
Proof.
  intros env a b Ha Hb. simpl. f_equal.
  symmetry. apply Z.bits_inj'. intros i Hi.
  rewrite Int.bits_signed by lia.
  rewrite Int.bits_xor by (destruct (zlt i Int.zwordsize); change Int.zwordsize with 32 in *; lia).
  rewrite <- !Int.bits_signed by lia.
  rewrite (Int.signed_repr a Ha), (Int.signed_repr b Hb).
  rewrite Z.lxor_spec. reflexivity.
Qed.

Theorem bridge_eval_c_or_compcert : forall env a b,
  Int.min_signed <= a <= Int.max_signed ->
  Int.min_signed <= b <= Int.max_signed ->
  eval_c_expr env (CEBinop CBOr (CEConst a) (CEConst b)) =
    Some (Int.signed (Int.or (Int.repr a) (Int.repr b))).
Proof.
  intros env a b Ha Hb. simpl. f_equal.
  symmetry. apply Z.bits_inj'. intros i Hi.
  rewrite Int.bits_signed by lia.
  rewrite Int.bits_or by (destruct (zlt i Int.zwordsize); change Int.zwordsize with 32 in *; lia).
  rewrite <- !Int.bits_signed by lia.
  rewrite (Int.signed_repr a Ha), (Int.signed_repr b Hb).
  rewrite Z.lor_spec. reflexivity.
Qed.

Theorem bridge_eval_c_div_neg7_2_compcert : forall env,
  eval_c_expr env (CEBinop CBDiv (CEConst (-7)) (CEConst 2)) = Some (-3) /\
  Int.divs (Int.repr (-7)) (Int.repr 2) = Int.repr (-3) /\
  Int.signed (Int.divs (Int.repr (-7)) (Int.repr 2)) = -3 /\
  eval_c_expr env (CEBinop CBMod (CEConst (-7)) (CEConst 2)) = Some (-1) /\
  Int.mods (Int.repr (-7)) (Int.repr 2) = Int.repr (-1).
Proof.
  intro env. repeat split; vm_compute; reflexivity.
Qed.

Definition c_int32_ty : Ctypes.type := Tint I32 Signed noattr.

Lemma sem_cast_int32_id : forall n m,
  Cop.sem_cast (Vint n) c_int32_ty c_int32_ty m = Some (Vint n).
Proof.
  intros n m. reflexivity.
Qed.

Theorem bridge_eval_c_cop_sem_div : forall env m a b v,
  Int.min_signed <= a <= Int.max_signed ->
  Int.min_signed <= b <= Int.max_signed ->
  b <> 0 ->
  ~(a = Int.min_signed /\ b = -1) ->
  eval_c_expr env (CEBinop CBDiv (CEConst a) (CEConst b)) = Some v ->
  Cop.sem_div (Vint (Int.repr a)) c_int32_ty (Vint (Int.repr b)) c_int32_ty m =
    Some (Vint (Int.repr v)).
Proof.
  intros env m a b v Ha Hb Hb0 Hnoovf Heval.
  pose proof (bridge_eval_c_div_compcert env a b Ha Hb Hb0 Hnoovf) as Hdiv.
  rewrite Heval in Hdiv. inversion Hdiv; subst v.
  unfold Cop.sem_div, Cop.sem_binarith.
  change (Cop.classify_binarith c_int32_ty c_int32_ty) with (Cop.bin_case_i Signed).
  change (Cop.binarith_type (Cop.bin_case_i Signed)) with c_int32_ty.
  rewrite !sem_cast_int32_id.
  pose proof (Int.eq_spec (Int.repr b) Int.zero) as Ez.
  destruct (Int.eq (Int.repr b) Int.zero).
  { exfalso. apply Hb0. rewrite <- (Int.signed_repr b Hb), Ez. reflexivity. }
  pose proof (Int.eq_spec (Int.repr a) (Int.repr Int.min_signed)) as Ea.
  destruct (Int.eq (Int.repr a) (Int.repr Int.min_signed)).
  { pose proof (Int.eq_spec (Int.repr b) Int.mone) as Eb.
    destruct (Int.eq (Int.repr b) Int.mone).
    - exfalso. apply Hnoovf. split.
      + rewrite <- (Int.signed_repr a Ha), Ea. reflexivity.
      + rewrite <- (Int.signed_repr b Hb), Eb. reflexivity.
    - simpl. rewrite Int.repr_signed. reflexivity. }
  simpl. rewrite Int.repr_signed. reflexivity.
Qed.

Theorem bridge_eval_c_cop_sem_mod : forall env m a b v,
  Int.min_signed <= a <= Int.max_signed ->
  Int.min_signed <= b <= Int.max_signed ->
  b <> 0 ->
  ~(a = Int.min_signed /\ b = -1) ->
  eval_c_expr env (CEBinop CBMod (CEConst a) (CEConst b)) = Some v ->
  Cop.sem_mod (Vint (Int.repr a)) c_int32_ty (Vint (Int.repr b)) c_int32_ty m =
    Some (Vint (Int.repr v)).
Proof.
  intros env m a b v Ha Hb Hb0 Hnoovf Heval.
  pose proof (bridge_eval_c_mod_compcert env a b Ha Hb Hb0) as Hmod.
  rewrite Heval in Hmod. inversion Hmod; subst v.
  unfold Cop.sem_mod, Cop.sem_binarith.
  change (Cop.classify_binarith c_int32_ty c_int32_ty) with (Cop.bin_case_i Signed).
  change (Cop.binarith_type (Cop.bin_case_i Signed)) with c_int32_ty.
  rewrite !sem_cast_int32_id.
  pose proof (Int.eq_spec (Int.repr b) Int.zero) as Ez.
  destruct (Int.eq (Int.repr b) Int.zero).
  { exfalso. apply Hb0. rewrite <- (Int.signed_repr b Hb), Ez. reflexivity. }
  pose proof (Int.eq_spec (Int.repr a) (Int.repr Int.min_signed)) as Ea.
  destruct (Int.eq (Int.repr a) (Int.repr Int.min_signed)).
  { pose proof (Int.eq_spec (Int.repr b) Int.mone) as Eb.
    destruct (Int.eq (Int.repr b) Int.mone).
    - exfalso. apply Hnoovf. split.
      + rewrite <- (Int.signed_repr a Ha), Ea. reflexivity.
      + rewrite <- (Int.signed_repr b Hb), Eb. reflexivity.
    - simpl. rewrite Int.repr_signed. reflexivity. }
  simpl. rewrite Int.repr_signed. reflexivity.
Qed.

Theorem bridge_eval_c_cop_sem_bitwise : forall m a b,
  Int.min_signed <= a <= Int.max_signed ->
  Int.min_signed <= b <= Int.max_signed ->
  Cop.sem_and (Vint (Int.repr a)) c_int32_ty (Vint (Int.repr b)) c_int32_ty m =
    Some (Vint (Int.repr (Z.land a b))) /\
  Cop.sem_xor (Vint (Int.repr a)) c_int32_ty (Vint (Int.repr b)) c_int32_ty m =
    Some (Vint (Int.repr (Z.lxor a b))) /\
  Cop.sem_or (Vint (Int.repr a)) c_int32_ty (Vint (Int.repr b)) c_int32_ty m =
    Some (Vint (Int.repr (Z.lor a b))).
Proof.
  intros m a b Ha Hb.
  pose proof (bridge_eval_c_and_compcert (fun _ => 0) a b Ha Hb) as Hand.
  pose proof (bridge_eval_c_xor_compcert (fun _ => 0) a b Ha Hb) as Hxor.
  pose proof (bridge_eval_c_or_compcert (fun _ => 0) a b Ha Hb) as Hor.
  simpl in Hand, Hxor, Hor.
  inversion Hand as [Eand]; inversion Hxor as [Exor]; inversion Hor as [Eor].
  unfold Cop.sem_and, Cop.sem_xor, Cop.sem_or, Cop.sem_binarith.
  change (Cop.classify_binarith c_int32_ty c_int32_ty) with (Cop.bin_case_i Signed).
  change (Cop.binarith_type (Cop.bin_case_i Signed)) with c_int32_ty.
  rewrite !sem_cast_int32_id.
  repeat split; f_equal; f_equal.
  - rewrite Eand, Int.repr_signed. reflexivity.
  - rewrite Exor, Int.repr_signed. reflexivity.
  - rewrite Eor, Int.repr_signed. reflexivity.
Qed.

Theorem bridge_parse_c_expr_prec_compcert : forall env,
  exists e,
    parse_c_expr [CTokInt 1; CTokPlus; CTokInt 2; CTokStar; CTokInt 3] = Ok e /\
    eval_c_expr env e =
      Some (Int.signed (Int.add (Int.repr 1) (Int.mul (Int.repr 2) (Int.repr 3)))) /\
    Int.signed (Int.add (Int.repr 1) (Int.mul (Int.repr 2) (Int.repr 3))) = 7.
Proof.
  intro env.
  exists (CEBinop CBAdd (CEConst 1) (CEBinop CBMul (CEConst 2) (CEConst 3))).
  repeat split; vm_compute; reflexivity.
Qed.

(* ================================================================== *)
(* 4. C99 unary '+' integer promotion & sizeof(+c) (Ctypes / Cop, D11) *)
(* ================================================================== *)

Definition to_compcert_type (ik : c_int_kind) : Ctypes.type :=
  match ik with
  | CIKChar  => Tint I8 Signed noattr
  | CIKUChar => Tint I8 Unsigned noattr
  | CIKInt   => Tint I32 Signed noattr
  | CIKUInt  => Tint I32 Unsigned noattr
  | CIKLong  => Tlong Signed noattr
  | CIKULong => Tlong Unsigned noattr
  end.

Definition empty_cenv : composite_env := PTree.empty composite.

Theorem bridge_c_int_kind_sizeof : forall env ik,
  Ctypes.sizeof env (to_compcert_type ik) = c_int_kind_sizeof ik.
Proof.
  intros env ik. destruct ik; reflexivity.
Qed.

Theorem bridge_int_promote_typeconv : forall ik,
  Ctypes.typeconv (to_compcert_type ik) = to_compcert_type (c_int_promote ik).
Proof.
  intro ik. destruct ik; reflexivity.
Qed.

Theorem bridge_usual_arith_conv_compcert : forall k1 k2,
  Cop.binarith_type
    (Cop.classify_binarith (to_compcert_type k1) (to_compcert_type k2)) =
    to_compcert_type (c_usual_arith_conv k1 k2).
Proof.
  intros k1 k2. destruct k1, k2; reflexivity.
Qed.

Theorem bridge_unary_plus_promotion_compcert : forall env ty_of_var c,
  ty_of_var c = CIKChar ->
  Ctypes.typeconv (to_compcert_type (ty_of_var c)) = Tint I32 Signed noattr /\
  Cop.classify_add (to_compcert_type (ty_of_var c)) (Tint I32 Signed noattr) =
    Cop.add_default /\
  Cop.binarith_type
    (Cop.classify_binarith (to_compcert_type (ty_of_var c)) (Tint I32 Signed noattr)) =
    Tint I32 Signed noattr /\
  Ctypes.sizeof env (Tint I32 Signed noattr) = 4 /\
  Ctypes.sizeof env (Tint I8 Signed noattr) = 1 /\
  acsl_sizeof_expr ty_of_var (AEUnop AUPlus (AEVar c)) =
    Ctypes.sizeof env (Ctypes.typeconv (to_compcert_type (ty_of_var c))) /\
  acsl_sizeof_expr_upstream ty_of_var (AEUnop AUPlus (AEVar c)) =
    Ctypes.sizeof env (to_compcert_type (ty_of_var c)) /\
  acsl_sizeof_expr ty_of_var (AEUnop AUPlus (AEVar c)) <>
    acsl_sizeof_expr_upstream ty_of_var (AEUnop AUPlus (AEVar c)).
Proof.
  intros env ty_of_var c Hc.
  unfold acsl_sizeof_expr_upstream, acsl_sizeof_expr.
  simpl. rewrite Hc. simpl.
  repeat split; try reflexivity; discriminate.
Qed.

(* ================================================================== *)
(* 5. ISO C99 6.7.5.3p11 parameter adjustment (Ctypes, D3 #333)        *)
(* ================================================================== *)

Fixpoint to_compcert_ctype (t : c_type) : Ctypes.type :=
  match t with
  | CTInt ik => to_compcert_type ik
  | CTPtr t' => Tpointer (to_compcert_ctype t') noattr
  | CTFn ret params =>
    Tfunction (map to_compcert_ctype params) (to_compcert_ctype ret) cc_default
  end.

Definition param_decl_ctype (d : c_param_decl) : c_type :=
  match d with
  | ParamNamed _ ty => ty
  | ParamAbstract ty => ty
  end.

Theorem bridge_fn_param_decay_typeconv : forall ret params,
  Ctypes.typeconv (to_compcert_ctype (CTFn ret params)) =
    to_compcert_ctype (CTPtr (CTFn ret params)).
Proof.
  intros ret params. reflexivity.
Qed.

Theorem bridge_param_typedef_distinct_compcert_type : forall env id,
  lh_classify env id = SymType ->
  to_compcert_ctype (param_decl_ctype (parse_param_paren env (CTInt CIKInt) id)) =
    Tpointer
      (Tfunction [Tint I32 Signed noattr] (Tint I32 Signed noattr) cc_default)
      noattr /\
  to_compcert_ctype (param_decl_ctype (parse_param_paren_upstream env (CTInt CIKInt) id)) =
    Tint I32 Signed noattr /\
  to_compcert_ctype (param_decl_ctype (parse_param_paren env (CTInt CIKInt) id)) <>
    to_compcert_ctype (param_decl_ctype (parse_param_paren_upstream env (CTInt CIKInt) id)).
Proof.
  intros env id Hty.
  unfold parse_param_paren, parse_param_paren_upstream.
  rewrite Hty. simpl.
  repeat split; try reflexivity; discriminate.
Qed.

Theorem bridge_param_ident_agrees_compcert_type : forall env id,
  lh_classify env id = SymIdent ->
  to_compcert_ctype (param_decl_ctype (parse_param_paren env (CTInt CIKInt) id)) =
    Tint I32 Signed noattr /\
  to_compcert_ctype (param_decl_ctype (parse_param_paren env (CTInt CIKInt) id)) =
    to_compcert_ctype (param_decl_ctype (parse_param_paren_upstream env (CTInt CIKInt) id)).
Proof.
  intros env id Hid.
  unfold parse_param_paren, parse_param_paren_upstream.
  rewrite Hid. simpl.
  split; reflexivity.
Qed.
