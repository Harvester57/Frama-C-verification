(* AcslCompCertBridge.v -- Stage 40 (AcslTyping_core).

   Bridge between the AcslTyping_core model and the C semantics of
   upstream CompCert 3.18 (compcert.lib.Integers, compcert.lib.Floats,
   compcert.cfrontend.Cop) and Flocq 4.2.2 (IEEE754.Binary):

   - [wrap] (AcslTypes) is the value of CompCert's machine integers:
     Int.signed / Int.unsigned / Int64.signed / Int64.unsigned of
     [repr z] ([bridge_wrap_*]);
   - the logic cast to _Bool is CompCert's [Cop.cast_int_int Ctypes.IBool]
     ([bridge_cast_bool]);
   - C [/] and [%] on int (Int.divs / Int.mods, Cop.sem_div / sem_mod)
     truncate toward zero, which is what [AcslFold.fold] computes and
     what the upstream Euclidean folding does not
     ([bridge_mods_rem], [bridge_divs_example]);
   - C [+] on int wraps around ([bridge_add_wraps]), while the logic
     [+] on the promoted [integer] operands is exact
     (AcslTyping.promoted_add_exact);
   - the exact rational [q_of_double] used by AcslCoerce is the real
     value [B2R] of the Flocq float ([bridge_q_of_binary_exact]), so
     the C literal 0.1, rounded by CompCert's [Float.from_parsed], is a
     real number different from 1/10 ([bridge_literal_01_inexact]).
     This last group depends on the Stdlib.Reals axioms only. *)

From Stdlib Require Import ZArith QArith Reals Qreals Lia Lra.
From Flocq Require Import Core.Core IEEE754.Binary.
From compcert.lib Require Import Coqlib Integers Floats.
From compcert.cfrontend Require Import Ctypes Cop.
From AcslTypingVerified Require Import AcslTypes AcslCoerce AcslFold.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Machine integers.                                                   *)
(* ------------------------------------------------------------------ *)

Theorem bridge_wrap_int : forall z, Int.signed (Int.repr z) = wrap IInt z.
Proof.
  intros z. unfold Int.signed. rewrite Int.unsigned_repr_eq.
  rewrite (wrap_eq IInt) by discriminate. unfold wrap_s.
  change (ik_signed IInt) with true. cbv beta iota.
  change (2 ^ (ik_bits IInt - 1)) with Int.half_modulus.
  replace (2 * Int.half_modulus) with Int.modulus by reflexivity.
  destruct (zlt (z mod Int.modulus) Int.half_modulus);
    destruct (Z.leb_spec (z mod Int.modulus) (Int.half_modulus - 1)); lia.
Qed.

Theorem bridge_wrap_uint : forall z, Int.unsigned (Int.repr z) = wrap IUInt z.
Proof.
  intros z. rewrite Int.unsigned_repr_eq. reflexivity.
Qed.

Theorem bridge_wrap_long : forall z, Int64.signed (Int64.repr z) = wrap ILong z.
Proof.
  intros z. unfold Int64.signed. rewrite Int64.unsigned_repr_eq.
  rewrite (wrap_eq ILong) by discriminate. unfold wrap_s.
  change (ik_signed ILong) with true. cbv beta iota.
  change (2 ^ (ik_bits ILong - 1)) with Int64.half_modulus.
  replace (2 * Int64.half_modulus) with Int64.modulus by reflexivity.
  destruct (zlt (z mod Int64.modulus) Int64.half_modulus);
    destruct (Z.leb_spec (z mod Int64.modulus) (Int64.half_modulus - 1)); lia.
Qed.

Theorem bridge_wrap_ulong : forall z, Int64.unsigned (Int64.repr z) = wrap IULong z.
Proof.
  intros z. rewrite Int64.unsigned_repr_eq. reflexivity.
Qed.

(* (_Bool)i in CompCert is 0 or 1 according to i == 0. *)
Theorem bridge_cast_bool : forall z,
  Int.unsigned (Cop.cast_int_int Ctypes.IBool Unsigned (Int.repr z)) = wrap IBool (wrap IInt z).
Proof.
  intros z. unfold Cop.cast_int_int.
  rewrite <- bridge_wrap_int. unfold wrap at 1.
  pose proof (Int.eq_spec (Int.repr z) Int.zero) as E.
  destruct (Int.eq (Int.repr z) Int.zero).
  - rewrite E. reflexivity.
  - destruct (Z.eqb_spec (Int.signed (Int.repr z)) 0) as [Z0 | NZ].
    + exfalso. apply E. rewrite <- (Int.repr_signed (Int.repr z)), Z0. reflexivity.
    + reflexivity.
Qed.

Theorem bridge_cast_bool_two :
  Int.unsigned (Cop.cast_int_int Ctypes.IBool Unsigned (Int.repr 2)) = 1 /\ wrap IBool 2 = 1.
Proof. split; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Division and remainder.                                             *)
(* ------------------------------------------------------------------ *)

Theorem bridge_divs_def : forall x y,
  Int.divs x y = Int.repr (Z.quot (Int.signed x) (Int.signed y)).
Proof. reflexivity. Qed.

Theorem bridge_mods_rem : forall a b,
  Int.min_signed <= a <= Int.max_signed -> Int.min_signed <= b <= Int.max_signed ->
  b <> 0 ->
  Int.signed (Int.mods (Int.repr a) (Int.repr b)) = Z.rem a b.
Proof.
  intros a b Ha Hb Hb0. unfold Int.mods.
  rewrite (Int.signed_repr a Ha), (Int.signed_repr b Hb).
  apply Int.signed_repr.
  pose proof (Z.rem_bound_abs a b Hb0).
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *.
  pose proof (Z.abs_le (Z.rem a b) (Z.abs b - 1)).
  destruct (Z.abs_spec b) as [[_ E] | [_ E]]; rewrite E in *; lia.
Qed.

Theorem bridge_divs_example :
  Int.signed (Int.divs (Int.repr (-7)) (Int.repr 2)) = -3 /\
  Int.signed (Int.mods (Int.repr (-7)) (Int.repr 2)) = -1 /\
  fold (FBin FDiv (FK (-7)) (FK 2)) = Some (-3) /\
  fold (FBin FMod (FK (-7)) (FK 2)) = Some (-1) /\
  fold_upstream (FBin FDiv (FK (-7)) (FK 2)) = FVal (Some (-4)) /\
  fold_upstream (FBin FMod (FK (-7)) (FK 2)) = FVal (Some 1).
Proof. vm_compute. repeat split; reflexivity. Qed.

Theorem bridge_fold_div_compcert : forall a b,
  Int.min_signed <= a <= Int.max_signed -> Int.min_signed <= b <= Int.max_signed ->
  b <> 0 -> ~(a = Int.min_signed /\ b = -1) ->
  fold (FBin FDiv (FK a) (FK b)) = Some (Int.signed (Int.divs (Int.repr a) (Int.repr b))).
Proof.
  intros a b Ha Hb Hb0 Hnoovf. unfold Int.divs.
  rewrite (Int.signed_repr a Ha), (Int.signed_repr b Hb).
  simpl. destruct (Z.eqb_spec b 0); [contradiction|].
  f_equal. symmetry. apply Int.signed_repr.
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

(* The corrected folder agrees with CompCert's signed remainder on
   every in-range operand pair. *)
Theorem bridge_fold_mod_compcert : forall a b,
  Int.min_signed <= a <= Int.max_signed -> Int.min_signed <= b <= Int.max_signed ->
  b <> 0 ->
  fold (FBin FMod (FK a) (FK b)) = Some (Int.signed (Int.mods (Int.repr a) (Int.repr b))).
Proof.
  intros a b Ha Hb Hb0. rewrite bridge_mods_rem by assumption.
  simpl. destruct (Z.eqb_spec b 0); [contradiction | reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* Addition: C wraps, the logic does not.                              *)
(* ------------------------------------------------------------------ *)

Theorem bridge_add_wraps : forall a b,
  Int.min_signed <= a <= Int.max_signed -> Int.min_signed <= b <= Int.max_signed ->
  Int.signed (Int.add (Int.repr a) (Int.repr b)) = wrap IInt (a + b).
Proof.
  intros a b Ha Hb. rewrite Int.add_signed.
  rewrite (Int.signed_repr a Ha), (Int.signed_repr b Hb). apply bridge_wrap_int.
Qed.

(* ------------------------------------------------------------------ *)
(* Floats: exact rational value of a binary float.                     *)
(* ------------------------------------------------------------------ *)

Lemma Q2R_mant_exp : forall s m e,
  Q2R (q_of_mant_exp s m e) = F2R (Float radix2 (cond_Zopp s (Zpos m)) e).
Proof.
  intros s m e. unfold F2R, q_of_mant_exp, Q2R. simpl.
  assert (Hn : (if s then Z.neg m else Z.pos m) = cond_Zopp s (Zpos m))
    by (destruct s; reflexivity).
  rewrite Hn. destruct e as [|p|p]; simpl.
  - rewrite Rinv_1. reflexivity.
  - rewrite Rinv_1, Rmult_1_r, mult_IZR. f_equal.
  - f_equal. rewrite Pos2Z.inj_pow_pos. reflexivity.
Qed.

Theorem bridge_q_of_binary_exact : forall prec emax (f : binary_float prec emax) q,
  q_of_binary f = Some q -> Q2R q = @B2R prec emax f.
Proof.
  intros prec emax f q H. destruct f as [s|s| |s m e Hb]; simpl in H; try discriminate.
  - inversion H; subst. unfold Q2R. simpl. lra.
  - inversion H; subst. apply Q2R_mant_exp.
Qed.

Definition lit_01_bridge : lreal := c_literal FDouble 1 (-1).

Theorem bridge_literal_01_inexact :
  forall q, q_of_double (Float.from_parsed 10 1 (-1)) = Some q ->
  @B2R 53 1024 (Float.from_parsed 10 1 (-1)) <> Q2R (1 # 10) /\ r_lit lit_01_bridge = (1 # 10)%Q.
Proof.
  intros q H. split; [|reflexivity].
  rewrite <- (bridge_q_of_binary_exact _ _ _ q H). intros E.
  apply eqR_Qeq in E. apply Qeq_bool_iff in E.
  unfold q_of_double in H. vm_compute in H. inversion H; subst.
  vm_compute in E. discriminate.
Qed.
