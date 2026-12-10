(** * CintRealization: Track B Rocq 9.2 realization of [frama_c_wp/cint.mlw].

    Realizes [module Cint] (0 axioms, 37 lemmas) covering all 8/16/32/64/128-bit
    unsigned/signed bounds, range predicates, modular conversions, and generic
    [is_uint]/[is_sint]/[to_uint]/[to_sint]. Every theorem is strictly
    [Closed under the global context]. *)

From WpWhy3IntMem Require Import IntMemPrelude.
Open Scope Z_scope.

(* ========================================================================= *)
(* Parametric helper layer for width-generic proofs                          *)
(* ========================================================================= *)

Module CintHelpers.
  Definition max_uint_w (w : Z) : Z := 2 ^ w.
  Definition max_sint_w (w : Z) : Z := 2 ^ (w - 1).
  Definition is_uint_w (w x : Z) : Prop := 0 <= x < max_uint_w w.
  Definition is_sint_w (w x : Z) : Prop := - max_sint_w w <= x < max_sint_w w.
  Definition to_uint_w (w x : Z) : Z := x mod max_uint_w w.
  Definition to_sint_w (w x : Z) : Z := (x + max_sint_w w) mod max_uint_w w - max_sint_w w.

  Lemma max_uint_w_split : forall w, 0 < w -> max_uint_w w = 2 * max_sint_w w.
  Proof.
    intros w Hw. unfold max_uint_w, max_sint_w.
    replace w with (Z.succ (w - 1)) at 1 by lia.
    rewrite Z.pow_succ_r by lia. lia.
  Qed.

  Lemma max_sint_w_pos : forall w, 0 < w -> 0 < max_sint_w w.
  Proof. intros w Hw. unfold max_sint_w. apply Z.pow_pos_nonneg; lia. Qed.

  Lemma max_uint_w_pos : forall w, 0 <= w -> 0 < max_uint_w w.
  Proof. intros w Hw. unfold max_uint_w. apply Z.pow_pos_nonneg; lia. Qed.

  Lemma is_to_uint_w : forall w x, 0 <= w -> is_uint_w w (to_uint_w w x).
  Proof.
    intros w x Hw. pose proof (max_uint_w_pos w Hw).
    unfold is_uint_w, to_uint_w. apply Z.mod_pos_bound; lia.
  Qed.

  Lemma is_to_sint_w : forall w x, 0 < w -> is_sint_w w (to_sint_w w x).
  Proof.
    intros w x Hw. pose proof (max_uint_w_split w Hw). pose proof (max_sint_w_pos w Hw).
    unfold is_sint_w, to_sint_w.
    pose proof (Z.mod_pos_bound (x + max_sint_w w) (max_uint_w w) ltac:(lia)). lia.
  Qed.

  Lemma id_uint_w : forall w x, 0 <= w -> is_uint_w w x -> to_uint_w w x = x.
  Proof.
    intros w x Hw Hx. unfold is_uint_w, to_uint_w in *. apply Z.mod_small. exact Hx.
  Qed.

  Lemma id_sint_w : forall w x, 0 < w -> is_sint_w w x -> to_sint_w w x = x.
  Proof.
    intros w x Hw Hx. pose proof (max_uint_w_split w Hw). pose proof (max_sint_w_pos w Hw).
    unfold is_sint_w, to_sint_w in *. rewrite Z.mod_small by lia. lia.
  Qed.

  Lemma proj_int_w : forall w x, 0 < w -> to_sint_w w (to_uint_w w x) = to_sint_w w x.
  Proof.
    intros w x Hw. pose proof (max_uint_w_split w Hw). pose proof (max_sint_w_pos w Hw).
    unfold to_sint_w, to_uint_w. f_equal. rewrite Z.add_mod_idemp_l by lia. reflexivity.
  Qed.

  Lemma to_uint_w_equations : forall w x, 0 <= w ->
    (x < 0 -> to_uint_w w x = to_uint_w w (x + max_uint_w w)) /\
    (0 <= x -> max_uint_w w <= x -> to_uint_w w x = to_uint_w w (x - max_uint_w w)) /\
    (0 <= x < max_uint_w w -> to_uint_w w x = x).
  Proof.
    intros w x Hw. pose proof (max_uint_w_pos w Hw). unfold to_uint_w. wp_splits.
    - intros _. rewrite <- Z.add_mod_idemp_r, Z.mod_same, Z.add_0_r by lia. reflexivity.
    - intros _ _. replace x with (x - max_uint_w w + 1 * max_uint_w w) at 1 by lia.
      rewrite Z.mod_add by lia. reflexivity.
    - intros Hrng. apply Z.mod_small. exact Hrng.
  Qed.

  Lemma to_sint_w_equations : forall w x, 0 < w ->
    (x < - max_sint_w w -> to_sint_w w x = to_sint_w w (x + max_uint_w w)) /\
    (- max_sint_w w <= x -> max_sint_w w <= x -> to_sint_w w x = to_sint_w w (x - max_uint_w w)) /\
    (- max_sint_w w <= x < max_sint_w w -> to_sint_w w x = x).
  Proof.
    intros w x Hw. pose proof (max_uint_w_split w Hw). pose proof (max_sint_w_pos w Hw).
    unfold to_sint_w. wp_splits.
    - intros _. f_equal.
      replace (x + max_uint_w w + max_sint_w w) with (x + max_sint_w w + 1 * max_uint_w w) by lia.
      rewrite Z.mod_add by lia. reflexivity.
    - intros _ _. f_equal.
      replace (x + max_sint_w w) with (x - max_uint_w w + max_sint_w w + 1 * max_uint_w w) at 1 by lia.
      rewrite Z.mod_add by lia. reflexivity.
    - intros Hrng. rewrite Z.mod_small by lia. lia.
  Qed.
End CintHelpers.

(* ========================================================================= *)
(* Exact realization of Why3 [module Cint]                                   *)
(* ========================================================================= *)

Module Cint.

  (** * C-Integer bounds *)

  Definition max_uint8   : Z := 256.
  Definition max_sint8   : Z := 128.
  Definition max_uint16  : Z := 65536.
  Definition max_sint16  : Z := 32768.
  Definition max_uint32  : Z := 4294967296.
  Definition max_sint32  : Z := 2147483648.
  Definition max_uint64  : Z := 18446744073709551616.
  Definition max_sint64  : Z := 9223372036854775808.
  Definition max_uint128 : Z := 340282366920938463463374607431768211456.
  Definition max_sint128 : Z := 170141183460469231731687303715884105728.

  (** * C-Integer Ranges *)

  Definition is_bool (x : Z) : Prop := x = 0 \/ x = 1.
  Definition is_uint8 (x : Z) : Prop := 0 <= x < max_uint8.
  Definition is_sint8 (x : Z) : Prop := - max_sint8 <= x < max_sint8.
  Definition is_uint16 (x : Z) : Prop := 0 <= x < max_uint16.
  Definition is_sint16 (x : Z) : Prop := - max_sint16 <= x < max_sint16.
  Definition is_uint32 (x : Z) : Prop := 0 <= x < max_uint32.
  Definition is_sint32 (x : Z) : Prop := - max_sint32 <= x < max_sint32.
  Definition is_uint64 (x : Z) : Prop := 0 <= x < max_uint64.
  Definition is_sint64 (x : Z) : Prop := - max_sint64 <= x < max_sint64.
  Definition is_uint128 (x : Z) : Prop := 0 <= x < max_uint128.
  Definition is_sint128 (x : Z) : Prop := - max_sint128 <= x < max_sint128.

  Theorem is_bool0 : is_bool 0.
  Proof. left. reflexivity. Qed.

  Theorem is_bool1 : is_bool 1.
  Proof. right. reflexivity. Qed.

  (** * C-Integer Conversion *)

  Definition to_bool (x : Z) : Z := if Z.eqb x 0 then 0 else 1.

  Definition to_uint8 (x : Z) : Z := CintHelpers.to_uint_w 8 x.
  Definition to_sint8 (x : Z) : Z := CintHelpers.to_sint_w 8 x.
  Definition to_uint16 (x : Z) : Z := CintHelpers.to_uint_w 16 x.
  Definition to_sint16 (x : Z) : Z := CintHelpers.to_sint_w 16 x.
  Definition to_uint32 (x : Z) : Z := CintHelpers.to_uint_w 32 x.
  Definition to_sint32 (x : Z) : Z := CintHelpers.to_sint_w 32 x.
  Definition to_uint64 (x : Z) : Z := CintHelpers.to_uint_w 64 x.
  Definition to_sint64 (x : Z) : Z := CintHelpers.to_sint_w 64 x.
  Definition to_uint128 (x : Z) : Z := CintHelpers.to_uint_w 128 x.
  Definition to_sint128 (x : Z) : Z := CintHelpers.to_sint_w 128 x.

  Definition two_power_abs (n : Z) : Z := 2 ^ Z.abs n.

  Definition is_uint (n x : Z) : Prop := 0 <= x < two_power_abs n.
  Definition is_sint (n x : Z) : Prop := - (two_power_abs n) <= x < two_power_abs n.

  Definition to_uint (n x : Z) : Z := x mod two_power_abs n.
  Definition to_sint (n x : Z) : Z :=
    (x + two_power_abs n) mod (2 * two_power_abs n) - two_power_abs n.

  (** * C-Integer Conversions are in-range *)

  Theorem is_to_uint8 : forall x : Z, is_uint8 (to_uint8 x).
  Proof. intros x. exact (CintHelpers.is_to_uint_w 8 x ltac:(lia)). Qed.

  Theorem is_to_sint8 : forall x : Z, is_sint8 (to_sint8 x).
  Proof. intros x. exact (CintHelpers.is_to_sint_w 8 x ltac:(lia)). Qed.

  Theorem is_to_uint16 : forall x : Z, is_uint16 (to_uint16 x).
  Proof. intros x. exact (CintHelpers.is_to_uint_w 16 x ltac:(lia)). Qed.

  Theorem is_to_sint16 : forall x : Z, is_sint16 (to_sint16 x).
  Proof. intros x. exact (CintHelpers.is_to_sint_w 16 x ltac:(lia)). Qed.

  Theorem is_to_uint32 : forall x : Z, is_uint32 (to_uint32 x).
  Proof. intros x. exact (CintHelpers.is_to_uint_w 32 x ltac:(lia)). Qed.

  Theorem is_to_sint32 : forall x : Z, is_sint32 (to_sint32 x).
  Proof. intros x. exact (CintHelpers.is_to_sint_w 32 x ltac:(lia)). Qed.

  Theorem is_to_uint64 : forall x : Z, is_uint64 (to_uint64 x).
  Proof. intros x. exact (CintHelpers.is_to_uint_w 64 x ltac:(lia)). Qed.

  Theorem is_to_sint64 : forall x : Z, is_sint64 (to_sint64 x).
  Proof. intros x. exact (CintHelpers.is_to_sint_w 64 x ltac:(lia)). Qed.

  Theorem is_to_uint128 : forall x : Z, is_uint128 (to_uint128 x).
  Proof. intros x. exact (CintHelpers.is_to_uint_w 128 x ltac:(lia)). Qed.

  Theorem is_to_sint128 : forall x : Z, is_sint128 (to_sint128 x).
  Proof. intros x. exact (CintHelpers.is_to_sint_w 128 x ltac:(lia)). Qed.

  (** * C-Integer Conversions are identity when in-range *)

  Theorem id_uint8 : forall x : Z, is_uint8 x -> to_uint8 x = x.
  Proof. intros x H. exact (CintHelpers.id_uint_w 8 x ltac:(lia) H). Qed.

  Theorem id_sint8 : forall x : Z, is_sint8 x -> to_sint8 x = x.
  Proof. intros x H. exact (CintHelpers.id_sint_w 8 x ltac:(lia) H). Qed.

  Theorem id_uint16 : forall x : Z, is_uint16 x -> to_uint16 x = x.
  Proof. intros x H. exact (CintHelpers.id_uint_w 16 x ltac:(lia) H). Qed.

  Theorem id_sint16 : forall x : Z, is_sint16 x -> to_sint16 x = x.
  Proof. intros x H. exact (CintHelpers.id_sint_w 16 x ltac:(lia) H). Qed.

  Theorem id_uint32 : forall x : Z, is_uint32 x -> to_uint32 x = x.
  Proof. intros x H. exact (CintHelpers.id_uint_w 32 x ltac:(lia) H). Qed.

  Theorem id_sint32 : forall x : Z, is_sint32 x -> to_sint32 x = x.
  Proof. intros x H. exact (CintHelpers.id_sint_w 32 x ltac:(lia) H). Qed.

  Theorem id_uint64 : forall x : Z, is_uint64 x -> to_uint64 x = x.
  Proof. intros x H. exact (CintHelpers.id_uint_w 64 x ltac:(lia) H). Qed.

  Theorem id_sint64 : forall x : Z, is_sint64 x -> to_sint64 x = x.
  Proof. intros x H. exact (CintHelpers.id_sint_w 64 x ltac:(lia) H). Qed.

  Theorem id_uint128 : forall x : Z, is_uint128 x -> to_uint128 x = x.
  Proof. intros x H. exact (CintHelpers.id_uint_w 128 x ltac:(lia) H). Qed.

  Theorem id_sint128 : forall x : Z, is_sint128 x -> to_sint128 x = x.
  Proof. intros x H. exact (CintHelpers.id_sint_w 128 x ltac:(lia) H). Qed.

  Theorem id_uint8_inl : forall x : Z, 0 <= x < max_uint8 -> to_uint8 x = x.
  Proof. exact id_uint8. Qed.

  Theorem id_sint8_inl : forall x : Z, - max_sint8 <= x < max_sint8 -> to_sint8 x = x.
  Proof. exact id_sint8. Qed.

  Theorem id_uint16_inl : forall x : Z, 0 <= x < max_uint16 -> to_uint16 x = x.
  Proof. exact id_uint16. Qed.

  Theorem id_sint16_inl : forall x : Z, - max_sint16 <= x < max_sint16 -> to_sint16 x = x.
  Proof. exact id_sint16. Qed.

  Theorem id_uint32_inl : forall x : Z, 0 <= x < max_uint32 -> to_uint32 x = x.
  Proof. exact id_uint32. Qed.

  Theorem id_sint32_inl : forall x : Z, - max_sint32 <= x < max_sint32 -> to_sint32 x = x.
  Proof. exact id_sint32. Qed.

  Theorem id_uint64_inl : forall x : Z, 0 <= x < max_uint64 -> to_uint64 x = x.
  Proof. exact id_uint64. Qed.

  Theorem id_sint64_inl : forall x : Z, - max_sint64 <= x < max_sint64 -> to_sint64 x = x.
  Proof. exact id_sint64. Qed.

  Theorem id_uint128_inl : forall x : Z, 0 <= x < max_uint128 -> to_uint128 x = x.
  Proof. exact id_uint128. Qed.

  Theorem id_sint128_inl : forall x : Z, - max_sint128 <= x < max_sint128 -> to_sint128 x = x.
  Proof. exact id_sint128. Qed.

  (** * C-Integer Conversions are projections *)

  Theorem proj_int8 : forall x : Z, to_sint8 (to_uint8 x) = to_sint8 x.
  Proof. intros x. exact (CintHelpers.proj_int_w 8 x ltac:(lia)). Qed.

  Theorem proj_int16 : forall x : Z, to_sint16 (to_uint16 x) = to_sint16 x.
  Proof. intros x. exact (CintHelpers.proj_int_w 16 x ltac:(lia)). Qed.

  Theorem proj_int32 : forall x : Z, to_sint32 (to_uint32 x) = to_sint32 x.
  Proof. intros x. exact (CintHelpers.proj_int_w 32 x ltac:(lia)). Qed.

  Theorem proj_int64 : forall x : Z, to_sint64 (to_uint64 x) = to_sint64 x.
  Proof. intros x. exact (CintHelpers.proj_int_w 64 x ltac:(lia)). Qed.

  Theorem proj_int128 : forall x : Z, to_sint128 (to_uint128 x) = to_sint128 x.
  Proof. intros x. exact (CintHelpers.proj_int_w 128 x ltac:(lia)). Qed.

End Cint.
