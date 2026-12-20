(** * CbitsRealization: Track B Rocq 9.2 realization of [frama_c_wp/cbits.mlw].

    Realizes [theory Cbits] with standard two's-complement bitwise operations
    over [Z]:
    - 3 [algebra.AC] clones (6 named theorems: [land_assoc], [land_comm],
      [lxor_assoc], [lxor_comm], [lor_assoc], [lor_comm])
    - All 119 [axiom] declarations as individual named [Theorem]s
    - All 38 [lemma] declarations as individual named [Theorem]s
    Total: 163 named theorems inside [Module Cbits], all strictly
    [Closed under the global context]. *)

From WpWhy3IntMem Require Import IntMemPrelude CdivRealization CintRealization.
Open Scope Z_scope.

(* ========================================================================= *)
(* Parametric helper lemmas for width-generic bitwise proofs                 *)
(* ========================================================================= *)

Module CbitsHelpers.
  Import CintHelpers.

  Lemma lnot_eq : forall x : Z, - x - 1 = Z.lnot x.
  Proof. intros x. pose proof (Z.add_lnot_diag x). lia. Qed.

  Lemma lsl_pow : forall x n : Z, 0 <= n -> Z.shiftl x n = x * 2 ^ n.
  Proof. intros x n Hn. apply Z.shiftl_mul_pow2. exact Hn. Qed.

  Lemma lsl1 : forall n : Z, 0 <= n -> Z.shiftl 1 n = 2 ^ n.
  Proof. intros n Hn. rewrite lsl_pow by exact Hn. lia. Qed.

  Lemma land_pow2 : forall x k : Z, 0 <= k ->
    Z.land x (2 ^ k) = if Z.testbit x k then 2 ^ k else 0.
  Proof.
    intros x k Hk. destruct (Z.testbit x k) eqn:E; apply Z.bits_inj'; intros i Hi;
      rewrite Z.land_spec; rewrite ?Z.bits_0; repeat rewrite Z.pow2_bits_eqb by lia;
      destruct (Z.eqb_spec k i);
      [ subst; rewrite E; reflexivity
      | apply andb_false_r
      | subst; rewrite E; reflexivity
      | apply andb_false_r ].
  Qed.

  Lemma pow2_neq0 : forall k : Z, 0 <= k -> 2 ^ k <> 0.
  Proof. intros k Hk. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk). lia. Qed.

  Lemma is_uint_w_shiftr : forall w x : Z, 0 <= w -> (is_uint_w w x <-> Z.shiftr x w = 0).
  Proof.
    intros w x Hw. unfold is_uint_w, max_uint_w. rewrite Z.shiftr_div_pow2 by lia.
    pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) Hw). split; intros.
    - apply Z.div_small; lia.
    - pose proof (Z.div_mod x (2 ^ w) ltac:(lia)).
      pose proof (Z.mod_pos_bound x (2 ^ w) ltac:(lia)). nia.
  Qed.

  Lemma is_sint_w_shiftr : forall w x : Z, 0 < w ->
    (is_sint_w w x <-> Z.shiftr x (w - 1) = 0 \/ Z.shiftr x (w - 1) = -1).
  Proof.
    intros w x Hw. unfold is_sint_w, max_sint_w. rewrite Z.shiftr_div_pow2 by lia.
    pose proof (Z.pow_pos_nonneg 2 (w - 1) ltac:(lia) ltac:(lia)).
    pose proof (Z.div_mod x (2 ^ (w - 1)) ltac:(lia)).
    pose proof (Z.mod_pos_bound x (2 ^ (w - 1)) ltac:(lia)).
    split; intros.
    - destruct (Z.le_gt_cases 0 x).
      + left. apply Z.div_small; lia.
      + right. assert (x / 2 ^ (w - 1) < 0) by (apply Z.div_lt_upper_bound; nia).
        assert (-1 <= x / 2 ^ (w - 1)) by (apply Z.div_le_lower_bound; nia). lia.
    - destruct H2 as [E|E]; rewrite E in H0; nia.
  Qed.

  Lemma bitwise_mx : forall a b : Z,
    (a = 0 \/ a = -1) -> (b = 0 \/ b = -1) ->
    (Z.land a b = 0 \/ Z.land a b = -1) /\
    (Z.lor a b = 0 \/ Z.lor a b = -1) /\
    (Z.lxor a b = 0 \/ Z.lxor a b = -1).
  Proof. intros a b [-> | ->] [-> | ->]; cbn; auto. Qed.

  Lemma m1_shiftr : forall y : Z, 0 <= y -> Z.shiftr (-1) y = -1.
  Proof.
    intros y Hy. rewrite Z.shiftr_div_pow2 by exact Hy.
    pose proof (Z.pow_pos_nonneg 2 y ltac:(lia) Hy).
    symmetry. apply Z.div_unique with (r := 2 ^ y - 1); lia.
  Qed.

  Lemma low_bits_congr : forall a b w i : Z, 0 <= i < w ->
    a mod 2 ^ w = b mod 2 ^ w -> Z.testbit a i = Z.testbit b i.
  Proof.
    intros a b w i Hi E.
    rewrite <- (Z.mod_pow2_bits_low a w i), <- (Z.mod_pow2_bits_low b w i), E by lia.
    reflexivity.
  Qed.

  Lemma to_sint_w_congr : forall w x : Z, 0 < w -> to_sint_w w x mod 2 ^ w = x mod 2 ^ w.
  Proof.
    intros w x Hw. pose proof (max_uint_w_pos w ltac:(lia)).
    unfold to_sint_w, max_uint_w in *.
    rewrite Zminus_mod_idemp_l. f_equal. lia.
  Qed.

  Lemma land_uint_w_mask_l : forall w x : Z, 0 <= w -> is_uint_w w x ->
    Z.land (max_uint_w w - 1) x = x.
  Proof.
    intros w x Hw Hx. unfold is_uint_w, max_uint_w in *.
    rewrite Z.land_comm. replace (2 ^ w - 1) with (Z.ones w) by (rewrite Z.ones_equiv; lia).
    rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx.
  Qed.

  Lemma land_uint_w_mask_r : forall w x : Z, 0 <= w -> is_uint_w w x ->
    Z.land x (max_uint_w w - 1) = x.
  Proof.
    intros w x Hw Hx. rewrite Z.land_comm. apply land_uint_w_mask_l; assumption.
  Qed.

  Lemma to_uint_w_extraction_sup : forall w x i : Z, 0 <= w -> w <= i -> is_uint_w w x ->
    ~ (Z.testbit x i = true).
  Proof.
    intros w x i Hw Hi Hx E.
    rewrite is_uint_w_shiftr in Hx by lia.
    assert (H1 : Z.testbit (Z.shiftr x w) (i - w) = true).
    { rewrite Z.shiftr_spec by lia. replace (i - w + w) with i by lia. exact E. }
    rewrite Hx, Z.bits_0 in H1. discriminate.
  Qed.

  Lemma to_uint_w_extraction_inf : forall w x i : Z, 0 <= w -> 0 <= i < w ->
    (Z.testbit (to_uint_w w x) i = true <-> Z.testbit x i = true).
  Proof.
    intros w x i Hw Hi. unfold to_uint_w, max_uint_w.
    rewrite <- Z.land_ones, Z.land_spec, Z.ones_spec_low by lia.
    rewrite andb_true_r. tauto.
  Qed.

  Lemma to_sint_w_extraction_sup : forall w x i : Z, 0 < w -> w - 1 <= i -> is_sint_w w x ->
    (Z.testbit x i = true <-> x < 0).
  Proof.
    intros w x i Hw Hi Hx.
    pose proof Hx as Hs. rewrite is_sint_w_shiftr in Hx by lia.
    assert (E : Z.testbit x i = Z.testbit (Z.shiftr x (w - 1)) (i - (w - 1)))
      by (rewrite Z.shiftr_spec by lia; f_equal; lia).
    rewrite E. unfold is_sint_w, max_sint_w in Hs.
    pose proof (Z.pow_pos_nonneg 2 (w - 1) ltac:(lia) ltac:(lia)).
    destruct Hx as [D|D]; rewrite D.
    - rewrite Z.bits_0. split; [discriminate|]. intro Hn.
      rewrite Z.shiftr_div_pow2 in D by lia.
      assert (x / 2 ^ (w - 1) < 0) by (apply Z.div_lt_upper_bound; nia). lia.
    - rewrite Z.bits_m1 by lia. split; [intros _|reflexivity].
      rewrite Z.shiftr_div_pow2 in D by lia.
      destruct (Z.le_gt_cases 0 x); [|lia].
      rewrite Z.div_small in D by lia. discriminate.
  Qed.

  Lemma to_sint_w_extraction_inf : forall w x i : Z, 0 < w -> 0 <= i < w - 1 ->
    (Z.testbit (to_sint_w w x) i = true <-> Z.testbit x i = true).
  Proof.
    intros w x i Hw Hi.
    rewrite (low_bits_congr (to_sint_w w x) x w i) by (try lia; apply to_sint_w_congr; lia).
    tauto.
  Qed.

  Lemma uint_w_lxor_closure : forall w x y : Z, 0 <= w ->
    is_uint_w w x -> is_uint_w w y -> is_uint_w w (Z.lxor x y).
  Proof.
    intros w x y Hw Hx Hy. rewrite is_uint_w_shiftr in * by lia.
    rewrite Z.shiftr_lxor, Hx, Hy. reflexivity.
  Qed.

  Lemma uint_w_lor_closure : forall w x y : Z, 0 <= w ->
    is_uint_w w x -> is_uint_w w y -> is_uint_w w (Z.lor x y).
  Proof.
    intros w x y Hw Hx Hy. rewrite is_uint_w_shiftr in * by lia.
    rewrite Z.shiftr_lor, Hx, Hy. reflexivity.
  Qed.

  Lemma uint_w_land_closure : forall w x y : Z, 0 <= w ->
    is_uint_w w x -> is_uint_w w y -> is_uint_w w (Z.land x y).
  Proof.
    intros w x y Hw Hx Hy. rewrite is_uint_w_shiftr in * by lia.
    rewrite Z.shiftr_land, Hx, Hy. reflexivity.
  Qed.

  Lemma uint_w_lsr_closure : forall w x y : Z, 0 <= w -> 0 <= y ->
    is_uint_w w x -> is_uint_w w (Z.shiftr x y).
  Proof.
    intros w x y Hw Hy Hx. rewrite is_uint_w_shiftr in * by lia.
    rewrite Z.shiftr_shiftr, Z.add_comm, <- Z.shiftr_shiftr, Hx by lia.
    apply Z.shiftr_0_l.
  Qed.

  Lemma uint_w_lsl1_inf : forall w y : Z, 0 <= w -> 0 <= y < w ->
    to_uint_w w (Z.shiftl 1 y) = Z.shiftl 1 y.
  Proof.
    intros w y Hw Hy. rewrite lsl1 by lia. unfold to_uint_w, max_uint_w.
    apply Z.mod_small. split; [lia|]. apply Z.pow_lt_mono_r; lia.
  Qed.

  Lemma uint_w_lsl1_sup : forall w y : Z, 0 <= w -> w <= y ->
    to_uint_w w (Z.shiftl 1 y) = 0.
  Proof.
    intros w y Hw Hy. rewrite lsl1 by lia. unfold to_uint_w, max_uint_w.
    replace y with (w + (y - w)) by lia. rewrite Z.pow_add_r by lia.
    rewrite Z.mul_comm. apply Z.mod_mul. pose proof (Z.pow_pos_nonneg 2 w); lia.
  Qed.

  Lemma sint_w_lnot : forall w x : Z, 0 < w ->
    is_sint_w w x -> to_sint_w w (- x - 1) = - x - 1.
  Proof.
    intros w x Hw Hx. apply id_sint_w; [exact Hw|].
    unfold is_sint_w in *. lia.
  Qed.

  Lemma sint_w_lxor_closure : forall w x y : Z, 0 < w ->
    is_sint_w w x -> is_sint_w w y -> is_sint_w w (Z.lxor x y).
  Proof.
    intros w x y Hw Hx Hy. rewrite is_sint_w_shiftr in * by lia.
    rewrite Z.shiftr_lxor. apply (bitwise_mx _ _ Hx Hy).
  Qed.

  Lemma sint_w_lor_closure : forall w x y : Z, 0 < w ->
    is_sint_w w x -> is_sint_w w y -> is_sint_w w (Z.lor x y).
  Proof.
    intros w x y Hw Hx Hy. rewrite is_sint_w_shiftr in * by lia.
    rewrite Z.shiftr_lor. apply (bitwise_mx _ _ Hx Hy).
  Qed.

  Lemma sint_w_land_closure : forall w x y : Z, 0 < w ->
    is_sint_w w x -> is_sint_w w y -> is_sint_w w (Z.land x y).
  Proof.
    intros w x y Hw Hx Hy. rewrite is_sint_w_shiftr in * by lia.
    rewrite Z.shiftr_land. apply (bitwise_mx _ _ Hx Hy).
  Qed.

  Lemma sint_w_lsr_closure : forall w x y : Z, 0 < w -> 0 <= y ->
    is_sint_w w x -> is_sint_w w (Z.shiftr x y).
  Proof.
    intros w x y Hw Hy Hx. rewrite is_sint_w_shiftr in * by lia.
    rewrite Z.shiftr_shiftr, Z.add_comm, <- Z.shiftr_shiftr by lia.
    destruct Hx as [E|E]; rewrite E; [left; apply Z.shiftr_0_l | right; apply m1_shiftr; lia].
  Qed.

  Lemma sint_w_lsl1_inf : forall w y : Z, 0 < w -> 0 <= y < w - 1 ->
    to_sint_w w (Z.shiftl 1 y) = Z.shiftl 1 y.
  Proof.
    intros w y Hw Hy. pose proof (max_uint_w_split w Hw) as Hs.
    rewrite lsl1 by lia. unfold to_sint_w. rewrite Hs. unfold max_sint_w in *.
    assert (2 ^ y < 2 ^ (w - 1)) by (apply Z.pow_lt_mono_r; lia).
    pose proof (Z.pow_pos_nonneg 2 y ltac:(lia) ltac:(lia)).
    rewrite Z.mod_small by lia. lia.
  Qed.

  Lemma sint_w_lsl1_sup : forall w y : Z, 0 < w -> w <= y ->
    to_sint_w w (Z.shiftl 1 y) = 0.
  Proof.
    intros w y Hw Hy. pose proof (max_uint_w_split w Hw) as Hs.
    pose proof (max_sint_w_pos w Hw).
    rewrite lsl1 by lia. unfold to_sint_w. rewrite Hs.
    replace (2 ^ y) with (2 ^ (y - w) * max_uint_w w)
      by (unfold max_uint_w; rewrite <- Z.pow_add_r by lia; f_equal; lia).
    rewrite Hs, Z.add_comm, Z.mod_add by lia.
    rewrite Z.mod_small by lia. lia.
  Qed.
End CbitsHelpers.

(* ========================================================================= *)
(* Exact realization of Why3 [theory Cbits]                                  *)
(* ========================================================================= *)

Module Cbits.
  Import Cint.
  Import ComputerDivision.

  Definition bit_test (x k : Z) : Prop := Z.testbit x k = true.

  (** * C-Integer Bits *)

  Definition lnot (x : Z) : Z := - x - 1.
  Definition land (x y : Z) : Z := Z.land x y.
  Definition lxor (x y : Z) : Z := Z.lxor x y.
  Definition lor  (x y : Z) : Z := Z.lor x y.
  Definition lsl  (x n : Z) : Z := Z.shiftl x n.
  Definition lsr  (x n : Z) : Z := Z.shiftr x n.

  (** * Algebra.AC clones (Land, Lxor, Lor) *)

  Theorem land_assoc : forall x y z : Z, land (land x y) z = land x (land y z).
  Proof. intros x y z. symmetry. apply Z.land_assoc. Qed.

  Theorem land_comm : forall x y : Z, land x y = land y x.
  Proof. intros x y. apply Z.land_comm. Qed.

  Theorem lxor_assoc : forall x y z : Z, lxor (lxor x y) z = lxor x (lxor y z).
  Proof. intros x y z. apply Z.lxor_assoc. Qed.

  Theorem lxor_comm : forall x y : Z, lxor x y = lxor y x.
  Proof. intros x y. apply Z.lxor_comm. Qed.

  Theorem lor_assoc : forall x y z : Z, lor (lor x y) z = lor x (lor y z).
  Proof. intros x y z. symmetry. apply Z.lor_assoc. Qed.

  Theorem lor_comm : forall x y : Z, lor x y = lor y x.
  Proof. intros x y. apply Z.lor_comm. Qed.

  (** * Bitwise identities *)

  (** ** land identities *)

  Theorem land_idemp : forall x : Z, land x x = x.
  Proof. intros x. apply Z.land_diag. Qed.

  Theorem land_idemp_bis : forall x y : Z, land x (land x y) = land x y.
  Proof.
    intros x y. unfold land. rewrite Z.land_assoc, Z.land_diag. reflexivity.
  Qed.

  Theorem land_0 : forall x : Z, land 0 x = 0.
  Proof. intros x. apply Z.land_0_l. Qed.

  Theorem land_0bis : forall x : Z, land x 0 = 0.
  Proof. intros x. apply Z.land_0_r. Qed.

  Theorem land_1 : forall x : Z, land (-1) x = x.
  Proof. intros x. apply Z.land_m1_l. Qed.

  Theorem land_1bis : forall x : Z, land x (-1) = x.
  Proof. intros x. apply Z.land_m1_r. Qed.

  Theorem land_mask : forall n x : Z, 0 <= n -> is_uint n x -> land ((lsl 1 n) - 1) x = x.
  Proof.
    intros n x Hn [H0 H1]. unfold two_power_abs in H1. rewrite Z.abs_eq in H1 by lia.
    unfold land, lsl. rewrite CbitsHelpers.lsl1 by lia.
    exact (CbitsHelpers.land_uint_w_mask_l n x Hn (conj H0 H1)).
  Qed.

  Theorem land_maskbis : forall n x : Z, 0 <= n -> is_uint n x -> land x ((lsl 1 n) - 1) = x.
  Proof.
    intros n x Hn Hx. rewrite land_comm. apply land_mask; assumption.
  Qed.

  Theorem land_uint8_mask : forall x : Z, is_uint8 x -> land 255 x = x.
  Proof. intros x Hx. exact (CbitsHelpers.land_uint_w_mask_l 8 x ltac:(lia) Hx). Qed.

  Theorem land_uint8_maskbis : forall x : Z, is_uint8 x -> land x 255 = x.
  Proof. intros x Hx. exact (CbitsHelpers.land_uint_w_mask_r 8 x ltac:(lia) Hx). Qed.

  Theorem land_uint16_mask : forall x : Z, is_uint16 x -> land 65535 x = x.
  Proof. intros x Hx. exact (CbitsHelpers.land_uint_w_mask_l 16 x ltac:(lia) Hx). Qed.

  Theorem land_uint16_maskbis : forall x : Z, is_uint16 x -> land x 65535 = x.
  Proof. intros x Hx. exact (CbitsHelpers.land_uint_w_mask_r 16 x ltac:(lia) Hx). Qed.

  Theorem land_uint32_mask : forall x : Z, is_uint32 x -> land 4294967295 x = x.
  Proof. intros x Hx. exact (CbitsHelpers.land_uint_w_mask_l 32 x ltac:(lia) Hx). Qed.

  Theorem land_uint32_maskbis : forall x : Z, is_uint32 x -> land x 4294967295 = x.
  Proof. intros x Hx. exact (CbitsHelpers.land_uint_w_mask_r 32 x ltac:(lia) Hx). Qed.

  Theorem land_uint64_mask : forall x : Z, is_uint64 x -> land 18446744073709551615 x = x.
  Proof. intros x Hx. exact (CbitsHelpers.land_uint_w_mask_l 64 x ltac:(lia) Hx). Qed.

  Theorem land_uint64_maskbis : forall x : Z, is_uint64 x -> land x 18446744073709551615 = x.
  Proof. intros x Hx. exact (CbitsHelpers.land_uint_w_mask_r 64 x ltac:(lia) Hx). Qed.

  Theorem land_nonneg_bound : forall x y : Z, 0 <= x -> 0 <= land x y <= x.
  Proof.
    intros x y Hx. unfold land. split.
    - apply Z.land_nonneg. left. exact Hx.
    - assert (Hdisj : Z.land (Z.land x y) (Z.ldiff x y) = 0).
      { apply Z.bits_inj'; intros i Hi.
        rewrite Z.land_spec, Z.land_spec, Z.ldiff_spec, Z.bits_0 by exact Hi.
        destruct (Z.testbit x i), (Z.testbit y i); reflexivity. }
      assert (Hxor : Z.lxor (Z.land x y) (Z.ldiff x y) = x).
      { apply Z.bits_inj'; intros i Hi.
        rewrite Z.lxor_spec, Z.land_spec, Z.ldiff_spec by exact Hi.
        destruct (Z.testbit x i), (Z.testbit y i); reflexivity. }
      assert (Hsum : Z.land x y + Z.ldiff x y = x).
      { rewrite (Z.add_nocarry_lxor _ _ Hdisj). exact Hxor. }
      assert (Hdiff : 0 <= Z.ldiff x y).
      { apply Z.ldiff_nonneg. left. exact Hx. }
      lia.
  Qed.

  Theorem land_nonneg_bound_bis : forall x y : Z, 0 <= y -> 0 <= land x y <= y.
  Proof.
    intros x y Hy. rewrite land_comm. apply land_nonneg_bound. exact Hy.
  Qed.

  (** ** lor identities *)

  Theorem lor_idemp : forall x : Z, lor x x = x.
  Proof. intros x. apply Z.lor_diag. Qed.

  Theorem lor_idemp_bis : forall x y : Z, lor x (lor x y) = lor x y.
  Proof. intros x y. unfold lor. rewrite Z.lor_assoc, Z.lor_diag. reflexivity. Qed.

  Theorem lor_1 : forall x : Z, lor (-1) x = -1.
  Proof. intros x. apply Z.lor_m1_l. Qed.

  Theorem lor_1bis : forall x : Z, lor x (-1) = -1.
  Proof. intros x. apply Z.lor_m1_r. Qed.

  Theorem lor_0 : forall x : Z, lor 0 x = x.
  Proof. intros x. apply Z.lor_0_l. Qed.

  Theorem lor_0bis : forall x : Z, lor x 0 = x.
  Proof. intros x. apply Z.lor_0_r. Qed.

  (** ** lxor identities *)

  Theorem lxor_nilpotent : forall x : Z, lxor x x = 0.
  Proof. intros x. apply Z.lxor_nilpotent. Qed.

  Theorem lxor_nilpotent_bis : forall x y : Z, lxor x (lxor x y) = y.
  Proof.
    intros x y. unfold lxor. rewrite <- Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_l. reflexivity.
  Qed.

  Theorem lxor_1 : forall x : Z, lxor (-1) x = lnot x.
  Proof.
    intros x. unfold lxor, lnot. rewrite CbitsHelpers.lnot_eq.
    apply Z.bits_inj'; intros i Hi.
    rewrite Z.lxor_spec, Z.lnot_spec, Z.bits_m1 by lia.
    destruct (Z.testbit x i); reflexivity.
  Qed.

  Theorem lxor_1bis : forall x : Z, lxor x (-1) = lnot x.
  Proof. intros x. rewrite lxor_comm. apply lxor_1. Qed.

  Theorem lxor_0 : forall x : Z, lxor 0 x = x.
  Proof. intros x. apply Z.lxor_0_l. Qed.

  Theorem lxor_0bis : forall x : Z, lxor x 0 = x.
  Proof. intros x. apply Z.lxor_0_r. Qed.

  (** ** lsl identities *)

  Theorem lsl_0 : forall x : Z, lsl x 0 = x.
  Proof. intros x. apply Z.shiftl_0_r. Qed.

  Theorem lsl_1 : forall x : Z, lsl x 1 = 2 * x.
  Proof. intros x. unfold lsl. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

  Theorem lsl_add : forall x p q : Z, 0 <= p -> 0 <= q -> lsl (lsl x p) q = lsl x (p + q).
  Proof. intros x p q Hp Hq. unfold lsl. rewrite Z.shiftl_shiftl by lia. f_equal; lia. Qed.

  (** ** lsr identities *)

  Theorem lsr_0 : forall x : Z, lsr x 0 = x.
  Proof. intros x. apply Z.shiftr_0_r. Qed.

  Theorem lsr_1 : forall x : Z, 0 <= x -> lsr x 1 = div x 2.
  Proof.
    intros x Hx. unfold lsr, div.
    rewrite Z.shiftr_div_pow2 by lia. rewrite Z.quot_div_nonneg by lia. reflexivity.
  Qed.

  Theorem lsr_add : forall x p q : Z, 0 <= p -> 0 <= q -> lsr (lsr x p) q = lsr x (p + q).
  Proof. intros x p q Hp Hq. unfold lsr. rewrite Z.shiftr_shiftr by lia. f_equal; lia. Qed.

  (** ** lsl+lsr combination *)

  Theorem lsl_lsr_add : forall x p q : Z, 0 <= q <= p -> lsr (lsl x p) q = lsl x (p - q).
  Proof. intros x p q Hpq. unfold lsr, lsl. apply Z.shiftr_shiftl_l. lia. Qed.

  (** * Bit extraction *)

  Theorem bit_test_extraction : forall x k : Z,
    0 <= k -> (land x (lsl 1 k) <> 0 <-> bit_test x k).
  Proof.
    intros x k Hk. unfold land, lsl, bit_test.
    rewrite CbitsHelpers.lsl1, CbitsHelpers.land_pow2 by lia. split.
    - intros Hn. destruct (Z.testbit x k); [reflexivity|]. exfalso. apply Hn. reflexivity.
    - intros Ht. rewrite Ht. apply CbitsHelpers.pow2_neq0. exact Hk.
  Qed.

  Theorem lsl_1_0 : lsl 1 0 = 1.
  Proof. reflexivity. Qed.

  Theorem bit_test_extraction_bis : forall x : Z,
    land 1 x <> 0 -> bit_test x 0.
  Proof.
    intros x Hn. unfold land, bit_test in *.
    rewrite Z.land_comm in Hn.
    pose proof (CbitsHelpers.land_pow2 x 0 ltac:(lia)) as H0.
    change (2 ^ 0) with 1 in H0. rewrite H0 in Hn.
    destruct (Z.testbit x 0); [reflexivity|]. exfalso. apply Hn. reflexivity.
  Qed.

  Theorem bit_test_extraction_bis_eq : forall x : Z,
    bit_test x 0 -> land 1 x = 1.
  Proof.
    intros x Ht. unfold land, bit_test in *.
    rewrite Z.land_comm.
    pose proof (CbitsHelpers.land_pow2 x 0 ltac:(lia)) as H0.
    change (2 ^ 0) with 1 in H0. rewrite H0, Ht. reflexivity.
  Qed.

  Theorem lnot_extraction : forall x i : Z,
    0 <= i -> (bit_test (lnot x) i <-> ~ bit_test x i).
  Proof.
    intros x i Hi. unfold bit_test, lnot. rewrite CbitsHelpers.lnot_eq.
    rewrite Z.lnot_spec by exact Hi. destruct (Z.testbit x i); cbn; intuition congruence.
  Qed.

  Theorem land_extraction : forall x y i : Z,
    0 <= i -> (bit_test (land x y) i <-> (bit_test x i /\ bit_test y i)).
  Proof.
    intros x y i Hi. unfold bit_test, land.
    rewrite Z.land_spec by exact Hi.
    destruct (Z.testbit x i), (Z.testbit y i); cbn; intuition congruence.
  Qed.

  Theorem lor_extraction : forall x y i : Z,
    0 <= i -> (bit_test (lor x y) i <-> (bit_test x i \/ bit_test y i)).
  Proof.
    intros x y i Hi. unfold bit_test, lor.
    rewrite Z.lor_spec by exact Hi.
    destruct (Z.testbit x i), (Z.testbit y i); cbn; intuition congruence.
  Qed.

  Theorem lxor_extraction : forall x y i : Z,
    0 <= i -> (bit_test (lxor x y) i <-> (bit_test x i <-> ~ bit_test y i)).
  Proof.
    intros x y i Hi. unfold bit_test, lxor.
    rewrite Z.lxor_spec by exact Hi.
    destruct (Z.testbit x i), (Z.testbit y i); cbn; intuition congruence.
  Qed.

  (** ** Shift operators *)

  Theorem land_1_lsl_1 : forall a x n : Z,
    0 <= n -> a < lsl 1 n -> 2 * a + land 1 x < lsl 1 (1 + n).
  Proof.
    intros a x n Hn Ha. unfold lsl, land in *.
    rewrite CbitsHelpers.lsl1 in * by lia.
    rewrite Z.land_comm. change 1 with (Z.ones 1) at 1. rewrite Z.land_ones by lia.
    pose proof (Z.mod_pos_bound x (2 ^ 1) ltac:(lia)).
    rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2 in *. lia.
  Qed.

  Theorem lsl_extraction_sup : forall x n m : Z,
    0 <= n -> 0 <= m -> m >= n -> (bit_test (lsl x n) m <-> bit_test x (m - n)).
  Proof.
    intros x n m Hn Hm Hge. unfold bit_test, lsl.
    rewrite Z.shiftl_spec_high by lia. tauto.
  Qed.

  Theorem lsl_extraction_inf : forall x n m : Z,
    0 <= n -> 0 <= m -> m < n -> ~ bit_test (lsl x n) m.
  Proof.
    intros x n m Hn Hm Hlt. unfold bit_test, lsl.
    rewrite Z.shiftl_spec_low by lia. discriminate.
  Qed.

  Theorem lsr_extractionl : forall x n m : Z,
    0 <= n -> 0 <= m -> (bit_test (lsr x n) m <-> bit_test x (m + n)).
  Proof.
    intros x n m Hn Hm. unfold bit_test, lsr.
    rewrite Z.shiftr_spec by lia. tauto.
  Qed.

  Theorem lsl1_extraction : forall i j : Z,
    0 <= i -> 0 <= j -> (bit_test (lsl 1 i) j <-> i = j).
  Proof.
    intros i j Hi Hj. unfold bit_test, lsl.
    rewrite Z.shiftl_1_l, Z.pow2_bits_eqb by lia. rewrite Z.eqb_eq. tauto.
  Qed.

  (** * Link between Bit extraction and C type conversions *)

  (** *** Cast to uint8 C type *)
  Theorem to_uint8_extraction_sup : forall x i : Z, 8 <= i -> is_uint8 x -> ~ bit_test x i.
  Proof. intros x i Hi Hx. exact (CbitsHelpers.to_uint_w_extraction_sup 8 x i ltac:(lia) Hi Hx). Qed.

  Theorem to_uint8_extraction_inf : forall x i : Z,
    0 <= i < 8 -> (bit_test (to_uint8 x) i <-> bit_test x i).
  Proof. intros x i Hi. exact (CbitsHelpers.to_uint_w_extraction_inf 8 x i ltac:(lia) Hi). Qed.

  (** *** Cast to uint16 C type *)
  Theorem to_uint16_extraction_sup : forall x i : Z, 16 <= i -> is_uint16 x -> ~ bit_test x i.
  Proof. intros x i Hi Hx. exact (CbitsHelpers.to_uint_w_extraction_sup 16 x i ltac:(lia) Hi Hx). Qed.

  Theorem to_uint16_extraction_inf : forall x i : Z,
    0 <= i < 16 -> (bit_test (to_uint16 x) i <-> bit_test x i).
  Proof. intros x i Hi. exact (CbitsHelpers.to_uint_w_extraction_inf 16 x i ltac:(lia) Hi). Qed.

  (** *** Cast to uint32 C type *)
  Theorem to_uint32_extraction_sup : forall x i : Z, 32 <= i -> is_uint32 x -> ~ bit_test x i.
  Proof. intros x i Hi Hx. exact (CbitsHelpers.to_uint_w_extraction_sup 32 x i ltac:(lia) Hi Hx). Qed.

  Theorem to_uint32_extraction_inf : forall x i : Z,
    0 <= i < 32 -> (bit_test (to_uint32 x) i <-> bit_test x i).
  Proof. intros x i Hi. exact (CbitsHelpers.to_uint_w_extraction_inf 32 x i ltac:(lia) Hi). Qed.

  (** *** Cast to uint64 C type *)
  Theorem to_uint64_extraction_sup : forall x i : Z, 64 <= i -> is_uint64 x -> ~ bit_test x i.
  Proof. intros x i Hi Hx. exact (CbitsHelpers.to_uint_w_extraction_sup 64 x i ltac:(lia) Hi Hx). Qed.

  Theorem to_uint64_extraction_inf : forall x i : Z,
    0 <= i < 64 -> (bit_test (to_uint64 x) i <-> bit_test x i).
  Proof. intros x i Hi. exact (CbitsHelpers.to_uint_w_extraction_inf 64 x i ltac:(lia) Hi). Qed.

  (** *** Cast to sint8 C type *)
  Theorem to_sint8_extraction_sup : forall x i : Z,
    7 <= i -> is_sint8 x -> (bit_test x i <-> x < 0).
  Proof. intros x i Hi Hx. exact (CbitsHelpers.to_sint_w_extraction_sup 8 x i ltac:(lia) Hi Hx). Qed.

  Theorem to_sint8_extraction_inf : forall x i : Z,
    0 <= i < 7 -> (bit_test (to_sint8 x) i <-> bit_test x i).
  Proof. intros x i Hi. exact (CbitsHelpers.to_sint_w_extraction_inf 8 x i ltac:(lia) Hi). Qed.

  (** *** Cast to sint16 C type *)
  Theorem to_sint16_extraction_sup : forall x i : Z,
    15 <= i -> is_sint16 x -> (bit_test x i <-> x < 0).
  Proof. intros x i Hi Hx. exact (CbitsHelpers.to_sint_w_extraction_sup 16 x i ltac:(lia) Hi Hx). Qed.

  Theorem to_sint16_extraction_inf : forall x i : Z,
    0 <= i < 15 -> (bit_test (to_sint16 x) i <-> bit_test x i).
  Proof. intros x i Hi. exact (CbitsHelpers.to_sint_w_extraction_inf 16 x i ltac:(lia) Hi). Qed.

  (** *** Cast to sint32 C type *)
  Theorem to_sint32_extraction_sup : forall x i : Z,
    31 <= i -> is_sint32 x -> (bit_test x i <-> x < 0).
  Proof. intros x i Hi Hx. exact (CbitsHelpers.to_sint_w_extraction_sup 32 x i ltac:(lia) Hi Hx). Qed.

  Theorem to_sint32_extraction_inf : forall x i : Z,
    0 <= i < 31 -> (bit_test (to_sint32 x) i <-> bit_test x i).
  Proof. intros x i Hi. exact (CbitsHelpers.to_sint_w_extraction_inf 32 x i ltac:(lia) Hi). Qed.

  (** *** Cast to sint64 C type *)
  Theorem to_sint64_extraction_sup : forall x i : Z,
    63 <= i -> is_sint64 x -> (bit_test x i <-> x < 0).
  Proof. intros x i Hi Hx. exact (CbitsHelpers.to_sint_w_extraction_sup 64 x i ltac:(lia) Hi Hx). Qed.

  Theorem to_sint64_extraction_inf : forall x i : Z,
    0 <= i < 63 -> (bit_test (to_sint64 x) i <-> bit_test x i).
  Proof. intros x i Hi. exact (CbitsHelpers.to_sint_w_extraction_inf 64 x i ltac:(lia) Hi). Qed.

  (** * Some C-Integer Bits Conversions are identity *)

  (** ** Unsigned conversions *)
  Theorem is_uint_lxor : forall n x y : Z,
    is_uint n x -> is_uint n y -> to_uint n (lxor x y) = lxor x y.
  Proof.
    intros n x y Hx Hy. unfold is_uint, two_power_abs, to_uint, lxor in *.
    assert (Hux : CintHelpers.is_uint_w (Z.abs n) x) by exact Hx.
    assert (Huy : CintHelpers.is_uint_w (Z.abs n) y) by exact Hy.
    pose proof (CbitsHelpers.uint_w_lxor_closure (Z.abs n) x y ltac:(lia) Hux Huy) as H.
    apply Z.mod_small. exact H.
  Qed.

  (** *** Cast to uint8 C type *)
  Theorem is_uint8_lxor_closure : forall x y : Z, is_uint8 x -> is_uint8 y -> is_uint8 (lxor x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_lxor_closure 8 x y ltac:(lia)). Qed.

  Theorem is_uint8_lxor : forall x y : Z, is_uint8 x -> is_uint8 y -> to_uint8 (lxor x y) = lxor x y.
  Proof. intros x y Hx Hy. apply id_uint8. apply is_uint8_lxor_closure; assumption. Qed.

  Theorem is_uint8_lor_closure : forall x y : Z, is_uint8 x -> is_uint8 y -> is_uint8 (lor x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_lor_closure 8 x y ltac:(lia)). Qed.

  Theorem is_uint8_lor : forall x y : Z, is_uint8 x -> is_uint8 y -> to_uint8 (lor x y) = lor x y.
  Proof. intros x y Hx Hy. apply id_uint8. apply is_uint8_lor_closure; assumption. Qed.

  Theorem is_uint8_land_closure : forall x y : Z, is_uint8 x -> is_uint8 y -> is_uint8 (land x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_land_closure 8 x y ltac:(lia)). Qed.

  Theorem is_uint8_land : forall x y : Z, is_uint8 x -> is_uint8 y -> to_uint8 (land x y) = land x y.
  Proof. intros x y Hx Hy. apply id_uint8. apply is_uint8_land_closure; assumption. Qed.

  Theorem is_uint8_lsr_closure : forall x y : Z, 0 <= y -> is_uint8 x -> is_uint8 (lsr x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_lsr_closure 8 x y ltac:(lia)). Qed.

  Theorem is_uint8_lsr : forall x y : Z, 0 <= y -> is_uint8 x -> to_uint8 (lsr x y) = lsr x y.
  Proof. intros x y Hy Hx. apply id_uint8. apply is_uint8_lsr_closure; assumption. Qed.

  Theorem is_uint8_lsl1_inf : forall y : Z, 0 <= y < 8 -> to_uint8 (lsl 1 y) = lsl 1 y.
  Proof. intros y. exact (CbitsHelpers.uint_w_lsl1_inf 8 y ltac:(lia)). Qed.

  Theorem is_uint8_lsl1_sup : forall y : Z, 8 <= y -> to_uint8 (lsl 1 y) = 0.
  Proof. intros y. exact (CbitsHelpers.uint_w_lsl1_sup 8 y ltac:(lia)). Qed.

  (** *** Cast to uint16 C type *)
  Theorem is_uint16_lxor_closure : forall x y : Z, is_uint16 x -> is_uint16 y -> is_uint16 (lxor x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_lxor_closure 16 x y ltac:(lia)). Qed.

  Theorem is_uint16_lxor : forall x y : Z, is_uint16 x -> is_uint16 y -> to_uint16 (lxor x y) = lxor x y.
  Proof. intros x y Hx Hy. apply id_uint16. apply is_uint16_lxor_closure; assumption. Qed.

  Theorem is_uint16_lor_closure : forall x y : Z, is_uint16 x -> is_uint16 y -> is_uint16 (lor x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_lor_closure 16 x y ltac:(lia)). Qed.

  Theorem is_uint16_lor : forall x y : Z, is_uint16 x -> is_uint16 y -> to_uint16 (lor x y) = lor x y.
  Proof. intros x y Hx Hy. apply id_uint16. apply is_uint16_lor_closure; assumption. Qed.

  Theorem is_uint16_land_closure : forall x y : Z, is_uint16 x -> is_uint16 y -> is_uint16 (land x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_land_closure 16 x y ltac:(lia)). Qed.

  Theorem is_uint16_land : forall x y : Z, is_uint16 x -> is_uint16 y -> to_uint16 (land x y) = land x y.
  Proof. intros x y Hx Hy. apply id_uint16. apply is_uint16_land_closure; assumption. Qed.

  Theorem is_uint16_lsr_closure : forall x y : Z, 0 <= y -> is_uint16 x -> is_uint16 (lsr x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_lsr_closure 16 x y ltac:(lia)). Qed.

  Theorem is_uint16_lsr : forall x y : Z, 0 <= y -> is_uint16 x -> to_uint16 (lsr x y) = lsr x y.
  Proof. intros x y Hy Hx. apply id_uint16. apply is_uint16_lsr_closure; assumption. Qed.

  Theorem is_uint16_lsl1_inf : forall y : Z, 0 <= y < 16 -> to_uint16 (lsl 1 y) = lsl 1 y.
  Proof. intros y. exact (CbitsHelpers.uint_w_lsl1_inf 16 y ltac:(lia)). Qed.

  Theorem is_uint16_lsl1_sup : forall y : Z, 16 <= y -> to_uint16 (lsl 1 y) = 0.
  Proof. intros y. exact (CbitsHelpers.uint_w_lsl1_sup 16 y ltac:(lia)). Qed.

  (** *** Cast to uint32 C type *)
  Theorem is_uint32_lxor_closure : forall x y : Z, is_uint32 x -> is_uint32 y -> is_uint32 (lxor x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_lxor_closure 32 x y ltac:(lia)). Qed.

  Theorem is_uint32_lxor : forall x y : Z, is_uint32 x -> is_uint32 y -> to_uint32 (lxor x y) = lxor x y.
  Proof. intros x y Hx Hy. apply id_uint32. apply is_uint32_lxor_closure; assumption. Qed.

  Theorem is_uint32_lor_closure : forall x y : Z, is_uint32 x -> is_uint32 y -> is_uint32 (lor x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_lor_closure 32 x y ltac:(lia)). Qed.

  Theorem is_uint32_lor : forall x y : Z, is_uint32 x -> is_uint32 y -> to_uint32 (lor x y) = lor x y.
  Proof. intros x y Hx Hy. apply id_uint32. apply is_uint32_lor_closure; assumption. Qed.

  Theorem is_uint32_land_closure : forall x y : Z, is_uint32 x -> is_uint32 y -> is_uint32 (land x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_land_closure 32 x y ltac:(lia)). Qed.

  Theorem is_uint32_land : forall x y : Z, is_uint32 x -> is_uint32 y -> to_uint32 (land x y) = land x y.
  Proof. intros x y Hx Hy. apply id_uint32. apply is_uint32_land_closure; assumption. Qed.

  Theorem is_uint32_lsr_closure : forall x y : Z, 0 <= y -> is_uint32 x -> is_uint32 (lsr x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_lsr_closure 32 x y ltac:(lia)). Qed.

  Theorem is_uint32_lsr : forall x y : Z, 0 <= y -> is_uint32 x -> to_uint32 (lsr x y) = lsr x y.
  Proof. intros x y Hy Hx. apply id_uint32. apply is_uint32_lsr_closure; assumption. Qed.

  Theorem is_uint32_lsl1_inf : forall y : Z, 0 <= y < 32 -> to_uint32 (lsl 1 y) = lsl 1 y.
  Proof. intros y. exact (CbitsHelpers.uint_w_lsl1_inf 32 y ltac:(lia)). Qed.

  Theorem is_uint32_lsl1_sup : forall y : Z, 32 <= y -> to_uint32 (lsl 1 y) = 0.
  Proof. intros y. exact (CbitsHelpers.uint_w_lsl1_sup 32 y ltac:(lia)). Qed.

  (** *** Cast to uint64 C type *)
  Theorem is_uint64_lxor_closure : forall x y : Z, is_uint64 x -> is_uint64 y -> is_uint64 (lxor x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_lxor_closure 64 x y ltac:(lia)). Qed.

  Theorem is_uint64_lxor : forall x y : Z, is_uint64 x -> is_uint64 y -> to_uint64 (lxor x y) = lxor x y.
  Proof. intros x y Hx Hy. apply id_uint64. apply is_uint64_lxor_closure; assumption. Qed.

  Theorem is_uint64_lor_closure : forall x y : Z, is_uint64 x -> is_uint64 y -> is_uint64 (lor x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_lor_closure 64 x y ltac:(lia)). Qed.

  Theorem is_uint64_lor : forall x y : Z, is_uint64 x -> is_uint64 y -> to_uint64 (lor x y) = lor x y.
  Proof. intros x y Hx Hy. apply id_uint64. apply is_uint64_lor_closure; assumption. Qed.

  Theorem is_uint64_land_closure : forall x y : Z, is_uint64 x -> is_uint64 y -> is_uint64 (land x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_land_closure 64 x y ltac:(lia)). Qed.

  Theorem is_uint64_land : forall x y : Z, is_uint64 x -> is_uint64 y -> to_uint64 (land x y) = land x y.
  Proof. intros x y Hx Hy. apply id_uint64. apply is_uint64_land_closure; assumption. Qed.

  Theorem is_uint64_lsr_closure : forall x y : Z, 0 <= y -> is_uint64 x -> is_uint64 (lsr x y).
  Proof. intros x y. exact (CbitsHelpers.uint_w_lsr_closure 64 x y ltac:(lia)). Qed.

  Theorem is_uint64_lsr : forall x y : Z, 0 <= y -> is_uint64 x -> to_uint64 (lsr x y) = lsr x y.
  Proof. intros x y Hy Hx. apply id_uint64. apply is_uint64_lsr_closure; assumption. Qed.

  Theorem is_uint64_lsl1_inf : forall y : Z, 0 <= y < 64 -> to_uint64 (lsl 1 y) = lsl 1 y.
  Proof. intros y. exact (CbitsHelpers.uint_w_lsl1_inf 64 y ltac:(lia)). Qed.

  Theorem is_uint64_lsl1_sup : forall y : Z, 64 <= y -> to_uint64 (lsl 1 y) = 0.
  Proof. intros y. exact (CbitsHelpers.uint_w_lsl1_sup 64 y ltac:(lia)). Qed.

  (** *** Cast to sint8 C type *)
  Theorem is_sint8_lnot : forall x : Z, is_sint8 x -> to_sint8 (lnot x) = lnot x.
  Proof. intros x. exact (CbitsHelpers.sint_w_lnot 8 x ltac:(lia)). Qed.

  Theorem is_sint8_lxor_closure : forall x y : Z, is_sint8 x -> is_sint8 y -> is_sint8 (lxor x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_lxor_closure 8 x y ltac:(lia)). Qed.

  Theorem is_sint8_lxor : forall x y : Z, is_sint8 x -> is_sint8 y -> to_sint8 (lxor x y) = lxor x y.
  Proof. intros x y Hx Hy. apply id_sint8. apply is_sint8_lxor_closure; assumption. Qed.

  Theorem is_sint8_lor_closure : forall x y : Z, is_sint8 x -> is_sint8 y -> is_sint8 (lor x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_lor_closure 8 x y ltac:(lia)). Qed.

  Theorem is_sint8_lor : forall x y : Z, is_sint8 x -> is_sint8 y -> to_sint8 (lor x y) = lor x y.
  Proof. intros x y Hx Hy. apply id_sint8. apply is_sint8_lor_closure; assumption. Qed.

  Theorem is_sint8_land_closure : forall x y : Z, is_sint8 x -> is_sint8 y -> is_sint8 (land x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_land_closure 8 x y ltac:(lia)). Qed.

  Theorem is_sint8_land : forall x y : Z, is_sint8 x -> is_sint8 y -> to_sint8 (land x y) = land x y.
  Proof. intros x y Hx Hy. apply id_sint8. apply is_sint8_land_closure; assumption. Qed.

  Theorem is_sint8_lsr_closure : forall x y : Z, 0 <= y -> is_sint8 x -> is_sint8 (lsr x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_lsr_closure 8 x y ltac:(lia)). Qed.

  Theorem is_sint8_lsr : forall x y : Z, 0 <= y -> is_sint8 x -> to_sint8 (lsr x y) = lsr x y.
  Proof. intros x y Hy Hx. apply id_sint8. apply is_sint8_lsr_closure; assumption. Qed.

  Theorem is_sint8_lsl1 : lsl 1 7 = Cint.max_sint8.
  Proof. reflexivity. Qed.

  Theorem is_sint8_lsl1_inf : forall y : Z, 0 <= y < 7 -> to_sint8 (lsl 1 y) = lsl 1 y.
  Proof. intros y. exact (CbitsHelpers.sint_w_lsl1_inf 8 y ltac:(lia)). Qed.

  Theorem is_sint8_lsl1_sup : forall y : Z, 8 <= y -> to_sint8 (lsl 1 y) = 0.
  Proof. intros y. exact (CbitsHelpers.sint_w_lsl1_sup 8 y ltac:(lia)). Qed.

  (** *** Cast to sint16 C type *)
  Theorem is_sint16_lnot : forall x : Z, is_sint16 x -> to_sint16 (lnot x) = lnot x.
  Proof. intros x. exact (CbitsHelpers.sint_w_lnot 16 x ltac:(lia)). Qed.

  Theorem is_sint16_lxor_closure : forall x y : Z, is_sint16 x -> is_sint16 y -> is_sint16 (lxor x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_lxor_closure 16 x y ltac:(lia)). Qed.

  Theorem is_sint16_lxor : forall x y : Z, is_sint16 x -> is_sint16 y -> to_sint16 (lxor x y) = lxor x y.
  Proof. intros x y Hx Hy. apply id_sint16. apply is_sint16_lxor_closure; assumption. Qed.

  Theorem is_sint16_lor_closure : forall x y : Z, is_sint16 x -> is_sint16 y -> is_sint16 (lor x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_lor_closure 16 x y ltac:(lia)). Qed.

  Theorem is_sint16_lor : forall x y : Z, is_sint16 x -> is_sint16 y -> to_sint16 (lor x y) = lor x y.
  Proof. intros x y Hx Hy. apply id_sint16. apply is_sint16_lor_closure; assumption. Qed.

  Theorem is_sint16_land_closure : forall x y : Z, is_sint16 x -> is_sint16 y -> is_sint16 (land x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_land_closure 16 x y ltac:(lia)). Qed.

  Theorem is_sint16_land : forall x y : Z, is_sint16 x -> is_sint16 y -> to_sint16 (land x y) = land x y.
  Proof. intros x y Hx Hy. apply id_sint16. apply is_sint16_land_closure; assumption. Qed.

  Theorem is_sint16_lsr_closure : forall x y : Z, 0 <= y -> is_sint16 x -> is_sint16 (lsr x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_lsr_closure 16 x y ltac:(lia)). Qed.

  Theorem is_sint16_lsr : forall x y : Z, 0 <= y -> is_sint16 x -> to_sint16 (lsr x y) = lsr x y.
  Proof. intros x y Hy Hx. apply id_sint16. apply is_sint16_lsr_closure; assumption. Qed.

  Theorem is_sint16_lsl1 : lsl 1 15 = Cint.max_sint16.
  Proof. reflexivity. Qed.

  Theorem is_sint16_lsl1_inf : forall y : Z, 0 <= y < 15 -> to_sint16 (lsl 1 y) = lsl 1 y.
  Proof. intros y. exact (CbitsHelpers.sint_w_lsl1_inf 16 y ltac:(lia)). Qed.

  Theorem is_sint16_lsl1_sup : forall y : Z, 16 <= y -> to_sint16 (lsl 1 y) = 0.
  Proof. intros y. exact (CbitsHelpers.sint_w_lsl1_sup 16 y ltac:(lia)). Qed.

  (** *** Cast to sint32 C type *)
  Theorem is_sint32_lnot : forall x : Z, is_sint32 x -> to_sint32 (lnot x) = lnot x.
  Proof. intros x. exact (CbitsHelpers.sint_w_lnot 32 x ltac:(lia)). Qed.

  Theorem is_sint32_lxor_closure : forall x y : Z, is_sint32 x -> is_sint32 y -> is_sint32 (lxor x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_lxor_closure 32 x y ltac:(lia)). Qed.

  Theorem is_sint32_lxor : forall x y : Z, is_sint32 x -> is_sint32 y -> to_sint32 (lxor x y) = lxor x y.
  Proof. intros x y Hx Hy. apply id_sint32. apply is_sint32_lxor_closure; assumption. Qed.

  Theorem is_sint32_lor_closure : forall x y : Z, is_sint32 x -> is_sint32 y -> is_sint32 (lor x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_lor_closure 32 x y ltac:(lia)). Qed.

  Theorem is_sint32_lor : forall x y : Z, is_sint32 x -> is_sint32 y -> to_sint32 (lor x y) = lor x y.
  Proof. intros x y Hx Hy. apply id_sint32. apply is_sint32_lor_closure; assumption. Qed.

  Theorem is_sint32_land_closure : forall x y : Z, is_sint32 x -> is_sint32 y -> is_sint32 (land x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_land_closure 32 x y ltac:(lia)). Qed.

  Theorem is_sint32_land : forall x y : Z, is_sint32 x -> is_sint32 y -> to_sint32 (land x y) = land x y.
  Proof. intros x y Hx Hy. apply id_sint32. apply is_sint32_land_closure; assumption. Qed.

  Theorem is_sint32_lsr_closure : forall x y : Z, 0 <= y -> is_sint32 x -> is_sint32 (lsr x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_lsr_closure 32 x y ltac:(lia)). Qed.

  Theorem is_sint32_lsr : forall x y : Z, 0 <= y -> is_sint32 x -> to_sint32 (lsr x y) = lsr x y.
  Proof. intros x y Hy Hx. apply id_sint32. apply is_sint32_lsr_closure; assumption. Qed.

  Theorem is_sint32_lsl1 : lsl 1 31 = Cint.max_sint32.
  Proof. reflexivity. Qed.

  Theorem is_sint32_lsl1_inf : forall y : Z, 0 <= y < 31 -> to_sint32 (lsl 1 y) = lsl 1 y.
  Proof. intros y. exact (CbitsHelpers.sint_w_lsl1_inf 32 y ltac:(lia)). Qed.

  Theorem is_sint32_lsl1_sup : forall y : Z, 32 <= y -> to_sint32 (lsl 1 y) = 0.
  Proof. intros y. exact (CbitsHelpers.sint_w_lsl1_sup 32 y ltac:(lia)). Qed.

  (** *** Cast to sint64 C type *)
  Theorem is_sint64_lnot : forall x : Z, is_sint64 x -> to_sint64 (lnot x) = lnot x.
  Proof. intros x. exact (CbitsHelpers.sint_w_lnot 64 x ltac:(lia)). Qed.

  Theorem is_sint64_lxor_closure : forall x y : Z, is_sint64 x -> is_sint64 y -> is_sint64 (lxor x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_lxor_closure 64 x y ltac:(lia)). Qed.

  Theorem is_sint64_lxor : forall x y : Z, is_sint64 x -> is_sint64 y -> to_sint64 (lxor x y) = lxor x y.
  Proof. intros x y Hx Hy. apply id_sint64. apply is_sint64_lxor_closure; assumption. Qed.

  Theorem is_sint64_lor_closure : forall x y : Z, is_sint64 x -> is_sint64 y -> is_sint64 (lor x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_lor_closure 64 x y ltac:(lia)). Qed.

  Theorem is_sint64_lor : forall x y : Z, is_sint64 x -> is_sint64 y -> to_sint64 (lor x y) = lor x y.
  Proof. intros x y Hx Hy. apply id_sint64. apply is_sint64_lor_closure; assumption. Qed.

  Theorem is_sint64_land_closure : forall x y : Z, is_sint64 x -> is_sint64 y -> is_sint64 (land x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_land_closure 64 x y ltac:(lia)). Qed.

  Theorem is_sint64_land : forall x y : Z, is_sint64 x -> is_sint64 y -> to_sint64 (land x y) = land x y.
  Proof. intros x y Hx Hy. apply id_sint64. apply is_sint64_land_closure; assumption. Qed.

  Theorem is_sint64_lsr_closure : forall x y : Z, 0 <= y -> is_sint64 x -> is_sint64 (lsr x y).
  Proof. intros x y. exact (CbitsHelpers.sint_w_lsr_closure 64 x y ltac:(lia)). Qed.

  Theorem is_sint64_lsr : forall x y : Z, 0 <= y -> is_sint64 x -> to_sint64 (lsr x y) = lsr x y.
  Proof. intros x y Hy Hx. apply id_sint64. apply is_sint64_lsr_closure; assumption. Qed.

  Theorem is_sint64_lsl1 : lsl 1 63 = Cint.max_sint64.
  Proof. reflexivity. Qed.

  Theorem is_sint64_lsl1_inf : forall y : Z, 0 <= y < 63 -> to_sint64 (lsl 1 y) = lsl 1 y.
  Proof. intros y. exact (CbitsHelpers.sint_w_lsl1_inf 64 y ltac:(lia)). Qed.

  Theorem is_sint64_lsl1_sup : forall y : Z, 64 <= y -> to_sint64 (lsl 1 y) = 0.
  Proof. intros y. exact (CbitsHelpers.sint_w_lsl1_sup 64 y ltac:(lia)). Qed.

  (** * Link between bitwise operators and addition *)

  Theorem lor_addition : forall x y : Z, land x y = 0 -> x + y = lor x y.
  Proof.
    intros x y H. unfold land, lor in *.
    rewrite (Z.add_nocarry_lxor x y H). apply Z.lxor_lor. exact H.
  Qed.

  Theorem lxor_addition : forall x y : Z, land x y = 0 -> x + y = lxor x y.
  Proof.
    intros x y H. unfold land, lxor in *. apply Z.add_nocarry_lxor. exact H.
  Qed.

End Cbits.
