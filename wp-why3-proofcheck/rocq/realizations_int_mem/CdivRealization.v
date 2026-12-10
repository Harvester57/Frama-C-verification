(** * CdivRealization: Track B Rocq 9.2 realization of [frama_c_wp/cdiv.mlw].

    Realizes [module Cdiv] (0 axioms, 5 lemmas) with C99 truncated-toward-zero
    division ([Z.quot]) and remainder ([Z.rem]). Every theorem is strictly
    [Closed under the global context]. *)

From WpWhy3IntMem Require Import IntMemPrelude.
Open Scope Z_scope.

Module Cdiv.

  Definition div (x y : Z) : Z := ComputerDivision.div x y.
  (* Note: Why3's [Cdiv.mod] is named [cmod] because [mod] is a reserved infix
     operator token in Stdlib's [Z_scope]. *)
  Definition cmod (x y : Z) : Z := ComputerDivision.cmod x y.

  Theorem euclidian : forall n d : Z,
    d <> 0 -> n = div n d * d + cmod n d.
  Proof.
    intros n d Hd. unfold div, cmod, ComputerDivision.div, ComputerDivision.cmod.
    rewrite Z.mul_comm. apply Z.quot_rem. exact Hd.
  Qed.

  Theorem remainder : forall n d : Z,
    ((n >= 0) -> (d > 0) -> 0 <= cmod n d < d) /\
    ((n <= 0) -> (d > 0) -> - d < cmod n d <= 0) /\
    ((n >= 0) -> (d < 0) -> 0 <= cmod n d < - d) /\
    ((n <= 0) -> (d < 0) -> d < cmod n d <= 0).
  Proof.
    intros n d. unfold cmod, ComputerDivision.cmod. wp_splits; intros.
    - pose proof (Z.rem_bound_pos n d ltac:(lia) ltac:(lia)). lia.
    - pose proof (Z.rem_opp_l (- n) d ltac:(lia)) as Hopp.
      rewrite Z.opp_involutive in Hopp.
      pose proof (Z.rem_bound_pos (- n) d ltac:(lia) ltac:(lia)). lia.
    - rewrite <- Z.rem_opp_r by lia.
      pose proof (Z.rem_bound_pos n (- d) ltac:(lia) ltac:(lia)). lia.
    - rewrite <- Z.rem_opp_r by lia.
      pose proof (Z.rem_opp_l (- n) (- d) ltac:(lia)) as Hopp.
      rewrite Z.opp_involutive in Hopp.
      pose proof (Z.rem_bound_pos (- n) (- d) ltac:(lia) ltac:(lia)). lia.
  Qed.

  Theorem cdiv_neutral : forall a : Z,
    div a 1 = a.
  Proof.
    intros a. unfold div, ComputerDivision.div. apply Z.quot_1_r.
  Qed.

  Theorem cdiv_inv : forall a : Z,
    a <> 0 -> div a a = 1.
  Proof.
    intros a Ha. unfold div, ComputerDivision.div. apply Z.quot_same. exact Ha.
  Qed.

  Theorem remainder_ext : forall a b n : Z,
    0 <= a -> 0 <= b -> 0 <= b - a < n ->
    cmod a n = cmod b n -> a = b.
  Proof.
    intros a b n Ha Hb Hn E.
    unfold cmod, ComputerDivision.cmod in E.
    rewrite !Z.rem_mod_nonneg in E by lia.
    rewrite (Z.div_mod a n), (Z.div_mod b n) by lia.
    assert (Hq : b / n - a / n = (b - a) / n).
    { pose proof (Z.div_mod a n ltac:(lia)).
      pose proof (Z.div_mod b n ltac:(lia)).
      assert ((b - a) / n = 0) by (apply Z.div_small; lia).
      assert (n * (b / n - a / n) = b - a) by lia.
      assert (b / n - a / n = 0) by nia. lia. }
    assert ((b - a) / n = 0) by (apply Z.div_small; lia).
    nia.
  Qed.

End Cdiv.
