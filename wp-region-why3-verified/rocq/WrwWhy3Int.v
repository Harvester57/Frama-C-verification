(** * WrwWhy3Int: a model of the WP Why3 theories cint, cdiv and cbits

    Frama-C 35.0~~dev (commit 438c6df4c2),
    [plugins/wp/share/why3/frama_c_wp/{cint,cdiv,cbits}.mlw].

    The abstract symbols of these theories ([land], [lor], [lxor], [lsl],
    [lsr], [bit_test], [two_power_abs], [to_uint], [to_sint]) are given
    their standard two's-complement meaning over [Z], and every [axiom] of
    [cbits.mlw] (including the three [clone algebra.AC ... axiom .] lines)
    is proved in that model. The width-indexed families
    ([is_uint8_lxor_closure] ... [is_sint64_lsl1_sup],
    [to_uint8_extraction_sup] ...) are proved once for an arbitrary width
    [w > 0]; the 8/16/32/64 instances are their specializations. A model
    satisfying every axiom shows that the axiom set is consistent: no
    proof of [False] can come from cbits alone.

    The recursive [to_uintN] / [to_sintN] of [cint.mlw] are characterized
    by their defining equations, and [Cdiv.div] / [Cdiv.mod] are C99's
    truncated [Z.quot] / [Z.rem]; the five Why3-proved cdiv lemmas are
    re-proved here. *)

From Stdlib Require Import ZArith Lia Bool.
Open Scope Z_scope.

(** Split conjunctions and equivalences only (never close an equation). *)
Ltac splits := repeat match goal with |- _ /\ _ => split | |- _ <-> _ => split end.

(* ========================================================================= *)
(* Section 1: cint                                                           *)
(* ========================================================================= *)

Definition max_uint (w : Z) : Z := 2 ^ w.
Definition max_sint (w : Z) : Z := 2 ^ (w - 1).

Definition is_uintw (w x : Z) : Prop := 0 <= x < max_uint w.
Definition is_sintw (w x : Z) : Prop := - max_sint w <= x < max_sint w.

Definition to_uintw (w x : Z) : Z := x mod max_uint w.
Definition to_sintw (w x : Z) : Z := (x + max_sint w) mod max_uint w - max_sint w.

Definition two_power_abs (n : Z) : Z := 2 ^ Z.abs n.
Definition is_uint (n x : Z) : Prop := 0 <= x < two_power_abs n.
Definition is_sint (n x : Z) : Prop := - two_power_abs n <= x < two_power_abs n.
Definition to_uint (n x : Z) : Z := x mod two_power_abs n.

Lemma max_uint_split : forall w, 0 < w -> max_uint w = 2 * max_sint w.
Proof.
  intros w Hw. unfold max_uint, max_sint.
  replace w with (Z.succ (w - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.

Lemma max_sint_pos : forall w, 0 < w -> 0 < max_sint w.
Proof. intros w Hw. unfold max_sint. apply Z.pow_pos_nonneg; lia. Qed.

Lemma max_uint_pos : forall w, 0 <= w -> 0 < max_uint w.
Proof. intros w Hw. unfold max_uint. apply Z.pow_pos_nonneg; lia. Qed.

(** The Why3 [let rec function to_uintN] is the unique function with these
    defining equations; [to_uintw] satisfies them. *)
Theorem cint_to_uint_equations : forall w x, 0 <= w ->
  (x < 0 -> to_uintw w x = to_uintw w (x + max_uint w)) /\
  (0 <= x -> max_uint w <= x -> to_uintw w x = to_uintw w (x - max_uint w)) /\
  (0 <= x < max_uint w -> to_uintw w x = x).
Proof.
  intros w x Hw. pose proof (max_uint_pos w Hw) as HM. unfold to_uintw. splits.
  - intros _. rewrite <- Z.add_mod_idemp_r, Z.mod_same, Z.add_0_r by lia. reflexivity.
  - intros _ _. replace x with (x - max_uint w + 1 * max_uint w) at 1 by lia.
    rewrite Z.mod_add by lia. reflexivity.
  - intros H. apply Z.mod_small; lia.
Qed.

Theorem cint_to_sint_equations : forall w x, 0 < w ->
  (x < - max_sint w -> to_sintw w x = to_sintw w (x + max_uint w)) /\
  (- max_sint w <= x -> max_sint w <= x -> to_sintw w x = to_sintw w (x - max_uint w)) /\
  (- max_sint w <= x < max_sint w -> to_sintw w x = x).
Proof.
  intros w x Hw. pose proof (max_uint_split w Hw). pose proof (max_sint_pos w Hw).
  unfold to_sintw. splits.
  - intros _. f_equal. replace (x + max_uint w + max_sint w) with (x + max_sint w + 1 * max_uint w) by lia.
    rewrite Z.mod_add by lia. reflexivity.
  - intros _ _. f_equal. replace (x + max_sint w) with (x - max_uint w + max_sint w + 1 * max_uint w) at 1 by lia.
    rewrite Z.mod_add by lia. reflexivity.
  - intros H1. rewrite Z.mod_small by lia. lia.
Qed.

Theorem cint_to_uint_range : forall w x, 0 <= w -> is_uintw w (to_uintw w x).
Proof. intros w x Hw. pose proof (max_uint_pos w Hw). unfold is_uintw, to_uintw. apply Z.mod_pos_bound; lia. Qed.

Theorem cint_to_sint_range : forall w x, 0 < w -> is_sintw w (to_sintw w x).
Proof.
  intros w x Hw. pose proof (max_uint_split w Hw). pose proof (max_sint_pos w Hw).
  unfold is_sintw, to_sintw. pose proof (Z.mod_pos_bound (x + max_sint w) (max_uint w)). lia.
Qed.

(** [proj_intN]: [to_sintN (to_uintN x) = to_sintN x]. *)
Theorem cint_proj_int : forall w x, 0 < w -> to_sintw w (to_uintw w x) = to_sintw w x.
Proof.
  intros w x Hw. pose proof (max_uint_split w Hw). pose proof (max_sint_pos w Hw).
  unfold to_sintw, to_uintw. f_equal. rewrite Z.add_mod_idemp_l by lia. reflexivity.
Qed.

(* ========================================================================= *)
(* Section 2: cdiv (C99 truncated division)                                  *)
(* ========================================================================= *)

Definition cdiv (x y : Z) : Z := Z.quot x y.
Definition cmod (x y : Z) : Z := Z.rem x y.

Theorem cdiv_euclidian : forall n d, d <> 0 -> n = cdiv n d * d + cmod n d.
Proof. intros n d Hd. unfold cdiv, cmod. rewrite Z.mul_comm. apply Z.quot_rem. exact Hd. Qed.

Theorem cdiv_remainder : forall n d,
  (n >= 0 -> d > 0 -> 0 <= cmod n d < d) /\
  (n <= 0 -> d > 0 -> - d < cmod n d <= 0) /\
  (n >= 0 -> d < 0 -> 0 <= cmod n d < - d) /\
  (n <= 0 -> d < 0 -> d < cmod n d <= 0).
Proof.
  intros n d; unfold cmod; splits; intros.
  all: first [ pose proof (Z.rem_bound_pos n d ltac:(lia) ltac:(lia)); lia
             | pose proof (Z.rem_bound_neg_pos n d ltac:(lia) ltac:(lia)); lia
             | pose proof (Z.rem_bound_pos_neg n d ltac:(lia) ltac:(lia)); lia
             | pose proof (Z.rem_bound_neg_neg n d ltac:(lia) ltac:(lia)); lia
             | idtac ].
Qed.

Theorem cdiv_neutral : forall a, cdiv a 1 = a.
Proof. intros a. unfold cdiv. apply Z.quot_1_r. Qed.

Theorem cdiv_inv : forall a, a <> 0 -> cdiv a a = 1.
Proof. intros a Ha. unfold cdiv. apply Z.quot_same. exact Ha. Qed.

Theorem cdiv_remainder_ext : forall a b n,
  0 <= a -> 0 <= b -> 0 <= b - a < n -> cmod a n = cmod b n -> a = b.
Proof.
  intros a b n Ha Hb Hn E. unfold cmod in E.
  rewrite !Z.rem_mod_nonneg in E by lia.
  rewrite (Z.div_mod a n), (Z.div_mod b n) by lia.
  assert (Hq : b / n - a / n = (b - a) / n).
  { assert (Z.rem (b - a) n = b - a) by (apply Z.rem_small; lia).
    pose proof (Z.div_mod a n ltac:(lia)). pose proof (Z.div_mod b n ltac:(lia)).
    assert ((b - a) / n = 0) by (apply Z.div_small; lia).
    assert (n * (b / n - a / n) = b - a) by lia.
    assert (b / n - a / n = 0) by nia. lia. }
  assert ((b - a) / n = 0) by (apply Z.div_small; lia). nia.
Qed.

(* ========================================================================= *)
(* Section 3: cbits, the standard two's-complement model                     *)
(* ========================================================================= *)

Definition land (x y : Z) : Z := Z.land x y.
Definition lor (x y : Z) : Z := Z.lor x y.
Definition lxor (x y : Z) : Z := Z.lxor x y.
Definition lnot (x : Z) : Z := - x - 1.
Definition lsl (x n : Z) : Z := Z.shiftl x n.
Definition lsr (x n : Z) : Z := Z.shiftr x n.
Definition bit_test (x k : Z) : Prop := Z.testbit x k = true.

Lemma lnot_eq : forall x, lnot x = Z.lnot x.
Proof. intros x. unfold lnot. pose proof (Z.add_lnot_diag x). lia. Qed.

Lemma lsl_pow : forall x n, 0 <= n -> lsl x n = x * 2 ^ n.
Proof. intros x n Hn. unfold lsl. apply Z.shiftl_mul_pow2. exact Hn. Qed.

Lemma lsl1 : forall n, 0 <= n -> lsl 1 n = 2 ^ n.
Proof. intros n Hn. rewrite lsl_pow by exact Hn. lia. Qed.

(** The three [clone algebra.AC ... axiom .] lines (Land, Lxor, Lor). *)
Theorem cbits_ac : forall x y z,
  land x y = land y x /\ land (land x y) z = land x (land y z) /\
  lxor x y = lxor y x /\ lxor (lxor x y) z = lxor x (lxor y z) /\
  lor x y = lor y x /\ lor (lor x y) z = lor x (lor y z).
Proof.
  intros; unfold land, lxor, lor; splits;
    first [apply Z.land_comm | apply Z.lxor_comm | apply Z.lor_comm
          | apply Z.land_assoc | apply Z.lxor_assoc | apply Z.lor_assoc
          | symmetry; apply Z.land_assoc | symmetry; apply Z.lxor_assoc
          | symmetry; apply Z.lor_assoc].
Qed.

(** [land_idemp], [land_idemp_bis], [land_0], [land_0bis], [land_1],
    [land_1bis], [lor_*], [lxor_*]. *)
Theorem cbits_constants : forall x y,
  land x x = x /\ land x (land x y) = land x y /\ land 0 x = 0 /\ land x 0 = 0 /\
  land (-1) x = x /\ land x (-1) = x /\
  lor x x = x /\ lor x (lor x y) = lor x y /\ lor (-1) x = -1 /\ lor x (-1) = -1 /\
  lor 0 x = x /\ lor x 0 = x /\
  lxor x x = 0 /\ lxor x (lxor x y) = y /\ lxor (-1) x = lnot x /\ lxor x (-1) = lnot x /\
  lxor 0 x = x /\ lxor x 0 = x.
Proof.
  intros x y. unfold land, lor, lxor. rewrite !lnot_eq.
  splits; apply Z.bits_inj'; intros i Hi;
    repeat rewrite ?Z.land_spec, ?Z.lor_spec, ?Z.lxor_spec, ?Z.lnot_spec, ?Z.bits_0, ?Z.bits_m1 by lia;
    destruct (Z.testbit x i), (Z.testbit y i); reflexivity.
Qed.

(** [land_mask], [land_maskbis] (generic [is_uint n]). *)
Theorem cbits_land_mask : forall n x, 0 <= n -> is_uint n x ->
  land (lsl 1 n - 1) x = x /\ land x (lsl 1 n - 1) = x.
Proof.
  intros n x Hn [H0 H1]. unfold two_power_abs in H1. rewrite Z.abs_eq in H1 by lia.
  rewrite lsl1 by lia. unfold land.
  assert (E : Z.land x (2 ^ n - 1) = x).
  { replace (2 ^ n - 1) with (Z.ones n) by (rewrite Z.ones_equiv; lia).
    rewrite Z.land_ones by lia. apply Z.mod_small; lia. }
  split; [rewrite Z.land_comm|]; exact E.
Qed.

(** [land_uintN_mask], [land_uintN_maskbis]. *)
Theorem cbits_land_uint_mask : forall w x, 0 <= w -> is_uintw w x ->
  land (max_uint w - 1) x = x /\ land x (max_uint w - 1) = x.
Proof.
  intros w x Hw Hx. pose proof (cbits_land_mask w x Hw) as H.
  rewrite lsl1 in H by exact Hw. apply H.
  unfold is_uint, two_power_abs. rewrite Z.abs_eq by exact Hw. exact Hx.
Qed.

(** [lsl_0], [lsl_1], [lsl_add], [lsr_0], [lsr_1], [lsr_add],
    [lsl_lsr_add], [lsl_1_0]. *)
Theorem cbits_shifts : forall x p q,
  lsl x 0 = x /\ lsl x 1 = 2 * x /\
  (0 <= p -> 0 <= q -> lsl (lsl x p) q = lsl x (p + q)) /\
  lsr x 0 = x /\ (0 <= x -> lsr x 1 = cdiv x 2) /\
  (0 <= p -> 0 <= q -> lsr (lsr x p) q = lsr x (p + q)) /\
  (0 <= q <= p -> lsr (lsl x p) q = lsl x (p - q)) /\
  lsl 1 0 = 1.
Proof.
  intros x p q. unfold lsl, lsr, cdiv. splits; intros.
  - apply Z.shiftl_0_r.
  - rewrite Z.shiftl_mul_pow2 by lia. lia.
  - rewrite Z.shiftl_shiftl by lia. try (f_equal; lia).
  - apply Z.shiftr_0_r.
  - rewrite Z.shiftr_div_pow2 by lia. rewrite Z.quot_div_nonneg by lia. reflexivity.
  - rewrite Z.shiftr_shiftr by lia. try (f_equal; lia).
  - rewrite Z.shiftr_shiftl_l by lia. reflexivity.
  - reflexivity.
Qed.

Lemma land_pow2 : forall x k, 0 <= k ->
  Z.land x (2 ^ k) = if Z.testbit x k then 2 ^ k else 0.
Proof.
  intros x k Hk. destruct (Z.testbit x k) eqn:E; apply Z.bits_inj'; intros i Hi;
    rewrite Z.land_spec; rewrite ?Z.bits_0; repeat rewrite Z.pow2_bits_eqb by lia;
    destruct (Z.eqb_spec k i); [subst; rewrite E; reflexivity | apply andb_false_r
                               | subst; rewrite E; reflexivity | apply andb_false_r].
Qed.

Lemma pow2_neq0 : forall k, 0 <= k -> 2 ^ k <> 0.
Proof. intros k Hk. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk). lia. Qed.

(** [bit_test_extraction], [bit_test_extraction_bis],
    [bit_test_extraction_bis_eq]. *)
Theorem cbits_bit_test_extraction : forall x k,
  (0 <= k -> (land x (lsl 1 k) <> 0 <-> bit_test x k)) /\
  (land 1 x <> 0 -> bit_test x 0) /\
  (bit_test x 0 -> land 1 x = 1).
Proof.
  intros x k. unfold land, bit_test.
  assert (H0 : Z.land 1 x = if Z.testbit x 0 then 1 else 0)
    by (rewrite Z.land_comm; exact (land_pow2 x 0 ltac:(lia))).
  splits.
  - intros Hk. rewrite lsl1, land_pow2 by lia. split.
    + intros Hn. destruct (Z.testbit x k); [reflexivity|]. exfalso; apply Hn; reflexivity.
    + intros Ht. rewrite Ht. apply pow2_neq0. exact Hk.
  - intros Hn. rewrite H0 in Hn. destruct (Z.testbit x 0); [reflexivity|]. exfalso; apply Hn; reflexivity.
  - intros Ht. rewrite H0, Ht. reflexivity.
Qed.


(** [lnot_extraction], [land_extraction], [lor_extraction],
    [lxor_extraction]. *)
Theorem cbits_logic_extraction : forall x y i, 0 <= i ->
  (bit_test (lnot x) i <-> ~ bit_test x i) /\
  (bit_test (land x y) i <-> bit_test x i /\ bit_test y i) /\
  (bit_test (lor x y) i <-> bit_test x i \/ bit_test y i) /\
  (bit_test (lxor x y) i <-> (bit_test x i <-> ~ bit_test y i)).
Proof.
  intros x y i Hi. unfold bit_test. rewrite lnot_eq. unfold land, lor, lxor.
  rewrite Z.lnot_spec, Z.land_spec, Z.lor_spec, Z.lxor_spec by exact Hi.
  destruct (Z.testbit x i), (Z.testbit y i); cbn; intuition congruence.
Qed.

(** [land_1_lsl_1]. *)
Theorem cbits_land_1_lsl_1 : forall a x n, 0 <= n -> a < lsl 1 n ->
  2 * a + land 1 x < lsl 1 (1 + n).
Proof.
  intros a x n Hn Ha. rewrite lsl1 in * by lia. unfold land.
  rewrite Z.land_comm. change 1 with (Z.ones 1) at 1. rewrite Z.land_ones by lia.
  pose proof (Z.mod_pos_bound x (2 ^ 1) ltac:(lia)).
  rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2 in *. lia.
Qed.

(** [lsl_extraction_sup], [lsl_extraction_inf], [lsr_extractionl],
    [lsl1_extraction]. *)
Theorem cbits_shift_extraction : forall x n m,
  (0 <= n -> 0 <= m -> m >= n -> (bit_test (lsl x n) m <-> bit_test x (m - n))) /\
  (0 <= n -> 0 <= m -> m < n -> ~ bit_test (lsl x n) m) /\
  (0 <= n -> 0 <= m -> (bit_test (lsr x n) m <-> bit_test x (m + n))) /\
  (0 <= n -> 0 <= m -> (bit_test (lsl 1 n) m <-> n = m)).
Proof.
  intros x n m. unfold bit_test, lsl, lsr. splits.
  - intros Hn Hm Hge. rewrite Z.shiftl_spec_high by lia. tauto.
  - intros Hn Hm Hlt. rewrite Z.shiftl_spec_low by lia. discriminate.
  - intros Hn Hm. rewrite Z.shiftr_spec by lia. tauto.
  - intros Hn Hm. rewrite Z.shiftl_1_l, Z.pow2_bits_eqb by lia. rewrite Z.eqb_eq. tauto.
Qed.

(* ------------------------------------------------------------------------- *)
(* Width-indexed families                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma is_uintw_shiftr : forall w x, 0 <= w -> (is_uintw w x <-> Z.shiftr x w = 0).
Proof.
  intros w x Hw. unfold is_uintw, max_uint. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) Hw). split; intros.
  - apply Z.div_small; lia.
  - pose proof (Z.div_mod x (2 ^ w) ltac:(lia)). pose proof (Z.mod_pos_bound x (2 ^ w) ltac:(lia)). nia.
Qed.

Lemma is_sintw_shiftr : forall w x, 0 < w ->
  (is_sintw w x <-> Z.shiftr x (w - 1) = 0 \/ Z.shiftr x (w - 1) = -1).
Proof.
  intros w x Hw. unfold is_sintw, max_sint. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 (w - 1) ltac:(lia) ltac:(lia)).
  pose proof (Z.div_mod x (2 ^ (w - 1)) ltac:(lia)). pose proof (Z.mod_pos_bound x (2 ^ (w - 1)) ltac:(lia)).
  split; intros.
  - destruct (Z.le_gt_cases 0 x).
    + left. apply Z.div_small; lia.
    + right. assert (x / 2 ^ (w - 1) < 0) by (apply Z.div_lt_upper_bound; nia).
      assert (-1 <= x / 2 ^ (w - 1)) by (apply Z.div_le_lower_bound; nia). lia.
  - destruct H2 as [E|E]; rewrite E in H0; nia.
Qed.

Lemma bitwise_mx : forall a b, (a = 0 \/ a = -1) -> (b = 0 \/ b = -1) ->
  (Z.land a b = 0 \/ Z.land a b = -1) /\ (Z.lor a b = 0 \/ Z.lor a b = -1) /\
  (Z.lxor a b = 0 \/ Z.lxor a b = -1).
Proof. intros a b [-> | ->] [-> | ->]; cbn; auto. Qed.

(** [is_uint_lxor] (generic [n], abstract [two_power_abs] and [to_uint]). *)
Theorem cbits_is_uint_lxor : forall n x y, is_uint n x -> is_uint n y ->
  to_uint n (lxor x y) = lxor x y.
Proof.
  intros n x y Hx Hy. unfold is_uint, two_power_abs, to_uint, lxor in *.
  assert (Hux : is_uintw (Z.abs n) x) by exact Hx.
  assert (Huy : is_uintw (Z.abs n) y) by exact Hy.
  rewrite is_uintw_shiftr in Hux, Huy by lia.
  assert (H : is_uintw (Z.abs n) (Z.lxor x y)).
  { apply is_uintw_shiftr; [lia|]. rewrite Z.shiftr_lxor, Hux, Huy. reflexivity. }
  apply Z.mod_small. exact H.
Qed.

(** [is_uintN_lxor_closure], [is_uintN_lor_closure],
    [is_uintN_land_closure], [is_uintN_lsr_closure],
    [is_uintN_lsl1_inf], [is_uintN_lsl1_sup] for any width. *)
Theorem cbits_uint_closures : forall w x y, 0 <= w ->
  (is_uintw w x -> is_uintw w y -> is_uintw w (lxor x y)) /\
  (is_uintw w x -> is_uintw w y -> is_uintw w (lor x y)) /\
  (is_uintw w x -> is_uintw w y -> is_uintw w (land x y)) /\
  (0 <= y -> is_uintw w x -> is_uintw w (lsr x y)) /\
  (0 <= y < w -> to_uintw w (lsl 1 y) = lsl 1 y) /\
  (w <= y -> to_uintw w (lsl 1 y) = 0).
Proof.
  intros w x y Hw. unfold lxor, lor, land, lsr. splits; intros.
  1-3: rewrite is_uintw_shiftr in * by lia;
       first [rewrite Z.shiftr_lxor | rewrite Z.shiftr_lor | rewrite Z.shiftr_land];
       rewrite H, H0; reflexivity.
  - rewrite is_uintw_shiftr in * by lia. rewrite Z.shiftr_shiftr, Z.add_comm, <- Z.shiftr_shiftr, H0 by lia.
    apply Z.shiftr_0_l.
  - rewrite lsl1 by lia. unfold to_uintw, max_uint. apply Z.mod_small. split; [lia|].
    apply Z.pow_lt_mono_r; lia.
  - rewrite lsl1 by lia. unfold to_uintw, max_uint. replace y with (w + (y - w)) by lia.
    rewrite Z.pow_add_r by lia. rewrite Z.mul_comm. apply Z.mod_mul.
    pose proof (Z.pow_pos_nonneg 2 w); lia.
Qed.

(** [to_uintN_extraction_sup], [to_uintN_extraction_inf]. *)
Theorem cbits_to_uint_extraction : forall w x i, 0 <= w ->
  (w <= i -> is_uintw w x -> ~ bit_test x i) /\
  (0 <= i < w -> (bit_test (to_uintw w x) i <-> bit_test x i)).
Proof.
  intros w x i Hw. unfold bit_test, to_uintw, max_uint. split; intros.
  - rewrite is_uintw_shiftr in H0 by lia. intro E.
    assert (Z.testbit (Z.shiftr x w) (i - w) = true) by (rewrite Z.shiftr_spec by lia; replace (i - w + w) with i by lia; exact E).
    rewrite H0, Z.bits_0 in H1. discriminate.
  - rewrite <- Z.land_ones, Z.land_spec, Z.ones_spec_low by lia. rewrite andb_true_r. tauto.
Qed.

Lemma low_bits_congr : forall a b w i, 0 <= i < w -> a mod 2 ^ w = b mod 2 ^ w ->
  Z.testbit a i = Z.testbit b i.
Proof.
  intros a b w i Hi E.
  rewrite <- (Z.mod_pow2_bits_low a w i), <- (Z.mod_pow2_bits_low b w i), E by lia. reflexivity.
Qed.

Lemma to_sintw_congr : forall w x, 0 < w -> to_sintw w x mod 2 ^ w = x mod 2 ^ w.
Proof.
  intros w x Hw. pose proof (max_uint_pos w ltac:(lia)). unfold to_sintw. fold (max_uint w).
  unfold max_uint in *. rewrite Zminus_mod_idemp_l. f_equal. lia.
Qed.

Lemma m1_shiftr : forall y, 0 <= y -> Z.shiftr (-1) y = -1.
Proof.
  intros y Hy. rewrite Z.shiftr_div_pow2 by exact Hy. pose proof (Z.pow_pos_nonneg 2 y ltac:(lia) Hy).
  symmetry. apply Z.div_unique with (r := 2 ^ y - 1); lia.
Qed.

(** [to_sintN_extraction_sup], [to_sintN_extraction_inf]. *)
Theorem cbits_to_sint_extraction : forall w x i, 0 < w ->
  (w - 1 <= i -> is_sintw w x -> (bit_test x i <-> x < 0)) /\
  (0 <= i < w - 1 -> (bit_test (to_sintw w x) i <-> bit_test x i)).
Proof.
  intros w x i Hw. unfold bit_test. split; intros.
  - pose proof H0 as Hs. rewrite is_sintw_shiftr in H0 by lia.
    assert (E : Z.testbit x i = Z.testbit (Z.shiftr x (w - 1)) (i - (w - 1)))
      by (rewrite Z.shiftr_spec by lia; f_equal; lia).
    rewrite E. unfold is_sintw, max_sint in Hs.
    pose proof (Z.pow_pos_nonneg 2 (w - 1) ltac:(lia) ltac:(lia)).
    destruct H0 as [D|D]; rewrite D.
    + rewrite Z.bits_0. split; [discriminate|]. intro Hn.
      rewrite Z.shiftr_div_pow2 in D by lia.
      assert (x / 2 ^ (w - 1) < 0) by (apply Z.div_lt_upper_bound; nia). lia.
    + rewrite Z.bits_m1 by lia. split; [intros _|reflexivity].
      rewrite Z.shiftr_div_pow2 in D by lia.
      destruct (Z.le_gt_cases 0 x); [|lia]. rewrite Z.div_small in D by lia. discriminate.
  - rewrite (low_bits_congr (to_sintw w x) x w i) by (try lia; apply to_sintw_congr; lia). tauto.
Qed.

(** [is_sintN_lxor_closure], [is_sintN_lor_closure],
    [is_sintN_land_closure], [is_sintN_lsr_closure], [is_sintN_lsl1],
    [is_sintN_lsl1_inf], [is_sintN_lsl1_sup] for any width. *)
Theorem cbits_sint_closures : forall w x y, 0 < w ->
  (is_sintw w x -> is_sintw w y -> is_sintw w (lxor x y)) /\
  (is_sintw w x -> is_sintw w y -> is_sintw w (lor x y)) /\
  (is_sintw w x -> is_sintw w y -> is_sintw w (land x y)) /\
  (0 <= y -> is_sintw w x -> is_sintw w (lsr x y)) /\
  lsl 1 (w - 1) = max_sint w /\
  (0 <= y < w - 1 -> to_sintw w (lsl 1 y) = lsl 1 y) /\
  (w <= y -> to_sintw w (lsl 1 y) = 0).
Proof.
  intros w x y Hw. pose proof (max_uint_split w Hw) as Hs. pose proof (max_sint_pos w Hw).
  unfold lxor, lor, land, lsr. splits; intros.
  1-3: rewrite is_sintw_shiftr in * by lia;
       first [rewrite Z.shiftr_lxor | rewrite Z.shiftr_lor | rewrite Z.shiftr_land];
       apply (bitwise_mx _ _ H0 H1).
  - rewrite is_sintw_shiftr in * by lia.
    rewrite Z.shiftr_shiftr, Z.add_comm, <- Z.shiftr_shiftr by lia.
    destruct H1 as [E|E]; rewrite E; [left; apply Z.shiftr_0_l|right; apply m1_shiftr; lia].
  - rewrite lsl1 by lia. reflexivity.
  - rewrite lsl1 by lia. unfold to_sintw. rewrite Hs. unfold max_sint in *.
    assert (2 ^ y < 2 ^ (w - 1)) by (apply Z.pow_lt_mono_r; lia).
    pose proof (Z.pow_pos_nonneg 2 y ltac:(lia) ltac:(lia)).
    rewrite Z.mod_small by lia. lia.
  - rewrite lsl1 by lia. unfold to_sintw. fold (max_uint w) in *. rewrite Hs.
    replace (2 ^ y) with (2 ^ (y - w) * max_uint w)
      by (unfold max_uint; rewrite <- Z.pow_add_r by lia; f_equal; lia).
    rewrite Hs. rewrite Z.add_comm, Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
Qed.

(** [lor_addition], [lxor_addition]. *)
Theorem cbits_addition : forall x y, land x y = 0 -> x + y = lor x y /\ x + y = lxor x y.
Proof.
  intros x y H. unfold land, lor, lxor in *. rewrite (Z.add_nocarry_lxor x y H).
  split; [apply Z.lxor_lor; exact H | reflexivity].
Qed.
