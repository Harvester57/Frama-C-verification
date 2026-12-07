(** * NegativeWitnesses: Paired Refutation and Soundness Witnesses for Frama-C WP/Qed

    Proves 34 paired theorems (68 total) across all five WP/Qed verification
    domains:
      - Qed Core ([qed/term.ml]): 3 pairs
      - WP Integer Arithmetic ([wp/Cmath.ml], [wp/Cint.ml]): 2 pairs
      - WP Bitwise & Shifts ([wp/Cint.ml], [wp/TacBitrange.ml]): 5 pairs
      - WP Floating-Point ([wp/Cfloat.ml], [cfloat.mlw], [CodeSemantics.ml], [MemBytes.ml]): 8 pairs
      - WP Memory Models ([MemLoader], [MemTyped], [MemAddr], [MemVar], [RefUsage], [Cstring]): 16 pairs

    Each defect has a [refute_buggy_<name>] theorem witnessing that the
    faithful [_upstream] Frama-C 34.0~beta model violates the mathematical,
    C99, IEEE-754, or Why3 soundness specification (or crashes with overflow),
    paired with [fixed_<name>_satisfies_spec] proving that our verified
    implementation satisfies the specification both universally and on the
    exact concrete witness.

    Zero custom axioms, zero admitted proofs; Track B (Rocq 9.2.0, Flocq 4.2.2). *)

From Stdlib Require Import ZArith Reals Bool List Lia.
From Flocq Require Import Core IEEE754.BinarySingleNaN.
From WpQedVerified Require Import QedCore WpArith WpBitwise WpFloat WpMemory.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Qed Core (qed/term.ml) -- 3 pairs                                      *)
(* ========================================================================= *)

(** Pair 1: [qed/term.ml:1869-1870] [eq_symb]/[neq_symb] on [Aset]/[Acst].
    Upstream rewrites [Aset(m, k, v) = Acst(v0)] into [v = v0 /\ m = Acst(v0)],
    falsely rejecting arrays where [m] differs from [v0] only at key [k]. *)
Theorem refute_buggy_qed_acst_aset_eq :
  exists env m k v v0,
    eval_qbool env (QBAeq (QAAset m k v) (QAAcst v0)) = true /\
    eval_qbool env (qed_eq_acst_aset_upstream m k v v0) = false.
Proof.
  exists (mkQEnv (fun _ => 0) (fun _ => false) (fun _ => (0, []))),
         (QAAset (QAAcst (QIKint 0)) (QIKint 0) (QIKint 1)),
         (QIKint 0), (QIKint 0), (QIKint 0).
  split; vm_compute; reflexivity.
Qed.

Theorem fixed_qed_acst_aset_eq_satisfies_spec :
  (forall env m k v v0,
     eval_qbool env (qed_eq_acst_aset m k v v0) =
     eval_qbool env (QBAeq (QAAset m k v) (QAAcst v0))) /\
  (let env := mkQEnv (fun _ => 0) (fun _ => false) (fun _ => (0, [])) in
   let m := QAAset (QAAcst (QIKint 0)) (QIKint 0) (QIKint 1) in
   eval_qbool env (qed_eq_acst_aset m (QIKint 0) (QIKint 0) (QIKint 0)) = true).
Proof.
  split; [exact qed_eq_acst_aset_sound | vm_compute; reflexivity].
Qed.

(** Pair 2: [qed/term.ml:1750-1770] contextual [consequence] on [Or] and
    contradictory [Imply] premise. *)
Theorem refute_buggy_qed_consequence_or_imply :
  exists env h p_or p_imp,
    eval_qbool env h = true /\
    eval_qbool env p_or = true /\
    eval_qbool env (qed_consequence_upstream h p_or) = false /\
    eval_qbool env p_imp = true /\
    eval_qbool env (qed_consequence_upstream h p_imp) = false.
Proof.
  exists (mkQEnv (fun _ => 0) (fun _ => true) (fun _ => (0, []))),
         (QBVar 0),
         (QBOr (QBNot (QBVar 0)) (QBVar 1)),
         (QBImply (QBNot (QBVar 0)) (QBVar 1)).
  repeat split; vm_compute; reflexivity.
Qed.

Theorem fixed_qed_consequence_or_imply_satisfies_spec :
  (forall env h p,
     eval_qbool env h = true ->
     eval_qbool env (qed_consequence h p) = eval_qbool env p) /\
  (let env := mkQEnv (fun _ => 0) (fun _ => true) (fun _ => (0, [])) in
   let h := QBVar 0 in
   eval_qbool env (qed_consequence h (QBOr (QBNot h) (QBVar 1))) = true /\
   eval_qbool env (qed_consequence h (QBImply (QBNot h) (QBVar 1))) = true).
Proof.
  split; [exact qed_consequence_sound | split; vm_compute; reflexivity].
Qed.

(** Pair 3: [qed/term.ml:2170,2256] [lc_alpha]/[rebuild] skipping [Acst]. *)
Theorem refute_buggy_qed_acst_subst_alpha :
  exists env x s m i,
    eval_qarr env (qed_subst_arr_upstream x s m) i <>
    eval_qarr (env_upd_int env x (eval_qint env s)) m i.
Proof.
  exists (mkQEnv (fun _ => 0) (fun _ => false) (fun _ => (0, []))),
         0, (QIKint 42), (QAAcst (QIVar 0)), 0.
  vm_compute. discriminate.
Qed.

Theorem fixed_qed_acst_subst_alpha_satisfies_spec :
  (forall env x s m i,
     eval_qarr env (qed_subst_arr x s m) i =
     eval_qarr (env_upd_int env x (eval_qint env s)) m i) /\
  (let env := mkQEnv (fun _ => 0) (fun _ => false) (fun _ => (0, [])) in
   eval_qarr env (qed_subst_arr 0 (QIKint 42) (QAAcst (QIVar 0))) 0 = 42).
Proof.
  split; [exact qed_subst_arr_sound | vm_compute; reflexivity].
Qed.

(* ========================================================================= *)
(* 2. WP Integer Arithmetic (wp/Cmath.ml, wp/Cint.ml) -- 2 pairs             *)
(* ========================================================================= *)

(** Pair 4: [wp/Cmath.ml:252-257] [builtin_pow] rewriting [pow(a, 0) -> 1]
    and [pow(a, 1) -> a] without requiring [a > 0]. *)
Theorem refute_buggy_cmath_pow_nonpos :
  exists (pow_sem : Z -> Z -> Z),
    (forall x, 0 < x -> pow_sem x 0 = 1) /\
    (forall x, 0 < x -> pow_sem x 1 = x) /\
    cmath_pow_simp_upstream 0 0 = Some 1 /\ pow_sem 0 0 <> 1 /\
    cmath_pow_simp_upstream (-1) 1 = Some (-1) /\ pow_sem (-1) 1 <> -1.
Proof.
  exists (fun a e => if 0 <? a then Z.pow a e else 99).
  split; [intros x Hx; rewrite (proj2 (Z.ltb_lt 0 x) Hx); reflexivity |].
  split; [intros x Hx; rewrite (proj2 (Z.ltb_lt 0 x) Hx); apply Z.pow_1_r |].
  split; [reflexivity |].
  split; [vm_compute; discriminate |].
  split; [reflexivity | vm_compute; discriminate].
Qed.

Theorem fixed_cmath_pow_nonpos_satisfies_spec :
  (forall (pow_sem : Z -> Z -> Z) (a_pos_known : bool) (a e res : Z),
     (forall x, 0 < x -> pow_sem x 0 = 1) ->
     (forall x, 0 < x -> pow_sem x 1 = x) ->
     (a_pos_known = true -> 0 < a) ->
     cmath_pow_simp_opt a_pos_known a e = Some res ->
     res = pow_sem a e) /\
  cmath_pow_simp_opt false 0 0 = None /\
  cmath_pow_simp_opt false (-1) 1 = None.
Proof.
  split; [exact cmath_pow_simp_sound | split; reflexivity].
Qed.

(** Pair 5: [wp/Cint.ml] [downcast] skipping [to_bool] on [CBool] when
    [-warn-unsigned-downcast] is enabled. *)
Theorem refute_buggy_cint_bool_downcast :
  cint_downcast_upstream true CBool 2 = 2 /\
  cint_downcast_upstream true CBool 2 <> to_cint CBool 2 /\
  is_cint_b CBool (cint_downcast_upstream true CBool 2) = false.
Proof.
  repeat split; try reflexivity; vm_compute; discriminate.
Qed.

Theorem fixed_cint_bool_downcast_satisfies_spec :
  (forall warn_unsigned x,
     cint_downcast warn_unsigned CBool x = to_cint CBool x /\
     is_cint_b CBool (cint_downcast warn_unsigned CBool x) = true) /\
  cint_downcast true CBool 2 = 1.
Proof.
  split; [| reflexivity].
  intros warn_unsigned x.
  rewrite cint_downcast_bool_sound.
  split; [reflexivity | apply to_cint_is_cint].
Qed.

(* ========================================================================= *)
(* 3. WP Bitwise & Shifts (wp/Cint.ml, wp/TacBitrange.ml) -- 5 pairs         *)
(* ========================================================================= *)

(** Pair 6: [wp/Cint.ml:715-720] [smp_cmp_with_lsl] accepting [sign_non_zero]
    for positive-monotonicity shift comparison on negative [a = -1]. *)
Theorem refute_buggy_cint_lsl_cmp_nonzero :
  forall undef,
    sign_gamma sign_non_zero (-1) /\
    smp_cmp_with_lsl_upstream sign_non_zero 1 2 = Some true /\
    (lsl_sem undef (-1) 1 <=? lsl_sem undef (-1) 2) = false.
Proof.
  intro undef.
  split; [apply sign_gamma_non_zero; lia | split; reflexivity].
Qed.

Theorem fixed_cint_lsl_cmp_nonzero_satisfies_spec :
  (forall undef sa a p q b,
     sign_gamma sa a ->
     smp_cmp_with_lsl sa p q = Some b ->
     (lsl_sem undef a p <=? lsl_sem undef a q) = b) /\
  smp_cmp_with_lsl sign_non_zero 1 2 = None.
Proof.
  split; [exact smp_cmp_with_lsl_sound | reflexivity].
Qed.

(** Pair 7: [wp/Cint.ml:452-470] [smp_bitk_positive] omitting [k >= 0],
    deriving a congruence contradiction at [x = 5, k = -1] because
    [lsr 5 1 = 2 = 2^1], [bit_test (lsr 5 1) (-1) -> bit_test 5 0 = true],
    and [bit_test (2^1) (-1) -> false]. *)
Theorem refute_buggy_cint_bittest_neg_k :
  forall undef_lsr undef_bt,
    lsr_sem undef_lsr 5 1 = Z.pow 2 1 /\
    smp_bitk_lsr_upstream (-1) 1 = Some 0 /\
    smp_bitk_power2_upstream 1 (-1) = Some false /\
    (bittest_sem undef_bt (lsr_sem undef_lsr 5 1) (-1) = bittest_sem undef_bt 5 0 ->
     bittest_sem undef_bt (Z.pow 2 1) (-1) = false ->
     False).
Proof.
  intros undef_lsr undef_bt.
  repeat split; try reflexivity.
  intros Hlsr Hpow.
  replace (lsr_sem undef_lsr 5 1) with (Z.pow 2 1) in Hlsr by reflexivity.
  rewrite Hpow in Hlsr.
  compute in Hlsr. discriminate.
Qed.

Theorem fixed_cint_bittest_neg_k_satisfies_spec :
  (forall undef_lsr undef_bt x k n k',
     smp_bitk_lsr k n = Some k' ->
     bittest_sem undef_bt (lsr_sem undef_lsr x n) k = bittest_sem undef_bt x k') /\
  (forall undef_bt exp k b,
     smp_bitk_power2 exp k = Some b ->
     bittest_sem undef_bt (Z.pow 2 exp) k = b) /\
  smp_bitk_lsr (-1) 1 = None /\
  smp_bitk_power2 1 (-1) = None.
Proof.
  split; [exact smp_bitk_lsr_sound | split; [exact smp_bitk_power2_sound | split; reflexivity]].
Qed.

(** Pair 8: [wp/Cint.ml:690-699] [smp_eq_with_lsl_cst] testing [not (e < 0)]
    instead of [0 <= e], falsified on [sign_top], [a1 = 1, b1 = 0] at [k = -1]. *)
Theorem refute_buggy_cint_lsl_cst_unconstrained_shift :
  let undef := fun (_ _ : Z) => 0 in
  sign_gamma sign_top (-1) /\
  smp_eq_with_lsl_cst_upstream sign_top 1 0 = Some false /\
  (lsl_sem undef 1 (-1) =? 0) = true.
Proof.
  split; [apply sign_gamma_top | split; reflexivity].
Qed.

Theorem fixed_cint_lsl_cst_unconstrained_shift_satisfies_spec :
  (forall undef se e a1 b1 b,
     sign_gamma se e ->
     smp_eq_with_lsl_cst se a1 b1 = Some b ->
     (lsl_sem undef a1 e =? b1) = b) /\
  smp_eq_with_lsl_cst sign_top 1 0 = None.
Proof.
  split; [exact smp_eq_with_lsl_cst_sound | reflexivity].
Qed.

(** Pair 9: [wp/Cint.ml:538] [smp_shift] raising uncaught [Z.Overflow] on
    large shift counts such as [1 << 2^62]. *)
Theorem refute_buggy_cint_shift_overflow_crash :
  pow2_62 = Z.pow 2 62 /\
  smp_shift_lsl_upstream 1 pow2_62 = ShiftOverflow.
Proof.
  split; [exact pow2_62_eq | vm_compute; reflexivity].
Qed.

Theorem fixed_cint_shift_overflow_crash_satisfies_spec :
  (forall undef c1 c2 r,
     smp_shift_lsl_safe c1 c2 = Some r ->
     lsl_sem undef c1 c2 = r) /\
  smp_shift_lsl_safe 1 pow2_62 = None.
Proof.
  split; [exact smp_shift_lsl_safe_sound | vm_compute; reflexivity].
Qed.

(** Pair 10: [wp/TacBitrange.ml:55,61,65] [land_leq] using [existsb] ([p_any])
    instead of [forallb] ([p_all]) for [n <= 0], wrongly proving
    [(-1 & 5) <= 0] when [(-1 & 5) = 5]. *)
Theorem refute_buggy_tac_bitrange_land_leq :
  tac_bitrange_land_leq_upstream [-1; 5] 0 = true /\
  list_land [-1; 5] = 5 /\
  ~ (list_land [-1; 5] <= 0).
Proof.
  repeat split; try reflexivity.
  replace (list_land [-1; 5]) with 5 by reflexivity. lia.
Qed.

Theorem fixed_tac_bitrange_land_leq_satisfies_spec :
  (forall es n, tac_bitrange_land_leq es n = true -> list_land es <= n) /\
  tac_bitrange_land_leq [-1; 5] 0 = false.
Proof.
  split; [exact tac_bitrange_land_leq_sound | reflexivity].
Qed.

(* ========================================================================= *)
(* 4. WP Floating-Point (Cfloat.ml, cfloat.mlw, CodeSemantics, MemBytes)     *)
(*    -- 8 pairs                                                             *)
(* ========================================================================= *)

(** Pair 11: [wp/Cfloat.ml:134,330,400-408] collapsing [-0.0f] to [+0.0f],
    turning [1.0f / (-0.0f) = -inf] into [+inf]. *)
Theorem refute_buggy_cfloat_neg_zero_fold :
  cfloat_f32_fold_upstream f32_neg_zero = f32_pos_zero /\
  cfloat_f32_div f32_one (cfloat_f32_fold_upstream f32_neg_zero) = f32_pos_inf /\
  cfloat_f32_div f32_one (cfloat_f32_fold_upstream f32_neg_zero) <>
  cfloat_f32_div f32_one f32_neg_zero.
Proof.
  split; [reflexivity
    | split; [exact cfloat_f32_div_one_neg_zero_upstream
             | exact cfloat_f32_fold_upstream_disagrees_div]].
Qed.

Theorem fixed_cfloat_neg_zero_fold_satisfies_spec :
  cfloat_f32_div f32_one f32_neg_zero = f32_neg_inf /\
  cfloat_f32_neg f32_pos_zero = f32_neg_zero /\
  (forall x : f32, cfloat_f32_neg (cfloat_f32_neg x) = x).
Proof.
  split; [exact cfloat_f32_div_one_neg_zero
    | split; [exact cfloat_f32_neg_pos_zero
             | exact cfloat_f32_neg_involutive]].
Qed.

(** Pair 12: [wp/Cfloat.ml:388-396] unconditionally rewriting
    [to_f32(of_f32 b) -> b], unsound on [NaN], [+/-inf], and [-0.0f]. *)
Theorem refute_buggy_cfloat_round_of_real_uncond :
  f32_is_nan (cfloat_round_of_real_f32_upstream f32_nan) = true /\
  f32_is_inf (cfloat_round_of_real_f32_upstream f32_pos_inf) = true /\
  cfloat_round_of_real_f32_upstream f32_neg_zero = f32_neg_zero /\
  cfloat_round_of_real_f32_upstream f32_neg_zero <> f32_pos_zero.
Proof.
  repeat split; try reflexivity; discriminate.
Qed.

Theorem fixed_cfloat_round_of_real_uncond_satisfies_spec :
  (forall b res : f32,
     cfloat_round_of_real_f32 b = Some res ->
     f32_is_finite b = true /\ f32_is_finite res = true /\ B2R res = B2R b /\
     B2R res = round radix2 (SpecFloat.fexp 24 128) ZnearestE (B2R b) /\
     f32_feq res b = true /\ f32_is_neg_zero res = false) /\
  cfloat_round_of_real_f32 f32_nan = None /\
  cfloat_round_of_real_f32 f32_pos_inf = None /\
  cfloat_round_of_real_f32 f32_neg_zero = Some f32_pos_zero.
Proof.
  split; [exact cfloat_round_of_real_f32_sound
    | split; [reflexivity | split; reflexivity]].
Qed.

(** Pair 13: [wp_share/why3/frama_c_wp/cfloat.mlw:61] RNE overflow axiom
    claiming [+inf] on [f32_rne_gap_witness] in [(max_real, max_real + 2^103)],
    contradicting exact IEEE-754 RNE which rounds to finite [f32_max_fin]. *)
Theorem refute_buggy_cfloat_mlw_conv_overflow_inconsistent :
  cfloat_mlw_overflow_upstream f32_rne_gap_witness = true /\
  cfloat_of_Z_mode mode_NE f32_rne_gap_witness = f32_max_fin /\
  f32_is_inf (cfloat_of_Z_mode mode_NE f32_rne_gap_witness) = false.
Proof.
  split; [vm_compute; reflexivity
    | split; [exact cfloat_of_Z_rne_gap_finite
             | rewrite cfloat_of_Z_rne_gap_finite; reflexivity]].
Qed.

Theorem fixed_cfloat_mlw_conv_overflow_inconsistent_satisfies_spec :
  (forall z : Z,
     f32_is_inf (cfloat_of_Z_mode mode_NE z) = true <->
     f32_rne_overflow_num <= Z.abs z) /\
  cfloat_rne_overflows_Z f32_rne_gap_witness = false /\
  cfloat_of_Z_mode mode_NE f32_rne_gap_witness = f32_max_fin.
Proof.
  split; [exact cfloat_of_Z_rne_overflow_iff
    | split; [vm_compute; reflexivity
             | exact cfloat_of_Z_rne_gap_finite]].
Qed.

(** Pair 14: [wp_share/why3/frama_c_wp/cfloat.mlw] total 2-constructor
    [sign_f32] deriving [False] on [NaN]. *)
Theorem refute_buggy_cfloat_mlw_sign_nan_false :
  ((forall x : f32, cfloat_sign_f32_upstream x = FPos -> f32_is_nan x = false) ->
   (forall x : f32, cfloat_sign_f32_upstream x = FNeg -> f32_is_nan x = false) ->
   False) /\
  (cfloat_sign_f32_upstream f32_nan = FPos \/ cfloat_sign_f32_upstream f32_nan = FNeg).
Proof.
  split.
  - exact (cfloat_sign_f32_upstream_nan_contradiction cfloat_sign_f32_upstream).
  - destruct (cfloat_sign_f32_upstream f32_nan); [left | right]; reflexivity.
Qed.

Theorem fixed_cfloat_mlw_sign_nan_false_satisfies_spec :
  (forall x : f32, cfloat_sign_f32 x = None <-> f32_is_nan x = true) /\
  cfloat_sign_f32 f32_nan = None /\
  cfloat_sign_f32 f32_pos_zero = Some FPos /\
  cfloat_sign_f32 f32_neg_zero = Some FNeg.
Proof.
  split; [exact cfloat_sign_f32_none_iff | split; [reflexivity | split; reflexivity]].
Qed.

(** Pair 15: [wp_share/why3/frama_c_wp/cfloat.mlw:76-80] directed rounding
    [RTZ] overflowing [2^128] to [+inf] instead of clamping to [f32_max_fin]. *)
Theorem refute_buggy_cfloat_mlw_round_rtz_overflow :
  cfloat_mlw_rtz_upstream (2 ^ 128) = f32_pos_inf /\
  f32_is_finite (cfloat_mlw_rtz_upstream (2 ^ 128)) = false /\
  cfloat_mlw_rtz_upstream (2 ^ 128) <> cfloat_of_Z_mode mode_ZR (2 ^ 128).
Proof.
  destruct cfloat_mlw_rtz_upstream_wrong_on_2p128 as [Hup [_ Hneq]].
  split; [exact Hup | split; [rewrite Hup; reflexivity | exact Hneq]].
Qed.

Theorem fixed_cfloat_mlw_round_rtz_overflow_satisfies_spec :
  (forall z : Z, f32_is_finite (cfloat_of_Z_mode mode_ZR z) = true) /\
  cfloat_of_Z_mode mode_ZR (2 ^ 128) = f32_max_fin.
Proof.
  split; [exact cfloat_of_Z_rtz_always_finite | exact cfloat_of_Z_rtz_2p128].
Qed.

(** Pair 16: [wp/CodeSemantics.ml] float-to-bool checking structural inequality
    with [+0.0f], returning [true] on [-0.0f] in violation of C99 6.3.1.2. *)
Theorem refute_buggy_cfloat_bool_struct_neg_zero :
  cfloat_f32_to_bool_struct_upstream f32_neg_zero = true /\
  f32_is_zero f32_neg_zero = true /\
  cfloat_f32_to_bool_struct_upstream f32_neg_zero <> cfloat_f32_to_bool f32_neg_zero.
Proof.
  repeat split; try reflexivity; discriminate.
Qed.

Theorem fixed_cfloat_bool_struct_neg_zero_satisfies_spec :
  (forall x : f32, cfloat_f32_to_bool x = false <-> (x = f32_pos_zero \/ x = f32_neg_zero)) /\
  cfloat_f32_to_bool f32_neg_zero = false /\
  cfloat_f32_to_bool f32_pos_zero = false.
Proof.
  split; [exact cfloat_f32_to_bool_false_iff | split; reflexivity].
Qed.

(** Pair 17: [wp/Cfloat.ml] double rounding [Z -> f64 -> f32] disagreeing with
    single rounding [Z -> f32] on [f32_double_rounding_witness = 2^54 + 2^30 + 1]. *)
Theorem refute_buggy_cfloat_double_rounding :
  bits_of_f32 (cfloat_z_to_f32_double_upstream f32_double_rounding_witness) = 1518338048 /\
  bits_of_f32 (cfloat_z_to_f32_single f32_double_rounding_witness) = 1518338049 /\
  cfloat_z_to_f32_double_upstream f32_double_rounding_witness <>
  cfloat_z_to_f32_single f32_double_rounding_witness.
Proof.
  destruct cfloat_z_to_f32_double_rounding_disagrees as [Hs [Hd Hneq]].
  split; [exact Hd | split; [exact Hs | intro Heq; apply Hneq; symmetry; exact Heq]].
Qed.

Theorem fixed_cfloat_double_rounding_satisfies_spec :
  (forall z : Z,
     let r := IZR z in
     let y := round radix2 (SpecFloat.fexp 24 128) (round_mode mode_NE) r in
     let res := cfloat_z_to_f32_single z in
     if Rlt_bool (Rabs y) (bpow radix2 128)
     then B2R res = y /\ f32_is_finite res = true
     else B2SF res = binary_overflow 24 128 mode_NE (Rlt_bool r 0)) /\
  bits_of_f32 (cfloat_z_to_f32_single f32_double_rounding_witness) = 1518338049.
Proof.
  split; [intro z; exact (cfloat_of_Z_mode_correct mode_NE z) |].
  exact (proj1 cfloat_z_to_f32_double_rounding_disagrees).
Qed.

(** Pair 18: [wp/MemBytes.ml] unconditional float codec contradicting
    [0 <= encode(x) < 2^32] and [encode(decode(i)) = i] on [i = -1]. *)
Theorem refute_buggy_membytes_float_codec_false :
  membytes_int_of_f32 (membytes_codec_upstream (-1)) <> -1 /\
  ((forall i : Z, membytes_int_of_f32 (membytes_codec_upstream i) = i) -> False).
Proof.
  split; [exact (proj1 membytes_codec_upstream_oob_breaks_roundtrip) |].
  intro Hrt.
  exact (membytes_upstream_axioms_inconsistent
           membytes_int_of_f32 membytes_codec_upstream Hrt membytes_int_of_f32_range).
Qed.

Theorem fixed_membytes_float_codec_false_satisfies_spec :
  (forall x : f32,
     0 <= membytes_int_of_f32 x < 2 ^ 32 /\
     membytes_f32_of_int (membytes_int_of_f32 x) = Some x) /\
  (forall (i : Z) (x : f32),
     membytes_f32_of_int i = Some x ->
     f32_is_nan x = false ->
     membytes_int_of_f32 x = i) /\
  membytes_f32_of_int (-1) = None.
Proof.
  split.
  - intro x. split; [apply membytes_int_of_f32_range | apply membytes_f32_roundtrip_float].
  - split; [exact membytes_f32_roundtrip_int_non_nan | reflexivity].
Qed.

(* ========================================================================= *)
(* 5. WP Memory Models: Typed, Typed+ref, Typed+cast -- 16 pairs             *)
(* ========================================================================= *)

(** Pair 19: [qed/term.ml:2066-2071], [wp/MemLoader.ml:303-311] [getmatrix]
    reversing 2D indices [(k1, k2)] to [k2 * cols + k1]. *)
Theorem refute_buggy_memloader_2d_index_reversal :
  let base_p := mk_addr 1 0 in
  let m : typed_mem := fun q => a_offset q in
  memloader_2d_get_rev_upstream m base_p 2 3 0 1 = Some 3 /\
  memloader_2d_get_rev_upstream m base_p 2 3 0 1 <> Some (m (addr_shift base_p (0 * 3 + 1))).
Proof.
  split; [reflexivity | vm_compute; discriminate].
Qed.

Theorem fixed_memloader_2d_index_reversal_satisfies_spec :
  (forall m base_p rows cols k1 k2,
     0 <= k1 < rows -> 0 <= k2 < cols ->
     memloader_2d_get m base_p rows cols k1 k2 =
     Some (m (addr_shift base_p (k1 * cols + k2)))) /\
  (let base_p := mk_addr 1 0 in
   let m : typed_mem := fun q => a_offset q in
   memloader_2d_get m base_p 2 3 0 1 = Some 1).
Proof.
  split; [exact memloader_2d_get_in_bounds | reflexivity].
Qed.

(** Pair 20: [wp/MemLoader.ml:303-311] unconditional OOB [Array_get] violating
    [Array_framed] ([tm_eqmem] on [rows * cols]). *)
Theorem refute_buggy_memloader_oob_vs_framed :
  let base_p := mk_addr 1 0 in
  let m1 : typed_mem := fun _ => 0 in
  let m2 : typed_mem := tm_write m1 (addr_shift base_p 6) 42 in
  tm_eqmem m1 m2 base_p (2 * 3) /\
  memloader_oob_get_upstream m1 base_p 2 3 2 0 <>
  memloader_oob_get_upstream m2 base_p 2 3 2 0.
Proof.
  exact memloader_oob_get_upstream_violates_framed.
Qed.

Theorem fixed_memloader_oob_vs_framed_satisfies_spec :
  (forall m1 m2 base_p rows cols k1 k2,
     tm_eqmem m1 m2 base_p (rows * cols) ->
     memloader_2d_get m1 base_p rows cols k1 k2 =
     memloader_2d_get m2 base_p rows cols k1 k2) /\
  (let base_p := mk_addr 1 0 in
   let m1 : typed_mem := fun _ => 0 in
   let m2 : typed_mem := tm_write m1 (addr_shift base_p 6) 42 in
   memloader_2d_get m1 base_p 2 3 2 0 = None /\
   memloader_2d_get m2 base_p 2 3 2 0 = None).
Proof.
  split; [exact memloader_2d_get_framed | split; reflexivity].
Qed.

(** Pair 21: [wp/MemTyped.ml:120-150] [Chunk.rank] colliding [CM_U128]/[CM_F32]
    at rank 9 and [CM_S128]/[CM_F64] at rank 10. *)
Theorem refute_buggy_memtyped_chunk_rank_u128_f32 :
  chunk_rank_upstream CM_U128 = 9 /\
  chunk_rank_upstream CM_F32 = 9 /\
  CM_U128 <> CM_F32 /\
  chunk_rank_upstream CM_S128 = 10 /\
  chunk_rank_upstream CM_F64 = 10 /\
  CM_S128 <> CM_F64.
Proof.
  repeat split; try reflexivity; discriminate.
Qed.

Theorem fixed_memtyped_chunk_rank_u128_f32_satisfies_spec :
  (forall c1 c2, chunk_rank c1 = chunk_rank c2 -> c1 = c2) /\
  chunk_rank CM_U128 <> chunk_rank CM_F32 /\
  chunk_rank CM_S128 <> chunk_rank CM_F64.
Proof.
  split; [exact chunk_rank_injective | split; discriminate].
Qed.

(** Pair 22: [wp/MemAddr.ml:385-397] [MemAddr.range] dropping base offset on
    semi-infinite ranges ([p + 5]) and off-by-one closed upper bound. *)
Theorem refute_buggy_memaddr_range_drop_offset :
  let p := mk_addr 1 5 in
  let r := mk_addr 1 2 in
  in_addr_range r (memaddr_range_upstream p 1 (Some 0) None) /\
  ~ rseg_elem_in r p 1 (Some 0) None /\
  in_addr_range (mk_addr 1 1) (memaddr_range_upstream (mk_addr 1 0) 1 (Some 0) (Some 0)) /\
  ~ rseg_elem_in (mk_addr 1 1) (mk_addr 1 0) 1 (Some 0) (Some 0).
Proof.
  simpl. unfold in_addr_range, rseg_elem_in. simpl. lia.
Qed.

Theorem fixed_memaddr_range_drop_offset_satisfies_spec :
  (forall p elem_sz lo hi r,
     in_addr_range r (memaddr_range_of_rseg p elem_sz lo hi) <->
     rseg_elem_in r p elem_sz lo hi) /\
  ~ in_addr_range (mk_addr 1 2) (memaddr_range_of_rseg (mk_addr 1 5) 1 (Some 0) None) /\
  ~ in_addr_range (mk_addr 1 1) (memaddr_range_of_rseg (mk_addr 1 0) 1 (Some 0) (Some 0)).
Proof.
  split; [exact memaddr_range_of_rseg_sound
    | split; unfold memaddr_range_of_rseg, in_addr_range; simpl; lia].
Qed.

(** Pair 23: [wp/MemVar.ml:1302-1356] [included_delta] proving [(..) \subset (5..5)]
    on [None] bounds and rejecting empty ranges. *)
Theorem refute_buggy_memvar_included_none_empty :
  memvar_included_delta_upstream (1, None, None) (1, Some 5, Some 5) = true /\
  in_addr_range (mk_addr 1 0) (1, None, None) /\
  ~ in_addr_range (mk_addr 1 0) (1, Some 5, Some 5) /\
  memvar_included_delta_upstream (1, Some 5, Some 2) (2, Some 0, Some 1) = false.
Proof.
  repeat split; try reflexivity; unfold in_addr_range; simpl; lia.
Qed.

Theorem fixed_memvar_included_none_empty_satisfies_spec :
  (forall r1 r2,
     range_included r1 r2 = true <->
     (forall p, in_addr_range p r1 -> in_addr_range p r2)) /\
  range_included (1, None, None) (1, Some 5, Some 5) = false /\
  range_included (1, Some 5, Some 2) (2, Some 0, Some 1) = true.
Proof.
  split; [exact range_included_sound_complete | split; reflexivity].
Qed.

(** Pair 24: [wp/MemVar.ml:706] [range_check] passing outer dimension [n] into
    inner check, proving [\valid(a[2]+(0..11))] on [int a[3][4]]. *)
Theorem refute_buggy_memvar_2d_range_check :
  memvar_range_check_2d_upstream 3 4 2 0 11 = true /\
  ~ (2 * 4 + 11 < 3 * 4).
Proof.
  split; [reflexivity | lia].
Qed.

Theorem fixed_memvar_2d_range_check_satisfies_spec :
  (forall n m k lo hi,
     memvar_range_check_2d n m k lo hi = true ->
     forall j, lo <= j <= hi -> 0 <= k < n /\ 0 <= j < m /\ 0 <= k * m + j < n * m) /\
  memvar_range_check_2d 3 4 2 0 11 = false.
Proof.
  split; [exact memvar_range_check_2d_sound | reflexivity].
Qed.

(** Pair 25: [wp/MemVar.ml:626-639] [loc_compare] on [<], returning [CmpTrue]
    for distinct variables in both directions ([&x < &y && &y < &x]). *)
Theorem refute_buggy_memvar_loc_compare_lt :
  memvar_loc_lt_upstream false 0 0 = CmpTrue /\
  (forall (lt : wp_addr -> wp_addr -> Prop),
     (forall u v, lt u v -> ~ lt v u) ->
     (memvar_loc_lt_upstream false 0 0 = CmpTrue -> lt (mk_addr 1 0) (mk_addr 2 0)) ->
     (memvar_loc_lt_upstream false 0 0 = CmpTrue -> lt (mk_addr 2 0) (mk_addr 1 0)) ->
     False).
Proof.
  split; [reflexivity |].
  intros lt Hasym H12 H21.
  exact (Hasym _ _ (H12 eq_refl) (H21 eq_refl)).
Qed.

Theorem fixed_memvar_loc_compare_lt_satisfies_spec :
  (forall p q same_var,
     (same_var = true -> a_base p = a_base q) ->
     match memvar_loc_lt same_var (a_offset p) (a_offset q) with
     | CmpTrue => a_base p = a_base q /\ a_offset p < a_offset q
     | CmpFalse => a_base p = a_base q /\ a_offset q <= a_offset p
     | CmpUnknown => True
     end) /\
  memvar_loc_lt false 0 0 = CmpUnknown.
Proof.
  split; [exact memvar_loc_lt_sound | reflexivity].
Qed.

(** Pair 26: [wp/MemVar.ml:626-639] [loc_compare] on distinct nullable formals
    both equal to [NULL], wrongly proving [NULL != NULL]. *)
Theorem refute_buggy_memvar_loc_compare_nullable :
  memvar_loc_eq_nullable_upstream true true false true true = CmpFalse /\
  addr_null = addr_null.
Proof.
  split; reflexivity.
Qed.

Theorem fixed_memvar_loc_compare_nullable_satisfies_spec :
  (forall p1 p2 nullable1 nullable2 same_var is_null1 is_null2,
     (is_null1 = true -> nullable1 = true /\ p1 = addr_null) ->
     (is_null1 = false -> a_base p1 <> 0 /\ a_offset p1 = 0) ->
     (is_null2 = true -> nullable2 = true /\ p2 = addr_null) ->
     (is_null2 = false -> a_base p2 <> 0 /\ a_offset p2 = 0) ->
     (same_var = true -> is_null1 = false -> is_null2 = false -> a_base p1 = a_base p2) ->
     (same_var = false -> is_null1 = false -> is_null2 = false -> a_base p1 <> a_base p2) ->
     match memvar_loc_eq_nullable nullable1 nullable2 same_var is_null1 is_null2 with
     | CmpTrue => p1 = p2
     | CmpFalse => p1 <> p2
     | CmpUnknown => True
     end) /\
  memvar_loc_eq_nullable true true false true true = CmpTrue.
Proof.
  split; [exact memvar_loc_eq_nullable_sound | reflexivity].
Qed.

(** Pair 27: [wp/MemVar.ml:541,899], [wp/Cvalues.ml:175] [CREF] pointee
    unconditionally assumed initialized even when [sinit_p = false]. *)
Theorem refute_buggy_memvar_cref_always_initialized :
  memvar_cref_initialized_upstream false = true /\
  memvar_cref_initialized_upstream false <> false.
Proof.
  split; [reflexivity | discriminate].
Qed.

Theorem fixed_memvar_cref_always_initialized_satisfies_spec :
  (forall sinit_p, memvar_cref_initialized sinit_p = sinit_p) /\
  memvar_cref_initialized false = false.
Proof.
  split; [exact memvar_cref_initialized_sound | reflexivity].
Qed.

(** Pair 28: [wp/RefUsage.ml:693-697] [param] dropping [U_ByAddr] to
    [U_NoAccess] across function call boundaries. *)
Theorem refute_buggy_refusage_byaddr_escape :
  refusage_param_upstream U_ByAddr = U_NoAccess /\
  usage_le U_ByAddr (refusage_param_upstream U_ByAddr) = false.
Proof.
  exact refusage_param_upstream_unsound.
Qed.

Theorem fixed_refusage_byaddr_escape_satisfies_spec :
  (forall u, usage_le u (refusage_param u) = true) /\
  (forall u1 u2, usage_le u1 u2 = true ->
                 usage_le (refusage_param u1) (refusage_param u2) = true) /\
  refusage_param U_ByAddr = U_ByAddr.
Proof.
  split; [exact refusage_param_sound | split; [exact refusage_param_monotone | reflexivity]].
Qed.

(** Pair 29: [wp/MemTyped.ml:1061-1084] [s_valid OBJ] dropping range length
    [n], proving [\object_pointer(p + (0..1000))] on a 1-cell block. *)
Theorem refute_buggy_memtyped_obj_drops_len :
  let alloc : alloc_table := fun b => if Z.eqb b 1 then 1 else 0 in
  let p := mk_addr 1 0 in
  alloc_wf alloc /\
  valid_obj_upstream alloc p 1001 = true /\
  addr_in_range (mk_addr 1 1000) p 1001 /\
  ~ (0 <= a_offset (mk_addr 1 1000) < alloc 1).
Proof.
  split; [split; [reflexivity | intro b; destruct (Z.eqb b 1); lia] |].
  split; [reflexivity |].
  split; [unfold addr_in_range; simpl; lia | simpl; lia].
Qed.

Theorem fixed_memtyped_obj_drops_len_satisfies_spec :
  (forall alloc p n,
     valid_obj alloc p n = true ->
     forall r, addr_in_range r p n ->
       a_base r <> 0 /\ 0 <= a_offset r < alloc (a_base r)) /\
  (let alloc : alloc_table := fun b => if Z.eqb b 1 then 1 else 0 in
   valid_obj alloc (mk_addr 1 0) 1001 = false).
Proof.
  split; [exact valid_obj_sound_cells | reflexivity].
Qed.

(** Pair 30: [wp/MemVar.ml:745-755] [valid_base] omitting [const] check on
    non-global local variables, returning [true] for RW on a [const] local. *)
Theorem refute_buggy_memvar_const_local_valid :
  let alloc : alloc_table := fun b => if Z.eqb b (-1) then 4 else 0 in
  let p := mk_addr (-1) 0 in
  memvar_valid_base_upstream false true true true = true /\
  valid_rw alloc p 1 = false.
Proof.
  split; reflexivity.
Qed.

Theorem fixed_memvar_const_local_valid_satisfies_spec :
  (forall alloc p n is_const allocated,
     0 < n -> a_base p <> 0 -> (is_const = true <-> a_base p < 0) ->
     (allocated = true <-> 0 <= a_offset p /\ a_offset p + n <= alloc (a_base p)) ->
     memvar_valid_base is_const true allocated = valid_rw alloc p n /\
     memvar_valid_base is_const false allocated = valid_rd alloc p n) /\
  memvar_valid_base true true true = false.
Proof.
  split; [exact memvar_valid_base_sound | reflexivity].
Qed.

(** Pair 31: [wp/MemTyped.ml:662,755-903] [Layout.fits] accepting tail-padded
    struct mismatches and [int** -> char**] pointer-to-pointer punning. *)
Theorem refute_buggy_memtyped_layout_fits_padding_ptr :
  let f_s32 := mk_fl 0 4 CM_S32 in
  let f_s32_hi := mk_fl 4 4 CM_S32 in
  let f_s32_ptr := mk_tf (mk_fl 0 8 CM_Ptr) (Some CM_S32) in
  let f_s8_ptr := mk_tf (mk_fl 0 8 CM_Ptr) (Some CM_S8) in
  layout_fits_upstream [f_s32] [f_s32; f_s32_hi] = true /\
  [f_s32] <> [f_s32; f_s32_hi] /\
  layout_fits_typed_upstream 8 16 [f_s32_ptr] [f_s8_ptr] = true /\
  8 <> 16 /\
  [f_s32_ptr] <> [f_s8_ptr].
Proof.
  repeat split; try reflexivity; try discriminate; lia.
Qed.

Theorem fixed_memtyped_layout_fits_padding_ptr_satisfies_spec :
  (forall dst src, layout_fits dst src = true <-> dst = src) /\
  (forall dst_b src_b dst src,
     layout_fits_typed dst_b src_b dst src = true <-> (dst_b = src_b /\ dst = src)) /\
  layout_fits [mk_fl 0 4 CM_S32] [mk_fl 0 4 CM_S32; mk_fl 4 4 CM_S32] = false /\
  layout_fits_typed 8 16
    [mk_tf (mk_fl 0 8 CM_Ptr) (Some CM_S32)]
    [mk_tf (mk_fl 0 8 CM_Ptr) (Some CM_S8)] = false.
Proof.
  split; [exact layout_fits_sound
    | split; [exact layout_fits_typed_sound | split; reflexivity]].
Qed.

(** Pair 32: [wp/MemTyped.ml:933-937] [Typed+cast] ([MemTyped.Unsafe]) silently
    splitting [unsigned int] and [int] into disjoint heaps, leaving [x = 1]
    after writing [2] through an [unsigned int] pointer to [&x]. *)
Theorem refute_buggy_memtyped_cast_type_pun :
  let h0 : split_typed_heap := fun _ _ => 1 in
  let bh0 : byte_heap := bh_write_u32_le (fun _ => 0) (mk_addr 1 0) 1 in
  let p := mk_addr 1 0 in
  typed_cast_unsafe_read_after_write_upstream CM_U32 CM_S32 h0 p 2 = 1 /\
  bh_read_s32_le (bh_write_u32_le bh0 p 2) p = 2 /\
  typed_cast_unsafe_read_after_write_upstream CM_U32 CM_S32 h0 p 2 <>
  bh_read_s32_le (bh_write_u32_le bh0 p 2) p.
Proof.
  repeat split; try reflexivity; vm_compute; discriminate.
Qed.

Theorem fixed_memtyped_cast_type_pun_satisfies_spec :
  (forall mode c1 c2 h p v r,
     typed_cast_read_after_write mode c1 c2 h p v = Some r -> r = v) /\
  (forall bh p v,
     0 <= v < 2147483648 ->
     bh_read_s32_le (bh_write_u32_le bh p v) p = v) /\
  typed_cast_sound CM_U32 CM_S32 = false /\
  typed_cast_read_after_write CM_Unsafe CM_U32 CM_S32 (fun _ _ => 1) (mk_addr 1 0) 2 = None.
Proof.
  split; [exact typed_cast_read_after_write_sound
    | split; [exact bh_write_u32_read_s32_small | split; reflexivity]].
Qed.

(** Pair 33: [wp/MemAddr.ml:293-300] [int_of_addr(addr_of_int(a)) -> a]
    preserving [2^32] on a 32-bit pointer without modular truncation. *)
Theorem refute_buggy_memaddr_int_of_addr_trunc :
  int_of_addr_upstream (2 ^ 32) = 2 ^ 32 /\
  ~ (0 <= int_of_addr_upstream (2 ^ 32) < ptr_modulus 32) /\
  int_of_addr_upstream (2 ^ 32) <> int_of_addr_trunc 32 (addr_of_int_trunc 32 (2 ^ 32)).
Proof.
  split; [reflexivity
    | split; [unfold int_of_addr_upstream, ptr_modulus; simpl; lia
             | vm_compute; discriminate]].
Qed.

Theorem fixed_memaddr_int_of_addr_trunc_satisfies_spec :
  (forall ptr_bits p, 0 <= int_of_addr_trunc ptr_bits p < ptr_modulus ptr_bits) /\
  (forall ptr_bits v,
     0 < ptr_bits -> 0 <= v < Z.pow 2 ptr_bits ->
     int_of_addr_trunc ptr_bits (addr_of_int_trunc ptr_bits v) = v) /\
  int_of_addr_trunc 32 (addr_of_int_trunc 32 (2 ^ 32)) = 0.
Proof.
  split; [exact int_of_addr_trunc_bounds
    | split; [exact int_of_addr_trunc_in_range | vm_compute; reflexivity]].
Qed.

(** Pair 34: [wp/Cstring.ml:58] emitting unsigned byte [255] for [0xff]
    contradicting [is_sint8] ([-128 <= c <= 127]) on signed-[char] platforms. *)
Theorem refute_buggy_cstring_signed_char_false :
  cstring_char_val_upstream 255 = 255 /\
  ~ (-128 <= cstring_char_val_upstream 255 <= 127).
Proof.
  destruct cstring_char_val_upstream_violates_sint8 as [Hval [_ Hout]].
  split; [exact Hval | exact Hout].
Qed.

Theorem fixed_cstring_signed_char_false_satisfies_spec :
  (forall byte, -128 <= cstring_char_val true byte <= 127) /\
  (forall byte, Z.modulo (cstring_char_val true byte) 256 = Z.modulo byte 256) /\
  cstring_char_val true 255 = -1.
Proof.
  split; [exact cstring_char_val_signed_bounds
    | split; [intro byte; exact (cstring_char_val_mod_256 true byte) | reflexivity]].
Qed.
