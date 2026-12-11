From Stdlib Require Import ZArith Lia Bool List.
From CvalueVerified Require Import
  CvalTypes IntSet IvalUnified CvalSpec CvalLattice
  IntValExt IntValBitwise IvalExt CvalExt.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** CvalApiExt.v: Wave 2 extended non-dependent extraction API for            *)
(**   Int_val, Ival, and Cvalue.V.                                            *)
(** All small-cardinal-dependent ops take [sc : Z] explicitly so Frama-C can  *)
(** pass dynamic [Int_val.get_small_cardinal ()].                             *)
(** Zero breaking changes to CvalApi (all 106 legacy exports untouched).      *)
(** ========================================================================= *)

(** Section 1: Extended Int_val operations (33 operations) *)

Definition api_iv_join_v2 (sc : Z) (v1 v2 : ival) : option ival :=
  iv_join_v2 sc v1 v2.

Definition api_iv_join_int_v2 (sc : Z) (v1 v2 : ival) : ival :=
  iv_join_int_v2 sc v1 v2.

Definition api_iv_diff_if_one (sc : Z) (v1 v2 : ival) : ival :=
  iv_diff_if_one sc v1 v2.

Definition api_iv_diff (sc : Z) (v1 v2 : ival) : ival :=
  iv_diff sc v1 v2.

Definition api_iv_backward_comp_int_left_full (sc : Z) (op : crel) (v1 v2 : ival) : ival :=
  iv_backward_comp_int_left_full sc op v1 v2.

Definition api_iv_widen_full (sc : Z) (size : option Z) (hints : list Z) (v1 v2 : ival) : option ival :=
  iv_widen_full sc size hints v1 v2.

Definition api_iv_cardinal (v : ival) : option Z :=
  iv_cardinal v.

Definition api_iv_intersects (v1 v2 : ival) : bool :=
  iv_intersects v1 v2.

Definition api_iv_link (sc : Z) (v1 v2 : ival) : ival :=
  iv_link sc v1 v2.

Definition api_iv_add_under (sc : Z) (v1 v2 : ival) : ival :=
  iv_add_under sc v1 v2.

Definition api_iv_add_singleton (sc : Z) (k : Z) (v : ival) : ival :=
  iv_add_singleton sc k v.

Definition api_iv_neg (sc : Z) (v : ival) : ival :=
  iv_neg sc v.

Definition api_iv_abs (sc : Z) (v : ival) : ival :=
  iv_abs sc v.

Definition api_iv_scale (sc : Z) (f : Z) (v : ival) : ival :=
  iv_scale sc f v.

Definition api_iv_scale_div (sc : Z) (pos : bool) (f : Z) (v : ival) : ival :=
  iv_scale_div sc pos f v.

Definition api_iv_scale_div_under (sc : Z) (pos : bool) (f : Z) (v : ival) : ival :=
  iv_scale_div_under sc pos f v.

Definition api_iv_scale_rem (sc : Z) (pos : bool) (f : Z) (v : ival) : ival :=
  iv_scale_rem sc pos f v.

Definition api_iv_subdivide (sc : Z) (v : ival) : option (ival * ival) :=
  iv_subdivide sc v.

Definition api_iv_extract_bits (sc : Z) (start stop : Z) (v : ival) : ival :=
  iv_extract_bits sc start stop v.

Definition api_iv_create_all_values (sc : Z) (signed : bool) (size : Z) : ival :=
  iv_create_all_values sc signed size.

Definition api_iv_all_values (sc : Z) (size : Z) (v : ival) : bool :=
  iv_all_values sc size v.

Definition api_iv_complement_under (sc : Z) (size : Z) (signed : bool) (v : ival) : ival :=
  iv_complement_under sc size signed v.

Definition api_iv_add_int_v2 (sc : Z) (v1 v2 : ival) : ival :=
  iv_add_int_v2 sc v1 v2.

Definition api_iv_sub_int_v2 (sc : Z) (v1 v2 : ival) : ival :=
  iv_sub_int_v2 sc v1 v2.

Definition api_iv_mul_v2 (sc : Z) (v1 v2 : ival) : ival :=
  iv_mul_v2 sc v1 v2.

Definition api_iv_div_v2 (sc : Z) (v1 v2 : ival) : ival :=
  iv_div_v2 sc v1 v2.

Definition api_iv_ediv_v2 (sc : Z) (v1 v2 : ival) : ival :=
  iv_ediv_v2 sc v1 v2.

Definition api_iv_c_rem_v2 (sc : Z) (v1 v2 : ival) : ival :=
  iv_c_rem_v2 sc v1 v2.

Definition api_iv_shift_left_v2 (sc : Z) (v1 v2 : ival) : ival :=
  iv_shift_left_v2 sc v1 v2.

Definition api_iv_shift_right_v2 (sc : Z) (v1 v2 : ival) : ival :=
  iv_shift_right_v2 sc v1 v2.

Definition api_iv_bitwise_and_precise (sc : Z) (v1 v2 : ival) : ival :=
  iv_bitwise_and_precise sc v1 v2.

Definition api_iv_bitwise_or_precise (sc : Z) (v1 v2 : ival) : ival :=
  iv_bitwise_or_precise sc v1 v2.

Definition api_iv_bitwise_xor_precise (sc : Z) (v1 v2 : ival) : ival :=
  iv_bitwise_xor_precise sc v1 v2.

(** Section 2: Extended Ival operations (7 operations) *)

Definition api_ival_narrow_full (sc : Z) (v1 v2 : ival) : ival :=
  ival_narrow_full sc v1 v2.

Definition api_ival_intersects_v2 (v1 v2 : ival) : bool :=
  ival_intersects_v2 v1 v2.

Definition api_ival_reinterpret_as_int_v2 (sc : Z) (signed : bool) (size : Z) (v : ival) : ival :=
  ival_reinterpret_as_int_v2 sc signed size v.

Definition api_ival_extract_bits_v2 (sc : Z) (start stop size : Z) (v : ival) : ival :=
  ival_extract_bits_v2 sc start stop size v.

Definition api_ival_subdivide (sc : Z) (v : ival) : option (ival * ival) :=
  ival_subdivide sc v.

Definition api_ival_cardinal (v : ival) : option Z :=
  ival_cardinal v.

Definition api_ival_cardinal_zero_or_one (v : ival) : bool :=
  ival_cardinal_zero_or_one v.

(** Section 3: Extended Cvalue.V operations (19 operations) *)

Definition api_cv_contains_zero_v2
  (base_is_valid_zero_offset : base_id -> ival -> bool) (v : cval) : bool :=
  cv_contains_zero_v2 base_is_valid_zero_offset v.

Definition api_cv_cardinal_zero_or_one_v2 (v : cval) : bool :=
  cv_cardinal_zero_or_one_v2 v.

Definition api_cv_intersects_v2 (v1 v2 : cval) : bool :=
  cv_intersects_v2 v1 v2.

Definition api_cv_forward_comp_int_v2 (signed : bool) (op : crel) (v1 v2 : cval) : ctruth :=
  cv_forward_comp_int_v2 signed op v1 v2.

Definition api_cv_diff_if_one (sc : Z) (v1 v2 : cval) : cval :=
  cv_diff_if_one sc v1 v2.

Definition api_cv_backward_comp_int_left_v2 (sc : Z) (op : crel) (l r : cval) : cval :=
  cv_backward_comp_int_left_v2 sc op l r.

Definition api_cv_cast_int_to_int_v2 (sc : Z) (org : origin)
  (ptr_size size : Z) (signed : bool) (v : cval) : cval :=
  cv_cast_int_to_int_v2 sc org ptr_size size signed v.

Definition api_cv_reinterpret_as_int_v2 (sc : Z) (org : origin)
  (ptr_size size : Z) (signed : bool) (v : cval) : cval :=
  cv_reinterpret_as_int_v2 sc org ptr_size size signed v.

Definition api_cv_add_untyped_v2 (sc : Z) (org : origin)
  (factor : Z) (v1 v2 : cval) : cval :=
  cv_add_untyped_v2 sc org factor v1 v2.

Definition api_cv_add_untyped_under (sc : Z) (factor : Z) (v1 v2 : cval) : cval :=
  cv_add_untyped_under sc factor v1 v2.

Definition api_cv_sub_untyped_pointwise_v2 (sc : Z) (v1 v2 : cval) : ival :=
  cv_sub_untyped_pointwise_v2 sc v1 v2.

Definition api_cv_bitwise_or_v2 (sc : Z) (org : origin) (v1 v2 : cval) : cval :=
  cv_bitwise_or_v2 sc org v1 v2.

Definition api_cv_bitwise_and_v2 (sc : Z) (org : origin) (v1 v2 : cval) : cval :=
  cv_bitwise_and_v2 sc org v1 v2.

Definition api_cv_bitwise_xor_v2 (sc : Z) (org : origin) (v1 v2 : cval) : cval :=
  cv_bitwise_xor_v2 sc org v1 v2.

Definition api_cv_extract_bits_v2 (sc : Z) (org : origin) (le : bool)
  (start stop size ptr_size : Z) (v : cval) : bool * cval :=
  cv_extract_bits_v2 sc org le start stop size ptr_size v.

Definition api_cv_shift_bits_v2 (sc : Z) (org : origin)
  (offset size : Z) (v : cval) : cval :=
  cv_shift_bits_v2 sc org offset size v.

Definition api_cv_merge_distinct_bits_v2 (sc : Z) (org : origin)
  (conflate_bottom : bool) (v1 v2 : cval) : cval :=
  cv_merge_distinct_bits_v2 sc org conflate_bottom v1 v2.

Definition api_cv_all_values_v2 (sc : Z) (size : Z) (v : cval) : bool :=
  cv_all_values_v2 sc size v.

Definition api_cv_anisotropic_cast_v2 (sc : Z) (size : Z) (v : cval) : cval :=
  cv_anisotropic_cast_v2 sc size v.

(** API-level soundness & well-formedness summary theorems *)

Theorem api_iv_join_v2_sound : forall sc v1 v2 r c,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  api_iv_join_v2 sc v1 v2 = Some r ->
  (gamma_ival v1 c \/ gamma_ival v2 c) ->
  gamma_ival r c.
Proof. intros sc v1 v2 r c _ H1 H2 Hr Hc; exact (iv_join_v2_sound sc v1 v2 r H1 H2 Hr c Hc). Qed.

Theorem api_iv_bitwise_and_precise_sound : forall sc v1 v2 x1 x2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
  gamma_ival_int (api_iv_bitwise_and_precise sc v1 v2) (Z.land x1 x2).
Proof. intros; apply iv_bitwise_and_precise_sound; assumption. Qed.

Theorem api_iv_bitwise_or_precise_sound : forall sc v1 v2 x1 x2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
  gamma_ival_int (api_iv_bitwise_or_precise sc v1 v2) (Z.lor x1 x2).
Proof. intros; apply iv_bitwise_or_precise_sound; assumption. Qed.

Theorem api_iv_bitwise_xor_precise_sound : forall sc v1 v2 x1 x2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x1 -> gamma_ival_int v2 x2 ->
  gamma_ival_int (api_iv_bitwise_xor_precise sc v1 v2) (Z.lxor x1 x2).
Proof. intros; apply iv_bitwise_xor_precise_sound; assumption. Qed.

Theorem api_ival_narrow_full_sound : forall sc v1 v2 c,
  wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival v1 c -> gamma_ival v2 c ->
  gamma_ival (api_ival_narrow_full sc v1 v2) c.
Proof. intros; apply ival_narrow_full_sound; assumption. Qed.

Theorem api_ival_intersects_v2_exact : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  (api_ival_intersects_v2 v1 v2 = true <->
   exists c, gamma_ival v1 c /\ gamma_ival v2 c).
Proof. intros sc v1 v2 H1 H2; exact (ival_intersects_v2_exact sc v1 v2 H1 H2). Qed.

Theorem api_cv_contains_zero_v2_sound : forall sc p v,
  wf_cval sc v ->
  gamma_cval v (CCInt 0) ->
  api_cv_contains_zero_v2 p v = true.
Proof. intros; eapply cv_contains_zero_v2_sound_int; eassumption. Qed.

Theorem api_cv_intersects_v2_exact : forall sc v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  (api_cv_intersects_v2 v1 v2 = true <->
   exists c, gamma_cval v1 c /\ gamma_cval v2 c).
Proof. intros sc v1 v2 H1 H2; exact (cv_intersects_v2_exact sc v1 v2 H1 H2). Qed.
