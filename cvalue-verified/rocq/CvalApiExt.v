From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require Import IvalSpec IvalExtended.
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

Definition api_cv_forward_comp_int_v2
  (signed weak1 weak2 : bool) (op : crel) (v1 v2 : cval) : ctruth :=
  cv_forward_comp_int_v2 signed weak1 weak2 op v1 v2.

Definition api_cv_diff_if_one (sc : Z) (v1 v2 : cval) : cval :=
  cv_diff_if_one sc v1 v2.

Definition api_cv_backward_comp_int_left_v2
  (sc : Z) (weak_l weak_r : bool) (op : crel) (l r : cval) : cval :=
  cv_backward_comp_int_left_v2 sc weak_l weak_r op l r.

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

(* Forwarding soundness/spec theorems for all remaining live Extract.v wrappers *)

Theorem api_iv_diff_if_one_sound : forall sc val rem z,
  wf_ival sc val -> wf_ival sc rem ->
  gamma_ival_int val z -> ~ gamma_ival_int rem z ->
  gamma_ival_int (api_iv_diff_if_one sc val rem) z.
Proof. exact iv_diff_if_one_sound. Qed.

Theorem api_iv_diff_sound : forall sc val rem z,
  wf_ival sc val -> wf_ival sc rem ->
  gamma_ival_int val z -> ~ gamma_ival_int rem z ->
  gamma_ival_int (api_iv_diff sc val rem) z.
Proof. exact iv_diff_sound. Qed.

Theorem api_iv_backward_comp_int_left_full_sound : forall sc op l r x y,
  0 <= sc -> wf_ival sc l -> wf_ival sc r ->
  gamma_ival_int l x -> gamma_ival_int r y ->
  eval_crel op x y ->
  gamma_ival_int (api_iv_backward_comp_int_left_full sc op l r) x.
Proof. exact iv_backward_comp_int_left_full_sound. Qed.

Theorem api_iv_widen_full_sound : forall sc size hints v1 v2 v,
  wf_ival sc v1 -> wf_ival sc v2 ->
  api_iv_widen_full sc size hints v1 v2 = Some v ->
  forall c, (gamma_ival v1 c \/ gamma_ival v2 c) -> gamma_ival v c.
Proof. exact iv_widen_full_sound. Qed.

Theorem api_iv_cardinal_int_exact : forall sc v c,
  wf_ival sc v -> ival_is_int_only v ->
  api_iv_cardinal v = Some c ->
  0 <= c /\
  exists l : list Z,
    NoDup l /\ Z.of_nat (length l) = c /\
    (forall x, In x l <-> gamma_ival_int v x).
Proof. exact iv_cardinal_int_exact. Qed.

Theorem api_iv_cardinal_float_spec : forall sc v c,
  wf_ival sc v ->
  (match v with IFloat32 _ | IFloat64 _ => Logic.True | _ => Logic.False end) ->
  (api_iv_cardinal v = Some c <->
   c = 1 /\ exists x, forall y, gamma_ival v y <-> y = x).
Proof. exact iv_cardinal_float_spec. Qed.

Theorem api_iv_intersects_iff : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  ival_is_int_only v1 -> ival_is_int_only v2 ->
  (api_iv_intersects v1 v2 = true <-> exists z, gamma_ival_int v1 z /\ gamma_ival_int v2 z).
Proof. exact iv_intersects_iff. Qed.

Theorem api_iv_link_sound : forall sc v1 v2 z,
  wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int (api_iv_link sc v1 v2) z ->
  gamma_ival_int v1 z \/ gamma_ival_int v2 z.
Proof. exact iv_link_sound. Qed.

Theorem api_iv_add_under_sound : forall sc v1 v2 z,
  wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int (api_iv_add_under sc v1 v2) z ->
  exists x y, gamma_ival_int v1 x /\ gamma_ival_int v2 y /\ x + y = z.
Proof. exact iv_add_under_sound. Qed.

Theorem api_iv_add_singleton_sound : forall sc k v x,
  wf_ival sc v -> gamma_ival_int v x ->
  gamma_ival_int (api_iv_add_singleton sc k v) (k + x).
Proof. exact iv_add_singleton_sound. Qed.

Theorem api_iv_neg_sound : forall sc v x,
  wf_ival sc v -> gamma_ival_int v x ->
  gamma_ival_int (api_iv_neg sc v) (- x).
Proof. exact iv_neg_sound. Qed.

Theorem api_iv_abs_sound : forall sc v x,
  wf_ival sc v -> gamma_ival_int v x ->
  gamma_ival_int (api_iv_abs sc v) (Z.abs x).
Proof. exact iv_abs_sound. Qed.

Theorem api_iv_scale_sound : forall sc f v x,
  wf_ival sc v -> gamma_ival_int v x ->
  gamma_ival_int (api_iv_scale sc f v) (f * x).
Proof. exact iv_scale_sound. Qed.

Theorem api_iv_scale_div_sound : forall sc pos f v x,
  wf_ival sc v -> f <> 0 -> gamma_ival_int v x ->
  gamma_ival_int (api_iv_scale_div sc pos f v) (IvalExtended.div_op pos x f).
Proof. exact iv_scale_div_sound. Qed.

Theorem api_iv_scale_div_under_sound : forall sc pos f v y,
  wf_ival sc v -> f <> 0 ->
  gamma_ival_int (api_iv_scale_div_under sc pos f v) y ->
  exists x, gamma_ival_int v x /\ IvalExtended.div_op pos x f = y.
Proof. exact iv_scale_div_under_sound. Qed.

Theorem api_iv_scale_rem_sound : forall sc pos f v x,
  wf_ival sc v -> f <> 0 -> gamma_ival_int v x ->
  gamma_ival_int (api_iv_scale_rem sc pos f v) (IvalExtended.rem_op pos x f).
Proof. exact iv_scale_rem_sound. Qed.

Theorem api_iv_subdivide_spec : forall sc v v1 v2,
  wf_ival sc v ->
  api_iv_subdivide sc v = Some (v1, v2) ->
  wf_ival sc v1 /\ wf_ival sc v2 /\
  (forall z, gamma_ival_int v z <-> gamma_ival_int v1 z \/ gamma_ival_int v2 z) /\
  (forall z, ~ (gamma_ival_int v1 z /\ gamma_ival_int v2 z)).
Proof. exact iv_subdivide_spec. Qed.

Theorem api_iv_extract_bits_sound : forall sc start stop v x,
  0 <= sc -> wf_ival sc v ->
  0 <= start -> start <= stop ->
  gamma_ival_int v x ->
  gamma_ival_int (api_iv_extract_bits sc start stop v) (z_extract_bits start stop x).
Proof. exact iv_extract_bits_sound. Qed.

Theorem api_iv_create_all_values_sound : forall sc (signed : bool) size z,
  0 < size ->
  (if signed then - Z.pow 2 (size - 1) <= z <= Z.pow 2 (size - 1) - 1
   else 0 <= z <= Z.pow 2 size - 1) ->
  gamma_ival_int (api_iv_create_all_values sc signed size) z.
Proof. exact iv_create_all_values_sound. Qed.

Theorem api_iv_all_values_sound : forall sc size v,
  0 <= sc -> wf_ival sc v -> 0 < size ->
  api_iv_all_values sc size v = true ->
  forall z, 0 <= z < Z.pow 2 size ->
    exists x, gamma_ival_int v x /\ IvalSpec.z_cast size false x = z.
Proof. exact iv_all_values_sound. Qed.

Theorem api_iv_complement_under_sound : forall sc size (signed : bool) v z,
  wf_ival sc v ->
  gamma_ival_int (api_iv_complement_under sc size signed v) z ->
  1 <= size <= 4096 /\
  (if signed then - Z.pow 2 (size - 1) <= z <= Z.pow 2 (size - 1) - 1
   else 0 <= z <= Z.pow 2 size - 1) /\
  ~ gamma_ival_int v z.
Proof. exact iv_complement_under_sound. Qed.

Theorem api_iv_add_int_v2_sound : forall sc v1 v2 x y,
  wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (api_iv_add_int_v2 sc v1 v2) (x + y).
Proof. exact iv_add_int_v2_sound. Qed.

Theorem api_iv_sub_int_v2_sound : forall sc v1 v2 x y,
  wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (api_iv_sub_int_v2 sc v1 v2) (x - y).
Proof. exact iv_sub_int_v2_sound. Qed.

Theorem api_iv_mul_v2_sound : forall sc v1 v2 x y,
  wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (api_iv_mul_v2 sc v1 v2) (x * y).
Proof. exact iv_mul_v2_sound. Qed.

Theorem api_iv_div_v2_sound : forall sc v1 v2 x y,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y -> y <> 0 ->
  gamma_ival_int (api_iv_div_v2 sc v1 v2) (Z.quot x y).
Proof. exact iv_div_v2_sound. Qed.

Theorem api_iv_ediv_v2_sound : forall sc v1 v2 x y,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y -> y <> 0 ->
  gamma_ival_int (api_iv_ediv_v2 sc v1 v2) (IvalExtended.div_op true x y).
Proof. exact iv_ediv_v2_sound. Qed.

Theorem api_iv_c_rem_v2_sound : forall sc v1 v2 x y,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y -> y <> 0 ->
  gamma_ival_int (api_iv_c_rem_v2 sc v1 v2) (Z.rem x y).
Proof. exact iv_c_rem_v2_sound. Qed.

Theorem api_iv_shift_left_v2_sound : forall sc v1 v2 x y,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y -> 0 <= y ->
  gamma_ival_int (api_iv_shift_left_v2 sc v1 v2) (Z.shiftl x y).
Proof. exact iv_shift_left_v2_sound. Qed.

Theorem api_iv_shift_right_v2_sound : forall sc v1 v2 x y,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y -> 0 <= y ->
  gamma_ival_int (api_iv_shift_right_v2 sc v1 v2) (Z.shiftr x y).
Proof. exact iv_shift_right_v2_sound. Qed.

Theorem api_ival_reinterpret_as_int_v2_sound_int : forall sc signed size v z,
  0 <= sc -> wf_ival sc v -> 1 <= size ->
  gamma_ival_int v z ->
  gamma_ival_int (api_ival_reinterpret_as_int_v2 sc signed size v)
                 (IvalSpec.z_cast size signed z).
Proof. exact ival_reinterpret_as_int_v2_sound_int. Qed.

Theorem api_ival_extract_bits_v2_sound_int : forall sc start stop size v z,
  0 <= sc -> wf_ival sc v ->
  0 <= start -> start <= stop ->
  gamma_ival_int v z ->
  gamma_ival_int (api_ival_extract_bits_v2 sc start stop size v)
                 (z_extract_bits start stop z).
Proof. exact ival_extract_bits_v2_sound_int. Qed.

Theorem api_ival_subdivide_spec : forall sc v v1 v2,
  wf_ival sc v ->
  api_ival_subdivide sc v = Some (v1, v2) ->
  wf_ival sc v1 /\ wf_ival sc v2 /\
  (forall c, gamma_ival v c <-> gamma_ival v1 c \/ gamma_ival v2 c) /\
  (forall c, ~ (gamma_ival v1 c /\ gamma_ival v2 c)).
Proof. exact ival_subdivide_spec. Qed.

Theorem api_ival_cardinal_int_exact : forall sc v c,
  wf_ival sc v -> ival_is_int_only v ->
  api_ival_cardinal v = Some c ->
  0 <= c /\
  exists l : list Z,
    NoDup l /\ Z.of_nat (length l) = c /\
    (forall x, In x l <-> gamma_ival_int v x).
Proof. exact iv_cardinal_int_exact. Qed.

Theorem api_ival_cardinal_float_spec : forall sc v c,
  wf_ival sc v ->
  (match v with IFloat32 _ | IFloat64 _ => Logic.True | _ => Logic.False end) ->
  (api_ival_cardinal v = Some c <->
   c = 1 /\ exists x, forall y, gamma_ival v y <-> y = x).
Proof. exact iv_cardinal_float_spec. Qed.

Theorem api_ival_cardinal_zero_or_one_int_iff : forall sc v,
  wf_ival sc v -> ival_is_int_only v ->
  (api_ival_cardinal_zero_or_one v = true <->
   forall x y, gamma_ival_int v x -> gamma_ival_int v y -> x = y).
Proof. exact ival_cardinal_zero_or_one_int_iff. Qed.

Theorem api_ival_cardinal_zero_or_one_f32_iff : forall sc fv,
  wf_ival sc (IFloat32 fv) ->
  (api_ival_cardinal_zero_or_one (IFloat32 fv) = true <->
   exists x, forall y, gamma_ival_f32 (IFloat32 fv) y <-> y = x).
Proof. exact ival_cardinal_zero_or_one_f32_iff. Qed.

Theorem api_ival_cardinal_zero_or_one_f64_iff : forall sc fv,
  wf_ival sc (IFloat64 fv) ->
  (api_ival_cardinal_zero_or_one (IFloat64 fv) = true <->
   exists x, forall y, gamma_ival_f64 (IFloat64 fv) y <-> y = x).
Proof. exact ival_cardinal_zero_or_one_f64_iff. Qed.

Theorem api_cv_cardinal_zero_or_one_v2_sound : forall sc v c1 c2,
  wf_cval sc v ->
  api_cv_cardinal_zero_or_one_v2 v = true ->
  gamma_cval v c1 -> gamma_cval v c2 ->
  (match c1, c2 with
   | CCInt x, CCInt y => x = y
   | CCFloat32 f1, CCFloat32 f2 => f1 = f2
   | CCFloat64 f1, CCFloat64 f2 => f1 = f2
   | CCPtr b1 o1, CCPtr b2 o2 => b1 = b2 /\ o1 = o2
   | _, _ => Logic.True
   end).
Proof. exact cv_cardinal_zero_or_one_v2_sound. Qed.

Theorem api_cv_forward_comp_int_v2_sound_int : forall sc signed weak1 weak2 op v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  (api_cv_forward_comp_int_v2 signed weak1 weak2 op v1 v2 = CTTrue -> eval_crel op z1 z2) /\
  (api_cv_forward_comp_int_v2 signed weak1 weak2 op v1 v2 = CTFalse -> ~ eval_crel op z1 z2).
Proof. exact cv_forward_comp_int_v2_sound_int. Qed.

Theorem api_cv_forward_comp_int_v2_sound_ptr_null_unsigned : forall sc weak1 weak2 op v1 v2 b o,
  wf_cval sc v1 -> wf_cval sc v2 ->
  ((gamma_cval v1 (CCInt 0) /\ gamma_cval v2 (CCPtr b o)) ->
   (api_cv_forward_comp_int_v2 false weak1 weak2 op v1 v2 = CTTrue -> eval_crel op 0 1) /\
   (api_cv_forward_comp_int_v2 false weak1 weak2 op v1 v2 = CTFalse -> ~ eval_crel op 0 1)) /\
  ((gamma_cval v1 (CCPtr b o) /\ gamma_cval v2 (CCInt 0)) ->
   (api_cv_forward_comp_int_v2 false weak1 weak2 op v1 v2 = CTTrue -> eval_crel op 1 0) /\
   (api_cv_forward_comp_int_v2 false weak1 weak2 op v1 v2 = CTFalse -> ~ eval_crel op 1 0)).
Proof. exact cv_forward_comp_int_v2_sound_ptr_null_unsigned. Qed.

Theorem api_cv_diff_if_one_sound_int : forall sc v1 v2 z,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z) -> ~ gamma_cval v2 (CCInt z) ->
  gamma_cval (api_cv_diff_if_one sc v1 v2) (CCInt z).
Proof. exact cv_diff_if_one_sound_int. Qed.

Theorem api_cv_backward_comp_int_left_v2_sound_int : forall sc weak_l weak_r op l r x y,
  1 <= sc -> wf_cval sc l -> wf_cval sc r ->
  gamma_cval l (CCInt x) -> gamma_cval r (CCInt y) ->
  eval_crel op x y ->
  gamma_cval (api_cv_backward_comp_int_left_v2 sc weak_l weak_r op l r) (CCInt x).
Proof. exact cv_backward_comp_int_left_v2_sound_int. Qed.

Theorem api_cv_cast_int_to_int_v2_sound_int : forall sc org ptr_size size signed v z,
  0 <= sc -> wf_cval sc v -> 1 <= size ->
  gamma_cval v (CCInt z) ->
  gamma_cval (api_cv_cast_int_to_int_v2 sc org ptr_size size signed v)
             (CCInt (IvalSpec.z_cast size signed z)).
Proof. exact cv_cast_int_to_int_v2_sound_int. Qed.

Theorem api_cv_reinterpret_as_int_v2_sound_int : forall sc org ptr_size size signed v z,
  0 <= sc -> wf_cval sc v -> 1 <= size ->
  gamma_cval v (CCInt z) ->
  gamma_cval (api_cv_reinterpret_as_int_v2 sc org ptr_size size signed v)
             (CCInt (IvalSpec.z_cast size signed z)).
Proof. exact cv_reinterpret_as_int_v2_sound_int. Qed.

Theorem api_cv_add_untyped_v2_sound_int : forall sc org factor v1 v2 z1 z2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (api_cv_add_untyped_v2 sc org factor v1 v2) (CCInt (z1 + factor * z2)).
Proof. exact cv_add_untyped_v2_sound_int. Qed.

Theorem api_cv_add_untyped_under_sound_int : forall sc factor v1 v2 z,
  wf_cval sc v1 -> wf_cval sc v2 ->
  (factor = 1 \/ factor = -1) ->
  (forall f, ~ gamma_cval v2 (CCFloat32 f)) ->
  (forall f, ~ gamma_cval v2 (CCFloat64 f)) ->
  gamma_cval (api_cv_add_untyped_under sc factor v1 v2) (CCInt z) ->
  (exists x y, gamma_cval v1 (CCInt x) /\ gamma_cval v2 (CCInt y) /\ x + factor * y = z) \/
  (factor = -1 /\ exists b o1 o2, gamma_cval v1 (CCPtr b o1) /\ gamma_cval v2 (CCPtr b o2) /\ o1 - o2 = z).
Proof. exact cv_add_untyped_under_sound_int. Qed.

Theorem api_cv_sub_untyped_pointwise_v2_sound_same_ptr : forall sc v1 v2 b o1 o2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCPtr b o1) -> gamma_cval v2 (CCPtr b o2) ->
  gamma_ival_int (api_cv_sub_untyped_pointwise_v2 sc v1 v2) (o1 - o2).
Proof. exact cv_sub_untyped_pointwise_v2_sound_same_ptr. Qed.

Theorem api_cv_bitwise_or_v2_sound_int : forall sc org v1 v2 z1 z2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (api_cv_bitwise_or_v2 sc org v1 v2) (CCInt (Z.lor z1 z2)).
Proof. exact cv_bitwise_or_v2_sound_int. Qed.

Theorem api_cv_bitwise_and_v2_sound_int : forall sc org v1 v2 z1 z2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (api_cv_bitwise_and_v2 sc org v1 v2) (CCInt (Z.land z1 z2)).
Proof. exact cv_bitwise_and_v2_sound_int. Qed.

Theorem api_cv_bitwise_xor_v2_sound_int : forall sc org v1 v2 z1 z2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (api_cv_bitwise_xor_v2 sc org v1 v2) (CCInt (Z.lxor z1 z2)).
Proof. exact cv_bitwise_xor_v2_sound_int. Qed.

Theorem api_cv_extract_bits_v2_sound_int : forall sc org (le : bool) start stop size ptr_size v z,
  0 <= sc -> wf_cval sc v ->
  let s0 := if le then start else size - 1 - stop in
  let e0 := if le then stop else size - 1 - start in
  0 <= s0 -> s0 <= e0 ->
  0 <= z < Z.pow 2 size ->
  gamma_cval v (CCInt z) ->
  gamma_cval (snd (api_cv_extract_bits_v2 sc org le start stop size ptr_size v))
             (CCInt (z_extract_bits s0 e0 z)).
Proof. exact cv_extract_bits_v2_sound_int. Qed.

Theorem api_cv_shift_bits_v2_sound_int : forall sc org offset size v z,
  0 <= sc -> wf_cval sc v ->
  0 < size -> 0 <= z < Z.pow 2 size -> 0 <= offset ->
  gamma_cval v (CCInt z) ->
  gamma_cval (api_cv_shift_bits_v2 sc org offset size v) (CCInt (Z.shiftl z offset)).
Proof. exact cv_shift_bits_v2_sound_int. Qed.

Theorem api_cv_merge_distinct_bits_v2_sound_int : forall sc org cb v1 v2 z1 z2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (api_cv_merge_distinct_bits_v2 sc org cb v1 v2) (CCInt (z1 + z2)).
Proof. exact cv_merge_distinct_bits_v2_sound_int. Qed.

Theorem api_cv_all_values_v2_sound : forall sc size v,
  0 <= sc -> wf_cval sc v -> 0 < size ->
  api_cv_all_values_v2 sc size v = true ->
  forall z, 0 <= z < Z.pow 2 size ->
    exists x, gamma_cval v (CCInt x) /\ IvalSpec.z_cast size false x = z.
Proof. exact cv_all_values_v2_sound. Qed.

Theorem api_cv_anisotropic_cast_v2_sound_int : forall sc size v z,
  gamma_cval v (CCInt z) ->
  gamma_cval (api_cv_anisotropic_cast_v2 sc size v) (CCInt z).
Proof. exact cv_anisotropic_cast_v2_sound_int. Qed.
