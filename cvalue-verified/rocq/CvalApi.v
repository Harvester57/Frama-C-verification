From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From OffsetmapVerified Require Import TrOffset.
From CvalueVerified Require Import
  CvalTypes IntSet IvalUnified CvalSpec CvalLattice CvalPointerArith CvalForwardBackward.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** CvalApi.v: Unified non-dependent CVALUE_CORE extraction API.              *)
(** Specializes small-cardinal threshold to Frama-C's default (8).            *)
(** Zero dependent casts, zero Obj.magic, zero assert false in OCaml.         *)
(** ========================================================================= *)

Definition sc_default : Z := default_small_cardinal.

Lemma sc_default_nonneg : 0 <= sc_default.
Proof. unfold sc_default, default_small_cardinal; lia. Qed.

(** ========================================================================= *)
(** Section 1: Unified Ival operations (43 operations)                        *)
(** ========================================================================= *)

Definition api_iv_bottom : ival := iv_bottom.
Definition api_iv_zero : ival := iv_zero.
Definition api_iv_one : ival := iv_one.
Definition api_iv_top : ival := iv_top.
Definition api_iv_inject_singleton (z : Z) : ival := iv_inject_singleton sc_default z.
Definition api_iv_inject_set (l : list Z) : ival := iv_inject_set sc_default l.
Definition api_iv_inject_range (mn mx : option Z) : ival := iv_inject_range sc_default mn mx.
Definition api_iv_inject_interval (mn mx : option Z) (r m : Z) : ival :=
  iv_inject_interval sc_default mn mx r m.
Definition api_iv_inject_float32 (fv : FvalSpec.fval 24 128) : ival := iv_inject_float32 fv.
Definition api_iv_inject_float64 (fv : FvalSpec.fval 53 1024) : ival := iv_inject_float64 fv.

Definition api_iv_is_bottom (v : ival) : bool := iv_is_bottom v.
Definition api_iv_is_zero (v : ival) : bool := iv_is_zero v.
Definition api_iv_is_int (v : ival) : bool := iv_is_int v.
Definition api_iv_is_float (v : ival) : bool := iv_is_float v.
Definition api_iv_contains_zero (v : ival) : bool := iv_contains_zero v.
Definition api_iv_contains_non_zero (v : ival) : bool := iv_contains_non_zero v.
Definition api_iv_cardinal_zero_or_one (v : ival) : bool := iv_cardinal_zero_or_one v.
Definition api_iv_project_small_set (v : ival) : option int_set := iv_project_small_set v.

Definition api_iv_is_included (v1 v2 : ival) : bool := IvalUnified.iv_is_included v1 v2.
Definition api_iv_join (v1 v2 : ival) : option ival := IvalUnified.iv_join sc_default v1 v2.
Definition api_iv_narrow (v1 v2 : ival) : ival := IvalUnified.iv_narrow sc_default v1 v2.
Definition api_iv_widen (hints : list Z) (v1 v2 : ival) : option ival :=
  IvalUnified.iv_widen sc_default hints v1 v2.

Definition api_iv_add_int (v1 v2 : ival) : ival := iv_add_int sc_default v1 v2.
Definition api_iv_sub_int (v1 v2 : ival) : ival := iv_sub_int sc_default v1 v2.
Definition api_iv_mul (v1 v2 : ival) : ival := iv_mul sc_default v1 v2.
Definition api_iv_div (v1 v2 : ival) : ival := iv_div sc_default v1 v2.
Definition api_iv_c_rem (v1 v2 : ival) : ival := iv_c_rem sc_default v1 v2.
Definition api_iv_cast_int_to_int (size : Z) (signed : bool) (v : ival) : ival :=
  iv_cast_int_to_int sc_default size signed v.
Definition api_iv_bitwise_and (v1 v2 : ival) : ival := iv_bitwise_and sc_default v1 v2.
Definition api_iv_bitwise_or (v1 v2 : ival) : ival := iv_bitwise_or sc_default v1 v2.
Definition api_iv_bitwise_xor (v1 v2 : ival) : ival := iv_bitwise_xor sc_default v1 v2.
Definition api_iv_bitwise_not (size : Z) (signed : bool) (v : ival) : ival :=
  iv_bitwise_not sc_default size signed v.
Definition api_iv_shift_left (v1 v2 : ival) : ival := iv_shift_left sc_default v1 v2.
Definition api_iv_shift_right (v1 v2 : ival) : ival := iv_shift_right sc_default v1 v2.
Definition api_iv_forward_comp_int (r : crel) (v1 v2 : ival) : ctruth :=
  iv_forward_comp_int r v1 v2.
Definition api_iv_backward_comp_int_left (r : crel) (v1 v2 : ival) : ival :=
  iv_backward_comp_int_left sc_default r v1 v2.
Definition api_iv_backward_mult_int_left (right result : ival) : cval_or_bottom (option ival) :=
  iv_backward_mult_int_left sc_default right result.

Definition api_iv_reinterpret_as_float (p : fprec) (iv : ival) : ival :=
  iv_reinterpret_as_float (fkind_of_fprec p) iv.
Definition api_iv_reinterpret_as_int (signed : bool) (size : Z) (iv : ival) : ival :=
  iv_reinterpret_as_int sc_default signed size iv.
Definition api_iv_cast_float_to_int (signed : bool) (size : Z) (iv : ival) : ival :=
  iv_cast_float_to_int sc_default signed size iv.
Definition api_iv_cast_int_to_float (p : fprec) (iv : ival) : ival :=
  iv_cast_int_to_float (fkind_of_fprec p) iv.
Definition api_iv_cast_float_to_int_inverse (p : fprec) (iv : ival) : option ival :=
  iv_cast_float_to_int_inverse p iv.
Definition api_iv_cast_int_to_float_inverse (p : fprec) (iv : ival) : option ival :=
  iv_cast_int_to_float_inverse sc_default p iv.

(** ========================================================================= *)
(** Section 2: Cvalue.V operations (48 operations)                            *)
(** ========================================================================= *)

(* Constructors (9) *)
Definition api_cv_bottom : cval := cv_bottom.
Definition api_cv_top : cval := cv_top.
Definition api_cv_top_int : cval := cv_top_int.
Definition api_cv_singleton_zero : cval := cv_singleton_zero.
Definition api_cv_inject_int (z : Z) : cval := cv_inject_int z.
Definition api_cv_inject_ival (iv : ival) : cval := cv_inject_ival iv.
Definition api_cv_inject_float32 (fv : FvalSpec.fval 24 128) : cval := cv_inject_float32 fv.
Definition api_cv_inject_float64 (fv : FvalSpec.fval 53 1024) : cval := cv_inject_float64 fv.
Definition api_cv_inject_ptr (b : base_id) (ofs : ival) : cval := cv_inject_ptr b ofs.

(* Predicates (7) *)
Definition api_cv_is_bottom (v : cval) : bool := cv_is_bottom v.
Definition api_cv_is_arithmetic (v : cval) : bool := cv_is_arithmetic v.
Definition api_cv_is_isotropic (v : cval) : bool := cv_is_isotropic v.
Definition api_cv_contains_zero (v : cval) : bool := cv_contains_zero v.
Definition api_cv_contains_non_zero (v : cval) : bool := cv_contains_non_zero v.
Definition api_cv_cardinal_zero_or_one (v : cval) : bool := cv_cardinal_zero_or_one v.
Definition api_cv_may_reach (b : base_id) (v : cval) : bool := cv_may_reach b v.

(* Base transforms (4) *)
Definition api_cv_topify_with_origin (org : origin) (v : cval) : cval :=
  cv_topify_with_origin org v.
Definition api_cv_filter_base (p : base_id -> bool) (v : cval) : cval :=
  cv_filter_base p v.
Definition api_cv_remove_escaping_locals (is_local : base_id -> bool) (v : cval) : cval :=
  cv_remove_escaping_locals is_local v.
Definition api_cv_replace_base (b_old b_new : base_id) (v : cval) : cval :=
  cv_replace_base b_old b_new v.

(* Lattice (4) *)
Definition api_cv_is_included (v1 v2 : cval) : bool := cv_is_included v1 v2.
Definition api_cv_join (v1 v2 : cval) : cval := cv_join sc_default v1 v2.
Definition api_cv_narrow (v1 v2 : cval) : cval := cv_narrow v1 v2.
Definition api_cv_widen (hints : list Z) (v1 v2 : cval) : cval := cv_widen sc_default hints v1 v2.

(* Offsetmap_lattice_with_isotropy.S bit-slice operations (5) *)
Definition api_cv_anisotropic_cast (size : Z) (v : cval) : cval := cv_anisotropic_cast size v.
Definition api_cv_extract_bits (le : bool) (start stop size : Z) (v : cval) : cval :=
  cv_extract_bits le start stop size v.
Definition api_cv_shift_bits (shift : Z) (v : cval) : cval := cv_shift_bits shift v.
Definition api_cv_merge_neutral_element : cval := cv_merge_neutral_element.
Definition api_cv_merge_distinct_bits (le : bool) (v1 v2 : cval) : cval :=
  cv_merge_distinct_bits le v1 v2.

(* Pointer/scalar arithmetic, bitwise, casts, comparisons, backward mult (19) *)
Definition api_cv_add_untyped (factor : Z) (v1 v2 : cval) : cval := cv_add_untyped factor v1 v2.
Definition api_cv_sub_untyped_pointwise (factor : Z) (v1 v2 : cval) : cval :=
  cv_sub_untyped_pointwise factor v1 v2.
Definition api_cv_cast_int_to_int (size : Z) (signed : bool) (v : cval) : cval :=
  cv_cast_int_to_int size signed v.
Definition api_cv_mul (v1 v2 : cval) : cval := cv_mul v1 v2.
Definition api_cv_div (v1 v2 : cval) : cval := cv_div v1 v2.
Definition api_cv_c_rem (v1 v2 : cval) : cval := cv_c_rem v1 v2.
Definition api_cv_shift_left (v1 v2 : cval) : cval := cv_shift_left v1 v2.
Definition api_cv_shift_right (v1 v2 : cval) : cval := cv_shift_right v1 v2.
Definition api_cv_bitwise_and (v1 v2 : cval) : cval := cv_bitwise_and v1 v2.
Definition api_cv_bitwise_or (v1 v2 : cval) : cval := cv_bitwise_or v1 v2.
Definition api_cv_bitwise_xor (v1 v2 : cval) : cval := cv_bitwise_xor v1 v2.
Definition api_cv_bitwise_not (v : cval) : cval := cv_bitwise_not v.
Definition api_cv_forward_comp_int (op : crel) (v1 v2 : cval) : ctruth :=
  cv_forward_comp_int op v1 v2.
Definition api_cv_backward_comp_int_left (op : crel) (v1 v2 : cval) : cval :=
  cv_backward_comp_int_left op v1 v2.
Definition api_cv_backward_comp_float32_left_true (op : crel) (v1 v2 : cval) : cval :=
  cv_backward_comp_float32_left_true op v1 v2.
Definition api_cv_backward_comp_float32_left_false (op : crel) (v1 v2 : cval) : cval :=
  cv_backward_comp_float32_left_false op v1 v2.
Definition api_cv_backward_comp_float64_left_true (op : crel) (v1 v2 : cval) : cval :=
  cv_backward_comp_float64_left_true op v1 v2.
Definition api_cv_backward_comp_float64_left_false (op : crel) (v1 v2 : cval) : cval :=
  cv_backward_comp_float64_left_false op v1 v2.
Definition api_cv_backward_mult_int_left (right result : cval) : cval_or_bottom (option cval) :=
  cv_backward_mult_int_left right result.

(** ========================================================================= *)
(** Section 3: Cvalue_forward & Cvalue_backward operations (15 operations)    *)
(** ========================================================================= *)

(* Alarm guards (6) *)
Definition api_assume_non_zero (v : cval) : atruth cval := assume_non_zero sc_default v.
Definition api_assume_bounded (lo hi : Z) (v : cval) : atruth cval :=
  assume_bounded sc_default lo hi v.
Definition api_assume_not_nan (p : fprec) (v : cval) : atruth cval := assume_not_nan p v.
Definition api_assume_pointer (v : cval) : atruth cval := assume_pointer sc_default v.
Definition api_assume_aligned (align : Z) (v : cval) : atruth cval :=
  assume_aligned sc_default align v.
Definition api_assume_comparable (env : base_env) (r : crel) (v1 v2 : cval)
  : atruth (cval * cval) :=
  assume_comparable env sc_default r v1 v2.

(* Forward evaluation (6) *)
Definition api_forward_unop (op : unop) (ty : ctype) (v : cval) : cval :=
  forward_unop sc_default op ty v.
Definition api_forward_binop_int (op : binop) (ik : ikind) (v1 v2 : cval) : cval :=
  forward_binop_int sc_default op ik v1 v2.
Definition api_forward_binop_float (p : fprec) (op : binop) (v1 v2 : cval) : cval :=
  forward_binop_float p op v1 v2.
Definition api_forward_cast (src dst : ctype) (v : cval) : cval :=
  forward_cast sc_default src dst v.
Definition api_rewrap_integer (ik : ikind) (v : cval) : cval :=
  rewrap_integer sc_default ik v.
Definition api_reinterpret (ty : ctype) (v : cval) : cval :=
  reinterpret sc_default ty v.

(* Backward evaluation (3) *)
Definition api_backward_unop (op : unop) (ty : ctype) (v res : cval) : option cval :=
  backward_unop sc_default op ty v res.
Definition api_backward_binop (op : binop) (ty : ctype) (v1 v2 res : cval)
  : option (cval * cval) :=
  backward_binop sc_default op ty v1 v2 res.
Definition api_backward_cast (src dst : ctype) (v res : cval) : option cval :=
  backward_cast sc_default src dst v res.

(** ========================================================================= *)
(** Top-level API soundness corollaries (audited in Extract.v)                *)
(** ========================================================================= *)

Theorem api_assume_non_zero_sound : forall v,
  wf_cval sc_default v ->
  atruth_sound (wf_cval sc_default) gamma_cval P_non_zero v (api_assume_non_zero v).
Proof. intros v Hwf. apply assume_non_zero_sound; [exact sc_default_nonneg | exact Hwf]. Qed.

Theorem api_assume_bounded_sound : forall lo hi v,
  wf_cval sc_default v ->
  atruth_sound (wf_cval sc_default) gamma_cval (P_bounded lo hi) v (api_assume_bounded lo hi v).
Proof. intros lo hi v Hwf. apply assume_bounded_sound; [exact sc_default_nonneg | exact Hwf]. Qed.

Theorem api_assume_comparable_sound : forall env r v1 v2,
  wf_cval sc_default v1 -> wf_cval sc_default v2 ->
  atruth_sound (wf_cval_pair sc_default) gamma_cval_pair
    (P_comparable env r) (v1, v2) (api_assume_comparable env r v1 v2).
Proof. intros env r v1 v2 H1 H2. apply assume_comparable_sound; [exact sc_default_nonneg | exact H1 | exact H2]. Qed.

Theorem api_forward_binop_int_sound : forall op ik v1 v2 z1 z2,
  wf_cval sc_default v1 -> wf_cval sc_default v2 ->
  1 <= ik.(ik_size) ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  eval_binop_int_cond op z1 z2 ->
  gamma_cval (api_forward_binop_int op ik v1 v2) (CCInt (eval_binop_int op ik z1 z2)).
Proof. intros. apply (forward_binop_int_sound_int sc_default); assumption. Qed.

Theorem api_reinterpret_sound_f32 : forall v z,
  wf_cval sc_default v ->
  gamma_cval v (CCInt z) ->
  gamma_cval (api_reinterpret (CTFloat Single) v)
             (CCFloat32 (flt32_of_bits (IvalSpec.z_cast 32 false z))).
Proof. intros. apply (reinterpret_sound_int_to_f32 sc_default); assumption. Qed.

Theorem api_backward_binop_sound_int : forall op ik v1 v2 res z1 z2,
  wf_cval sc_default v1 -> wf_cval sc_default v2 -> wf_cval sc_default res ->
  1 <= ik.(ik_size) ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  (op = BShiftlt -> 0 <= z2 < ik.(ik_size)) ->
  gamma_cval res (CCInt (eval_binop_int op ik z1 z2)) ->
  exists v1' v2',
    api_backward_binop op (CTInt ik) v1 v2 res = Some (v1', v2') /\
    gamma_cval v1' (CCInt z1) /\ gamma_cval v2' (CCInt z2).
Proof. intros. apply (backward_binop_sound_int sc_default); try exact sc_default_nonneg; assumption. Qed.

Theorem api_backward_cast_sound_f32_to_int : forall ik v res f z,
  0 < ik.(ik_size) ->
  wf_cval sc_default v -> wf_cval sc_default res ->
  gamma_cval v (CCFloat32 f) ->
  flt_trunc_to_Z 24 128 f = Some z ->
  FvalCast.min_int ik.(ik_signed) ik.(ik_size) <= z <= FvalCast.max_int ik.(ik_signed) ik.(ik_size) ->
  gamma_cval res (CCInt z) ->
  exists v', api_backward_cast (CTFloat Single) (CTInt ik) v res = Some v' /\ gamma_cval v' (CCFloat32 f).
Proof. intros. eapply (backward_cast_sound_f32_to_int sc_default); try exact sc_default_nonneg; eassumption. Qed.

Theorem api_backward_cast_sound_int_to_f32 : forall ik v res z,
  wf_cval sc_default v -> wf_cval sc_default res ->
  gamma_cval v (CCInt z) ->
  gamma_cval res (CCFloat32 (flt_of_Z 24 128 IvalUnified.f32_prec_gt_1 IvalUnified.f32_prec_lt_emax mode_NE z)) ->
  exists v', api_backward_cast (CTInt ik) (CTFloat Single) v res = Some v' /\ gamma_cval v' (CCInt z).
Proof. intros. apply (backward_cast_sound_int_to_f32 sc_default); try exact sc_default_nonneg; assumption. Qed.

Theorem api_iv_bottom_sound : forall c, ~ gamma_ival api_iv_bottom c.
Proof. exact iv_bottom_sound. Qed.

Theorem api_cv_bottom_sound : forall c, ~ gamma_cval api_cv_bottom c.
Proof. exact cv_bottom_sound. Qed.

Theorem api_cv_inject_int_sound : forall z x,
  gamma_cval (api_cv_inject_int z) (CCInt x) <-> x = z.
Proof. exact cv_inject_int_sound. Qed.

Theorem api_cv_inject_float64_sound : forall fv f,
  gamma_cval (api_cv_inject_float64 fv) (CCFloat64 f) <-> FvalSpec.gamma fv f.
Proof. exact cv_inject_float64_sound. Qed.

Theorem api_cv_is_bottom_sound : forall v,
  api_cv_is_bottom v = true -> forall c, ~ gamma_cval v c.
Proof. exact cv_is_bottom_sound. Qed.

Theorem api_cv_is_arithmetic_sound : forall v,
  api_cv_is_arithmetic v = true ->
  (forall b ofs, ~ gamma_cval v (CCPtr b ofs)) /\
  (forall bs, ~ gamma_cval v (CCGarbled bs)).
Proof. exact cv_is_arithmetic_sound. Qed.

Theorem api_cv_is_isotropic_spec : forall v,
  api_cv_is_isotropic v = true ->
  (exists bs org, v = CVTop bs org) \/
  v = cv_bottom \/
  (forall c, gamma_cval v c ->
     c = CCInt 0 \/ c = CCFloat32 (flt_pos_zero 24 128) \/ c = CCFloat64 (flt_pos_zero 53 1024)).
Proof. exact cv_is_isotropic_spec. Qed.

Theorem api_cv_contains_non_zero_sound_int : forall sc v z,
  wf_cval sc v ->
  gamma_cval v (CCInt z) -> z <> 0 -> api_cv_contains_non_zero v = true.
Proof. exact cv_contains_non_zero_sound_int. Qed.

Theorem api_cv_contains_non_zero_sound_ptr : forall v b ofs,
  gamma_cval v (CCPtr b ofs) -> api_cv_contains_non_zero v = true.
Proof. exact cv_contains_non_zero_sound_ptr. Qed.

Theorem api_cv_merge_neutral_element_neutral_l : forall le v,
  cv_merge_distinct_bits le api_cv_merge_neutral_element v = v.
Proof. exact cv_merge_distinct_bits_neutral_l. Qed.

Theorem api_assume_pointer_sound : forall v,
  wf_cval sc_default v ->
  atruth_sound (wf_cval sc_default) gamma_cval P_pointer v (api_assume_pointer v).
Proof. intros v Hwf. apply assume_pointer_sound; exact Hwf. Qed.
