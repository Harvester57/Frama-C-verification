(** * WpQedApi: Flat OCaml-Extraction API for [WpQed_core]

    Exposes 152 pure OCaml-friendly operations (115 verified + 37 [_upstream]
    differential models) across all five core modules:
    - [QedCore]   (23 ops: 20 verified,  3 upstream)
    - [WpArith]   (18 ops: 16 verified,  2 upstream)
    - [WpBitwise] (38 ops: 31 verified,  7 upstream)
    - [WpFloat]   (30 ops: 22 verified,  8 upstream; Z IEEE-754 bit patterns)
    - [WpMemory]  (43 ops: 26 verified, 17 upstream; Typed / Typed+ref / Typed+cast)

    Every exported operation operates strictly on [Z], [bool], [option], [list],
    and small algebraic datatypes, with zero [Prop], zero [R], and zero CompCert
    types in the extracted OCaml interface. *)

From Stdlib Require Import ZArith Bool List Lia.
From Flocq Require Import IEEE754.BinarySingleNaN.
From WpQedVerified Require Import
  QedCore WpArith WpBitwise WpFloat WpMemory.

Open Scope Z_scope.

(** Documented operation counts (115 verified + 37 upstream = 152 total). *)
Definition wp_qed_verified_op_count : Z := 115.
Definition wp_qed_upstream_op_count : Z := 37.
Definition wp_qed_total_op_count : Z :=
  wp_qed_verified_op_count + wp_qed_upstream_op_count.

(** ========================================================================= *)
(** Section 1: QedCore API (23 ops: 20 verified, 3 upstream)                  *)
(** ========================================================================= *)

Definition api_qed_not (p : qbool) : qbool :=
  qed_not p.

Definition api_qed_and (p q : qbool) : qbool :=
  qed_and p q.

Definition api_qed_or (p q : qbool) : qbool :=
  qed_or p q.

Definition api_qed_imply (p q : qbool) : qbool :=
  qed_imply p q.

Definition api_qed_if (c p q : qbool) : qbool :=
  qed_if c p q.

Definition api_qed_consequence (h p : qbool) : qbool :=
  qed_consequence h p.

Definition api_qed_consequence_upstream (h p : qbool) : qbool :=
  qed_consequence_upstream h p.

Definition api_qed_add (a b : qint) : qint :=
  qed_add a b.

Definition api_qed_sub (a b : qint) : qint :=
  qed_sub a b.

Definition api_qed_mul (a b : qint) : qint :=
  qed_mul a b.

Definition api_qed_times (k : Z) (a : qint) : qint :=
  qed_times k a.

Definition api_qed_div (a b : qint) : qint :=
  qed_div a b.

Definition api_qed_mod (a b : qint) : qint :=
  qed_mod a b.

Definition api_qed_gcd_cong_eq (g k0 : Z) (x : qint) : qbool :=
  qed_gcd_cong_eq g k0 x.

Definition api_qed_gcd_cong_lt (g k0 : Z) (x : qint) : qbool :=
  qed_gcd_cong_lt g k0 x.

Definition api_qed_ratio_max_le (c : Z) (a : qint) (k b : Z) : qbool :=
  qed_ratio_max_le c a k b.

Definition api_qed_ratio_min_le (c : Z) (a : qint) (k b : Z) : qbool :=
  qed_ratio_min_le c a k b.

Definition api_qed_aget (m : qarr) (k : qint) : qint :=
  qed_aget m k.

Definition api_qed_aset (m : qarr) (k v : qint) : qarr :=
  qed_aset m k v.

Definition api_qed_eq_acst_aset (m : qarr) (k v v0 : qint) : qbool :=
  qed_eq_acst_aset m k v v0.

Definition api_qed_eq_acst_aset_upstream (m : qarr) (k v v0 : qint) : qbool :=
  qed_eq_acst_aset_upstream m k v v0.

Definition api_qed_subst_arr (x : Z) (s : qint) (m : qarr) : qarr :=
  qed_subst_arr x s m.

Definition api_qed_subst_arr_upstream (x : Z) (s : qint) (m : qarr) : qarr :=
  qed_subst_arr_upstream x s m.

(** ========================================================================= *)
(** Section 2: WpArith API (18 ops: 16 verified, 2 upstream)                  *)
(** ========================================================================= *)

Definition api_cint_min (iota : cint) : Z :=
  cint_min iota.

Definition api_cint_max (iota : cint) : Z :=
  cint_max iota.

Definition api_is_cint (iota : cint) (x : Z) : bool :=
  is_cint_b iota x.

Definition api_to_cint (iota : cint) (x : Z) : Z :=
  to_cint iota x.

Definition api_simplify_range_comp (iota iota' : cint) (x : Z) : Z :=
  simplify_range_comp iota iota' x.

Definition api_simplify_f_to_bounds (iota : cint) (lo hi x : Z) : Z :=
  simplify_f_to_bounds iota lo hi x.

Definition api_simplify_leq_lo (iota : cint) (x y : Z) : option bool :=
  simplify_leq_lo iota x y.

Definition api_simplify_leq_hi (iota : cint) (x y : Z) : option bool :=
  simplify_leq_hi iota x y.

Definition api_simplify_is_cint_bounds (iota : cint) (lo hi : Z) : option bool :=
  simplify_is_cint_bounds iota lo hi.

Definition api_cint_downcast (warn_unsigned : bool) (iota : cint) (x : Z) : Z :=
  cint_downcast warn_unsigned iota x.

Definition api_cint_downcast_upstream (warn_unsigned : bool) (iota : cint) (x : Z) : Z :=
  cint_downcast_upstream warn_unsigned iota x.

Definition api_cint_overflow (warn_flag : bool) (iota : cint) (x : Z) : Z :=
  cint_overflow warn_flag iota x.

Definition api_cint_cdiv (a b : Z) : Z :=
  cint_cdiv a b.

Definition api_cint_cmod (a b : Z) : Z :=
  cint_cmod a b.

Definition api_cmath_iabs (x : Z) : Z :=
  cmath_iabs x.

Definition api_cmath_pow_simp (a_pos_known : bool) (a e : Z) : option Z :=
  cmath_pow_simp_opt a_pos_known a e.

Definition api_cmath_pow_simp_upstream (a e : Z) : option Z :=
  cmath_pow_simp_upstream a e.

Definition api_cmath_pow_simp_q {A : Type}
  (a_pos_known : bool) (one_val base_val : A) (e_num e_den : Z) : option A :=
  cmath_pow_simp_q a_pos_known one_val base_val e_num e_den.

(** ========================================================================= *)
(** Section 3: WpBitwise API (38 ops: 31 verified, 7 upstream)                *)
(** ========================================================================= *)

Definition api_z_lnot (x : Z) : Z :=
  z_lnot x.

Definition api_z_land (x y : Z) : Z :=
  z_land x y.

Definition api_z_lor (x y : Z) : Z :=
  z_lor x y.

Definition api_z_lxor (x y : Z) : Z :=
  z_lxor x y.

Definition api_to_uint (n x : Z) : Z :=
  to_uint n x.

Definition api_is_uint (n x : Z) : bool :=
  is_uint_b n x.

Definition api_smp_cmp_with_lsl (sa : sign_val) (p q : Z) : option bool :=
  smp_cmp_with_lsl sa p q.

Definition api_smp_cmp_with_lsl_upstream (sa : sign_val) (p q : Z) : option bool :=
  smp_cmp_with_lsl_upstream sa p q.

Definition api_smp_bitk_lsr (k n : Z) : option Z :=
  smp_bitk_lsr k n.

Definition api_smp_bitk_lsr_upstream (k n : Z) : option Z :=
  smp_bitk_lsr_upstream k n.

Definition api_smp_bitk_lsl (k n : Z) : option (option Z) :=
  smp_bitk_lsl k n.

Definition api_smp_bitk_lsl_upstream (k n : Z) : option (option Z) :=
  smp_bitk_lsl_upstream k n.

Definition api_smp_bitk_power2 (exp k : Z) : option bool :=
  smp_bitk_power2 exp k.

Definition api_smp_bitk_power2_upstream (exp k : Z) : option bool :=
  smp_bitk_power2_upstream exp k.

Definition api_smp_eq_with_lsl_cst (se : sign_val) (a1 b1 : Z) : option bool :=
  smp_eq_with_lsl_cst se a1 b1.

Definition api_smp_eq_with_lsl_cst_upstream (se : sign_val) (a1 b1 : Z) : option bool :=
  smp_eq_with_lsl_cst_upstream se a1 b1.

Definition api_smp_shift_lsl (c1 c2 : Z) : option Z :=
  smp_shift_lsl_safe c1 c2.

Definition api_smp_shift_lsr (c1 c2 : Z) : option Z :=
  smp_shift_lsr_safe c1 c2.

Definition api_smp_shift_lsl_upstream (c1 c2 : Z) : shift_eval_res :=
  smp_shift_lsl_upstream c1 c2.

Definition api_smp_eq_with_land_mask (a2 b1 : Z) : option bool :=
  smp_eq_with_land_mask a2 b1.

Definition api_smp_leq_with_land (a1 b : Z) : bool :=
  smp_leq_with_land a1 b.

Definition api_smp_leq_with_lsr_lo (x a p : Z) : bool :=
  smp_leq_with_lsr_lo x a p.

Definition api_smp_leq_with_lsr_hi (a y p : Z) : bool :=
  smp_leq_with_lsr_hi a y p.

Definition api_smp_eq_with_lsr (e b1 a2 : Z) : bool :=
  smp_eq_with_lsr e b1 a2.

Definition api_to_uint_land (n x y : Z) : Z :=
  to_uint_land_rewrite n x y.

Definition api_to_uint_lor (n x y : Z) : Z :=
  to_uint_lor_rewrite n x y.

Definition api_to_uint_lnot (n x : Z) : Z :=
  to_uint_lnot_rewrite n x.

Definition api_is_uint_lor (n x y : Z) : bool :=
  is_uint_lor_rewrite n x y.

Definition api_tac_bitrange_land_leq (es : list Z) (n : Z) : bool :=
  tac_bitrange_land_leq es n.

Definition api_tac_bitrange_land_leq_upstream (es : list Z) (n : Z) : bool :=
  tac_bitrange_land_leq_upstream es n.

Definition api_mask_lnot (m : bw_mask) : bw_mask :=
  mask_lnot m.

Definition api_mask_land (m1 m2 : bw_mask) : bw_mask :=
  mask_land m1 m2.

Definition api_mask_lor (m1 m2 : bw_mask) : bw_mask :=
  mask_lor m1 m2.

Definition api_mask_lxor (m1 m2 : bw_mask) : bw_mask :=
  mask_lxor m1 m2.

Definition api_mask_to_uint (n : Z) (m : bw_mask) : bw_mask :=
  mask_to_uint n m.

Definition api_mask_bittest (m : bw_mask) (k : Z) : option bool :=
  mask_bittest m k.

Definition api_smp_cmp_with_lsl_dispatch (inp : lsl_cmp_input) : lsl_cmp_action :=
  smp_cmp_with_lsl_dispatch inp.

Definition api_smp_bitk_dispatch
  (k_nonneg : bool) (k_const : option Z) (h : bitk_head) : bitk_action :=
  smp_bitk_dispatch k_nonneg k_const h.

(** ========================================================================= *)
(** Section 4: WpFloat API (30 ops: 22 verified, 8 upstream)                  *)
(** IEEE-754 binary32/binary64 values are exchanged as exact Z bit patterns   *)
(** via [f32_of_bits]/[bits_of_f32] and [f64_of_bits]/[bits_of_f64].          *)
(** ========================================================================= *)

Definition api_f32_is_finite (b : Z) : bool :=
  f32_is_finite (f32_of_bits b).

Definition api_f32_is_nan (b : Z) : bool :=
  f32_is_nan (f32_of_bits b).

Definition api_f32_is_inf (b : Z) : bool :=
  f32_is_inf (f32_of_bits b).

Definition api_f32_is_neg_zero (b : Z) : bool :=
  f32_is_neg_zero (f32_of_bits b).

Definition api_f32_feq (a b : Z) : bool :=
  f32_feq (f32_of_bits a) (f32_of_bits b).

Definition api_f32_neg (a : Z) : Z :=
  bits_of_f32 (cfloat_f32_neg (f32_of_bits a)).

Definition api_f32_add (a b : Z) : Z :=
  bits_of_f32 (cfloat_f32_add (f32_of_bits a) (f32_of_bits b)).

Definition api_f32_sub (a b : Z) : Z :=
  bits_of_f32 (cfloat_f32_sub (f32_of_bits a) (f32_of_bits b)).

Definition api_f32_mul (a b : Z) : Z :=
  bits_of_f32 (cfloat_f32_mul (f32_of_bits a) (f32_of_bits b)).

Definition api_f32_div (a b : Z) : Z :=
  bits_of_f32 (cfloat_f32_div (f32_of_bits a) (f32_of_bits b)).

Definition api_f32_fold_upstream (a : Z) : Z :=
  bits_of_f32 (cfloat_f32_fold_upstream (f32_of_bits a)).

Definition api_f32_round_of_real (a : Z) : option Z :=
  match cfloat_round_of_real_f32 (f32_of_bits a) with
  | Some r => Some (bits_of_f32 r)
  | None => None
  end.

Definition api_f32_round_of_real_upstream (a : Z) : Z :=
  bits_of_f32 (cfloat_round_of_real_f32_upstream (f32_of_bits a)).

Definition api_f32_of_Z_rne (z : Z) : Z :=
  bits_of_f32 (cfloat_of_Z_mode mode_NE z).

Definition api_f32_of_Z_rtz (z : Z) : Z :=
  bits_of_f32 (cfloat_of_Z_mode mode_ZR z).

Definition api_f32_of_Z_rtn (z : Z) : Z :=
  bits_of_f32 (cfloat_of_Z_mode mode_DN z).

Definition api_f32_of_Z_rtp (z : Z) : Z :=
  bits_of_f32 (cfloat_of_Z_mode mode_UP z).

Definition api_f32_mlw_overflow_upstream (z : Z) : bool :=
  cfloat_mlw_overflow_upstream z.

Definition api_f32_mlw_rtz_upstream (z : Z) : Z :=
  bits_of_f32 (cfloat_mlw_rtz_upstream z).

Definition api_f32_sign (a : Z) : option fsign :=
  cfloat_sign_f32 (f32_of_bits a).

Definition api_f32_sign_upstream (a : Z) : fsign :=
  cfloat_sign_f32_upstream (f32_of_bits a).

Definition api_f32_to_bool (a : Z) : bool :=
  cfloat_f32_to_bool (f32_of_bits a).

Definition api_f32_to_bool_upstream (a : Z) : bool :=
  cfloat_f32_to_bool_struct_upstream (f32_of_bits a).

Definition api_f32_to_f64 (a : Z) : Z :=
  bits_of_f64 (cfloat_f32_to_f64 (f32_of_bits a)).

Definition api_f64_to_f32 (a : Z) : Z :=
  bits_of_f32 (cfloat_f64_to_f32 (f64_of_bits a)).

Definition api_z_to_f32_single (z : Z) : Z :=
  bits_of_f32 (cfloat_z_to_f32_single z).

Definition api_z_to_f32_double_upstream (z : Z) : Z :=
  bits_of_f32 (cfloat_z_to_f32_double_upstream z).

Definition api_membytes_f32_of_int (i : Z) : option Z :=
  match membytes_f32_of_int i with
  | Some r => Some (bits_of_f32 r)
  | None => None
  end.

Definition api_membytes_int_of_f32 (a : Z) : Z :=
  membytes_int_of_f32 (f32_of_bits a).

Definition api_membytes_codec_upstream (i : Z) : Z :=
  bits_of_f32 (membytes_codec_upstream i).

(** ========================================================================= *)
(** Section 5: WpMemory API (43 ops: 26 verified, 17 upstream)                *)
(** ========================================================================= *)

Definition api_addr_shift (p : wp_addr) (k : Z) : wp_addr :=
  addr_shift p k.

Definition api_r_eq_shift (p q : wp_addr) : bool :=
  r_eq_shift p q.

Definition api_valid_rd (alloc_sz : Z) (p : wp_addr) (n : Z) : bool :=
  valid_rd (fun b => if Z.eqb b 0 then 0 else alloc_sz) p n.

Definition api_valid_rw (alloc_sz : Z) (p : wp_addr) (n : Z) : bool :=
  valid_rw (fun b => if Z.eqb b 0 then 0 else alloc_sz) p n.

Definition api_valid_obj (alloc_sz : Z) (p : wp_addr) (n : Z) : bool :=
  valid_obj (fun b => if Z.eqb b 0 then 0 else alloc_sz) p n.

Definition api_valid_obj_upstream (alloc_sz : Z) (p : wp_addr) (n : Z) : bool :=
  valid_obj_upstream (fun b => if Z.eqb b 0 then 0 else alloc_sz) p n.

Definition api_r_invalid (alloc_sz : Z) (p : wp_addr) (n : Z) : bool :=
  r_invalid (fun b => if Z.eqb b 0 then 0 else alloc_sz) p n.

Definition api_r_separated (p : wp_addr) (a : Z) (q : wp_addr) (b : Z) : bool :=
  r_separated p a q b.

Definition api_r_included (p : wp_addr) (a : Z) (q : wp_addr) (b : Z) : bool :=
  r_included p a q b.

Definition api_memaddr_range (p : wp_addr) (elem_sz : Z) (lo hi : range_bound) : addr_range :=
  memaddr_range_of_rseg p elem_sz lo hi.

Definition api_memaddr_range_upstream (p : wp_addr) (elem_sz : Z) (lo hi : range_bound) : addr_range :=
  memaddr_range_upstream p elem_sz lo hi.

Definition api_range_included (r1 r2 : addr_range) : bool :=
  range_included r1 r2.

Definition api_memvar_included_delta_upstream (r1 r2 : addr_range) : bool :=
  memvar_included_delta_upstream r1 r2.

Definition api_addr_of_int_trunc (ptr_bits v : Z) : wp_addr :=
  addr_of_int_trunc ptr_bits v.

Definition api_int_of_addr_trunc (ptr_bits : Z) (p : wp_addr) : Z :=
  int_of_addr_trunc ptr_bits p.

Definition api_int_of_addr_upstream (v : Z) : Z :=
  int_of_addr_upstream v.

Definition api_chunk_rank (c : chunk_kind) : Z :=
  chunk_rank c.

Definition api_chunk_rank_upstream (c : chunk_kind) : Z :=
  chunk_rank_upstream c.

Definition api_memloader_2d_get (m : typed_mem) (base_p : wp_addr) (rows cols k1 k2 : Z) : option Z :=
  memloader_2d_get m base_p rows cols k1 k2.

Definition api_memloader_2d_get_rev_upstream (m : typed_mem) (base_p : wp_addr) (rows cols k1 k2 : Z) : option Z :=
  memloader_2d_get_rev_upstream m base_p rows cols k1 k2.

Definition api_memloader_oob_get_upstream (m : typed_mem) (base_p : wp_addr) (rows cols k1 k2 : Z) : Z :=
  memloader_oob_get_upstream m base_p rows cols k1 k2.

Definition api_layout_fits (dst src : list field_layout) : bool :=
  layout_fits dst src.

Definition api_layout_fits_upstream (dst src : list field_layout) : bool :=
  layout_fits_upstream dst src.

Definition api_layout_fits_typed (dst_bytes src_bytes : Z) (dst src : list typed_field) : bool :=
  layout_fits_typed dst_bytes src_bytes dst src.

Definition api_layout_fits_typed_upstream (dst_bytes src_bytes : Z) (dst src : list typed_field) : bool :=
  layout_fits_typed_upstream dst_bytes src_bytes dst src.

Definition api_cstring_char_val (signed_char : bool) (byte : Z) : Z :=
  cstring_char_val signed_char byte.

Definition api_cstring_char_val_upstream (byte : Z) : Z :=
  cstring_char_val_upstream byte.

Definition api_refusage_param (u : var_usage) : var_usage :=
  refusage_param u.

Definition api_refusage_param_upstream (u : var_usage) : var_usage :=
  refusage_param_upstream u.

Definition api_memvar_range_check_2d (n m k lo hi : Z) : bool :=
  memvar_range_check_2d n m k lo hi.

Definition api_memvar_range_check_2d_upstream (n m k lo hi : Z) : bool :=
  memvar_range_check_2d_upstream n m k lo hi.

Definition api_memvar_loc_lt (same_var : bool) (o1 o2 : Z) : cmp_res :=
  memvar_loc_lt same_var o1 o2.

Definition api_memvar_loc_lt_upstream (same_var : bool) (o1 o2 : Z) : cmp_res :=
  memvar_loc_lt_upstream same_var o1 o2.

Definition api_memvar_loc_eq_nullable
  (nullable1 nullable2 same_var is_null1 is_null2 : bool) : cmp_res :=
  memvar_loc_eq_nullable nullable1 nullable2 same_var is_null1 is_null2.

Definition api_memvar_loc_eq_nullable_upstream
  (nullable1 nullable2 same_var is_null1 is_null2 : bool) : cmp_res :=
  memvar_loc_eq_nullable_upstream nullable1 nullable2 same_var is_null1 is_null2.

Definition api_memvar_cref_init (sinit_p : bool) : bool :=
  memvar_cref_initialized sinit_p.

Definition api_memvar_cref_init_upstream (sinit_p : bool) : bool :=
  memvar_cref_initialized_upstream sinit_p.

Definition api_memvar_valid_base (is_const for_write allocated : bool) : bool :=
  memvar_valid_base is_const for_write allocated.

Definition api_memvar_valid_base_upstream (is_glob is_const for_write allocated : bool) : bool :=
  memvar_valid_base_upstream is_glob is_const for_write allocated.

Definition api_typed_cast_sound (src_chunk dst_chunk : chunk_kind) : bool :=
  typed_cast_sound src_chunk dst_chunk.

Definition api_typed_cast_unsafe_upstream
  (write_chunk read_chunk : chunk_kind) (init_val new_val : Z) : Z :=
  typed_cast_unsafe_read_after_write_upstream
    write_chunk read_chunk (fun _ _ => init_val) (mk_addr 1 0) new_val.

Definition api_byte_heap_u32_to_s32 (v : Z) : Z :=
  let p := mk_addr 1 0 in
  bh_read_s32_le (bh_write_u32_le (fun _ => 0) p v) p.

Definition api_memvar_loc_compare
  (op : memvar_cmp_op) (k1 k2 : memvar_loc_kind) (same_var : bool)
  (o1 o2 : option Z) : memvar_cmp_action :=
  memvar_loc_compare op k1 k2 same_var o1 o2.

(** ========================================================================= *)
(** Section 6: API Boundary Sanity Theorems (4 closed, 1 Flocq-backed)        *)
(** ========================================================================= *)

Theorem api_op_counts_consistent :
  wp_qed_verified_op_count = 115 /\
  wp_qed_upstream_op_count = 37 /\
  wp_qed_total_op_count = 152.
Proof.
  repeat split; reflexivity.
Qed.

Theorem api_cint_downcast_bool_vs_upstream :
  api_cint_downcast true CBool 2 = 1 /\
  api_cint_downcast_upstream true CBool 2 = 2.
Proof.
  split; reflexivity.
Qed.

Theorem api_f32_neg_zero_preserved :
  api_f32_is_neg_zero (api_f32_neg 0) = true /\
  api_f32_is_neg_zero (api_f32_fold_upstream (api_f32_neg 0)) = false.
Proof.
  split; vm_compute; reflexivity.
Qed.

Theorem api_typed_cast_u32_s32_diverges :
  api_typed_cast_sound CM_U32 CM_S32 = false /\
  api_typed_cast_unsafe_upstream CM_U32 CM_S32 0 42 = 0 /\
  api_byte_heap_u32_to_s32 42 = 42.
Proof.
  repeat split; reflexivity.
Qed.

Theorem api_memvar_const_local_vs_upstream :
  api_memvar_valid_base true true true = false /\
  api_memvar_valid_base_upstream false true true true = true.
Proof.
  split; reflexivity.
Qed.
