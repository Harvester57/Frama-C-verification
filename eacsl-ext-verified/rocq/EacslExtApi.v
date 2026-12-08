(** * EacslExtApi: Flat Extractable Interface for EacslExt_core

    Exposes 70 flat operations (42 verified + 28 [_upstream] defect models)
    over [Z], [bool], [nat], [list], and [option] for native OCaml extraction
    with [Zarith_shim]. Every theorem in this module is closed under the
    global context. *)

From Stdlib Require Import ZArith Bool List Lia PeanoNat.
From EacslExtVerified Require Import
  EacslExtContract EacslExtLogic EacslExtTracking EacslExtBittree.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Encoding helpers for flat OCaml extraction                                *)
(* ========================================================================= *)

Definition ty_of_z (z : Z) : c_arith_ty :=
  if Z.eqb z 0 then TyU32
  else if Z.eqb z 1 then TyI32
  else if Z.eqb z 2 then TyI64
  else TyGmp.

Definition z_of_ty (t : c_arith_ty) : Z :=
  match t with
  | TyU32 => 0
  | TyI32 => 1
  | TyI64 => 2
  | TyGmp => 3
  end.

Definition inv_op_of_z (z : Z) : inv_op :=
  if Z.eqb z 0 then InvAdd
  else if Z.eqb z 1 then InvSub
  else InvDiv.

Definition z_of_eval_res (r : eval_res) : Z :=
  match r with
  | RTrue => 1
  | RFalse => 0
  | RRteDiv0 => -1
  end.

Definition z_of_rte_outcome (r : rte_outcome) : Z :=
  match r with
  | RtePass => 0
  | RteCleanAbort => 1
  | RteRawUb => 2
  end.

Definition z_of_lterm (t : lterm) : Z :=
  match t with
  | LTConst _ => 0
  | LTNumof _ _ => 1
  | LTSum _ _ => 2
  | LTCall _ => 3
  end.

Definition lterm_of_z (tag lo hi : Z) : lterm :=
  if Z.eqb tag 0 then LTConst lo
  else if Z.eqb tag 1 then LTNumof lo hi
  else if Z.eqb tag 2 then LTSum lo hi
  else LTCall (Z.to_nat lo).

Fixpoint build_trie (blks : list (Z * Z * bool * bool * list bool)) : pt_tree :=
  match blks with
  | [] => PTEmpty
  | (addr, sz, ro, fr, bits) :: tl =>
    pt_insert (build_trie tl) (mk_bt_block addr sz ro fr bits)
  end.

Definition build_bt_state
    (blks : list (Z * Z * bool * bool * list bool))
    (sls : list (Z * Z * bool * bool * bool)) : bt_state :=
  mk_bt_state
    (build_trie blks)
    (map (fun '(a, s, w, f, i) => mk_safe_loc a s w f i) sls).

(* ========================================================================= *)
(* Section 1: Contracts, \at labels, Exit_points, Injector (18 ops)          *)
(* ========================================================================= *)

Definition api_contract_get_assumes (bs : list bool) (idx : nat) : bool :=
  contract_get_assumes bs idx.

Definition api_contract_set_assumes (bs : list bool) (idx : nat) (v : bool) : list bool :=
  contract_set_assumes bs idx v.

Definition api_partial_count_behaviors (bs : list bool) (clause : list nat) : Z :=
  partial_count_behaviors bs clause.

Definition api_partial_count_behaviors_upstream (bs : list bool) (clause : list nat) : Z :=
  partial_count_behaviors_upstream bs clause.

Definition api_check_complete (bs : list bool) (clause : list nat) : bool :=
  check_complete bs clause.

Definition api_check_disjoint (bs : list bool) (clause : list nat) : bool :=
  check_disjoint bs clause.

Definition api_eval_contract_pre
    (def_req : bool) (bhvs : list (bool * bool * bool))
    (cc dc : list (list nat)) : bool :=
  eval_contract_pre def_req
    (map (fun '(a, r, e) => mk_behavior_eval a r e) bhvs) cc dc.

Definition api_eval_contract_post
    (def_ens : bool) (bhvs : list (bool * bool * bool)) : bool :=
  eval_contract_post def_ens
    (map (fun '(a, r, e) => mk_behavior_eval a r e) bhvs).

Definition api_at_eval
    (tbl : list (nat * nat * bool)) (occ syn : nat) (post : bool) : bool :=
  at_eval_verified
    (map (fun '(o, s, p) => mk_at_entry o s p) tbl) occ syn post.

Definition api_at_eval_upstream
    (tbl : list (nat * nat * bool)) (occ syn : nat) (post : bool) : bool :=
  at_eval_upstream
    (map (fun '(o, s, p) => mk_at_entry o s p) tbl) occ syn post.

Definition api_at_multivar_ok (m n : Z) : bool :=
  at_multivar_roundtrip_ok at_flat_index at_flat_index m n.

Definition api_at_multivar_ok_upstream (m n : Z) : bool :=
  at_multivar_roundtrip_ok at_flat_write_upstream at_flat_index m n.

Definition api_at_gmp_old (steps : list (nat * Z)) : list Z :=
  gmp_old_verified steps.

Definition api_at_gmp_old_upstream (steps : list (nat * Z)) : list Z :=
  gmp_old_upstream steps.

Definition api_continue_delete_vars (sw_ls loop_ls : list nat) : list nat :=
  continue_delete_vars [FSwitch sw_ls; FLoop loop_ls].

Definition api_continue_delete_vars_upstream (sw_ls loop_ls : list nat) : list nat :=
  continue_delete_vars_upstream [FSwitch sw_ls; FLoop loop_ls].

Definition api_call_init (lv_init : bool) : bool * bool :=
  call_init_verified lv_init.

Definition api_call_init_upstream (lv_init : bool) : bool * bool :=
  call_init_upstream lv_init.

(* ========================================================================= *)
(* Section 2: Logic functions, Inductive, Normalizer, Arrays, Interlang (14) *)
(* ========================================================================= *)

Definition api_logic_fn_eval
    (t1 lo1 hi1 t2 lo2 hi2 x k bound : Z) : bool :=
  eval_pred_add_lt
    (logic_fn_body_ty_verified (ty_of_z t1) lo1 hi1 (ty_of_z t2) lo2 hi2 k)
    x k bound.

Definition api_logic_fn_eval_upstream
    (t1 lo1 hi1 t2 lo2 hi2 x k bound : Z) : bool :=
  eval_pred_add_lt
    (logic_fn_body_ty_upstream (ty_of_z t1) lo1 hi1 (ty_of_z t2) lo2 hi2 k)
    x k bound.

Definition api_inductive_invert (op formal c : Z) : option Z :=
  mode_invert_complete_verified (inv_op_of_z op) formal c.

Definition api_inductive_invert_upstream (op formal c : Z) : option Z :=
  mode_invert_complete_upstream (inv_op_of_z op) formal c.

Definition api_half_odd_spec (n : Z) : bool :=
  spec_half_odd_b n.

Definition api_half_odd_upstream (n : Z) : bool :=
  half_odd_upstream n.

Definition api_inductive_ctor (x tag : Z) : Z :=
  z_of_eval_res (eval_ctor_verified x tag).

Definition api_inductive_ctor_upstream (x tag : Z) : Z :=
  z_of_eval_res (eval_ctor_upstream x tag).

Definition api_normalize_prog_has_numof
    (funs : list (nat * (Z * Z * Z))) (anns : list (Z * Z * Z)) : bool :=
  let p := mk_logic_prog
             (map (fun '(k, (tg, lo, hi)) => (k, lterm_of_z tg lo hi)) funs)
             (map (fun '(tg, lo, hi) => lterm_of_z tg lo hi) anns) in
  prog_has_numof (normalize_prog_verified p).

Definition api_normalize_prog_has_numof_upstream
    (funs : list (nat * (Z * Z * Z))) (anns : list (Z * Z * Z)) : bool :=
  let p := mk_logic_prog
             (map (fun '(k, (tg, lo, hi)) => (k, lterm_of_z tg lo hi)) funs)
             (map (fun '(tg, lo, hi) => lterm_of_z tg lo hi) anns) in
  prog_has_numof (normalize_prog_upstream p).

Definition api_array_cmp_safe (gmp_only : bool) (t1 t2 : Z) : bool :=
  array_cmp_type_safe (array_cmp_plan_verified gmp_only (ty_of_z t1) (ty_of_z t2)).

Definition api_array_cmp_safe_upstream (gmp_only : bool) (t1 t2 : Z) : bool :=
  array_cmp_type_safe (array_cmp_plan_upstream gmp_only (ty_of_z t1) (ty_of_z t2)).

Definition api_interlang_if_eq (c x_val other_val u_val : Z) : bool :=
  let e := ILIf (ILConst TyI32 c)
                (ILCoerce TyI64 (ILVar TyI32 x_val))
                (ILConst TyI64 other_val) in
  il_eval_eq (il_opt_verified e) (ILVar TyU32 u_val).

Definition api_interlang_if_eq_upstream (c x_val other_val u_val : Z) : bool :=
  let e := ILIf (ILConst TyI32 c)
                (ILCoerce TyI64 (ILVar TyI32 x_val))
                (ILConst TyI64 other_val) in
  il_eval_eq (il_opt_upstream e) (ILVar TyU32 u_val).

(* ========================================================================= *)
(* Section 3: Memory tracking, Global observer, RTE, Temporal (16 ops)       *)
(* ========================================================================= *)

Definition api_relevance_back_iter
    (k : nat) (edges : list (nat * nat)) (roots : list nat) : list nat :=
  back_iter k edges roots.

Definition api_mtrack_rec (idx : nat) : bool :=
  mtrack_rec_verified idx.

Definition api_mtrack_rec_upstream (idx : nat) : bool :=
  mtrack_rec_upstream idx.

Definition api_mtrack_seed_contract (has_contract is_gen : bool) : bool :=
  mtrack_seed_contract_verified has_contract is_gen.

Definition api_mtrack_seed_contract_upstream (has_contract is_gen : bool) : bool :=
  mtrack_seed_contract_upstream has_contract is_gen.

Definition api_global_mark_ro (addr val : Z) : Z :=
  global_mark_ro_verified addr val.

Definition api_global_mark_ro_upstream (addr val : Z) : Z :=
  global_mark_ro_upstream addr val.

Definition api_rte_array_cmp (d : Z) : Z :=
  z_of_rte_outcome (rte_array_cmp_verified d).

Definition api_rte_array_cmp_upstream (d : Z) : Z :=
  z_of_rte_outcome (rte_array_cmp_upstream d).

Definition api_temporal_uaf_reuse (clk base sz : Z) : bool * bool :=
  let st0 := mk_tstate clk [] in
  let '(st1, ts1) := tstate_alloc st0 base sz in
  let st2 := tstate_free st1 base in
  let '(st3, ts2) := tstate_alloc st2 base sz in
  (temporal_valid st3 base ts1, temporal_valid st3 base ts2).

Definition api_temporal_one_past_end (clk base sz : Z) : bool :=
  let '(st1, _) := tstate_alloc (mk_tstate clk []) base sz in
  let ref_ts := temporal_assign_end_verified st1 base (base + sz) in
  temporal_valid st1 (base + sz - 1) ref_ts.

Definition api_temporal_one_past_end_upstream (clk base sz : Z) : bool :=
  let '(st1, _) := tstate_alloc (mk_tstate clk []) base sz in
  let ref_ts := temporal_assign_end_upstream st1 base (base + sz) in
  temporal_valid st1 (base + sz - 1) ref_ts.

Definition api_temporal_vla_init (clk base sz : Z) : bool :=
  temporal_vla_init_verified (mk_tstate clk []) base sz.

Definition api_temporal_vla_init_upstream (clk base sz : Z) : bool :=
  temporal_vla_init_upstream (mk_tstate clk []) base sz.

Definition api_temporal_fp_call (clk base sz : Z) : bool :=
  let '(st1, ts1) := tstate_alloc (mk_tstate clk []) base sz in
  let st2 := tstate_free st1 base in
  let '(st3, _) := tstate_alloc st2 base sz in
  let res_ts := temporal_fp_call_verified st3 base ts1 in
  temporal_valid st3 base res_ts.

Definition api_temporal_fp_call_upstream (clk base sz : Z) : bool :=
  let '(st1, ts1) := tstate_alloc (mk_tstate clk []) base sz in
  let st2 := tstate_free st1 base in
  let '(st3, _) := tstate_alloc st2 base sz in
  let res_ts := temporal_fp_call_upstream st3 base ts1 in
  temporal_valid st3 base res_ts.

(* ========================================================================= *)
(* Section 4: Patricia trie, Bittree, Observation model, Libc (22 ops)       *)
(* ========================================================================= *)

Definition api_pt_lookup
    (blks : list (Z * Z * bool * bool * list bool)) (addr : Z) : option Z :=
  option_map bt_size (pt_lookup (build_trie blks) addr).

Definition api_pt_lookup_upstream
    (blks : list (Z * Z * bool * bool * list bool)) (addr : Z) : option Z :=
  option_map bt_size (pt_lookup_upstream (build_trie blks) addr).

Definition api_pt_find
    (blks : list (Z * Z * bool * bool * list bool)) (addr : Z) : option Z :=
  option_map bt_ptr (pt_find (build_trie blks) addr).

Definition api_bt_valid
    (blks : list (Z * Z * bool * bool * list bool))
    (sls : list (Z * Z * bool * bool * bool))
    (addr sz : Z) : bool :=
  bt_valid (build_bt_state blks sls) addr sz.

Definition api_bt_valid_read
    (blks : list (Z * Z * bool * bool * list bool))
    (sls : list (Z * Z * bool * bool * bool))
    (addr sz : Z) : bool :=
  bt_valid_read (build_bt_state blks sls) addr sz.

Definition api_bt_initialized
    (blks : list (Z * Z * bool * bool * list bool))
    (sls : list (Z * Z * bool * bool * bool))
    (addr sz : Z) : bool :=
  bt_initialized (build_bt_state blks sls) addr sz.

Definition api_bt_initialized_upstream
    (blks : list (Z * Z * bool * bool * list bool))
    (sls : list (Z * Z * bool * bool * bool))
    (addr sz : Z) : bool :=
  bt_initialized_upstream (build_bt_state blks sls) addr sz.

Definition api_bt_safeloc_valid (stdout_addr : Z) : bool :=
  bt_valid (bt_memory_init_verified stdout_addr) stdout_addr 216.

Definition api_bt_safeloc_valid_upstream (stdout_addr : Z) : bool :=
  bt_valid (bt_memory_init_upstream stdout_addr) stdout_addr 216.

Definition api_freeable_safeloc (stdout_addr : Z) : bool :=
  bt_freeable_verified (bt_memory_init_verified stdout_addr) stdout_addr.

Definition api_freeable_safeloc_upstream (stdout_addr : Z) : bool :=
  seg_freeable_upstream (bt_memory_init_verified stdout_addr) stdout_addr.

Definition api_bt_separated (a1 sz1 a2 sz2 : Z) : bool :=
  bt_separated a1 sz1 a2 sz2.

Definition api_bt_block_length
    (blks : list (Z * Z * bool * bool * list bool))
    (sls : list (Z * Z * bool * bool * bool))
    (addr : Z) : option Z :=
  bt_block_length (build_bt_state blks sls) addr.

Definition api_bt_offset
    (blks : list (Z * Z * bool * bool * list bool))
    (sls : list (Z * Z * bool * bool * bool))
    (addr : Z) : option Z :=
  bt_offset (build_bt_state blks sls) addr.

Definition api_object_pointer
    (blks : list (Z * Z * bool * bool * list bool))
    (sls : list (Z * Z * bool * bool * bool))
    (addr sz : Z) : bool :=
  object_pointer_verified (build_bt_state blks sls) addr sz.

Definition api_object_pointer_upstream
    (blks : list (Z * Z * bool * bool * list bool))
    (sls : list (Z * Z * bool * bool * bool))
    (addr sz : Z) : bool :=
  object_pointer_upstream (build_bt_state blks sls) addr sz.

Definition api_libc_memcpy_init (src_init : list bool) (n : nat) : list bool :=
  libc_memcpy_init_verified src_init n.

Definition api_libc_memcpy_init_upstream (src_init : list bool) (n : nat) : list bool :=
  libc_memcpy_init_upstream src_init n.

Definition api_libc_strncat_src_ok (src : list Z) (n : nat) : bool :=
  libc_strncat_src_ok_verified src n.

Definition api_libc_strncat_src_ok_upstream (src : list Z) (n : nat) : bool :=
  libc_strncat_src_ok_upstream src n.

Definition api_stdio_argno (ind : Z) (zflag : bool) : Z :=
  stdio_argno_verified ind zflag.

Definition api_stdio_argno_upstream (ind : Z) (zflag : bool) : Z :=
  stdio_argno_upstream ind zflag.

Definition api_string_memcmp_ok (v1 v2 : bool) (a1 a2 n : Z) : bool :=
  string_memcmp_ok_verified v1 v2 a1 a2 n.

Definition api_string_memcmp_ok_upstream (v1 v2 : bool) (a1 a2 n : Z) : bool :=
  string_memcmp_ok_upstream v1 v2 a1 a2 n.

(* ========================================================================= *)
(* Section 5: API Soundness Theorems                                         *)
(* ========================================================================= *)

Theorem api_partial_count_agrees_spec : forall bs clause,
  api_partial_count_behaviors bs clause = Z.min 2 (exact_active_count bs clause).
Proof. intros bs clause. apply partial_count_sound. Qed.

Theorem api_logic_fn_agrees_spec : forall t1 lo1 hi1 t2 lo2 hi2 x k bound,
  lo2 <= x <= hi2 ->
  api_logic_fn_eval t1 lo1 hi1 t2 lo2 hi2 x k bound = spec_pred_add_lt x k bound.
Proof. intros. apply logic_fn_memo_verified_sound; assumption. Qed.

Theorem api_temporal_uaf_sound : forall clk base sz,
  0 <= clk -> 0 < sz ->
  api_temporal_uaf_reuse clk base sz = (false, true).
Proof.
  intros clk base sz Hc Hs. unfold api_temporal_uaf_reuse.
  pose proof (temporal_detects_uaf_reuse (mk_tstate clk []) base sz Hc Hs) as [H1 H2].
  simpl in H1, H2 |- *.
  rewrite H1, H2. reflexivity.
Qed.

Theorem api_bt_separated_sym : forall a1 sz1 a2 sz2,
  api_bt_separated a1 sz1 a2 sz2 = api_bt_separated a2 sz2 a1 sz1.
Proof. intros. apply bt_separated_sym. Qed.

Theorem api_object_pointer_null : forall blks sls sz,
  api_object_pointer blks sls 0 sz = true.
Proof. intros. apply object_pointer_verified_null. Qed.
