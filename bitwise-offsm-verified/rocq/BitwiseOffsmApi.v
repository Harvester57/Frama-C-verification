(** * BitwiseOffsmApi: non-dependent OCaml-extraction API of [BitwiseOffsm_core].

    Re-exports every value operation of [OffsmValue] and domain operation
    of [OffsmDomain] under the frozen name [api_<op>], plus the faithful
    [_upstream] bug models and top-level soundness theorems. *)

From Stdlib Require Import ZArith List Bool.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit OffsetmapSpec.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes LmapModel.
From BitwiseOffsmVerified Require Import BitwiseTypes OffsmValue OffsmDomain.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: [OffsmValue] operations (34 operations)                        *)
(** ========================================================================= *)

Definition api_ov_default (size : Z) : offsetmap := ov_default size.
Definition api_ov_inject (size : Z) (v : v_or_uninit) : offsetmap := ov_inject size v.
Definition api_ov_basic_copy (start size : Z) (m : offsetmap) : or_bottom offsetmap :=
  ov_basic_copy start size m.
Definition api_ov_basic_paste (start size_src : Z) (src dst : offsetmap) : or_bottom offsetmap :=
  ov_basic_paste start size_src src dst.
Definition api_ov_basic_find (le : bool) (start size : Z) (m : offsetmap) : v_or_uninit :=
  ov_basic_find le start size m.
Definition api_ov_basic_add (le : bool) (start size : Z) (v : v_or_uninit) (m : offsetmap)
  : or_bottom offsetmap :=
  ov_basic_add le start size v m.
Definition api_ov_read_bit (le : bool) (m : offsetmap) (bit : Z) : bit_info :=
  ov_read_bit le m bit.
Definition api_ov_explode (le : bool) (m : offsetmap) : offsetmap :=
  ov_explode le m.
Definition api_ov_bitwise_or (le : bool) (m1 m2 : offsetmap) : option offsetmap :=
  ov_bitwise_or le m1 m2.
Definition api_ov_bitwise_and (le : bool) (m1 m2 : offsetmap) : option offsetmap :=
  ov_bitwise_and le m1 m2.
Definition api_ov_bitwise_xor (le : bool) (m1 m2 : offsetmap) : option offsetmap :=
  ov_bitwise_xor le m1 m2.
Definition api_ov_bnot (m : offsetmap) : offsetmap := ov_bnot m.
Definition api_ov_shift (le : bool) (size : Z) (signed : bool) (m : offsetmap)
  (dir : shift_dir) (n : Z) : offsetmap :=
  ov_shift le size signed m dir n.
Definition api_ov_cast (le : bool) (old_size new_size : Z) (signed : bool) (m : offsetmap)
  : offsm_or_top :=
  ov_cast le old_size new_size signed m.
Definition api_ov_top : offsm_or_top := ov_top.
Definition api_ov_is_included (o1 o2 : offsm_or_top) : bool := ov_is_included o1 o2.
Definition api_ov_join (o1 o2 : offsm_or_top) : offsm_or_top := ov_join o1 o2.
Definition api_ov_widen (o1 o2 : offsm_or_top) : offsm_or_top := ov_widen o1 o2.
Definition api_ov_narrow (le : bool) (o1 o2 : offsm_or_top) : or_bottom offsm_or_top :=
  ov_narrow le o1 o2.
Definition api_ov_forward_unop (op : bw_unop) (o : offsm_or_top) : offsm_or_top :=
  ov_forward_unop op o.
Definition api_ov_forward_binop (le : bool) (op : bw_binop) (o1 o2 : offsm_or_top)
  : offsm_or_top :=
  ov_forward_binop le op o1 o2.
Definition api_ov_forward_cast (le : bool) (src_t dst_t : scalar_type) (o : offsm_or_top)
  : offsm_or_top :=
  ov_forward_cast le src_t dst_t o.
Definition api_ov_backward_unop (op : bw_unop) (arg res : offsm_or_top)
  : option offsm_or_top :=
  ov_backward_unop op arg res.
Definition api_ov_backward_binop (op : bw_binop) (l r res : offsm_or_top)
  : option offsm_or_top * option offsm_or_top :=
  ov_backward_binop op l r res.
Definition api_ov_backward_cast (src_t dst_t : scalar_type) (src_val dst_val : offsm_or_top)
  : option offsm_or_top :=
  ov_backward_cast src_t dst_t src_val dst_val.
Definition api_ov_to_offsm (st : scalar_type) (cv : CvalTypes.cval) (o : offsm_or_top)
  : offsm_or_top :=
  ov_to_offsm st cv o.
Definition api_ov_strengthen_v (le : bool) (st : scalar_type) (cv : CvalTypes.cval)
  (o : offsm_or_top) : CvalTypes.cval :=
  ov_strengthen_v le st cv o.
Definition api_ov_reduced_unop (le : bool) (st : scalar_type) (op : bw_unop) (p : prod_val)
  : prod_val :=
  ov_reduced_unop le st op p.
Definition api_ov_reduced_binop (le : bool) (st : scalar_type) (op : bw_binop) (p1 p2 : prod_val)
  (cv_res : CvalTypes.cval) : prod_val :=
  ov_reduced_binop le st op p1 p2 cv_res.
Definition api_ov_reduced_cast (le : bool) (src_t dst_t : scalar_type) (p : prod_val)
  (cv_res : CvalTypes.cval) : prod_val :=
  ov_reduced_cast le src_t dst_t p cv_res.
Definition api_ov_float32_bits_to_offsm (bits : Z) : offsm_or_top :=
  ov_float32_bits_to_offsm bits.
Definition api_ov_float64_bits_to_offsm (bits : Z) : offsm_or_top :=
  ov_float64_bits_to_offsm bits.
Definition api_ov_bool_cast_fixed (le : bool) (old_w new_w : Z) (sg : bool) (m : offsetmap)
  : offsm_or_top :=
  ov_cast le old_w new_w sg m.

(** ========================================================================= *)
(** Section 2: [OffsmDomain] operations (22 operations)                       *)
(** ========================================================================= *)

Definition api_bw_bottom : bw_state := bw_bottom.
Definition api_bw_top : bw_state := bw_top.
Definition api_bw_empty : bw_state := bw_empty.
Definition api_bw_join (env : model_env) (st1 st2 : bw_state) : bw_state :=
  bw_join env st1 st2.
Definition api_bw_widen (env : model_env) (st1 st2 : bw_state) : bw_state :=
  bw_widen env st1 st2.
Definition api_bw_is_included (env : model_env) (st1 st2 : bw_state) : bool :=
  bw_is_included env st1 st2.
Definition api_bw_narrow (env : model_env) (le : bool) (st1 st2 : bw_state) : bw_state :=
  bw_narrow env le st1 st2.
Definition api_bw_kill_bases (env : model_env) (addr : addr_bits) (st : bw_state) : bw_state :=
  bw_kill_bases env addr st.
Definition api_bw_paste_offsetmap (env : model_env) (le exact : bool) (st : bw_state)
  (from : offsetmap) (dst : addr_bits) (size : Z) : bw_state :=
  bw_paste_offsetmap env le exact st from dst size.
Definition api_bw_kill (env : model_env) (le : bool) (loc : location) (st : bw_state) : bw_state :=
  bw_kill env le loc st.
Definition api_bw_store (env : model_env) (le exact : bool) (dst : location)
  (v : offsm_or_top) (st : bw_state) : bw_state :=
  bw_store env le exact dst v st.
Definition api_bw_assign (env : model_env) (le exact : bool) (dst : location)
  (v : offsm_or_top) (st : bw_state) : bw_state :=
  bw_assign env le exact dst v st.
Definition api_bw_find_loc (env : model_env) (le : bool) (st : bw_state) (loc : location)
  : offsm_or_top :=
  bw_find_loc env le st loc.
Definition api_bw_extract_lval (env : model_env) (le : bool) (st : bw_state) (loc : location)
  : offsm_or_top :=
  bw_extract_lval env le st loc.
Definition api_bw_extract_expr (env : model_env) (le : bool) (st : bw_state) (e : bw_expr)
  : offsm_or_top :=
  bw_extract_expr env le st e.
Definition api_bw_assume (env : model_env) (le : bool) (loc : location)
  (expected : offsm_or_top) (st : bw_state) : bw_state :=
  bw_assume env le loc expected st.
Definition api_bw_filter_base (f : base_id -> bool) (st : bw_state) : bw_state :=
  bw_filter_base f st.
Definition api_bw_remove_variables (bs : list base_id) (st : bw_state) : bw_state :=
  bw_remove_variables bs st.
Definition api_bw_enter_scope (vars : list base_id) (st : bw_state) : bw_state :=
  bw_enter_scope vars st.
Definition api_bw_leave_scope (vars : list base_id) (st : bw_state) : bw_state :=
  bw_leave_scope vars st.
Definition api_bw_start_call (formals : list (base_id * location * offsm_or_top))
  (env : model_env) (le : bool) (st : bw_state) : bw_state :=
  bw_start_call formals env le st.
Definition api_bw_finalize_call (callee_vars : list base_id) (st : bw_state) : bw_state :=
  bw_finalize_call callee_vars st.

(** ========================================================================= *)
(** Section 3: Faithful [_upstream] Bug Models (8 witnesses)                  *)
(** ========================================================================= *)

Definition api_ov_merge_split_rem_upstream (e1 b1 r2 s2 : Z) : Z :=
  ov_merge_split_rem_upstream e1 b1 r2 s2.
Definition api_ov_read_bit_upstream (le : bool) (m : offsetmap) (bit : Z) : bit_info :=
  ov_read_bit_upstream le m bit.
Definition api_ov_signed_default_upstream (le : bool) (size size_offsm : Z) (m : offsetmap)
  : offsetmap :=
  ov_signed_default_upstream le size size_offsm m.
Definition api_ov_bnot_float_upstream (is_float_slice : bool) (m : offsetmap) : option offsetmap :=
  ov_bnot_float_upstream is_float_slice m.
Definition api_ov_merge_mismatch_upstream (le : bool) (op : bw_binop) (m1 m2 : offsetmap)
  : option offsetmap :=
  ov_merge_mismatch_upstream le op m1 m2.
Definition api_ov_reduced_shift_upstream (le : bool) (st : scalar_type) (op : bw_binop)
  (p1 p2 : prod_val) (cv_res : CvalTypes.cval) : prod_val :=
  ov_reduced_shift_upstream le st op p1 p2 cv_res.
Definition api_bw_store_top_size_upstream (env : model_env) (le exact : bool)
  (dst : location) (v : offsm_or_top) (st : bw_state) : option bw_state :=
  bw_store_top_size_upstream env le exact dst v st.
Definition api_bw_store_size0_garbled_upstream (env : model_env) (le exact : bool)
  (dst : location) (v : offsm_or_top) (st : bw_state) : bw_state :=
  bw_store_size0_garbled_upstream env le exact dst v st.

Definition api_exported_ops : Z := 65.

(** ========================================================================= *)
(** Section 4: Top-level soundness re-exports                                 *)
(** ========================================================================= *)

Theorem api_ov_bnot_sound : forall le m cw,
  wf_offsetmap m ->
  gamma_offsetmap le m cw ->
  gamma_offsetmap le (api_ov_bnot m) (cword_bnot cw).
Proof. exact ov_bnot_sound. Qed.

Theorem api_ov_shift_sound : forall le size signed m dir n cw,
  wf_offsetmap m -> 0 < size -> om_size m = size ->
  0 <= n < size ->
  gamma_offsm_val le size (O m) cw ->
  gamma_offsm_val le size (O (api_ov_shift le size signed m dir n))
    (cword_shift le size signed dir n cw).
Proof. exact ov_shift_sound. Qed.

Theorem api_ov_cast_sound : forall le old_size new_size signed m cw,
  wf_offsetmap m -> 0 < old_size -> 0 < new_size -> om_size m = old_size ->
  gamma_offsm_val le old_size (O m) cw ->
  gamma_offsm_val le new_size (api_ov_cast le old_size new_size signed m)
    (cword_cast le old_size new_size signed cw).
Proof. exact ov_cast_sound. Qed.

Theorem api_ov_join_sound_l : forall le w o1 o2 cw,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  gamma_offsm_val le w o1 cw ->
  gamma_offsm_val le w (api_ov_join o1 o2) cw.
Proof. exact ov_join_sound_l. Qed.

Theorem api_ov_join_sound_r : forall le w o1 o2 cw,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  gamma_offsm_val le w o2 cw ->
  gamma_offsm_val le w (api_ov_join o1 o2) cw.
Proof. exact ov_join_sound_r. Qed.

Theorem api_ov_narrow_sound : forall le w o1 o2 cw,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  gamma_offsm_val le w o1 cw -> gamma_offsm_val le w o2 cw ->
  exists r, api_ov_narrow le o1 o2 = Value r /\ gamma_offsm_val le w r cw.
Proof. exact ov_narrow_sound. Qed.

Theorem api_ov_is_included_sound : forall le w o1 o2 cw,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  api_ov_is_included o1 o2 = true ->
  gamma_offsm_val le w o1 cw ->
  gamma_offsm_val le w o2 cw.
Proof. exact ov_is_included_sound. Qed.

Theorem api_ov_strengthen_v_sound_int : forall le w sg cv o z,
  0 < w -> wf_offsm_val w o ->
  CvalTypes.wf_cval 200 cv ->
  CvalTypes.gamma_cval cv (CvalTypes.CCInt z) ->
  gamma_offsm_int le w sg o z ->
  CvalTypes.gamma_cval (api_ov_strengthen_v le (STInt w sg) cv o) (CvalTypes.CCInt z).
Proof. exact ov_strengthen_v_sound_int. Qed.

Theorem api_bw_empty_sound : forall env le cs,
  wf_env env -> cs_static_live env cs -> gamma_bw_state env le api_bw_empty cs.
Proof. exact bw_empty_sound. Qed.

Theorem api_bw_join_sound_l : forall env le st1 st2 cs,
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le (api_bw_join env st1 st2) cs.
Proof. exact bw_join_sound_l. Qed.

Theorem api_bw_narrow_sound : forall env le st1 st2 cs,
  wf_env env -> wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le st2 cs ->
  gamma_bw_state env le (api_bw_narrow env le st1 st2) cs.
Proof. exact bw_narrow_sound. Qed.

Theorem api_bw_is_included_sound : forall env le st1 st2 cs,
  wf_env env -> wf_bw_state env st1 -> wf_bw_state env st2 ->
  api_bw_is_included env st1 st2 = true ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le st2 cs.
Proof. exact bw_is_included_sound. Qed.

Theorem api_bw_store_sound : forall env le exact dst sz v st cs M' b o cw,
  wf_env env -> wf_bw_state env st -> wf_loc dst ->
  0 < sz -> wf_offsm_val sz v ->
  gamma_bw_state env le st cs ->
  gamma_loc dst b o -> cs_live cs b = true ->
  gamma_offsm_val le sz v cw ->
  (match loc_size dst with
   | SValue szd => szd <= 0 \/ (szd = sz /\ valid_access (env_validity env b) o szd)
   | STop => bi_validity (env b) <> VInvalid
   end) ->
  (match loc_size dst with
   | SValue szd => if szd <=? 0 then M' = cs_mem cs b else M' = mem_write_slice (cs_mem cs b) o szd cw
   | STop => True
   end) ->
  gamma_bw_state env le (api_bw_store env le exact dst v st) (cs_set_mem cs b M').
Proof. exact bw_store_sound. Qed.

Theorem api_bw_find_loc_sound : forall env le st loc sz cs b o,
  wf_env env -> wf_bw_state env st -> wf_loc loc ->
  loc_size loc = SValue sz -> 0 < sz ->
  gamma_bw_state env le st cs ->
  gamma_loc loc b o -> cs_live cs b = true ->
  valid_access (env_validity env b) o sz ->
  gamma_offsm_val le sz (api_bw_find_loc env le st loc) (fun p => cs_mem cs b (o + p)).
Proof. exact bw_find_loc_sound. Qed.

Theorem api_bw_assume_sound : forall env le loc sz expected st cs b o,
  wf_env env -> wf_bw_state env st -> wf_loc loc ->
  0 < sz -> wf_offsm_val sz expected ->
  gamma_bw_state env le st cs ->
  gamma_loc loc b o -> cs_live cs b = true ->
  loc_size loc = SValue sz ->
  valid_access (env_validity env b) o sz ->
  gamma_offsm_val le sz expected (fun p => cs_mem cs b (o + p)) ->
  gamma_bw_state env le (api_bw_assume env le loc expected st) cs.
Proof. exact bw_assume_sound. Qed.

(** ========================================================================= *)
(** Frama-C-facing compositions                                               *)
(** ========================================================================= *)

(** Value join and narrowing that first apply the caller's equality test.
    The right-hand join theorem asks that the test imply equality. *)
Definition api_ov_join_fast (eq : offsm_or_top -> offsm_or_top -> bool)
    (o1 o2 : offsm_or_top) : offsm_or_top :=
  if eq o1 o2 then o1 else ov_join o1 o2.

Definition api_ov_narrow_fast (eq : offsm_or_top -> offsm_or_top -> bool) (le : bool)
    (o1 o2 : offsm_or_top) : or_bottom offsm_or_top :=
  if eq o1 o2 then Value o1 else ov_narrow le o1 o2.

Theorem api_ov_join_fast_sound_l : forall eq le w o1 o2 cw,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  gamma_offsm_val le w o1 cw ->
  gamma_offsm_val le w (api_ov_join_fast eq o1 o2) cw.
Proof.
  intros eq le w o1 o2 cw H1 H2 Hg. unfold api_ov_join_fast.
  destruct (eq o1 o2); [exact Hg | exact (ov_join_sound_l le w o1 o2 cw H1 H2 Hg)].
Qed.

Theorem api_ov_join_fast_sound_r : forall eq le w o1 o2 cw,
  (forall a b, eq a b = true -> a = b) ->
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  gamma_offsm_val le w o2 cw ->
  gamma_offsm_val le w (api_ov_join_fast eq o1 o2) cw.
Proof.
  intros eq le w o1 o2 cw Heq H1 H2 Hg. unfold api_ov_join_fast.
  destruct (eq o1 o2) eqn:E.
  - rewrite (Heq o1 o2 E). exact Hg.
  - exact (ov_join_sound_r le w o1 o2 cw H1 H2 Hg).
Qed.

Theorem api_ov_narrow_fast_sound : forall eq le w o1 o2 cw,
  wf_offsm_val w o1 -> wf_offsm_val w o2 ->
  gamma_offsm_val le w o1 cw -> gamma_offsm_val le w o2 cw ->
  exists r, api_ov_narrow_fast eq le o1 o2 = Value r /\ gamma_offsm_val le w r cw.
Proof.
  intros eq le w o1 o2 cw H1 H2 Hg1 Hg2. unfold api_ov_narrow_fast.
  destruct (eq o1 o2).
  - exists o1. split; [reflexivity | exact Hg1].
  - exact (ov_narrow_sound le w o1 o2 cw H1 H2 Hg1 Hg2).
Qed.
