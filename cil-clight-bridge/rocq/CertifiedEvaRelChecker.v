(** * CertifiedEvaRelChecker: Unified relational, C-string, flow-slot, and
      doubly-linked-list-pool CFG fixpoint and module checker.

      Combines:
      - `CertifiedEvaDomain` / `CertifiedEvaExprSound` (scalar, float32/64, casts,
        nullable pointers),
      - `CertifiedEvaFlowChecker` (flow-sensitive scalarized memory slots + aliases),
      - `CertifiedEvaRelState` / `CertifiedEvaRelTransfer` (linear pointer-bound
        relations, difference bounds, C-string NUL-termination, prefix copies),
      - `CertifiedEvaListPool` / `CertifiedEvaListTransfer` (cyclic-ring doubly-
        linked list pool with disjoint frames and multi-step init/insert/remove). *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Memory Events.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaArithAux CertifiedEvaFloat CertifiedEvaDomain
  CertifiedEvaBinopSound CertifiedEvaShiftSound
  CertifiedEvaExprSound CertifiedEvaMemSound CertifiedEvaAllocSound
  CertifiedEvaChecker CertifiedEvaFlowChecker
  CertifiedEvaRelState CertifiedEvaRelTransfer
  CertifiedEvaListPool CertifiedEvaListTransfer.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Unified abstract state, allocation plans, and callee summaries         *)
(* ========================================================================= *)

Record rel_state : Type := mk_rel_state {
  rs_env : abs_env;
  rs_slots : list flow_slot;
  rs_rel : rel_bundle;
  rs_dl : dlist_state;
}.

Definition rel_inv_map : Type := list (Z * rel_state).
Definition alloc_plan_map : Type := list (Z * list (Z * Z * dlist_alloc_part)).

Fixpoint rel_inv_lookup (inv : rel_inv_map) (pc : Z) : option rel_state :=
  match inv with
  | nil => None
  | (k, st) :: tl => if Z.eqb k pc then Some st else rel_inv_lookup tl pc
  end.

Fixpoint alloc_plan_lookup (plans : alloc_plan_map) (pc : Z)
  : list (Z * Z * dlist_alloc_part) :=
  match plans with
  | nil => nil
  | (k, ps) :: tl => if Z.eqb k pc then ps else alloc_plan_lookup tl pc
  end.

Definition ae_has_bot (ae : abs_env) : bool :=
  existsb (fun '(k, _) => Z.gtb k 0 && match ae_get ae k with AVBot => true | _ => false end) ae.

Definition rel_state_le (s1 s2 : rel_state) : bool :=
  ae_has_bot (rs_env s1) ||
  (ae_le (rs_env s1) (rs_env s2) &&
   flow_slots_le (rs_slots s1) (rs_slots s2) &&
   rel_bundle_le (rs_env s1) (rs_rel s1) (rs_rel s2) &&
   dlist_state_le (rs_dl s1) (rs_dl s2)).

Definition check_rel_edge (inv : rel_inv_map) (st : rel_state) (dst_pc : Z)
  : validation_result unit :=
  match rel_inv_lookup inv dst_pc with
  | None => VErr (ControlFlowMismatch 501)
  | Some dst_st =>
      if rel_state_le st dst_st then VOk tt
      else VErr (ControlFlowMismatch 502)
  end.

Definition rel_inv_slots_supported (inv : rel_inv_map) : bool :=
  forallb (fun p => flow_slots_supported (rs_slots (snd p))) inv.

(* ========================================================================= *)
(* 2. Parameter-indexed callee summary (slots, rels, cstrs, ret_lin, dlists) *)
(* ========================================================================= *)

Record dlist_callee_spec : Type := mk_dlist_callee_spec {
  dcs_in_lists : list (Z * Z * Z * bool);     (* pidx, off, max_hi, req_nonempty *)
  dcs_in_raws : list (Z * Z);                 (* pidx, off *)
  dcs_in_frees : list (Z * Z);                (* pidx, off *)
  dcs_in_node : option (Z * Z * bool);        (* item_pidx, list_pidx, req_non_sent *)
  dcs_out_lists : list (Z * Z * Z);           (* pidx, off, hi_delta *)
  dcs_consumes_free : option (Z * Z);         (* pidx, off *)
  dcs_promotes_raw : list (Z * Z);            (* pidx, off *)
  dcs_mod_only_dlists : bool;
}.

Record rel_callee_summary : Type := mk_rel_callee_summary {
  rcs_id : Z;
  rcs_callable : bool;
  rcs_arg_reqs : list abs_val;
  rcs_ret_av : option abs_val;
  rcs_ret_lin : option (Z * Z * Z * int_repr); (* p1, p2, bias, ir *)
  rcs_preserves_slots : bool;
  rcs_in_slots : list (Z * Z * btype * abs_val);
  rcs_out_slots : list (Z * Z * btype * abs_val);
  rcs_mod_params : list Z;
  rcs_mod_frame_ranges : list (Z * Z * Z);    (* pidx, lo, hi *)
  rcs_in_rels : list ptr_rel;                 (* var ids = 0-based param indices *)
  rcs_in_cstrs : list Z;                      (* 0-based param indices *)
  rcs_dlist_spec : option dlist_callee_spec;
}.

Fixpoint lookup_rel_callee_summary (cs : list rel_callee_summary) (cid : Z)
  : option rel_callee_summary :=
  match cs with
  | nil => None
  | c :: tl =>
      if rcs_callable c && Z.eqb (rcs_id c) cid then Some c
      else lookup_rel_callee_summary tl cid
  end.

Fixpoint nth_expr_opt (args : list clight_expr) (idx : Z) : option clight_expr :=
  match args with
  | nil => None
  | a :: tl =>
      if Z.ltb idx 0 then None
      else if Z.eqb idx 0 then Some a
      else nth_expr_opt tl (idx - 1)
  end.

Fixpoint nth_z_opt (xs : list Z) (idx : Z) : option Z :=
  match xs with
  | nil => None
  | x :: tl =>
      if Z.ltb idx 0 then None
      else if Z.eqb idx 0 then Some x
      else nth_z_opt tl (idx - 1)
  end.

(* ========================================================================= *)
(* 3. Expression, load, store, and branch helpers                            *)
(* ========================================================================= *)

Definition rel_expr_eval_av (ae : abs_env) (rb : rel_bundle) (e : clight_expr) : abs_val :=
  rel_eval_expr ae (rb_rels rb) (rb_cstrs rb) (rb_cals rb) e.

Definition rel_expr_ub_ok (ae : abs_env) (rb : rel_bundle) (e : clight_expr) : bool :=
  rel_expr_ub_free ae (rb_rels rb) (rb_cstrs rb) (rb_cals rb) e.

Definition rel_ptr_arg_av (ae : abs_env) (rb : rel_bundle) (arg : clight_expr) : abs_val :=
  let base_av := rel_expr_eval_av ae rb arg in
  match rel_ptr_expr_info ae (rb_rels rb) (rb_cstrs rb) arg with
  | None => base_av
  | Some (rem, al) =>
      match base_av with
      | AVPtr bid ol oh sz => AVPtr bid ol oh sz
      | AVPtrBound ol oh r0 a0 => AVPtrBound ol oh (Z.max r0 rem) (Z.max a0 al)
      | AVPtrOpt ol oh r0 a0 => AVPtrOpt ol oh (Z.max r0 rem) (Z.max a0 al)
      | AVBot => AVBot
      | _ => AVPtrBound 0 u64_max rem (Z.max 1 al)
      end
  end.

Definition rel_ptr_access_ok (ae : abs_env) (rb : rel_bundle) (dls : dlist_state)
  (ptr : clight_expr) (elem_ty : btype) : bool :=
  rel_ptr_expr_aligned_ok ae (rb_rels rb) (rb_cstrs rb) ptr
    (btype_elem_size elem_ty) (btype_elem_align elem_ty) ||
  dlist_ptr_valid_access dls ptr elem_ty.

Definition dlist_var_is_valid_node (dls : dlist_state) (v : Z) : bool :=
  match find_dnv v (dl_nodes dls) with
  | Some _ => true
  | None =>
      match dl_phase dls with
      | DPInsert _ _ pvs nvs _ _ _ _ _ => z_in_list v pvs || z_in_list v nvs
      | DPRemove _ ivs pvs nvs _ _ _ _ _ => z_in_list v ivs || z_in_list v pvs || z_in_list v nvs
      | _ => false
      end
  end.

Definition rel_load_result_av (fs : list flow_slot) (dls dls_post : dlist_state)
  (dst : Z) (ptr_av : abs_val) (ptr : clight_expr) (elem_ty : btype) : abs_val :=
  if match elem_ty with BTpointer _ false => dlist_var_is_valid_node dls_post dst | _ => false end
  then AVPtrBound 0 (u64_max - list_item_size) list_item_size 8
  else
    let base_av := flow_load_result_av fs ptr_av elem_ty in
    match dlist_load_u32_bounds dls ptr elem_ty with
    | Some (lo, hi) =>
        match base_av with
        | AVUInt bl bh =>
            let lo' := Z.max bl lo in
            let hi' := Z.min bh hi in
            if Z.leb lo' hi' then AVUInt lo' hi' else AVUInt lo hi
        | _ => AVUInt lo hi
        end
    | None => base_av
    end.

Definition slot_covered_by_frames (ae : abs_env) (frames : list (Z * Z * Z))
  (s : flow_slot) : bool :=
  let ssz := btype_elem_size (fs_ty s) in
  existsb (fun '(fv, lo, hi) =>
    match ae_get ae fv with
    | AVPtr bid 0 0 _ =>
        Z.eqb bid (fs_base s) && Z.leb lo (fs_off s) && Z.leb (fs_off s + ssz) hi
    | _ => false
    end) frames.

Definition preserve_frame_slots (ae : abs_env) (frames : list (Z * Z * Z))
  (fs : list flow_slot) : list flow_slot :=
  filter (slot_covered_by_frames ae frames) fs.

Definition mark_cstr_alias_nz (cond : clight_expr) (taken : bool)
  (cals : list cstr_byte_alias) : list cstr_byte_alias :=
  if taken then
    match cond with
    | KETemp tid (BTint BI8 _ false) =>
        map (fun a =>
          if Z.eqb (cba_tmp a) tid then mk_cstr_byte_alias (cba_tmp a) (cba_ptr a) (cba_ir a) true
          else a) cals
    | _ => cals
    end
  else cals.

Definition propagate_cstr_alias_nz (ae : abs_env) (rels : list ptr_rel)
  (cals : list cstr_byte_alias) : list cstr_byte_alias :=
  map (fun a =>
    if cba_nz a then a
    else if cstr_known_non_nul ae rels cals (cba_ptr a)
    then mk_cstr_byte_alias (cba_tmp a) (cba_ptr a) (cba_ir a) true
    else a) cals.

Definition rel_transfer_branch_bool_cond (ae_post : abs_env) (rb : rel_bundle)
  (cond : clight_expr) (taken : bool) : rel_bundle :=
  let rb' := rel_transfer_branch_bool ae_post rb in
  let cals1 := mark_cstr_alias_nz cond taken (rb_cals rb') in
  let cals2 := propagate_cstr_alias_nz ae_post (rb_rels rb') cals1 in
  mk_rel_bundle (rb_rels rb') (rb_cstrs rb') (rb_cbnds rb')
    cals2 (rb_cps rb') (rb_bias rb') (rb_dbs rb').

Definition rel_branch_bool_env (ae : abs_env) (cond : clight_expr) (taken : bool) : abs_env :=
  match cond with
  | KETemp tid (BTint _ BSigned false) =>
      if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp (if taken then BNe else BEq) (ae_get ae tid) (AVInt 0 0)) else ae
  | KETemp tid (BTint _ BUnsigned false) =>
      if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp (if taken then BNe else BEq) (ae_get ae tid) (AVUInt 0 0)) else ae
  | KETemp tid (BTlong BSigned false) =>
      if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp (if taken then BNe else BEq) (ae_get ae tid) (AVI64 0 0)) else ae
  | KETemp tid (BTlong BUnsigned false) =>
      if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp (if taken then BNe else BEq) (ae_get ae tid) (AVU64 0 0)) else ae
  | KETemp tid (BTpointer _ false) =>
      if Z.gtb tid 0 then ae_set ae tid (refine_ptr_bool taken (ae_get ae tid)) else ae
  | _ => ae
  end.

Definition rel_branch_cmp_can_refine (ae : abs_env) (lhs rhs : clight_expr) : bool :=
  btype_eqb (clight_typeof lhs) (clight_typeof rhs) &&
  is_num_btype (clight_typeof lhs) &&
  match clight_typeof lhs with
  | BTint (BI8 | BI16 | BIBool) _ false =>
      (match abs_eval_expr ae lhs with AVUInt _ h1 => Z.leb h1 i32_max | _ => true end) &&
      (match abs_eval_expr ae rhs with AVUInt _ h2 => Z.leb h2 i32_max | _ => true end)
  | _ => true
  end.

Definition rel_cond_bool_typed (ae : abs_env) (rb : rel_bundle) (cond : clight_expr) : bool :=
  match clight_typeof cond, rel_expr_eval_av ae rb cond with
  | BTint _ BSigned false, v => av_is_i32_safe v
  | BTint _ BUnsigned false, v => av_is_u32_safe v
  | BTlong BSigned false, v => av_is_i64_safe v
  | BTlong BUnsigned false, v => av_is_u64_safe v
  | BTpointer _ false, _ => true
  | BTfloat BF64 false, (AVBot | AVFloat64 | AVFloat64Fin _ _) => true
  | BTfloat BF32 false, (AVBot | AVFloat32 | AVFloat32Fin _ _) => true
  | _, _ => false
  end.

Fixpoint check_rel_switch_cases (inv : rel_inv_map) (st : rel_state)
  (scrut : clight_expr) (cases : list (Z * Z)) : validation_result unit :=
  match cases with
  | nil => VOk tt
  | (k, dst_pc) :: tl =>
      let ae_k := refine_switch_case (rs_env st) scrut k in
      let fs_k := refine_flow_slots_from_env ae_k (rs_slots st) in
      vbind (check_rel_edge inv (mk_rel_state ae_k fs_k (rs_rel st) (rs_dl st)) dst_pc)
            (fun _ => check_rel_switch_cases inv st scrut tl)
  end.

(* ========================================================================= *)
(* 4. Call-site verification and abstract post-state                         *)
(* ========================================================================= *)

Fixpoint check_rel_call_args (ae : abs_env) (rb : rel_bundle)
  (args : list clight_expr) (reqs : list abs_val) : bool :=
  match args, reqs with
  | nil, nil => true
  | a :: atl, rav :: rtl =>
      rel_expr_ub_ok ae rb a &&
      av_le (rel_ptr_arg_av ae rb a) rav &&
      check_rel_call_args ae rb atl rtl
  | _, _ => false
  end.

Definition arg_base_var_opt (arg : clight_expr) : option Z :=
  strip_ptr_casts_var arg.

Definition arg_int_var_opt (ir : int_repr) (arg : clight_expr) : option Z :=
  match unwrap_int_temp arg with
  | Some (v, ir') => if int_repr_eqb ir ir' then Some v else None
  | None => None
  end.

Definition subst_param_ptr_rel (args : list clight_expr) (r : ptr_rel) : option ptr_rel :=
  match r with
  | PRRemGe pidx c vidx ir bias =>
      match nth_expr_opt args pidx, nth_expr_opt args vidx with
      | Some ap, Some av =>
          match arg_base_var_opt ap, arg_int_var_opt ir av with
          | Some pv, Some vv => Some (PRRemGe pv c vv ir bias)
          | _, _ => None
          end
      | _, _ => None
      end
  | PRDiffLe lidx lir ridx rir bnd =>
      match nth_expr_opt args lidx, nth_expr_opt args ridx with
      | Some al, Some ar =>
          match arg_int_var_opt lir al, arg_int_var_opt rir ar with
          | Some lv, Some rv => Some (PRDiffLe lv lir rv rir bnd)
          | _, _ => None
          end
      | _, _ => None
      end
  | _ => None
  end.

Definition check_call_rem_static (ae : abs_env) (rb : rel_bundle)
  (args : list clight_expr) (r : ptr_rel) : bool :=
  match r with
  | PRRemGe pidx c vidx vir bias =>
      match nth_expr_opt args pidx, nth_expr_opt args vidx with
      | Some ap, Some av =>
          match expr_int_bounds ae av with
          | Some (ir', lo, hi) =>
              if int_repr_eqb ir' vir then
                match rel_ptr_arg_av ae rb ap with
                | AVNull => true
                | _ =>
                    match rel_ptr_expr_info ae (rb_rels rb) (rb_cstrs rb) ap with
                    | Some (rem, _) => Z.leb 0 rem && Z.leb (Z.max (c * lo + bias) (c * hi + bias)) rem
                    | None => false
                    end
                end
              else false
          | None => false
          end
      | _, _ => false
      end
  | _ => false
  end.

Definition check_call_in_rels (ae : abs_env) (rb : rel_bundle)
  (args : list clight_expr) (in_rels : list ptr_rel) : bool :=
  forallb (fun r =>
    match subst_param_ptr_rel args r with
    | Some r_call => ptr_rel_entailed ae (rb_rels rb) r_call || check_call_rem_static ae rb args r
    | None => check_call_rem_static ae rb args r
    end) in_rels.

Definition check_call_in_cstrs (rb : rel_bundle)
  (args : list clight_expr) (in_cstrs : list Z) : bool :=
  forallb (fun pidx =>
    match nth_expr_opt args pidx with
    | Some a =>
        match arg_base_var_opt a with
        | Some pv => existsb (Z.eqb pv) (rb_cstrs rb)
        | None => false
        end
    | None => false
    end) in_cstrs.

Definition arg_ptr_base_bid (ae : abs_env) (rb : rel_bundle) (arg : clight_expr)
  : option (Z * Z) :=
  match rel_ptr_arg_av ae rb arg with
  | AVPtr bid ol oh _ => if Z.eqb ol oh then Some (bid, ol) else None
  | _ => None
  end.

Definition check_call_in_slots (ae : abs_env) (rb : rel_bundle) (fs : list flow_slot)
  (args : list clight_expr) (in_slots : list (Z * Z * btype * abs_val)) : bool :=
  forallb (fun '(pidx, off, ty, req_av) =>
    match nth_expr_opt args pidx with
    | Some a =>
        match arg_ptr_base_bid ae rb a with
        | Some (bid, aoff) =>
            match lookup_flow_slot fs bid (aoff + off) ty with
            | Some s => av_le (fs_av s) req_av
            | None => false
            end
        | None => false
        end
    | None => false
    end) in_slots.

Definition collect_mod_bids (ae : abs_env) (rb : rel_bundle)
  (args : list clight_expr) (mod_params : list Z) : option (list Z) :=
  match mod_params with
  | nil => None
  | _ =>
      let fix go (ps : list Z) : option (list Z) :=
        match ps with
        | nil => Some nil
        | pidx :: tl =>
            match nth_expr_opt args pidx with
            | Some a =>
                match arg_ptr_base_bid ae rb a, go tl with
                | Some (bid, _), Some rest => Some (bid :: rest)
                | _, _ => None
                end
            | None => None
            end
        end in
      go mod_params
  end.

Definition build_out_slots (ae : abs_env) (rb : rel_bundle)
  (args : list clight_expr) (out_slots : list (Z * Z * btype * abs_val))
  : list flow_slot :=
  flat_map (fun '(pidx, off, ty, av) =>
    match nth_expr_opt args pidx with
    | Some a =>
        match arg_ptr_base_bid ae rb a with
        | Some (bid, aoff) => [mk_flow_slot bid (aoff + off) ty av None]
        | None => nil
        end
    | None => nil
    end) out_slots.

Definition arg_ptr_const_off (args : list clight_expr) (pidx off : Z)
  : option (Z * Z) :=
  match nth_expr_opt args pidx with
  | Some a =>
      match ptr_var_const_offset a with
      | Some (v, aoff) => Some (v, aoff + off)
      | None => None
      end
  | None => None
  end.

Definition slot_disjoint_from_raws (ae : abs_env) (args : list clight_expr)
  (in_raws : list (Z * Z)) (s : flow_slot) : bool :=
  is_supported_mem_btype (fs_ty s) &&
  forallb (fun '(pidx, off) =>
    match arg_ptr_const_off args pidx off with
    | Some (v, aoff) =>
        if Z.gtb v 0 then
          match ae_get ae v with
          | AVPtr bid 0 0 _ =>
              negb (Z.eqb bid (fs_base s)) ||
              Z.leb (fs_off s + btype_elem_size (fs_ty s)) aoff ||
              Z.leb (aoff + list_hdr_size) (fs_off s)
          | _ => false
          end
        else false
    | None => false
    end) in_raws.

Definition call_post_slots (ae : abs_env) (rb : rel_bundle) (fs : list flow_slot)
  (dls : dlist_state) (args : list clight_expr) (cs : rel_callee_summary)
  : list flow_slot :=
  if rcs_preserves_slots cs then fs
  else
    let kept_dlist :=
      match rcs_dlist_spec cs with
      | Some dcs =>
          if dcs_mod_only_dlists dcs then
            match dcs_in_lists dcs, dcs_in_frees dcs with
            | nil, nil =>
                filter (fun s => slot_covered_by_frames ae (dl_frames dls) s ||
                                 slot_disjoint_from_raws ae args (dcs_in_raws dcs) s) fs
            | _, _ => preserve_frame_slots ae (dl_frames dls) fs
            end
          else nil
      | None => nil
      end in
    let kept_disj :=
      match collect_mod_bids ae rb args (rcs_mod_params cs) with
      | Some mbids =>
          filter (fun s => negb (z_in_list (fs_base s) mbids)) fs
      | None => nil
      end in
    let base_kept :=
      match rcs_dlist_spec cs with
      | Some dcs => if dcs_mod_only_dlists dcs then kept_dlist else kept_disj
      | None => kept_disj
      end in
    build_out_slots ae rb args (rcs_out_slots cs) ++ base_kept.

Definition call_post_rel (rb : rel_bundle) (args : list clight_expr)
  (cs : rel_callee_summary) : rel_bundle :=
  if rcs_preserves_slots cs then rb
  else
    let mod_vars :=
      flat_map (fun pidx =>
        match nth_expr_opt args pidx with
        | Some a => match arg_base_var_opt a with Some v => [v] | None => nil end
        | None => nil
        end) (rcs_mod_params cs) in
    let all_mod_resolved :=
      match rcs_mod_params cs with
      | nil => false
      | _ => Z.eqb (Z.of_nat (length mod_vars)) (Z.of_nat (length (rcs_mod_params cs)))
      end in
    let dbs := rb_dbs rb in
    let disj_all (v : Z) : bool :=
      all_mod_resolved && forallb (fun mv => pair_distinct dbs v mv) mod_vars in
    mk_rel_bundle
      (rb_rels rb)
      (filter disj_all (rb_cstrs rb))
      (filter (fun '(p, _) => disj_all p) (rb_cbnds rb))
      (filter (fun a => disj_all (cba_ptr a)) (rb_cals rb))
      (filter (fun cp => disj_all (cpe_dst cp) && disj_all (cpe_src cp)) (rb_cps rb))
      (filter (fun a => disj_all (bia_src a)) (rb_bias rb))
      dbs.

Definition apply_ret_lin (ae : abs_env) (rb : rel_bundle)
  (dst : Z) (args : list clight_expr) (ret_lin : option (Z * Z * Z * int_repr))
  : list ptr_rel :=
  match ret_lin with
  | None => nil
  | Some (p1, p2, bias, ir) =>
      match nth_expr_opt args p1, nth_expr_opt args p2 with
      | Some a1, Some a2 =>
          match arg_int_var_opt ir a1, arg_int_var_opt ir a2 with
          | Some v1, Some v2 =>
              if negb (Z.eqb v1 dst) && negb (Z.eqb v2 dst) then
                let add_rel := [PRAddDef dst ir v1 ir v2 ir bias] in
                let step_diff :=
                  match av_bounds_for_repr ir (ae_get ae v2) with
                  | Some (lo2, _) =>
                      PRDiffLe v1 ir dst ir (-(lo2 + bias)) ::
                      flat_map (fun r =>
                        match r with
                        | PRDiffLe x xir y yir d =>
                            if Z.eqb y v1 && int_repr_eqb yir ir && negb (Z.eqb x dst) then
                              [PRDiffLe x xir dst ir (d - (lo2 + bias))]
                            else nil
                        | _ => nil
                        end) (rb_rels rb)
                  | None => nil
                  end in
                let ub_rels :=
                  flat_map (fun r =>
                    match r with
                    | PRSubDef av air len lir a_v air2 sb =>
                        if int_repr_eqb air ir && int_repr_eqb lir ir &&
                           int_repr_eqb air2 ir && Z.eqb a_v v1 && Z.eqb sb (-bias) &&
                           negb (Z.eqb len dst) then
                          match rel_diff_ub (rb_rels rb) v2 ir av ir with
                          | Some d_va => [PRDiffLe dst ir len ir d_va]
                          | None => nil
                          end
                        else nil
                    | _ => nil
                    end) (rb_rels rb) in
                add_rel ++ step_diff ++ ub_rels
              else nil
          | _, _ => nil
          end
      | _, _ => nil
      end
  end.

Definition check_and_apply_call_dlist (dls : dlist_state) (args : list clight_expr)
  (cs : rel_callee_summary) : option dlist_state :=
  if rcs_preserves_slots cs then Some dls
  else
    match rcs_dlist_spec cs with
    | None =>
        (* Callee has no dlist spec: preserve dls if all modified ranges are in dl_frames *)
        let all_in_frames :=
          match rcs_mod_frame_ranges cs with
          | nil => false
          | rs =>
              forallb (fun '(pidx, lo, hi) =>
                match arg_ptr_const_off args pidx 0 with
                | Some (v, 0) =>
                    existsb (fun '(fv, flo, fhi) =>
                      Z.eqb fv v && Z.leb flo lo && Z.leb hi fhi) (dl_frames dls)
                | _ => false
                end) rs
          end in
        if all_in_frames then Some dls else Some empty_dlist_state
    | Some dcs =>
        if match dl_phase dls with DPNone => true | _ => false end then
          let ok_lists :=
            forallb (fun '(pidx, off, max_hi, req_ne) =>
              match arg_ptr_const_off args pidx off with
              | Some (v, tot_off) =>
                  match find_dle_at v tot_off (dl_lists dls) with
                  | Some (e, 0) => Z.leb (dle_hi e) max_hi && implb req_ne (dle_nonempty e)
                  | _ =>
                      if Z.eqb tot_off 0 then
                        match find_dla v (dl_aliases dls) with
                        | Some a =>
                            implb req_ne (dla_nonempty a) &&
                            forallb (fun lid =>
                              existsb (fun e => Z.eqb (dle_id e) lid && Z.leb (dle_hi e) max_hi)
                                (dl_lists dls)) (dla_lids a)
                        | None => false
                        end
                      else false
                  end
              | None => false
              end) (dcs_in_lists dcs) in
          let ok_raws :=
            forallb (fun '(pidx, off) =>
              match arg_ptr_const_off args pidx off with
              | Some (v, tot_off) =>
                  match find_dre_at v tot_off (dl_raws dls) with
                  | Some (_, 0) => true
                  | _ => false
                  end
              | None => false
              end) (dcs_in_raws dcs) in
          let ok_frees :=
            forallb (fun '(pidx, off) =>
              match arg_ptr_const_off args pidx off with
              | Some (v, tot_off) =>
                  match find_dfe_at v tot_off (dl_frees dls) with
                  | Some (_, 0) => true
                  | _ => false
                  end
              | None => false
              end) (dcs_in_frees dcs) in
          let ok_node :=
            match dcs_in_node dcs with
            | None => true
            | Some (ipidx, lpidx, req_ns) =>
                match arg_ptr_const_off args ipidx 0, arg_ptr_const_off args lpidx 0 with
                | Some (iv, 0), Some (lv, loff) =>
                    match find_dnv iv (dl_nodes dls) with
                    | Some dn =>
                        implb req_ns (dnv_non_sent dn) &&
                        match find_dle_at lv loff (dl_lists dls) with
                        | Some (e, 0) => z_in_list (dle_id e) (dnv_lids dn)
                        | _ =>
                            if Z.eqb loff 0 && Z.eqb (dnv_alias_var dn) lv then true
                            else false
                        end
                    | None => false
                    end
                | _, _ => false
                end
            end in
          if ok_lists && ok_raws && ok_frees && ok_node then
            (* Apply promotions (raw -> list), free consumption, and hi_delta updates *)
            let promoted_rids :=
              flat_map (fun '(pidx, off) =>
                match arg_ptr_const_off args pidx off with
                | Some (v, tot_off) =>
                    match find_dre_at v tot_off (dl_raws dls) with
                    | Some (r, 0) => [dre_id r]
                    | _ => nil
                    end
                | None => nil
                end) (dcs_promotes_raw dcs) in
            let promoted_lists :=
              flat_map (fun '(pidx, off) =>
                match arg_ptr_const_off args pidx off with
                | Some (v, tot_off) =>
                    match find_dre_at v tot_off (dl_raws dls) with
                    | Some (r, 0) => [mk_dl_list_entry (dre_id r) (dre_var r) (dre_off r) 0 false]
                    | _ => nil
                    end
                | None => nil
                end) (dcs_promotes_raw dcs) in
            let raws' := filter (fun r => negb (z_in_list (dre_id r) promoted_rids)) (dl_raws dls) in
            let consumed_fid :=
              match dcs_consumes_free dcs with
              | Some (pidx, off) =>
                  match arg_ptr_const_off args pidx off with
                  | Some (v, tot_off) =>
                      match find_dfe_at v tot_off (dl_frees dls) with
                      | Some (f, 0) => Some (dfe_id f)
                      | _ => None
                      end
                  | None => None
                  end
              | None => None
              end in
            let frees' :=
              match consumed_fid with
              | Some fid => filter (fun f => negb (Z.eqb (dfe_id f) fid)) (dl_frees dls)
              | None => dl_frees dls
              end in
            let delta_for_lid (lid : Z) : option Z :=
              let fix go (xs : list (Z * Z * Z)) : option Z :=
                match xs with
                | nil => None
                | (pidx, off, hd) :: tl =>
                    match arg_ptr_const_off args pidx off with
                    | Some (v, tot_off) =>
                        match find_dle_at v tot_off (dl_lists dls) with
                        | Some (e, 0) => if Z.eqb (dle_id e) lid then Some hd else go tl
                        | _ =>
                            if Z.eqb tot_off 0 then
                              match find_dla v (dl_aliases dls) with
                              | Some a => if z_in_list lid (dla_lids a) then Some hd else go tl
                              | None => go tl
                              end
                            else go tl
                        end
                    | None => go tl
                    end
                end in
              go (dcs_out_lists dcs) in
            let lists' :=
              promoted_lists ++
              map (fun e =>
                match delta_for_lid (dle_id e) with
                | Some hd =>
                    mk_dl_list_entry (dle_id e) (dle_var e) (dle_off e)
                      (Z.min (dle_hi e + Z.max 0 hd) u32_max) false
                | None => e
                end) (dl_lists dls) in
            let aliases' :=
              map (fun a =>
                if existsb (fun lid => match delta_for_lid lid with Some _ => true | None => false end) (dla_lids a)
                then mk_dl_list_alias (dla_var a) (dla_lids a) false
                else a) (dl_aliases dls) in
            (* Drop cached nodes/adj/idx/num on mutated lists *)
            let mutated_lid (lid : Z) : bool :=
              match delta_for_lid lid with Some _ => true | None => false end in
            let nodes' :=
              filter (fun dn => negb (existsb mutated_lid (dnv_lids dn))) (dl_nodes dls) in
            let adj' :=
              filter (fun '(lid, _, _) => negb (mutated_lid lid)) (dl_adj dls) in
            let idx' :=
              filter (fun '(_, lid) => negb (mutated_lid lid)) (dl_idx_vars dls) in
            let num' :=
              filter (fun '(_, lid, _) => negb (mutated_lid lid)) (dl_num_vars dls) in
            let numa' :=
              filter (fun '(_, av) =>
                match find_dla av (dl_aliases dls) with
                | Some a => negb (existsb mutated_lid (dla_lids a))
                | None => false
                end) (dl_num_alias dls) in
            Some (mk_dlist_state lists' aliases' raws' frees' nodes' adj' idx' num' numa'
                    (dl_frames dls) DPNone)
          else None
        else None
    end.

(* ========================================================================= *)
(* 5. Unified CFG node and fixpoint checker                                  *)
(* ========================================================================= *)

Definition check_cfg_node_rel (callees : list rel_callee_summary)
  (plans : alloc_plan_map) (inv : rel_inv_map) (nd : cfg_node)
  : validation_result unit :=
  match rel_inv_lookup inv (cn_pc nd) with
  | None => VErr (ControlFlowMismatch 503)
  | Some st =>
      let ae := rs_env st in
      let fs := rs_slots st in
      let rb := rs_rel st in
      let dls := rs_dl st in
      match cn_instr nd with
      | CISkip next =>
          check_rel_edge inv st next
      | CISet dst rhs next =>
          if Z.gtb dst 0 && rel_expr_ub_ok ae rb rhs then
            let ae' := ae_set ae dst (rel_expr_eval_av ae rb rhs) in
            let fs' := clear_flow_alias dst fs in
            let rb' := rel_transfer_set ae rb dst rhs in
            let dls' := dlist_transfer_set dls dst rhs in
            check_rel_edge inv (mk_rel_state ae' fs' rb' dls') next
          else VErr (TypeOrSignednessMismatch 510)
      | CIBranchLt vid bound t_next f_next =>
          if Z.gtb vid 0 && av_is_i32_safe (ae_get ae vid) then
            let cur := ae_get ae vid in
            let ae_t := ae_set ae vid (refine_lt_true cur bound) in
            let ae_f := ae_set ae vid (refine_lt_false cur bound) in
            let fs_t := refine_flow_slots_from_env ae_t fs in
            let fs_f := refine_flow_slots_from_env ae_f fs in
            vbind (check_rel_edge inv (mk_rel_state ae_t fs_t rb dls) t_next)
                  (fun _ => check_rel_edge inv (mk_rel_state ae_f fs_f rb dls) f_next)
          else VErr (ControlFlowMismatch 511)
      | CIBranchCmp op lhs rhs t_next f_next =>
          if is_cmp_binop op && abs_expr_ub_free ae lhs && abs_expr_ub_free ae rhs &&
             abs_int_binop_ub_free op (clight_typeof lhs) (clight_typeof rhs)
               (BTint BI32 BSigned false) (abs_eval_expr ae lhs) (abs_eval_expr ae rhs) then
            let can_ref := rel_branch_cmp_can_refine ae lhs rhs in
            let ae_t := if can_ref then refine_env_cmp ae op lhs rhs else ae in
            let ae_f := if can_ref then refine_env_cmp ae (negate_cmp_op op) lhs rhs else ae in
            let fs_t := refine_flow_slots_from_env ae_t fs in
            let fs_f := refine_flow_slots_from_env ae_f fs in
            let rb_t := rel_transfer_branch_cmp ae_t rb op lhs rhs in
            let rb_f := rel_transfer_branch_cmp ae_f rb (negate_cmp_op op) lhs rhs in
            let dls_t := dlist_transfer_branch_cmp dls op lhs rhs true in
            let dls_f := dlist_transfer_branch_cmp dls op lhs rhs false in
            vbind (check_rel_edge inv (mk_rel_state ae_t fs_t rb_t dls_t) t_next)
                  (fun _ => check_rel_edge inv (mk_rel_state ae_f fs_f rb_f dls_f) f_next)
          else VErr (TypeOrSignednessMismatch 515)
      | CIBranchBool cond t_next f_next =>
          if rel_expr_ub_ok ae rb cond && rel_cond_bool_typed ae rb cond then
            let ae_t := rel_branch_bool_env ae cond true in
            let ae_f := rel_branch_bool_env ae cond false in
            let fs_t := refine_flow_slots_from_env ae_t fs in
            let fs_f := refine_flow_slots_from_env ae_f fs in
            let rb_t := rel_transfer_branch_bool_cond ae_t rb cond true in
            let rb_f := rel_transfer_branch_bool_cond ae_f rb cond false in
            vbind (check_rel_edge inv (mk_rel_state ae_t fs_t rb_t dls) t_next)
                  (fun _ => check_rel_edge inv (mk_rel_state ae_f fs_f rb_f dls) f_next)
          else VErr (TypeOrSignednessMismatch 516)
      | CISwitch scrut cases default_pc =>
          if abs_expr_ub_free ae scrut &&
             match clight_typeof scrut, abs_eval_expr ae scrut with
             | BTint _ BSigned false, v => av_is_i32_safe v
             | BTint _ BUnsigned false, v => av_is_u32_safe v
             | BTlong BSigned false, v => av_is_i64_safe v
             | BTlong BUnsigned false, v => av_is_u64_safe v
             | _, _ => false
             end then
            let ae_def := refine_switch_default ae scrut cases in
            let fs_def := refine_flow_slots_from_env ae_def fs in
            vbind (check_rel_switch_cases inv st scrut cases)
                  (fun _ => check_rel_edge inv (mk_rel_state ae_def fs_def rb dls) default_pc)
          else VErr (TypeOrSignednessMismatch 526)
      | CIBoundsCheck pvar esz next =>
          if Z.gtb pvar 0 &&
             (abs_ptr_deref_safe (ae_get ae pvar) esz ||
              match rel_ptr_expr_info ae (rb_rels rb) (rb_cstrs rb) (KETemp pvar (BTpointer (BTint BI8 BUnsigned false) false)) with
              | Some (rem, _) => Z.ltb 0 esz && Z.leb esz rem
              | None => false
              end) then
            check_rel_edge inv st next
          else VErr (ControlFlowMismatch 512)
      | CILoad dst ptr elem_ty next =>
          if Z.gtb dst 0 && is_supported_mem_btype elem_ty &&
             rel_expr_ub_ok ae rb ptr &&
             match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
             rel_ptr_access_ok ae rb dls ptr elem_ty then
            let ptr_av := rel_expr_eval_av ae rb ptr in
            let dls' := dlist_transfer_load dls dst ptr elem_ty in
            let res_av := rel_load_result_av fs dls dls' dst ptr_av ptr elem_ty in
            let fs' := record_flow_load_alias dst ptr_av elem_ty fs in
            let rb' := rel_transfer_load ae rb dst ptr elem_ty in
            check_rel_edge inv (mk_rel_state (ae_set ae dst res_av) fs' rb' dls') next
          else VErr (ControlFlowMismatch 517)
      | CIStore ptr rhs elem_ty next =>
          if is_supported_mem_btype elem_ty &&
             rel_expr_ub_ok ae rb ptr && rel_expr_ub_ok ae rb rhs &&
             match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
             rel_ptr_access_ok ae rb dls ptr elem_ty &&
             av_le (rel_expr_eval_av ae rb rhs) (av_of_loaded_btype elem_ty) then
            let ptr_av := rel_expr_eval_av ae rb ptr in
            let rhs_av := rel_expr_eval_av ae rb rhs in
            let rb' := rel_transfer_store ae rb ptr rhs elem_ty in
            match dlist_transfer_store dls ptr rhs elem_ty with
            | Some dls' =>
                let fs' :=
                  if store_in_frame dls ptr elem_ty || dlist_is_raw_only dls then
                    update_flow_slots_by_store fs ptr_av rhs_av elem_ty
                  else
                    preserve_frame_slots ae (dl_frames dls) fs in
                check_rel_edge inv (mk_rel_state ae fs' rb' dls') next
            | None =>
                let fs' := update_flow_slots_by_store fs ptr_av rhs_av elem_ty in
                check_rel_edge inv (mk_rel_state ae fs' rb' empty_dlist_state) next
            end
          else VErr (ControlFlowMismatch 518)
      | CIAlloc var_id base_id byte_size align next =>
          if Z.gtb var_id 0 && Z.ltb 0 byte_size && Z.ltb 0 align &&
             Z.leb byte_size u64_max &&
             (negb (Z.gtb base_id 0) ||
              (ae_base_fresh ae var_id base_id && flow_slots_base_fresh fs base_id)) then
            let av :=
              if Z.gtb base_id 0 then AVPtr base_id 0 0 byte_size
              else AVPtrBound 0 0 byte_size align in
            let ae' := ae_set ae var_id av in
            let fs' := clear_flow_alias var_id fs in
            let rb' := rel_transfer_alloc ae rb var_id in
            let dls' := dlist_transfer_alloc dls var_id byte_size (alloc_plan_lookup plans (cn_pc nd)) in
            check_rel_edge inv (mk_rel_state ae' fs' rb' dls') next
          else VErr (ControlFlowMismatch 519)
      | CIExternPure args next =>
          if forallb (rel_expr_ub_ok ae rb) args then check_rel_edge inv st next
          else VErr (TypeOrSignednessMismatch 520)
      | CICall ret_dst callee_id args next =>
          match lookup_rel_callee_summary callees callee_id with
          | None => VErr (ControlFlowMismatch 521)
          | Some cs =>
              if check_rel_call_args ae rb args (rcs_arg_reqs cs) &&
                 check_call_in_rels ae rb args (rcs_in_rels cs) &&
                 check_call_in_cstrs rb args (rcs_in_cstrs cs) &&
                 check_call_in_slots ae rb fs args (rcs_in_slots cs) then
                match check_and_apply_call_dlist dls args cs with
                | None => VErr (ControlFlowMismatch 528)
                | Some dls_call =>
                    let fs_call := call_post_slots ae rb fs dls args cs in
                    let rb_call := call_post_rel rb args cs in
                    match ret_dst, rcs_ret_av cs with
                    | None, _ =>
                        check_rel_edge inv (mk_rel_state ae fs_call rb_call dls_call) next
                    | Some d, Some rav =>
                        if Z.gtb d 0 then
                          let ae' := ae_set ae d rav in
                          let fs' := clear_flow_alias d fs_call in
                          let rb_k := kill_rel_bundle d rb_call in
                          let lin_rels := apply_ret_lin ae rb d args (rcs_ret_lin cs) in
                          let rb' :=
                            mk_rel_bundle (lin_rels ++ rb_rels rb_k)
                              (rb_cstrs rb_k) (rb_cbnds rb_k) (rb_cals rb_k)
                              (rb_cps rb_k) (rb_bias rb_k) (rb_dbs rb_k) in
                          let dls' := kill_dlist_var d dls_call in
                          check_rel_edge inv (mk_rel_state ae' fs' rb' dls') next
                        else VErr (ControlFlowMismatch 522)
                    | Some _, None => VErr (ControlFlowMismatch 523)
                    end
                end
              else VErr (ControlFlowMismatch 524)
          end
      | CIReturn expr =>
          if rel_expr_ub_ok ae rb expr then VOk tt
          else VErr (TypeOrSignednessMismatch 513)
      | CIReturnVoid => VOk tt
      end
  end.

Fixpoint check_cfg_nodes_rel (callees : list rel_callee_summary)
  (plans : alloc_plan_map) (inv : rel_inv_map) (nds : list cfg_node)
  : validation_result unit :=
  match nds with
  | nil => VOk tt
  | nd :: tl =>
      vbind (check_cfg_node_rel callees plans inv nd)
            (fun _ => check_cfg_nodes_rel callees plans inv tl)
  end.

Definition check_cfg_fixpoint_rel (f : cfg_func) (init_st : rel_state)
  (plans : alloc_plan_map) (callees : list rel_callee_summary) (inv : rel_inv_map)
  : validation_result unit :=
  if rel_inv_slots_supported inv &&
     ae_le (cg_entry_env f) (rs_env init_st) &&
     ae_le (rs_env init_st) (cg_entry_env f) then
    vbind (check_rel_edge inv init_st (cg_entry f))
          (fun _ => check_cfg_nodes_rel callees plans inv (cg_nodes f))
  else VErr (ControlFlowMismatch 527).

(* ========================================================================= *)
(* 6. Module-level DAG checker for relational + flow + dlist summaries       *)
(* ========================================================================= *)

Record cfg_rel_module_entry : Type := mk_cfg_rel_mod_entry {
  crme_id : Z;
  crme_params : list Z;
  crme_func : cfg_func;
  crme_init_state : rel_state;
  crme_alloc_plans : alloc_plan_map;
  crme_inv : rel_inv_map;
  crme_summary : rel_callee_summary;
}.

Definition check_entry_in_slots (entry_ae : abs_env) (params : list Z)
  (init_slots : list flow_slot) (in_slots : list (Z * Z * btype * abs_val)) : bool :=
  forallb (fun s =>
    match fs_alias s with
    | Some _ => false
    | None =>
        existsb (fun '(pidx, off, ty, req_av) =>
          match nth_z_opt params pidx with
          | Some pvar =>
              match ae_get entry_ae pvar with
              | AVPtr pbid 0 0 _ =>
                  Z.eqb (fs_base s) pbid && Z.eqb (fs_off s) off &&
                  btype_eqb (fs_ty s) ty && av_le req_av (fs_av s)
              | _ => false
              end
          | None => false
          end) in_slots
    end) init_slots.

Definition instantiate_param_ptr_rel (params : list Z) (r : ptr_rel) : option ptr_rel :=
  match r with
  | PRRemGe pidx c vidx ir bias =>
      match nth_z_opt params pidx, nth_z_opt params vidx with
      | Some pv, Some vv => Some (PRRemGe pv c vv ir bias)
      | _, _ => None
      end
  | PRDiffLe lidx lir ridx rir bnd =>
      match nth_z_opt params lidx, nth_z_opt params ridx with
      | Some lv, Some rv => Some (PRDiffLe lv lir rv rir bnd)
      | _, _ => None
      end
  | _ => None
  end.

Definition check_entry_rel_bundle (params : list Z) (init_rb : rel_bundle)
  (in_rels : list ptr_rel) (in_cstrs : list Z) : bool :=
  let param_rels :=
    flat_map (fun r => match instantiate_param_ptr_rel params r with Some r' => [r'] | None => nil end)
      in_rels in
  let param_cstrs :=
    flat_map (fun pidx => match nth_z_opt params pidx with Some pv => [pv] | None => nil end)
      in_cstrs in
  forallb (fun r => existsb (ptr_rel_eqb r) param_rels) (rb_rels init_rb) &&
  forallb (fun p => existsb (Z.eqb p) param_cstrs) (rb_cstrs init_rb) &&
  match rb_cbnds init_rb, rb_cals init_rb, rb_cps init_rb, rb_bias init_rb, rb_dbs init_rb with
  | nil, nil, nil, nil, nil => true
  | _, _, _, _, _ => false
  end.

Definition check_entry_dlist (params : list Z) (init_dl : dlist_state)
  (dcs_opt : option dlist_callee_spec) : bool :=
  match dl_phase init_dl, dl_aliases init_dl, dl_adj init_dl,
        dl_idx_vars init_dl, dl_num_vars init_dl, dl_num_alias init_dl, dl_frames init_dl with
  | DPNone, nil, nil, nil, nil, nil, nil =>
      match dcs_opt with
      | None =>
          match dl_lists init_dl, dl_raws init_dl, dl_frees init_dl, dl_nodes init_dl with
          | nil, nil, nil, nil => true
          | _, _, _, _ => false
          end
      | Some dcs =>
          forallb (fun e =>
            existsb (fun '(pidx, off, max_hi, req_ne) =>
              match nth_z_opt params pidx with
              | Some pv =>
                  Z.eqb (dle_var e) pv && Z.eqb (dle_off e) off &&
                  Z.leb max_hi (dle_hi e) && implb (dle_nonempty e) req_ne
              | None => false
              end) (dcs_in_lists dcs)) (dl_lists init_dl) &&
          forallb (fun r =>
            existsb (fun '(pidx, off) =>
              match nth_z_opt params pidx with
              | Some pv => Z.eqb (dre_var r) pv && Z.eqb (dre_off r) off
              | None => false
              end) (dcs_in_raws dcs)) (dl_raws init_dl) &&
          forallb (fun f =>
            existsb (fun '(pidx, off) =>
              match nth_z_opt params pidx with
              | Some pv => Z.eqb (dfe_var f) pv && Z.eqb (dfe_off f) off
              | None => false
              end) (dcs_in_frees dcs)) (dl_frees init_dl) &&
          forallb (fun dn =>
            match dcs_in_node dcs with
            | Some (ipidx, lpidx, req_ns) =>
                match nth_z_opt params ipidx, nth_z_opt params lpidx with
                | Some ipv, Some lpv =>
                    Z.eqb (dnv_var dn) ipv && implb (dnv_non_sent dn) req_ns &&
                    Z.eqb (dnv_alias_var dn) 0 &&
                    forallb (fun lid =>
                      existsb (fun e => Z.eqb (dle_id e) lid && Z.eqb (dle_var e) lpv) (dl_lists init_dl))
                      (dnv_lids dn)
                | _, _ => false
                end
            | None => false
            end) (dl_nodes init_dl)
      end
  | _, _, _, _, _, _, _ => false
  end.

Definition check_return_lin_at_node (st : rel_state) (params : list Z)
  (expr : clight_expr) (ret_lin : option (Z * Z * Z * int_repr)) : bool :=
  match ret_lin with
  | None => true
  | Some (p1, p2, bias, ir) =>
      match nth_z_opt params p1, nth_z_opt params p2, unwrap_int_temp expr with
      | Some v1, Some v2, Some (rv, rir) =>
          int_repr_eqb rir ir &&
          existsb (fun r =>
            match r with
            | PRAddDef d dir a air b bir sb =>
                Z.eqb d rv && int_repr_eqb dir ir &&
                int_repr_eqb air ir && int_repr_eqb bir ir && Z.eqb sb bias &&
                ((Z.eqb a v1 && Z.eqb b v2) || (Z.eqb a v2 && Z.eqb b v1))
            | _ => false
            end) (rb_rels (rs_rel st))
      | _, _, _ => false
      end
  end.

Definition check_return_out_slots (entry_ae : abs_env) (params : list Z)
  (st : rel_state) (out_slots : list (Z * Z * btype * abs_val)) : bool :=
  forallb (fun '(pidx, off, ty, out_av) =>
    match nth_z_opt params pidx with
    | Some pv =>
        match ae_get entry_ae pv with
        | AVPtr pbid 0 0 _ =>
            match lookup_flow_slot (rs_slots st) pbid off ty with
            | Some s => av_le (fs_av s) out_av
            | None => false
            end
        | _ => false
        end
    | None => false
    end) out_slots.

Definition check_return_dlist (params : list Z) (init_dl : dlist_state)
  (st : rel_state) (dcs_opt : option dlist_callee_spec) : bool :=
  match dcs_opt with
  | None => true
  | Some dcs =>
      match dl_phase (rs_dl st) with
      | DPNone =>
          forallb (fun '(pidx, off, hi_delta) =>
            match nth_z_opt params pidx with
            | Some pv =>
                existsb (fun e =>
                  Z.eqb (dle_var e) pv && Z.eqb (dle_off e) off &&
                  match find_dle_at pv off (dl_lists init_dl) with
                  | Some (e0, 0) => Z.leb (dle_hi e) (Z.min (dle_hi e0 + Z.max 0 hi_delta) u32_max)
                  | _ => Z.leb (dle_hi e) (Z.max 0 hi_delta)
                  end) (dl_lists (rs_dl st))
            | None => false
            end) (dcs_out_lists dcs)
      | _ => false
      end
  end.

Fixpoint check_rel_return_summary (entry_ae : abs_env) (params : list Z)
  (init_dl : dlist_state) (inv : rel_inv_map) (cs : rel_callee_summary)
  (nds : list cfg_node) : bool :=
  match nds with
  | nil => true
  | nd :: tl =>
      let ok_nd :=
        match cn_instr nd with
        | CIReturn expr =>
            match rel_inv_lookup inv (cn_pc nd), rcs_ret_av cs with
            | Some st, Some rav =>
                av_le (rel_expr_eval_av (rs_env st) (rs_rel st) expr) rav &&
                check_return_lin_at_node st params expr (rcs_ret_lin cs) &&
                check_return_out_slots entry_ae params st (rcs_out_slots cs) &&
                check_return_dlist params init_dl st (rcs_dlist_spec cs)
            | _, _ => false
            end
        | CIReturnVoid =>
            match rel_inv_lookup inv (cn_pc nd) with
            | Some st =>
                check_return_out_slots entry_ae params st (rcs_out_slots cs) &&
                check_return_dlist params init_dl st (rcs_dlist_spec cs)
            | None => false
            end
        | _ => true
        end in
      ok_nd && check_rel_return_summary entry_ae params init_dl inv cs tl
  end.

Fixpoint cfg_rel_is_slot_preserving (verified : list rel_callee_summary)
  (nds : list cfg_node) : bool :=
  match nds with
  | nil => true
  | nd :: tl =>
      let ok_nd :=
        match cn_instr nd with
        | CIStore _ _ _ _ => false
        | CICall _ cid _ _ =>
            match lookup_rel_callee_summary verified cid with
            | Some cs => rcs_preserves_slots cs
            | None => false
            end
        | _ => true
        end in
      ok_nd && cfg_rel_is_slot_preserving verified tl
  end.

Definition check_mod_frame_ranges_ok (entry_ae : abs_env) (params : list Z)
  (verified : list rel_callee_summary) (inv : rel_inv_map)
  (ranges : list (Z * Z * Z)) (nds : list cfg_node) : bool :=
  match ranges with
  | nil => true
  | _ =>
      let alloc_bids :=
        flat_map (fun nd =>
          match cn_instr nd with
          | CIAlloc _ bid _ _ _ => if Z.gtb bid 0 then [bid] else nil
          | _ => nil
          end) nds in
      forallb (fun nd =>
        match cn_instr nd with
        | CIStore ptr _ elem_ty _ =>
            match rel_inv_lookup inv (cn_pc nd) with
            | Some st =>
                match rel_expr_eval_av (rs_env st) (rs_rel st) ptr with
                | AVPtr bid ol oh _ =>
                    z_in_list bid alloc_bids ||
                    existsb (fun '(pidx, lo, hi) =>
                      match nth_z_opt params pidx with
                      | Some pv =>
                          match ae_get entry_ae pv with
                          | AVPtr pbid 0 0 _ =>
                              Z.eqb bid pbid && Z.leb lo ol &&
                              Z.leb (oh + btype_elem_size elem_ty) hi
                          | _ => false
                          end
                      | None => false
                      end) ranges
                | _ => false
                end
            | None => false
            end
        | CICall _ cid _ _ =>
            match lookup_rel_callee_summary verified cid with
            | Some cs => rcs_preserves_slots cs
            | None => false
            end
        | _ => true
        end) nds
  end.

Definition check_dcs_mod_only_dlists (verified : list rel_callee_summary)
  (inv : rel_inv_map) (dcs_opt : option dlist_callee_spec) (nds : list cfg_node) : bool :=
  match dcs_opt with
  | Some dcs =>
      if dcs_mod_only_dlists dcs then
        forallb (fun nd =>
          match cn_instr nd with
          | CIStore ptr rhs elem_ty _ =>
              match rel_inv_lookup inv (cn_pc nd) with
              | Some st =>
                  negb (store_in_frame (rs_dl st) ptr elem_ty) &&
                  match dlist_transfer_store (rs_dl st) ptr rhs elem_ty with
                  | Some _ => true
                  | None => false
                  end
              | None => false
              end
          | CICall _ cid _ _ =>
              match lookup_rel_callee_summary verified cid with
              | Some cs =>
                  rcs_preserves_slots cs ||
                  match rcs_dlist_spec cs with
                  | Some cdcs => dcs_mod_only_dlists cdcs
                  | None => false
                  end
              | None => false
              end
          | _ => true
          end) nds
      else true
  | None => true
  end.

Definition check_mod_params_ok (entry_ae : abs_env) (params : list Z)
  (verified : list rel_callee_summary) (inv : rel_inv_map)
  (mod_params : list Z) (nds : list cfg_node) : bool :=
  match mod_params with
  | nil => true
  | _ =>
      let alloc_bids :=
        flat_map (fun nd =>
          match cn_instr nd with
          | CIAlloc _ bid _ _ _ => if Z.gtb bid 0 then [bid] else nil
          | _ => nil
          end) nds in
      let param_bids :=
        flat_map (fun pidx =>
          match nth_z_opt params pidx with
          | Some pv =>
              match ae_get entry_ae pv with
              | AVPtr pbid 0 0 _ => [pbid]
              | _ => nil
              end
          | None => nil
          end) mod_params in
      let allowed_bids := alloc_bids ++ param_bids in
      Z.eqb (Z.of_nat (length param_bids)) (Z.of_nat (length mod_params)) &&
      forallb (fun nd =>
        match cn_instr nd with
        | CIStore ptr _ _ _ =>
            match rel_inv_lookup inv (cn_pc nd) with
            | Some st =>
                match rel_expr_eval_av (rs_env st) (rs_rel st) ptr with
                | AVPtr bid _ _ _ => z_in_list bid allowed_bids
                | _ => false
                end
            | None => false
            end
        | CICall _ cid args _ =>
            match lookup_rel_callee_summary verified cid, rel_inv_lookup inv (cn_pc nd) with
            | Some cs, Some st =>
                rcs_preserves_slots cs ||
                match collect_mod_bids (rs_env st) (rs_rel st) args (rcs_mod_params cs) with
                | Some mbids => forallb (fun b => z_in_list b allowed_bids) mbids
                | None => false
                end
            | _, _ => false
            end
        | _ => true
        end) nds
  end.

Fixpoint check_cfg_module_rel_aux (verified : list rel_callee_summary)
  (entries : list cfg_rel_module_entry) : validation_result unit :=
  match entries with
  | nil => VOk tt
  | e :: tl =>
      let cs := crme_summary e in
      let entry_ae := cg_entry_env (crme_func e) in
      let init_st := crme_init_state e in
      let nds := cg_nodes (crme_func e) in
      let callable_ok :=
        if rcs_callable cs then
          check_param_reqs entry_ae (crme_params e) (rcs_arg_reqs cs) &&
          check_entry_in_slots entry_ae (crme_params e) (rs_slots init_st) (rcs_in_slots cs) &&
          check_entry_rel_bundle (crme_params e) (rs_rel init_st) (rcs_in_rels cs) (rcs_in_cstrs cs) &&
          check_entry_dlist (crme_params e) (rs_dl init_st) (rcs_dlist_spec cs) &&
          check_rel_return_summary entry_ae (crme_params e) (rs_dl init_st) (crme_inv e) cs nds &&
          (negb (rcs_preserves_slots cs) || cfg_rel_is_slot_preserving verified nds) &&
          check_mod_params_ok entry_ae (crme_params e) verified (crme_inv e) (rcs_mod_params cs) nds &&
          check_mod_frame_ranges_ok entry_ae (crme_params e) verified (crme_inv e) (rcs_mod_frame_ranges cs) nds &&
          check_dcs_mod_only_dlists verified (crme_inv e) (rcs_dlist_spec cs) nds
        else true in
      if Z.eqb (rcs_id cs) (crme_id e) && callable_ok then
        vbind (check_cfg_fixpoint_rel (crme_func e) init_st (crme_alloc_plans e) verified (crme_inv e))
              (fun _ => check_cfg_module_rel_aux (cs :: verified) tl)
      else VErr (ControlFlowMismatch 525)
  end.

Definition check_cfg_module_rel (entries : list cfg_rel_module_entry) : validation_result unit :=
  check_cfg_module_rel_aux nil entries.

Lemma strip_ptr_casts_var_pure_temp : forall ptr pid,
  strip_ptr_casts_var ptr = Some pid ->
  expr_is_pure_temp ptr = true.
Proof.
  induction ptr; intros pid Hs; simpl in *; try discriminate.
  - destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (Z.gtb tid 0) eqn:Hp; [reflexivity | discriminate].
  - destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (clight_typeof ptr) as [| | | |et1 vol1| | | |]; try discriminate; destruct vol1; try discriminate.
    eapply IHptr; exact Hs.
Qed.

Lemma expr_int_bounds_pure_temp : forall ae e r,
  expr_int_bounds ae e = Some r ->
  expr_is_pure_temp e = true.
Proof.
  intros ae e r Hb; unfold expr_int_bounds in Hb.
  destruct (abs_expr_ub_free ae e) eqn:Hub; [|discriminate].
  eapply abs_expr_ub_free_pure_temp; exact Hub.
Qed.

Lemma rel_ptr_expr_info_pure_temp : forall ae rels cstrs e info,
  rel_ptr_expr_info ae rels cstrs e = Some info ->
  expr_is_pure_temp e = true.
Proof.
  intros ae rels cstrs e; induction e; intros info Hi; simpl in *; try discriminate.
  - destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (Z.gtb tid 0) eqn:Hp; [reflexivity | discriminate].
  - destruct op; try discriminate.
    destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (btype_eqb (clight_typeof e1) (BTpointer et false)); try discriminate.
    destruct (Z.ltb 0 (btype_elem_size et)); try discriminate.
    destruct (expr_int_bounds ae e2) as [[[ir lo] hi]|] eqn:Eb2; [|discriminate].
    destruct (Z.leb 0 lo); try discriminate.
    pose proof (expr_int_bounds_pure_temp _ _ _ Eb2) as Hp2.
    apply andb_true_iff; split; [|exact Hp2].
    destruct (rel_ptr_expr_info ae rels cstrs e1) as [[rp ap]|] eqn:Er1.
    + eapply IHe1; reflexivity.
    + destruct (Z.eqb (btype_elem_size et) 1); try discriminate.
      destruct (strip_ptr_casts_var e1) as [pid|] eqn:Esp; [|discriminate].
      eapply strip_ptr_casts_var_pure_temp; exact Esp.
  - destruct ty as [| | | |et vol| | | |]; try discriminate; destruct vol; try discriminate.
    destruct (clight_typeof e) as [| | | |et1 vol1| | | |]; try discriminate; destruct vol1; try discriminate.
    eapply IHe; exact Hi.
Qed.

Lemma rel_expr_ub_ok_pure_temp : forall ae rb e,
  rel_expr_ub_ok ae rb e = true ->
  expr_is_pure_temp e = true.
Proof.
  intros ae rb e Hub.
  unfold rel_expr_ub_ok, rel_expr_ub_free in Hub.
  apply orb_true_iff in Hub; destruct Hub as [Habs | Hrel].
  - eapply abs_expr_ub_free_pure_temp; exact Habs.
  - destruct e; try discriminate; destruct op; try discriminate.
    destruct ty as [|sz sg vol| | |et vol| | | |]; try discriminate.
    + destruct sz, sg, vol; try discriminate.
      destruct e1; try discriminate.
      destruct ty as [|sz1 sg1 vol1| | | | | | |]; try discriminate; destruct sz1, sg1, vol1; try discriminate.
      destruct e2; try discriminate.
      destruct ty as [|sz2 sg2 vol2| | | | | | |]; try discriminate; destruct sz2, sg2, vol2; try discriminate.
      apply andb_true_iff in Hrel; destruct Hrel as [Htid _].
      simpl; rewrite Htid; reflexivity.
    + destruct vol; try discriminate.
      destruct (rel_ptr_expr_info ae (rb_rels rb) (rb_cstrs rb) (KEBinop BAdd e1 e2 (BTpointer et false))) as [info|] eqn:Einfo.
      * eapply rel_ptr_expr_info_pure_temp; exact Einfo.
      * repeat rewrite andb_true_iff in Hrel; destruct Hrel as [[_ _] Hm].
        destruct (strip_ptr_casts_var e1) as [pid|] eqn:Esp; [|discriminate].
        destruct (expr_int_bounds ae e2) as [[[ir lo] hi]|] eqn:Eb2; [|discriminate].
        simpl; apply andb_true_iff; split;
          [eapply strip_ptr_casts_var_pure_temp; exact Esp | eapply expr_int_bounds_pure_temp; exact Eb2].
Qed.

