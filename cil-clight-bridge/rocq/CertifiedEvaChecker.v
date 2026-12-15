(** * CertifiedEvaChecker: Decidable, extractable post-fixpoint invariant
      checker over validated Clight functions, proved sound directly against
      CompCert 3.18 `Clight.eval_expr`, `ClightBigstep.exec_stmt`, and
      `Memory.Mem.load` / `Memory.Mem.store`.

    Removes Eva's OCaml engine, widening heuristics, and drop-in adapters from
    the TCB for all checked functions across all C99 integer widths, bitwise
    operations, casts, array/pointer loads & stores, scalarized struct fields,
    branches/loops, and non-recursive DAG call summaries. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Events Memory Memdata.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaDomain CertifiedEvaBinopSound CertifiedEvaShiftSound
  CertifiedEvaExprSound CertifiedEvaMemSound CertifiedEvaAllocSound.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 3. Decidable CFG post-fixpoint checker & DAG module checker               *)
(* ========================================================================= *)

Inductive cfg_instr : Type :=
  | CISkip (next : Z)
  | CISet (dst : Z) (rhs : clight_expr) (next : Z)
  | CIBranchLt (vid : Z) (bound : Z) (t_next f_next : Z)
  | CIBranchCmp (op : bbinop) (lhs rhs : clight_expr) (t_next f_next : Z)
  | CIBranchBool (cond : clight_expr) (t_next f_next : Z)
  | CISwitch (scrut : clight_expr) (cases : list (Z * Z)) (default_pc : Z)
  | CIBoundsCheck (ptr_var : Z) (elem_size : Z) (next : Z)
  | CILoad (dst : Z) (ptr : clight_expr) (elem_ty : btype) (next : Z)
  | CIStore (ptr : clight_expr) (rhs : clight_expr) (elem_ty : btype) (next : Z)
  | CIAlloc (var_id base_id byte_size align : Z) (next : Z)
  | CIExternPure (args : list clight_expr) (next : Z)
  | CICall (ret_dst : option Z) (callee_id : Z) (args : list clight_expr) (next : Z)
  | CIReturn (expr : clight_expr)
  | CIReturnVoid.

Record cfg_node : Type := mk_cfg_node {
  cn_pc : Z;
  cn_instr : cfg_instr;
}.

Record cfg_func : Type := mk_cfg_func {
  cg_entry : Z;
  cg_entry_env : abs_env;
  cg_nodes : list cfg_node;
}.

Definition inv_map : Type := list (Z * abs_env).

Fixpoint inv_lookup (m : inv_map) (pc : Z) : option abs_env :=
  match m with
  | nil => None
  | (k, ae) :: tl => if Z.eqb k pc then Some ae else inv_lookup tl pc
  end.

Definition check_edge (inv : inv_map) (post : abs_env) (dst_pc : Z)
  : validation_result unit :=
  match inv_lookup inv dst_pc with
  | None => VErr (ControlFlowMismatch 501)
  | Some dst_ae =>
      if ae_le post dst_ae then VOk tt
      else VErr (ControlFlowMismatch 502)
  end.

Fixpoint check_call_args (ae : abs_env) (args : list clight_expr) (reqs : list abs_val) : bool :=
  match args, reqs with
  | nil, nil => true
  | a :: atl, r :: rtl =>
      abs_expr_ub_free ae a && av_le (abs_eval_expr ae a) r && check_call_args ae atl rtl
  | _, _ => false
  end.

Definition refine_switch_case (ae : abs_env) (scrut : clight_expr) (k : Z) : abs_env :=
  match scrut with
  | KETemp tid (BTint _ BSigned false) =>
      if Z.gtb tid 0 && Z.leb 0 k && Z.leb k i32_max then
        ae_set ae tid (refine_av_cmp BEq (ae_get ae tid) (AVInt k k))
      else ae
  | KETemp tid (BTint _ BUnsigned false) =>
      if Z.gtb tid 0 && Z.leb 0 k && Z.leb k u32_max then
        ae_set ae tid (refine_av_cmp BEq (ae_get ae tid) (AVUInt k k))
      else ae
  | KETemp tid (BTlong BSigned false) =>
      if Z.gtb tid 0 && Z.leb 0 k && Z.leb k i64_max then
        ae_set ae tid (refine_av_cmp BEq (ae_get ae tid) (AVI64 k k))
      else ae
  | KETemp tid (BTlong BUnsigned false) =>
      if Z.gtb tid 0 && Z.leb 0 k && Z.leb k u64_max then
        ae_set ae tid (refine_av_cmp BEq (ae_get ae tid) (AVU64 k k))
      else ae
  | _ => ae
  end.

Fixpoint refine_switch_default (ae : abs_env) (scrut : clight_expr)
  (cases : list (Z * Z)) : abs_env :=
  match cases with
  | nil => ae
  | (k, _) :: tl =>
      let ae1 :=
        match scrut with
        | KETemp tid (BTint _ BSigned false) =>
            if Z.gtb tid 0 && Z.leb 0 k && Z.leb k i32_max then
              ae_set ae tid (refine_av_cmp BNe (ae_get ae tid) (AVInt k k))
            else ae
        | KETemp tid (BTint _ BUnsigned false) =>
            if Z.gtb tid 0 && Z.leb 0 k && Z.leb k u32_max then
              ae_set ae tid (refine_av_cmp BNe (ae_get ae tid) (AVUInt k k))
            else ae
        | KETemp tid (BTlong BSigned false) =>
            if Z.gtb tid 0 && Z.leb 0 k && Z.leb k i64_max then
              ae_set ae tid (refine_av_cmp BNe (ae_get ae tid) (AVI64 k k))
            else ae
        | KETemp tid (BTlong BUnsigned false) =>
            if Z.gtb tid 0 && Z.leb 0 k && Z.leb k u64_max then
              ae_set ae tid (refine_av_cmp BNe (ae_get ae tid) (AVU64 k k))
            else ae
        | _ => ae
        end in
      refine_switch_default ae1 scrut tl
  end.

Fixpoint check_switch_cases (inv : inv_map) (ae : abs_env) (scrut : clight_expr)
  (cases : list (Z * Z)) : validation_result unit :=
  match cases with
  | nil => VOk tt
  | (k, dst_pc) :: tl =>
      vbind (check_edge inv (refine_switch_case ae scrut k) dst_pc)
            (fun _ => check_switch_cases inv ae scrut tl)
  end.

Definition is_num_btype (t : btype) : bool :=
  is_int_btype t ||
  match t with
  | BTfloat _ false => true
  | _ => false
  end.

Definition refine_ptr_bool (b : bool) (v : abs_val) : abs_val :=
  if b then
    match v with
    | AVNull => AVBot
    | AVPtrOpt ol oh rem al => AVPtrBound ol oh rem al
    | _ => v
    end
  else
    match v with
    | AVPtr _ _ _ _ | AVPtrBound _ _ _ _ => AVBot
    | AVPtrOpt _ _ _ _ => AVNull
    | _ => v
    end.

Definition check_cfg_node_ext (slots : list mem_slot_inv) (callees : list callee_summary)
  (inv : inv_map) (nd : cfg_node) : validation_result unit :=
  match inv_lookup inv (cn_pc nd) with
  | None => VErr (ControlFlowMismatch 500)
  | Some ae =>
      match cn_instr nd with
      | CISkip next => check_edge inv ae next
      | CISet dst rhs next =>
          if Z.gtb dst 0 && abs_expr_ub_free ae rhs then
            check_edge inv (ae_set ae dst (abs_eval_expr ae rhs)) next
          else VErr (TypeOrSignednessMismatch 510)
      | CIBranchLt vid bound t_next f_next =>
          if Z.gtb vid 0 && av_is_i32_safe (ae_get ae vid) then
            let ae_t := ae_set ae vid (refine_lt_true (ae_get ae vid) bound) in
            let ae_f := ae_set ae vid (refine_lt_false (ae_get ae vid) bound) in
            vbind (check_edge inv ae_t t_next) (fun _ => check_edge inv ae_f f_next)
          else VErr (TypeOrSignednessMismatch 511)
      | CIBranchCmp op lhs rhs t_next f_next =>
          let t1 := clight_typeof lhs in
          let t2 := clight_typeof rhs in
          let av1 := abs_eval_expr ae lhs in
          let av2 := abs_eval_expr ae rhs in
          if is_cmp_binop op &&
             abs_expr_ub_free ae lhs && abs_expr_ub_free ae rhs &&
             abs_int_binop_ub_free op t1 t2 (BTint BI32 BSigned false) av1 av2 then
            let can_refine :=
              btype_eqb t1 t2 && is_num_btype t1 &&
              match t1 with
              | BTint (BI8 | BI16 | BIBool) _ false =>
                  (match av1 with AVUInt _ h1 => Z.leb h1 i32_max | _ => true end) &&
                  (match av2 with AVUInt _ h2 => Z.leb h2 i32_max | _ => true end)
              | _ => true
              end in
            let ae_t := if can_refine then refine_env_cmp ae op lhs rhs else ae in
            let ae_f := if can_refine then refine_env_cmp ae (negate_cmp_op op) lhs rhs else ae in
            vbind (check_edge inv ae_t t_next) (fun _ => check_edge inv ae_f f_next)
          else VErr (TypeOrSignednessMismatch 515)
      | CIBranchBool cond t_next f_next =>
          if abs_expr_ub_free ae cond &&
             match clight_typeof cond, abs_eval_expr ae cond with
             | BTint _ BSigned false, v => av_is_i32_safe v
             | BTint _ BUnsigned false, v => av_is_u32_safe v
             | BTlong BSigned false, v => av_is_i64_safe v
             | BTlong BUnsigned false, v => av_is_u64_safe v
             | BTpointer _ false, _ => true
             | BTfloat BF64 false, (AVBot | AVFloat64 | AVFloat64Fin _ _) => true
             | BTfloat BF32 false, (AVBot | AVFloat32 | AVFloat32Fin _ _) => true
             | _, _ => false
             end then
            let ae_t :=
              match cond with
              | KETemp tid (BTint _ BSigned false) =>
                  if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp BNe (ae_get ae tid) (AVInt 0 0)) else ae
              | KETemp tid (BTint _ BUnsigned false) =>
                  if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp BNe (ae_get ae tid) (AVUInt 0 0)) else ae
              | KETemp tid (BTlong BSigned false) =>
                  if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp BNe (ae_get ae tid) (AVI64 0 0)) else ae
              | KETemp tid (BTlong BUnsigned false) =>
                  if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp BNe (ae_get ae tid) (AVU64 0 0)) else ae
              | KETemp tid (BTpointer _ false) =>
                  if Z.gtb tid 0 then ae_set ae tid (refine_ptr_bool true (ae_get ae tid)) else ae
              | _ => ae
              end in
            let ae_f :=
              match cond with
              | KETemp tid (BTint _ BSigned false) =>
                  if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp BEq (ae_get ae tid) (AVInt 0 0)) else ae
              | KETemp tid (BTint _ BUnsigned false) =>
                  if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp BEq (ae_get ae tid) (AVUInt 0 0)) else ae
              | KETemp tid (BTlong BSigned false) =>
                  if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp BEq (ae_get ae tid) (AVI64 0 0)) else ae
              | KETemp tid (BTlong BUnsigned false) =>
                  if Z.gtb tid 0 then ae_set ae tid (refine_av_cmp BEq (ae_get ae tid) (AVU64 0 0)) else ae
              | KETemp tid (BTpointer _ false) =>
                  if Z.gtb tid 0 then ae_set ae tid (refine_ptr_bool false (ae_get ae tid)) else ae
              | _ => ae
              end in
            vbind (check_edge inv ae_t t_next) (fun _ => check_edge inv ae_f f_next)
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
            vbind (check_switch_cases inv ae scrut cases)
                  (fun _ => check_edge inv (refine_switch_default ae scrut cases) default_pc)
          else VErr (TypeOrSignednessMismatch 526)
      | CIBoundsCheck pvar esz next =>
          if Z.gtb pvar 0 && abs_ptr_deref_safe (ae_get ae pvar) esz then
            check_edge inv ae next
          else VErr (ControlFlowMismatch 512)
      | CILoad dst ptr elem_ty next =>
          if Z.gtb dst 0 && is_supported_mem_btype elem_ty &&
             abs_expr_ub_free ae ptr &&
             match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
             abs_ptr_expr_aligned_ok ae ptr (btype_elem_size elem_ty) (btype_elem_align elem_ty) then
            let res_av := abs_load_result_av slots (abs_eval_expr ae ptr) elem_ty in
            check_edge inv (ae_set ae dst res_av) next
          else VErr (ControlFlowMismatch 517)
      | CIStore ptr rhs elem_ty next =>
          if is_supported_mem_btype elem_ty &&
             abs_expr_ub_free ae ptr && abs_expr_ub_free ae rhs &&
             match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
             abs_ptr_expr_aligned_ok ae ptr (btype_elem_size elem_ty) (btype_elem_align elem_ty) &&
             av_le (abs_eval_expr ae rhs) (av_of_loaded_btype elem_ty) &&
             slots_preserved_by_store slots (abs_eval_expr ae ptr) (abs_eval_expr ae rhs) elem_ty then
            check_edge inv ae next
          else VErr (ControlFlowMismatch 518)
      | CIAlloc var_id base_id byte_size align next =>
          if Z.gtb var_id 0 && Z.ltb 0 byte_size && Z.ltb 0 align &&
             Z.leb byte_size u64_max &&
             (negb (Z.gtb base_id 0) ||
              (ae_base_fresh ae var_id base_id && slots_base_fresh slots base_id)) then
            let av :=
              if Z.gtb base_id 0 then AVPtr base_id 0 0 byte_size
              else AVPtrBound 0 0 byte_size align in
            check_edge inv (ae_set ae var_id av) next
          else VErr (ControlFlowMismatch 519)
      | CIExternPure args next =>
          if forallb (abs_expr_ub_free ae) args then check_edge inv ae next
          else VErr (TypeOrSignednessMismatch 520)
      | CICall ret_dst callee_id args next =>
          match lookup_callee_summary callees callee_id with
          | None => VErr (ControlFlowMismatch 521)
          | Some cs =>
              if check_call_args ae args (cs_arg_reqs cs) &&
                 (cs_preserves_slots cs || match slots with nil => true | _ => false end) then
                match ret_dst, cs_ret_av cs with
                | None, _ => check_edge inv ae next
                | Some d, Some rav =>
                    if Z.gtb d 0 then check_edge inv (ae_set ae d rav) next
                    else VErr (ControlFlowMismatch 522)
                | Some _, None => VErr (ControlFlowMismatch 523)
                end
              else VErr (ControlFlowMismatch 524)
          end
      | CIReturn expr =>
          if abs_expr_ub_free ae expr then VOk tt
          else VErr (TypeOrSignednessMismatch 513)
      | CIReturnVoid => VOk tt
      end
  end.

Fixpoint check_cfg_nodes_ext (slots : list mem_slot_inv) (callees : list callee_summary)
  (inv : inv_map) (nds : list cfg_node) : validation_result unit :=
  match nds with
  | nil => VOk tt
  | nd :: tl =>
      vbind (check_cfg_node_ext slots callees inv nd)
            (fun _ => check_cfg_nodes_ext slots callees inv tl)
  end.

Definition check_cfg_fixpoint_ext (f : cfg_func) (slots : list mem_slot_inv)
  (callees : list callee_summary) (inv : inv_map) : validation_result unit :=
  vbind (check_edge inv (cg_entry_env f) (cg_entry f))
        (fun _ => check_cfg_nodes_ext slots callees inv (cg_nodes f)).

Definition check_cfg_fixpoint (f : cfg_func) (inv : inv_map)
  : validation_result unit :=
  check_cfg_fixpoint_ext f nil nil inv.

(* Interprocedural DAG module checker *)

Record cfg_module_entry : Type := mk_cfg_mod_entry {
  cme_id : Z;
  cme_params : list Z;
  cme_func : cfg_func;
  cme_slots : list mem_slot_inv;
  cme_inv : inv_map;
  cme_summary : callee_summary;
}.

Fixpoint check_param_reqs (entry_ae : abs_env) (params : list Z) (reqs : list abs_val) : bool :=
  match params, reqs with
  | nil, nil => true
  | pid :: ptl, req :: rtl =>
      Z.gtb pid 0 && av_le req (ae_get entry_ae pid) && check_param_reqs entry_ae ptl rtl
  | _, _ => false
  end.

Fixpoint check_return_summary (inv : inv_map) (ret_av : option abs_val)
  (nds : list cfg_node) : bool :=
  match nds with
  | nil => true
  | nd :: tl =>
      let ok_nd :=
        match cn_instr nd with
        | CIReturn expr =>
            match inv_lookup inv (cn_pc nd), ret_av with
            | Some ae, Some rav => av_le (abs_eval_expr ae expr) rav
            | _, _ => false
            end
        | _ => true
        end in
      ok_nd && check_return_summary inv ret_av tl
  end.

Fixpoint cfg_is_slot_preserving (callees : list callee_summary) (nds : list cfg_node) : bool :=
  match nds with
  | nil => true
  | nd :: tl =>
      let ok_nd :=
        match cn_instr nd with
        | CIStore _ _ _ _ => false
        | CICall _ cid _ _ =>
            match lookup_callee_summary callees cid with
            | Some cs => cs_preserves_slots cs
            | None => false
            end
        | _ => true
        end in
      ok_nd && cfg_is_slot_preserving callees tl
  end.

Fixpoint check_cfg_module_aux (verified : list callee_summary)
  (entries : list cfg_module_entry) : validation_result unit :=
  match entries with
  | nil => VOk tt
  | e :: tl =>
      let cs := cme_summary e in
      if Z.eqb (cs_id cs) (cme_id e) &&
         check_param_reqs (cg_entry_env (cme_func e)) (cme_params e) (cs_arg_reqs cs) &&
         check_return_summary (cme_inv e) (cs_ret_av cs) (cg_nodes (cme_func e)) &&
         (negb (cs_preserves_slots cs) || cfg_is_slot_preserving verified (cg_nodes (cme_func e)))
      then
        vbind (check_cfg_fixpoint_ext (cme_func e) (cme_slots e) verified (cme_inv e))
              (fun _ => check_cfg_module_aux (cs :: verified) tl)
      else VErr (ControlFlowMismatch 525)
  end.

Definition check_cfg_module (entries : list cfg_module_entry) : validation_result unit :=
  check_cfg_module_aux nil entries.


(* ========================================================================= *)
(* 6. Direct ClightBigstep.exec_stmt & CFG inductive soundness theorems      *)
(* ========================================================================= *)

Theorem abs_set_step_sound : forall fe ge e le m mb bs ae dst rhs tr le' m' out,
  (forall b, bs b <= u64_max) ->
  dst > 0 ->
  gamma_env mb bs ae le ->
  abs_expr_ub_free ae rhs = true ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSet dst rhs)) tr le' m' out ->
  out = Out_normal /\
  gamma_env mb bs (ae_set ae dst (abs_eval_expr ae rhs)) le'.
Proof.
  intros fe ge e le m mb bs ae dst rhs tr le' m' out Hbsmax Hpos Hg Hub Hexec.
  inversion Hexec; subst. split; [reflexivity|].
  apply gamma_env_set; [exact Hg | exact Hpos | eapply abs_eval_expr_sound; eassumption].
Qed.

Fixpoint select_switch_target (k : Z) (cases : list (Z * Z)) (default_pc : Z) : Z :=
  match cases with
  | nil => default_pc
  | (ck, target_pc) :: tl =>
      if Z.eqb ck k then target_pc else select_switch_target k tl default_pc
  end.

Inductive cfg_step
  (fe : Clight.genv -> Clight.function -> list val -> mem -> Clight.env -> Clight.temp_env -> mem -> Prop)
  (ge : Clight.genv) (e : Clight.env) (f : cfg_func) :
  (Z * Clight.temp_env * mem) -> (Z * Clight.temp_env * mem) -> Prop :=
  | CStep_skip : forall pc next le m,
      In (mk_cfg_node pc (CISkip next)) (cg_nodes f) ->
      cfg_step fe ge e f (pc, le, m) (next, le, m)
  | CStep_set : forall pc dst rhs next le m tr le' m',
      In (mk_cfg_node pc (CISet dst rhs next)) (cg_nodes f) ->
      ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSet dst rhs)) tr le' m' Out_normal ->
      cfg_step fe ge e f (pc, le, m) (next, le', m')
  | CStep_branch_true : forall pc vid bound t_next f_next le m n,
      In (mk_cfg_node pc (CIBranchLt vid bound t_next f_next)) (cg_nodes f) ->
      Maps.PTree.get (pos_of_z vid) le = Some (Vint n) ->
      Int.signed n < bound ->
      cfg_step fe ge e f (pc, le, m) (t_next, le, m)
  | CStep_branch_false : forall pc vid bound t_next f_next le m n,
      In (mk_cfg_node pc (CIBranchLt vid bound t_next f_next)) (cg_nodes f) ->
      Maps.PTree.get (pos_of_z vid) le = Some (Vint n) ->
      Int.signed n >= bound ->
      cfg_step fe ge e f (pc, le, m) (f_next, le, m)
  | CStep_branch_cmp : forall pc op lhs rhs t_next f_next le m v1 v2 vb (b : bool),
      In (mk_cfg_node pc (CIBranchCmp op lhs rhs t_next f_next)) (cg_nodes f) ->
      Clight.eval_expr ge e le m (to_clight_expr lhs) v1 ->
      Clight.eval_expr ge e le m (to_clight_expr rhs) v2 ->
      Cop.sem_binary_operation ge (to_clight_binop op)
        v1 (to_ctype (clight_typeof lhs)) v2 (to_ctype (clight_typeof rhs)) m = Some vb ->
      Cop.bool_val vb (to_ctype (BTint BI32 BSigned false)) m = Some b ->
      cfg_step fe ge e f (pc, le, m) (if b then t_next else f_next, le, m)
  | CStep_branch_bool : forall pc cond t_next f_next le m vc (b : bool),
      In (mk_cfg_node pc (CIBranchBool cond t_next f_next)) (cg_nodes f) ->
      Clight.eval_expr ge e le m (to_clight_expr cond) vc ->
      Cop.bool_val vc (to_ctype (clight_typeof cond)) m = Some b ->
      cfg_step fe ge e f (pc, le, m) (if b then t_next else f_next, le, m)
  | CStep_switch : forall pc scrut cases default_pc le m vs k,
      In (mk_cfg_node pc (CISwitch scrut cases default_pc)) (cg_nodes f) ->
      Clight.eval_expr ge e le m (to_clight_expr scrut) vs ->
      Cop.sem_switch_arg vs (to_ctype (clight_typeof scrut)) = Some k ->
      cfg_step fe ge e f (pc, le, m) (select_switch_target k cases default_pc, le, m)
  | CStep_bounds : forall pc pvar esz next le m,
      In (mk_cfg_node pc (CIBoundsCheck pvar esz next)) (cg_nodes f) ->
      cfg_step fe ge e f (pc, le, m) (next, le, m)
  | CStep_load : forall pc dst ptr elem_ty next le m b ofs vl,
      In (mk_cfg_node pc (CILoad dst ptr elem_ty next)) (cg_nodes f) ->
      Clight.eval_expr ge e le m (to_clight_expr ptr) (Vptr b ofs) ->
      Mem.load (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) = Some vl ->
      val_is_defined_for_btype elem_ty vl ->
      cfg_step fe ge e f (pc, le, m) (next, Maps.PTree.set (pos_of_z dst) vl le, m)
  | CStep_store : forall pc ptr rhs elem_ty next le m b ofs v_wr m',
      In (mk_cfg_node pc (CIStore ptr rhs elem_ty next)) (cg_nodes f) ->
      Clight.eval_expr ge e le m (to_clight_expr ptr) (Vptr b ofs) ->
      Clight.eval_expr ge e le m (to_clight_expr rhs) v_wr ->
      Mem.store (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) v_wr = Some m' ->
      cfg_step fe ge e f (pc, le, m) (next, le, m')
  | CStep_alloc : forall pc var_id base_id byte_size align next le m m' b_new,
      In (mk_cfg_node pc (CIAlloc var_id base_id byte_size align next)) (cg_nodes f) ->
      Mem.alloc m 0 byte_size = (m', b_new) ->
      cfg_step fe ge e f (pc, le, m)
        (next, Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le, m')
  | CStep_extern_pure : forall pc args next le m,
      In (mk_cfg_node pc (CIExternPure args next)) (cg_nodes f) ->
      cfg_step fe ge e f (pc, le, m) (next, le, m).

Inductive cfg_reachable
  (fe : Clight.genv -> Clight.function -> list val -> mem -> Clight.env -> Clight.temp_env -> mem -> Prop)
  (ge : Clight.genv) (e : Clight.env) (f : cfg_func)
  (s0 : Z * Clight.temp_env * mem) : (Z * Clight.temp_env * mem) -> Prop :=
  | CReach_refl : cfg_reachable fe ge e f s0 s0
  | CReach_step : forall s1 s2,
      cfg_reachable fe ge e f s0 s1 ->
      cfg_step fe ge e f s1 s2 ->
      cfg_reachable fe ge e f s0 s2.

Lemma check_cfg_nodes_ext_in : forall slots callees inv nds nd,
  check_cfg_nodes_ext slots callees inv nds = VOk tt ->
  In nd nds ->
  check_cfg_node_ext slots callees inv nd = VOk tt.
Proof.
  induction nds as [|hd tl IH]; intros nd Hchk Hin; [contradiction|].
  simpl in Hchk.
  destruct (check_cfg_node_ext slots callees inv hd) as [[]|] eqn:Ehd; [|discriminate].
  destruct Hin as [Heq | Htl]; [subst; exact Ehd | apply IH; assumption].
Qed.

Lemma check_edge_sound : forall mb bs inv post dst_pc le,
  check_edge inv post dst_pc = VOk tt ->
  gamma_env mb bs post le ->
  exists dst_ae, inv_lookup inv dst_pc = Some dst_ae /\ gamma_env mb bs dst_ae le.
Proof.
  intros mb bs inv post dst_pc le Hchk Hg.
  unfold check_edge in Hchk.
  destruct (inv_lookup inv dst_pc) as [dst_ae|] eqn:Elu; [|discriminate].
  destruct (ae_le post dst_ae) eqn:Hle; [|discriminate].
  exists dst_ae; split; [reflexivity | eapply ae_le_sound; eassumption].
Qed.

Lemma cmp_sem_to_bool_val : forall ge op ty v1 v2 vb m (b : bool) mb bs av1 av2,
  is_cmp_binop op = true ->
  is_num_btype ty = true ->
  (match ty with
   | BTint (BI8 | BI16 | BIBool) _ false =>
       (match av1 with AVUInt _ h1 => h1 <= i32_max | _ => True end) /\
       (match av2 with AVUInt _ h2 => h2 <= i32_max | _ => True end)
   | _ => True
   end) ->
  av_matches_btype ty av1 ->
  av_matches_btype ty av2 ->
  gamma_val mb bs av1 v1 ->
  gamma_val mb bs av2 v2 ->
  Cop.sem_binary_operation ge (to_clight_binop op) v1 (to_ctype ty) v2 (to_ctype ty) m = Some vb ->
  Cop.bool_val vb (to_ctype (BTint BI32 BSigned false)) m = Some b ->
  let op' := if b then op else negate_cmp_op op in
  gamma_val mb bs (refine_av_cmp op' av1 av2) v1 /\
  gamma_val mb bs (refine_av_cmp (flip_cmp_op op') av2 av1) v2.
Proof.
  intros ge op ty v1 v2 vb m b mb bs av1 av2 Hcmp Hty Hsmall Hm1 Hm2 Hg1 Hg2 Hsem Hbv.
  destruct av1 as [|l1 h1|l1 h1|l1 h1|l1 h1| | | | | |l1 h1| |l1 h1|];
    destruct av2 as [|l2 h2|l2 h2|l2 h2|l2 h2| | | | | |l2 h2| |l2 h2|];
    simpl in Hg1, Hg2; try contradiction;
    try (split; assumption);
    destruct ty as [|sz sg vf|sg vf|fsz vf| | | | |]; simpl in Hty; try discriminate;
    try (destruct sz, sg, vf; simpl in Hm1, Hm2, Hsmall; try contradiction; try discriminate);
    try (destruct sg, vf; simpl in Hm1, Hm2; try contradiction; try discriminate);
    try (destruct fsz, vf; simpl in Hm1, Hm2; try contradiction; try discriminate);
    try (split; assumption);
    (eapply refine_av_cmp_sound_val; [exact Hcmp | exact Hg1 | exact Hg2 |]);
    destruct Hg1 as [n1 [-> Hn1]]; destruct Hg2 as [n2 [-> Hn2]];
    try (match type of Hsmall with _ /\ _ =>
           destruct Hsmall as [Hsm1 Hsm2];
           assert (Hsg1 : Int.signed n1 = Int.unsigned n1)
             by (unfold Int.signed; destruct (zlt (Int.unsigned n1) Int.half_modulus);
                 [reflexivity | unfold i32_max in Hsm1; change Int.half_modulus with 2147483648 in *; lia]);
           assert (Hsg2 : Int.signed n2 = Int.unsigned n2)
             by (unfold Int.signed; destruct (zlt (Int.unsigned n2) Int.half_modulus);
                 [reflexivity | unfold i32_max in Hsm2; change Int.half_modulus with 2147483648 in *; lia]);
           assert (Hlt_eq12 : Int.lt n1 n2 = Int.ltu n1 n2) by (unfold Int.lt, Int.ltu; rewrite Hsg1, Hsg2; reflexivity);
           assert (Hlt_eq21 : Int.lt n2 n1 = Int.ltu n2 n1) by (unfold Int.lt, Int.ltu; rewrite Hsg1, Hsg2; reflexivity)
         end);
    destruct op; try discriminate;
    cbn [to_ctype to_intsize to_signedness to_floatsize to_attr to_clight_binop cmp_of_bbinop] in Hsem, Hbv |- *;
    unfold Cop.sem_binary_operation, Cop.sem_cmp, Cop.sem_binarith, Cop.classify_cmp,
      Cop.binarith_type, Cop.sem_cast, Cop.classify_cast, Cop.bool_val, Cop.classify_bool,
      Ctypes.typeconv, Ctypes.remove_attributes, Ctypes.change_attributes in Hsem, Hbv;
    change Archi.ptr64 with true in Hsem, Hbv; cbv beta iota in Hsem, Hbv;
    try (injection Hsem as <-);
    try rewrite ?Hlt_eq12, ?Hlt_eq21 in Hbv;
    match goal with
    | |- ?c = b =>
        destruct c; unfold Val.of_bool, Vtrue, Vfalse in Hbv;
        change (Int.eq Int.one Int.zero) with false in Hbv;
        change (Int.eq Int.zero Int.zero) with true in Hbv;
        cbv beta iota in Hbv; injection Hbv as <-; reflexivity
    end.
Qed.

Lemma refine_ptr_bool_sound : forall mb bs m et av v b,
  gamma_val mb bs av v ->
  Cop.bool_val v (to_ctype (BTpointer et false)) m = Some b ->
  gamma_val mb bs (refine_ptr_bool b av) v.
Proof.
  intros mb bs m et av v b Hg Hbv.
  cbn [to_ctype to_attr] in Hbv.
  unfold Cop.bool_val, Cop.classify_bool in Hbv; change Archi.ptr64 with true in Hbv; simpl in Hbv.
  destruct av as [| | | | |base_id ol oh sz|ol oh rem al| |ol oh rem al| | | | |];
    destruct b; simpl in *; try exact Hg; try contradiction.
  - destruct Hg as [ofs [-> Hrest]].
    unfold Val.cmpu_bool in Hbv; simpl in Hbv.
    destruct (Mem.weak_valid_pointer m (fst (mb base_id)) (Ptrofs.unsigned ofs)); discriminate.
  - destruct Hg as [bl [ofs [-> Hrest]]].
    unfold Val.cmpu_bool in Hbv; simpl in Hbv.
    destruct (Mem.weak_valid_pointer m bl (Ptrofs.unsigned ofs)); discriminate.
  - subst v. change (Int64.eq Int64.zero Int64.zero) with true in Hbv.
    simpl in Hbv; discriminate.
  - destruct Hg as [-> | [bl [ofs [-> Hrest]]]].
    + change (Int64.eq Int64.zero Int64.zero) with true in Hbv.
      simpl in Hbv; discriminate.
    + exists bl, ofs; split; [reflexivity | exact Hrest].
  - destruct Hg as [-> | [bl [ofs [-> Hrest]]]].
    + reflexivity.
    + unfold Val.cmpu_bool in Hbv; simpl in Hbv.
      destruct (Mem.weak_valid_pointer m bl (Ptrofs.unsigned ofs)); discriminate.
Qed.

Lemma refine_switch_case_sound : forall ge e le m mb bs ae scrut vs k,
  gamma_env mb bs ae le ->
  Clight.eval_expr ge e le m (to_clight_expr scrut) vs ->
  Cop.sem_switch_arg vs (to_ctype (clight_typeof scrut)) = Some k ->
  gamma_env mb bs (refine_switch_case ae scrut k) le.
Proof.
  intros ge e le m mb bs ae scrut vs k Hg Hev Hsw.
  unfold refine_switch_case.
  destruct scrut; try exact Hg.
  destruct ty as [|sz sg vol|sg vol| | | | | |]; try exact Hg.
  - destruct sg, vol; try exact Hg;
    match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; try exact Hg;
    repeat rewrite andb_true_iff in E; destruct E as [[Ep Hk0] Hkm];
    apply Z.gtb_gt in Ep; apply Z.leb_le in Hk0; apply Z.leb_le in Hkm;
    inversion Hev; subst; try (match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end);
    cbn [clight_typeof to_ctype to_intsize to_signedness to_attr] in Hsw;
    unfold Cop.sem_switch_arg, Cop.classify_switch in Hsw; destruct sz; simpl in Hsw;
    destruct vs; try discriminate; injection Hsw as <-;
    eapply gamma_env_refine_existing; try lia; try exact Hg; try eassumption;
    destruct (ae_get ae tid) as [|lo hi|lo hi| | | | | | | | | | |] eqn:Ev;
      try (destruct (Hg tid ltac:(lia) ltac:(rewrite Ev; discriminate)) as [v0 [Hpt Hgv]];
           rewrite Ev in Hgv;
           match goal with Hpt0 : Maps.PTree.get (pos_of_z tid) le = Some (Vint _) |- _ => rewrite Hpt0 in Hpt end;
           injection Hpt as <-);
      cbn [refine_av_cmp]; try (cbn [gamma_val] in Hgv; contradiction); try exact I;
      try (cbn [gamma_val] in Hgv; destruct Hgv as [n [Heq Hn]]; injection Heq as Heqi; subst n;
           try (assert (Hsg : Int.signed i = Int.unsigned i)
                  by (unfold Int.signed; destruct (zlt (Int.unsigned i) Int.half_modulus);
                      [reflexivity | unfold i32_max in Hkm; change Int.half_modulus with 2147483648 in *; lia]));
           destruct (refine_itv_cmp_sound BEq _ (Int.unsigned i) lo hi (Int.unsigned i) (Int.unsigned i) Hn ltac:(lia) ltac:(simpl; lia)) as [l' [h' [Hr Hb']]];
           rewrite Hr; exists i; split; [reflexivity | exact Hb']);
      try exact Hgv.
  - destruct sg, vol; try exact Hg;
    match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; try exact Hg;
    repeat rewrite andb_true_iff in E; destruct E as [[Ep Hk0] Hkm];
    apply Z.gtb_gt in Ep; apply Z.leb_le in Hk0; apply Z.leb_le in Hkm;
    inversion Hev; subst; try (match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end);
    cbn [clight_typeof to_ctype to_signedness to_attr] in Hsw;
    unfold Cop.sem_switch_arg, Cop.classify_switch in Hsw; simpl in Hsw;
    destruct vs; try discriminate; injection Hsw as <-;
    eapply gamma_env_refine_existing; try lia; try exact Hg; try eassumption;
    destruct (ae_get ae tid) as [| | |lo hi|lo hi| | | | | | | | |] eqn:Ev;
      try (destruct (Hg tid ltac:(lia) ltac:(rewrite Ev; discriminate)) as [v0 [Hpt Hgv]];
           rewrite Ev in Hgv;
           match goal with Hpt0 : Maps.PTree.get (pos_of_z tid) le = Some (Vlong _) |- _ => rewrite Hpt0 in Hpt end;
           injection Hpt as <-);
      cbn [refine_av_cmp]; try (cbn [gamma_val] in Hgv; contradiction); try exact I;
      try (cbn [gamma_val] in Hgv; destruct Hgv as [n [Heq Hn]]; injection Heq as Heqi; subst n;
           try (assert (Hsg : Int64.signed i = Int64.unsigned i)
                  by (unfold Int64.signed; destruct (zlt (Int64.unsigned i) Int64.half_modulus);
                      [reflexivity | unfold i64_max in Hkm; change Int64.half_modulus with 9223372036854775808 in *; lia]));
           destruct (refine_itv_cmp_sound BEq _ (Int64.unsigned i) lo hi (Int64.unsigned i) (Int64.unsigned i) Hn ltac:(lia) ltac:(simpl; lia)) as [l' [h' [Hr Hb']]];
           rewrite Hr; exists i; split; [reflexivity | exact Hb']);
      try exact Hgv.
Qed.

Lemma refine_switch_default_step : forall ge e le m mb bs ae scrut vs k ck,
  gamma_env mb bs ae le ->
  Clight.eval_expr ge e le m (to_clight_expr scrut) vs ->
  Cop.sem_switch_arg vs (to_ctype (clight_typeof scrut)) = Some k ->
  ck <> k ->
  gamma_env mb bs
    (match scrut with
     | KETemp tid (BTint _ BSigned false) =>
         if Z.gtb tid 0 && Z.leb 0 ck && Z.leb ck i32_max then
           ae_set ae tid (refine_av_cmp BNe (ae_get ae tid) (AVInt ck ck))
         else ae
     | KETemp tid (BTint _ BUnsigned false) =>
         if Z.gtb tid 0 && Z.leb 0 ck && Z.leb ck u32_max then
           ae_set ae tid (refine_av_cmp BNe (ae_get ae tid) (AVUInt ck ck))
         else ae
     | KETemp tid (BTlong BSigned false) =>
         if Z.gtb tid 0 && Z.leb 0 ck && Z.leb ck i64_max then
           ae_set ae tid (refine_av_cmp BNe (ae_get ae tid) (AVI64 ck ck))
         else ae
     | KETemp tid (BTlong BUnsigned false) =>
         if Z.gtb tid 0 && Z.leb 0 ck && Z.leb ck u64_max then
           ae_set ae tid (refine_av_cmp BNe (ae_get ae tid) (AVU64 ck ck))
         else ae
     | _ => ae
     end) le.
Proof.
  intros ge e le m mb bs ae scrut vs k ck Hg Hev Hsw Hne.
  destruct scrut; try exact Hg.
  destruct ty as [|sz sg vol|sg vol| | | | | |]; try exact Hg.
  - destruct sg, vol; try exact Hg;
    match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; try exact Hg;
    repeat rewrite andb_true_iff in E; destruct E as [[Ep Hk0] Hkm];
    apply Z.gtb_gt in Ep; apply Z.leb_le in Hk0; apply Z.leb_le in Hkm;
    inversion Hev; subst; try (match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end);
    cbn [clight_typeof to_ctype to_intsize to_signedness to_attr] in Hsw;
    unfold Cop.sem_switch_arg, Cop.classify_switch in Hsw; destruct sz; simpl in Hsw;
    destruct vs; try discriminate; injection Hsw as <-;
    eapply gamma_env_refine_existing; try lia; try exact Hg; try eassumption;
    destruct (ae_get ae tid) as [|lo hi|lo hi| | | | | | | | | | |] eqn:Ev;
      try (destruct (Hg tid ltac:(lia) ltac:(rewrite Ev; discriminate)) as [v0 [Hpt Hgv]];
           rewrite Ev in Hgv;
           match goal with Hpt0 : Maps.PTree.get (pos_of_z tid) le = Some (Vint _) |- _ => rewrite Hpt0 in Hpt end;
           injection Hpt as <-);
      cbn [refine_av_cmp]; try (cbn [gamma_val] in Hgv; contradiction); try exact I;
      try (cbn [gamma_val] in Hgv; destruct Hgv as [n [Heq Hn]]; injection Heq as Heqi; subst n;
           assert (Hneq_v : Int.signed i <> ck)
             by (intro Hc; apply Hne; rewrite <- Hc, int_unsigned_eq_signed_nonneg by lia; reflexivity);
           destruct (refine_itv_cmp_sound BNe (Int.signed i) ck lo hi ck ck Hn ltac:(lia) Hneq_v) as [l' [h' [Hr Hb']]];
           rewrite Hr; exists i; split; [reflexivity | exact Hb']);
      try (cbn [gamma_val] in Hgv; destruct Hgv as [n [Heq Hn]]; injection Heq as Heqi; subst n;
           destruct (refine_itv_cmp_sound BNe (Int.unsigned i) ck lo hi ck ck Hn ltac:(lia) ltac:(simpl; lia)) as [l' [h' [Hr Hb']]];
           rewrite Hr; exists i; split; [reflexivity | exact Hb']);
      try exact Hgv.
  - destruct sg, vol; try exact Hg;
    match goal with |- context [if ?c then _ else _] => destruct c eqn:E end; try exact Hg;
    repeat rewrite andb_true_iff in E; destruct E as [[Ep Hk0] Hkm];
    apply Z.gtb_gt in Ep; apply Z.leb_le in Hk0; apply Z.leb_le in Hkm;
    inversion Hev; subst; try (match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end);
    cbn [clight_typeof to_ctype to_signedness to_attr] in Hsw;
    unfold Cop.sem_switch_arg, Cop.classify_switch in Hsw; simpl in Hsw;
    destruct vs; try discriminate; injection Hsw as <-;
    eapply gamma_env_refine_existing; try lia; try exact Hg; try eassumption;
    destruct (ae_get ae tid) as [| | |lo hi|lo hi| | | | | | | | |] eqn:Ev;
      try (destruct (Hg tid ltac:(lia) ltac:(rewrite Ev; discriminate)) as [v0 [Hpt Hgv]];
           rewrite Ev in Hgv;
           match goal with Hpt0 : Maps.PTree.get (pos_of_z tid) le = Some (Vlong _) |- _ => rewrite Hpt0 in Hpt end;
           injection Hpt as <-);
      cbn [refine_av_cmp]; try (cbn [gamma_val] in Hgv; contradiction); try exact I;
      try (cbn [gamma_val] in Hgv; destruct Hgv as [n [Heq Hn]]; injection Heq as Heqi; subst n;
           assert (Hneq_v : Int64.signed i <> ck)
             by (intro Hc; apply Hne; rewrite <- Hc, int64_unsigned_eq_signed_nonneg by lia; reflexivity);
           destruct (refine_itv_cmp_sound BNe (Int64.signed i) ck lo hi ck ck Hn ltac:(lia) Hneq_v) as [l' [h' [Hr Hb']]];
           rewrite Hr; exists i; split; [reflexivity | exact Hb']);
      try (cbn [gamma_val] in Hgv; destruct Hgv as [n [Heq Hn]]; injection Heq as Heqi; subst n;
           destruct (refine_itv_cmp_sound BNe (Int64.unsigned i) ck lo hi ck ck Hn ltac:(lia) ltac:(simpl; lia)) as [l' [h' [Hr Hb']]];
           rewrite Hr; exists i; split; [reflexivity | exact Hb']);
      try exact Hgv.
Qed.

Lemma check_switch_sound : forall ge e le m mb bs inv ae scrut cases default_pc vs k,
  gamma_env mb bs ae le ->
  Clight.eval_expr ge e le m (to_clight_expr scrut) vs ->
  Cop.sem_switch_arg vs (to_ctype (clight_typeof scrut)) = Some k ->
  check_switch_cases inv ae scrut cases = VOk tt ->
  check_edge inv (refine_switch_default ae scrut cases) default_pc = VOk tt ->
  exists dst_ae,
    inv_lookup inv (select_switch_target k cases default_pc) = Some dst_ae /\
    gamma_env mb bs dst_ae le.
Proof.
  intros ge e le m mb bs inv ae scrut cases. revert ae.
  induction cases as [|[ck dst_pc] tl IH]; intros ae default_pc vs k Hg Hev Hsw Hcs Hdef; simpl in *.
  - eapply check_edge_sound; eassumption.
  - unfold vbind in Hcs.
    destruct (check_edge inv (refine_switch_case ae scrut ck) dst_pc) as [[]|] eqn:Ehd; [|discriminate].
    destruct (Z.eqb ck k) eqn:Eeq.
    + apply Z.eqb_eq in Eeq; subst ck.
      eapply check_edge_sound; [exact Ehd | eapply refine_switch_case_sound; eassumption].
    + apply Z.eqb_neq in Eeq.
      pose proof (refine_switch_default_step ge e le m mb bs ae scrut vs k ck Hg Hev Hsw Eeq) as Hg1.
      (* Note: check_switch_cases checks each case against original ae, while default accumulates refinements. *)
      assert (Hcase_or_def :
        (exists dst, select_switch_target k tl default_pc = dst /\ In (k, dst) tl) \/
        (select_switch_target k tl default_pc = default_pc /\ forall c d, In (c, d) tl -> c <> k)).
      { clear -Eeq. induction tl as [|[c0 d0] r IHr]; simpl; [right; split; [reflexivity | intros; contradiction]|].
        destruct (Z.eqb c0 k) eqn:E0.
        - apply Z.eqb_eq in E0; subst c0. left; exists d0; split; [reflexivity | left; reflexivity].
        - apply Z.eqb_neq in E0. destruct IHr as [[d [Hs Hin]] | [Hs Hall]].
          + left; exists d; split; [exact Hs | right; exact Hin].
          + right; split; [exact Hs | intros c d [Heq|Hin]; [injection Heq as <- <-; exact E0 | eapply Hall; exact Hin]]. }
      destruct Hcase_or_def as [[dst [Hsel Hin]] | [Hsel Hall]].
      * rewrite Hsel.
        assert (Hedge : check_edge inv (refine_switch_case ae scrut k) dst = VOk tt).
        { clear -Hcs Hin. induction tl as [|[c0 d0] r IHr]; [contradiction|].
          simpl in Hcs; unfold vbind in Hcs.
          destruct (check_edge inv (refine_switch_case ae scrut c0) d0) as [[]|] eqn:E0; [|discriminate].
          destruct Hin as [Heq | Hr]; [injection Heq as -> ->; exact E0 | apply IHr; assumption]. }
        eapply check_edge_sound; [exact Hedge | eapply refine_switch_case_sound; eassumption].
      * rewrite Hsel.
        assert (Hgdef : forall cs ae0,
          gamma_env mb bs ae0 le ->
          (forall c d, In (c, d) cs -> c <> k) ->
          gamma_env mb bs (refine_switch_default ae0 scrut cs) le).
        { induction cs as [|[c0 d0] r IHr]; intros ae0 Hg0 Hall0; simpl; [exact Hg0|].
          apply IHr; [eapply refine_switch_default_step; [exact Hg0 | exact Hev | exact Hsw | eapply Hall0; left; reflexivity]
                     | intros c d Hin0; eapply Hall0; right; exact Hin0]. }
        eapply check_edge_sound; [exact Hdef | apply Hgdef; assumption].
Qed.

Theorem check_cfg_fixpoint_ext_inductive : forall fe ge e f slots callees inv mb bs le0 m0 pc le m,
  mb_injective mb ->
  (forall s, In s slots -> is_supported_mem_btype (ms_ty s) = true) ->
  check_cfg_fixpoint_ext f slots callees inv = VOk tt ->
  gamma_env mb bs (cg_entry_env f) le0 ->
  mem_bounds_ok bs m0 ->
  mem_slots_ok mb bs slots m0 ->
  temp_env_valid_blocks m0 le0 ->
  mem_ptrs_valid m0 ->
  cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
  exists mb' bs' ae,
    mb_injective mb' /\
    inv_lookup inv pc = Some ae /\
    gamma_env mb' bs' ae le /\
    mem_bounds_ok bs' m /\
    mem_slots_ok mb' bs' slots m /\
    temp_env_valid_blocks m le /\
    mem_ptrs_valid m.
Proof.
  intros fe ge e f slots callees inv mb bs le0 m0 pc le m Hinj Hssup Hchk Hg0 Hm0 Hms0 Hvb0 Hmv0 Hreach.
  unfold check_cfg_fixpoint_ext in Hchk.
  destruct (check_edge inv (cg_entry_env f) (cg_entry f)) as [[]|] eqn:Hent; [|discriminate].
  remember (cg_entry f, le0, m0) as s0 eqn:Hs0.
  remember (pc, le, m) as s1 eqn:Hs1.
  revert pc le m Hs1.
  induction Hreach as [|s1' s2' Hreach' IH Hstep]; intros pc le m Hs1.
  - rewrite Hs0 in Hs1. inversion Hs1; subst.
    destruct (check_edge_sound mb bs inv (cg_entry_env f) (cg_entry f) le Hent Hg0) as [ae [Elu Hg]].
    exists mb, bs, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
  - destruct s1' as [[pc1 le1] m1].
    destruct (IH pc1 le1 m1 eq_refl) as [mb1 [bs1 [ae1 [Hinj1 [Elu1 [Hg1 [Hm1 [Hms1 [Hvb1 Hmv1]]]]]]]]].
    subst s2'.
    inversion Hstep; subst;
      match goal with
      | [ Hin : In _ (cg_nodes f) |- _ ] =>
          pose proof (check_cfg_nodes_ext_in slots callees inv (cg_nodes f) _ Hchk Hin) as Hnd
      end;
      unfold check_cfg_node_ext in Hnd; simpl in Hnd; rewrite Elu1 in Hnd.
    + (* CISkip *)
      destruct (check_edge_sound mb1 bs1 inv ae1 pc le Hnd Hg1) as [ae [Elu Hg]].
      exists mb1, bs1, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CISet *)
      destruct (Z.gtb dst 0 && abs_expr_ub_free ae1 rhs) eqn:Hg; [|discriminate].
      apply andb_true_iff in Hg; destruct Hg as [Hpos Hub]. apply Z.gtb_lt in Hpos.
      pose proof (proj1 Hm1) as Hbsmax.
      match goal with
      | [ Hex : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ ] =>
          pose proof (abs_set_step_sound fe ge e le1 m1 mb1 bs1 ae1 dst rhs tr le m Out_normal
                        Hbsmax ltac:(lia) Hg1 Hub Hex) as [_ Hgpost];
          inversion Hex; subst
      end.
      assert (Hvb2 : temp_env_valid_blocks m (Maps.PTree.set (pos_of_z dst) v le1)).
      { apply temp_env_valid_blocks_set; [exact Hvb1 | lia|].
        intros b0 o0 ->; eapply eval_expr_pure_temp_valid_block;
          [exact Hvb1 | eapply abs_expr_ub_free_pure_temp; exact Hub | eassumption]. }
      destruct (check_edge_sound mb1 bs1 inv _ pc _ Hnd Hgpost) as [ae [Elu Hg]].
      exists mb1, bs1, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIBranchLt true *)
      destruct (Z.gtb vid 0 && av_is_i32_safe (ae_get ae1 vid)) eqn:Hg; [|discriminate].
      apply andb_true_iff in Hg; destruct Hg as [Hpos Hsafe]. apply Z.gtb_lt in Hpos.
      destruct (check_edge inv (ae_set ae1 vid (refine_lt_true (ae_get ae1 vid) bound)) pc) as [[]|] eqn:Ht; [|discriminate].
      assert (Hgpost : gamma_env mb1 bs1 (ae_set ae1 vid (refine_lt_true (ae_get ae1 vid) bound)) le).
      { eapply gamma_env_refine_existing; [lia | exact Hg1 | eassumption|].
        destruct (ae_get ae1 vid) eqn:Ev; simpl in Hsafe; try discriminate.
        - destruct (Hg1 vid ltac:(lia) ltac:(rewrite Ev; discriminate)) as [v0 [_ Hbot]]; rewrite Ev in Hbot; contradiction.
        - destruct (Hg1 vid ltac:(lia) ltac:(rewrite Ev; discriminate)) as [v0 [Hpt Hgv]].
          rewrite Ev in Hgv; destruct Hgv as [n0 [Hv0 Hr0]].
          match goal with [ Hpt0 : Maps.PTree.get (pos_of_z vid) _ = Some (Vint _) |- _ ] => rewrite Hpt0 in Hpt end.
          inversion Hpt as [Heqv]; rewrite Hv0 in Heqv; inversion Heqv; subst.
          unfold refine_lt_true.
          destruct (Z.leb lo (Z.min hi (bound - 1))) eqn:Er; simpl;
            [eexists; split; [reflexivity | lia] | apply Z.leb_gt in Er; lia]. }
      destruct (check_edge_sound mb1 bs1 inv _ pc le Ht Hgpost) as [ae [Elu Hg]].
      exists mb1, bs1, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIBranchLt false *)
      destruct (Z.gtb vid 0 && av_is_i32_safe (ae_get ae1 vid)) eqn:Hg; [|discriminate].
      apply andb_true_iff in Hg; destruct Hg as [Hpos Hsafe]. apply Z.gtb_lt in Hpos.
      destruct (check_edge inv (ae_set ae1 vid (refine_lt_true (ae_get ae1 vid) bound)) t_next) as [[]|]; [|discriminate].
      assert (Hgpost : gamma_env mb1 bs1 (ae_set ae1 vid (refine_lt_false (ae_get ae1 vid) bound)) le).
      { eapply gamma_env_refine_existing; [lia | exact Hg1 | eassumption|].
        destruct (ae_get ae1 vid) eqn:Ev; simpl in Hsafe; try discriminate.
        - destruct (Hg1 vid ltac:(lia) ltac:(rewrite Ev; discriminate)) as [v0 [_ Hbot]]; rewrite Ev in Hbot; contradiction.
        - destruct (Hg1 vid ltac:(lia) ltac:(rewrite Ev; discriminate)) as [v0 [Hpt Hgv]].
          rewrite Ev in Hgv; destruct Hgv as [n0 [Hv0 Hr0]].
          match goal with [ Hpt0 : Maps.PTree.get (pos_of_z vid) _ = Some (Vint _) |- _ ] => rewrite Hpt0 in Hpt end.
          inversion Hpt as [Heqv]; rewrite Hv0 in Heqv; inversion Heqv; subst.
          unfold refine_lt_false.
          destruct (Z.leb (Z.max lo bound) hi) eqn:Er; simpl;
            [eexists; split; [reflexivity | lia] | apply Z.leb_gt in Er; lia]. }
      destruct (check_edge_sound mb1 bs1 inv _ pc _ Hnd Hgpost) as [ae [Elu Hg]].
      exists mb1, bs1, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIBranchCmp *)
      cbv zeta in Hnd.
      destruct (is_cmp_binop op && abs_expr_ub_free ae1 lhs && abs_expr_ub_free ae1 rhs &&
                abs_int_binop_ub_free op (clight_typeof lhs) (clight_typeof rhs)
                  (BTint BI32 BSigned false) (abs_eval_expr ae1 lhs) (abs_eval_expr ae1 rhs)) eqn:Hgd; [|discriminate].
      repeat rewrite andb_true_iff in Hgd. destruct Hgd as [[[Hcmp Hub1] Hub2] Hbo].
      set (can_refine :=
        btype_eqb (clight_typeof lhs) (clight_typeof rhs) && is_num_btype (clight_typeof lhs) &&
        match clight_typeof lhs with
        | BTint (BI8 | BI16 | BIBool) _ false =>
            (match abs_eval_expr ae1 lhs with AVUInt _ h1 => Z.leb h1 i32_max | _ => true end) &&
            (match abs_eval_expr ae1 rhs with AVUInt _ h2 => Z.leb h2 i32_max | _ => true end)
        | _ => true
        end) in *.
      set (op' := if b then op else negate_cmp_op op) in *.
      set (ae_post := if can_refine then refine_env_cmp ae1 op' lhs rhs else ae1) in *.
      assert (Hged : check_edge inv ae_post (if b then t_next else f_next) = VOk tt).
      { unfold ae_post, op'; unfold vbind in Hnd;
        destruct (check_edge inv (if can_refine then refine_env_cmp ae1 op lhs rhs else ae1) t_next) as [[]|] eqn:Et; try discriminate;
        destruct b; assumption. }
      assert (Hgpost : gamma_env mb1 bs1 ae_post le).
      { unfold ae_post. destruct can_refine eqn:Ecr; [|exact Hg1].
        unfold can_refine in Ecr; repeat rewrite andb_true_iff in Ecr; destruct Ecr as [[Hteq Hint] Hsm].
        apply btype_eqb_eq in Hteq.
        pose proof (proj1 Hm1) as Hbsmax.
        pose proof (abs_eval_expr_sound ge e le m mb1 bs1 ae1 lhs v1 Hbsmax Hg1 Hub1 ltac:(assumption)) as Hgv1.
        pose proof (abs_eval_expr_sound ge e le m mb1 bs1 ae1 rhs v2 Hbsmax Hg1 Hub2 ltac:(assumption)) as Hgv2.
        pose proof (abs_expr_ub_free_matches_btype ae1 lhs Hub1) as Hmt1.
        pose proof (abs_expr_ub_free_matches_btype ae1 rhs Hub2) as Hmt2.
        rewrite <- Hteq in Hmt2.
        assert (Hsem' : Cop.sem_binary_operation ge (to_clight_binop op) v1 (to_ctype (clight_typeof lhs)) v2 (to_ctype (clight_typeof lhs)) m = Some vb)
          by (rewrite Hteq at 2; assumption).
        assert (Hsmall : match clight_typeof lhs with
                         | BTint (BI8 | BI16 | BIBool) _ false =>
                             (match abs_eval_expr ae1 lhs with AVUInt _ h1 => h1 <= i32_max | _ => True end) /\
                             (match abs_eval_expr ae1 rhs with AVUInt _ h2 => h2 <= i32_max | _ => True end)
                         | _ => True
                         end).
        { destruct (clight_typeof lhs) as [|sz0 sg0 vf0| | | | | | |]; try exact I;
          destruct sz0, vf0; try exact I;
          apply andb_true_iff in Hsm; destruct Hsm as [Hs1 Hs2];
          (split; [destruct (abs_eval_expr ae1 lhs); try exact I; apply Z.leb_le; exact Hs1
                  | destruct (abs_eval_expr ae1 rhs); try exact I; apply Z.leb_le; exact Hs2]). }
        pose proof (cmp_sem_to_bool_val ge op (clight_typeof lhs) v1 v2 vb m b mb1 bs1
                      (abs_eval_expr ae1 lhs) (abs_eval_expr ae1 rhs)
                      Hcmp Hint Hsmall Hmt1 Hmt2 Hgv1 Hgv2 Hsem' ltac:(assumption)) as [Hr1 Hr2].
        unfold refine_env_cmp.
        assert (Hge1 : gamma_env mb1 bs1
                         (match lhs with
                          | KETemp tid _ => if Z.gtb tid 0 then ae_set ae1 tid (refine_av_cmp op' (abs_eval_expr ae1 lhs) (abs_eval_expr ae1 rhs)) else ae1
                          | _ => ae1 end) le).
        { destruct lhs; try exact Hg1. destruct (Z.gtb tid 0) eqn:Ep; [|exact Hg1].
          apply Z.gtb_gt in Ep.
          match goal with H : Clight.eval_expr _ _ _ _ (to_clight_expr (KETemp tid _)) v1 |- _ =>
            inversion H; subst; [| match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end] end.
          eapply gamma_env_refine_existing; [lia | exact Hg1 | eassumption | exact Hr1]. }
        destruct rhs; try exact Hge1. destruct (Z.gtb tid 0) eqn:Ep; [|exact Hge1].
        apply Z.gtb_gt in Ep.
        match goal with H : Clight.eval_expr _ _ _ _ (to_clight_expr (KETemp tid _)) v2 |- _ =>
          inversion H; subst; [| match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end] end.
        eapply gamma_env_refine_existing; [lia | exact Hge1 | eassumption | exact Hr2]. }
      destruct (check_edge_sound mb1 bs1 inv ae_post _ le Hged Hgpost) as [ae [Elu Hg]].
      exists mb1, bs1, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIBranchBool *)
      destruct (abs_expr_ub_free ae1 cond &&
                match clight_typeof cond, abs_eval_expr ae1 cond with
                | BTint _ BSigned false, v => av_is_i32_safe v
                | BTint _ BUnsigned false, v => av_is_u32_safe v
                | BTlong BSigned false, v => av_is_i64_safe v
                | BTlong BUnsigned false, v => av_is_u64_safe v
                | BTpointer _ false, _ => true
                | BTfloat BF64 false, (AVBot | AVFloat64 | AVFloat64Fin _ _) => true
                | BTfloat BF32 false, (AVBot | AVFloat32 | AVFloat32Fin _ _) => true
                | _, _ => false
                end) eqn:Hgd; [|discriminate].
      apply andb_true_iff in Hgd; destruct Hgd as [Hubc Htyc].
      pose proof (proj1 Hm1) as Hbsmax.
      pose proof (abs_eval_expr_sound ge e le m mb1 bs1 ae1 cond vc Hbsmax Hg1 Hubc ltac:(assumption)) as Hgvc.
      set (ae_post :=
        if b then
           match cond with
           | KETemp tid (BTint _ BSigned false) => if Z.gtb tid 0 then ae_set ae1 tid (refine_av_cmp BNe (ae_get ae1 tid) (AVInt 0 0)) else ae1
           | KETemp tid (BTint _ BUnsigned false) => if Z.gtb tid 0 then ae_set ae1 tid (refine_av_cmp BNe (ae_get ae1 tid) (AVUInt 0 0)) else ae1
           | KETemp tid (BTlong BSigned false) => if Z.gtb tid 0 then ae_set ae1 tid (refine_av_cmp BNe (ae_get ae1 tid) (AVI64 0 0)) else ae1
           | KETemp tid (BTlong BUnsigned false) => if Z.gtb tid 0 then ae_set ae1 tid (refine_av_cmp BNe (ae_get ae1 tid) (AVU64 0 0)) else ae1
           | KETemp tid (BTpointer _ false) => if Z.gtb tid 0 then ae_set ae1 tid (refine_ptr_bool true (ae_get ae1 tid)) else ae1
           | _ => ae1
           end
         else
           match cond with
           | KETemp tid (BTint _ BSigned false) => if Z.gtb tid 0 then ae_set ae1 tid (refine_av_cmp BEq (ae_get ae1 tid) (AVInt 0 0)) else ae1
           | KETemp tid (BTint _ BUnsigned false) => if Z.gtb tid 0 then ae_set ae1 tid (refine_av_cmp BEq (ae_get ae1 tid) (AVUInt 0 0)) else ae1
           | KETemp tid (BTlong BSigned false) => if Z.gtb tid 0 then ae_set ae1 tid (refine_av_cmp BEq (ae_get ae1 tid) (AVI64 0 0)) else ae1
           | KETemp tid (BTlong BUnsigned false) => if Z.gtb tid 0 then ae_set ae1 tid (refine_av_cmp BEq (ae_get ae1 tid) (AVU64 0 0)) else ae1
           | KETemp tid (BTpointer _ false) => if Z.gtb tid 0 then ae_set ae1 tid (refine_ptr_bool false (ae_get ae1 tid)) else ae1
           | _ => ae1
           end).
      assert (Hgpost : gamma_env mb1 bs1 ae_post le).
      { unfold ae_post. destruct cond; try (destruct b; exact Hg1).
        destruct ty as [|sz sg vol|sg vol| |et vol| | | |]; try (destruct b; exact Hg1).
        - destruct sg, vol; try (destruct b; exact Hg1);
          destruct (Z.gtb tid 0) eqn:Ep; try (destruct b; exact Hg1);
          cbn [abs_eval_expr] in Hgvc, Htyc; rewrite Ep in Hgvc, Htyc;
          apply Z.gtb_gt in Ep;
          match goal with H : Clight.eval_expr _ _ _ _ (to_clight_expr (KETemp tid _)) vc |- _ =>
            inversion H; subst; try (match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end) end;
          simpl in *;
            destruct (ae_get ae1 tid) as [|lo hi|lo hi| | | | | | | | | | |]; simpl in Htyc, Hgvc;
            try contradiction; try discriminate;
            destruct Hgvc as [n [-> Hn]];
            match goal with Hbv : Cop.bool_val (Vint n) _ m = Some b |- _ =>
              cbn [to_ctype to_intsize to_signedness to_attr] in Hbv;
              unfold Cop.bool_val, Cop.classify_bool in Hbv; destruct sz; simpl in Hbv; injection Hbv as <-
            end;
            destruct (Int.eq n Int.zero) eqn:Ez; cbn [negb refine_av_cmp];
            pose proof (Int.eq_spec n Int.zero) as Hsp; rewrite Ez in Hsp;
            eapply gamma_env_refine_existing; try lia; try exact Hg1; try eassumption;
            try (subst; try change (Int.signed Int.zero) with 0 in *; try change (Int.unsigned Int.zero) with 0 in *;
                 destruct (refine_itv_cmp_sound BEq 0 0 lo hi 0 0 Hn ltac:(lia) eq_refl) as [l' [h' [Hr Hb']]];
                 rewrite Hr; exists Int.zero; split; [reflexivity | try change (Int.signed Int.zero) with 0; try change (Int.unsigned Int.zero) with 0; exact Hb']);
            try (assert (Hnz_s : Int.signed n <> 0) by (intro H0; apply Hsp; rewrite <- (Int.repr_signed n), H0; reflexivity);
                 destruct (refine_itv_cmp_sound BNe (Int.signed n) 0 lo hi 0 0 Hn ltac:(lia) Hnz_s) as [l' [h' [Hr Hb']]];
                 rewrite Hr; exists n; split; [reflexivity | exact Hb']);
            try (assert (Hnz_u : Int.unsigned n <> 0) by (intro H0; apply Hsp; rewrite <- (Int.repr_unsigned n), H0; reflexivity);
                 destruct (refine_itv_cmp_sound BNe (Int.unsigned n) 0 lo hi 0 0 Hn ltac:(lia) Hnz_u) as [l' [h' [Hr Hb']]];
                 rewrite Hr; exists n; split; [reflexivity | exact Hb']).
        - destruct sg, vol; try (destruct b; exact Hg1);
          destruct (Z.gtb tid 0) eqn:Ep; try (destruct b; exact Hg1);
          cbn [abs_eval_expr] in Hgvc, Htyc; rewrite Ep in Hgvc, Htyc;
          apply Z.gtb_gt in Ep;
          match goal with H : Clight.eval_expr _ _ _ _ (to_clight_expr (KETemp tid _)) vc |- _ =>
            inversion H; subst; try (match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end) end;
          simpl in *;
            destruct (ae_get ae1 tid) as [| | |lo hi|lo hi| | | | | | | | |]; simpl in Htyc, Hgvc;
            try contradiction; try discriminate;
            destruct Hgvc as [n [-> Hn]];
            match goal with Hbv : Cop.bool_val (Vlong n) _ m = Some b |- _ =>
              cbn [to_ctype to_signedness to_attr] in Hbv;
              unfold Cop.bool_val, Cop.classify_bool in Hbv; simpl in Hbv; injection Hbv as <-
            end;
            destruct (Int64.eq n Int64.zero) eqn:Ez; cbn [negb refine_av_cmp];
            pose proof (Int64.eq_spec n Int64.zero) as Hsp; rewrite Ez in Hsp;
            eapply gamma_env_refine_existing; try lia; try exact Hg1; try eassumption;
            try (subst; try change (Int64.signed Int64.zero) with 0 in *; try change (Int64.unsigned Int64.zero) with 0 in *;
                 destruct (refine_itv_cmp_sound BEq 0 0 lo hi 0 0 Hn ltac:(lia) eq_refl) as [l' [h' [Hr Hb']]];
                 rewrite Hr; exists Int64.zero; split; [reflexivity | try change (Int64.signed Int64.zero) with 0; try change (Int64.unsigned Int64.zero) with 0; exact Hb']);
            try (assert (Hnz_s : Int64.signed n <> 0) by (intro H0; apply Hsp; rewrite <- (Int64.repr_signed n), H0; reflexivity);
                 destruct (refine_itv_cmp_sound BNe (Int64.signed n) 0 lo hi 0 0 Hn ltac:(lia) Hnz_s) as [l' [h' [Hr Hb']]];
                 rewrite Hr; exists n; split; [reflexivity | exact Hb']);
            try (assert (Hnz_u : Int64.unsigned n <> 0) by (intro H0; apply Hsp; rewrite <- (Int64.repr_unsigned n), H0; reflexivity);
                 destruct (refine_itv_cmp_sound BNe (Int64.unsigned n) 0 lo hi 0 0 Hn ltac:(lia) Hnz_u) as [l' [h' [Hr Hb']]];
                 rewrite Hr; exists n; split; [reflexivity | exact Hb']).
        - destruct vol; try (destruct b; exact Hg1);
          destruct (Z.gtb tid 0) eqn:Ep; try (destruct b; exact Hg1);
          cbn [abs_eval_expr] in Hgvc; rewrite Ep in Hgvc;
          apply Z.gtb_gt in Ep;
          match goal with H : Clight.eval_expr _ _ _ _ (to_clight_expr (KETemp tid _)) vc |- _ =>
            inversion H; subst; try (match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end) end;
          destruct b;
          (eapply gamma_env_refine_existing; [lia | exact Hg1 | eassumption | eapply refine_ptr_bool_sound; eassumption]). }
      assert (Hged : check_edge inv ae_post (if b then t_next else f_next) = VOk tt).
      { unfold ae_post; cbv zeta in Hnd; unfold vbind in Hnd;
        destruct (check_edge inv _ t_next) as [[]|] eqn:Et; try discriminate;
        destruct b; assumption. }
      destruct (check_edge_sound mb1 bs1 inv ae_post _ le Hged Hgpost) as [ae [Elu Hg]].
      exists mb1, bs1, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CISwitch *)
      destruct (abs_expr_ub_free ae1 scrut &&
                match clight_typeof scrut, abs_eval_expr ae1 scrut with
                | BTint _ BSigned false, v => av_is_i32_safe v
                | BTint _ BUnsigned false, v => av_is_u32_safe v
                | BTlong BSigned false, v => av_is_i64_safe v
                | BTlong BUnsigned false, v => av_is_u64_safe v
                | _, _ => false
                end) eqn:Hgd; [|discriminate].
      unfold vbind in Hnd.
      destruct (check_switch_cases inv ae1 scrut cases) as [[]|] eqn:Ecs; [|discriminate].
      destruct (check_switch_sound ge e le m mb1 bs1 inv ae1 scrut cases default_pc vs k Hg1 ltac:(assumption) ltac:(assumption) Ecs Hnd)
        as [ae [Elu Hg]].
      exists mb1, bs1, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIBoundsCheck *)
      destruct (Z.gtb pvar 0 && abs_ptr_deref_safe (ae_get ae1 pvar) esz); [|discriminate].
      destruct (check_edge_sound mb1 bs1 inv ae1 pc le Hnd Hg1) as [ae [Elu Hg]].
      exists mb1, bs1, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CILoad *)
      repeat match goal with H : context [if ?c then _ else VErr _] |- _ => destruct c eqn:Hgd; [|discriminate] end.
      repeat rewrite andb_true_iff in Hgd. destruct Hgd as [[[[Hpos Hsup] Hubp] _] Hal].
      apply Z.gtb_gt in Hpos.
      assert (Hgvl : gamma_val mb1 bs1 (abs_load_result_av slots (abs_eval_expr ae1 ptr) elem_ty) vl).
      { unfold abs_load_result_av.
        pose proof (proj1 Hm1) as Hbsmax.
        pose proof (abs_eval_expr_sound ge e le1 m mb1 bs1 ae1 ptr (Vptr b ofs) Hbsmax Hg1 Hubp ltac:(assumption)) as Hgp.
        destruct (abs_eval_expr ae1 ptr) as [| | | | |bid ol oh sz| | | | | | | |]; simpl in Hgp; try contradiction;
          try (eapply mem_load_typed_bounds; eassumption).
        destruct (Z.eqb ol oh) eqn:Eoo; [|eapply mem_load_typed_bounds; eassumption].
        destruct (lookup_mem_slot slots bid ol elem_ty) as [sav|] eqn:Elu; [|eapply mem_load_typed_bounds; eassumption].
        apply Z.eqb_eq in Eoo. destruct Hgp as [ofs0 [Heqp [_ [_ Hro]]]]. injection Heqp as -> ->.
        pose proof (lookup_mem_slot_in slots bid ol elem_ty sav Elu) as Hin_s.
        destruct (Hms1 _ Hin_s) as [v0 [Hld0 Hgs0]]. simpl in Hld0, Hgs0.
        replace (Ptrofs.unsigned ofs0) with ol in * by lia.
        match goal with Hld : Mem.load _ m _ _ = Some vl |- _ => rewrite Hld in Hld0 end.
        injection Hld0 as <-. exact Hgs0. }
      assert (Hgpost : gamma_env mb1 bs1 (ae_set ae1 dst (abs_load_result_av slots (abs_eval_expr ae1 ptr) elem_ty))
                         (Maps.PTree.set (pos_of_z dst) vl le1))
        by (apply gamma_env_set; [exact Hg1 | lia | exact Hgvl]).
      assert (Hvb2 : temp_env_valid_blocks m (Maps.PTree.set (pos_of_z dst) vl le1)).
      { apply temp_env_valid_blocks_set; [exact Hvb1 | exact Hpos|].
        intros b' o' ->; eapply mem_ptrs_valid_load; [exact Hmv1 | eassumption]. }
      destruct (check_edge_sound mb1 bs1 inv _ pc _ Hnd Hgpost) as [ae [Elu Hg]].
      exists mb1, bs1, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIStore *)
      repeat match goal with H : context [if ?c then _ else VErr _] |- _ => destruct c eqn:Hgd; [|discriminate] end.
      repeat rewrite andb_true_iff in Hgd. destruct Hgd as [[[[[[Hsup Hubp] Hubr] _] Hal] Hle_wr] Hpres].
      destruct Hm1 as [Hbsmax Hpm1].
      pose proof (abs_eval_expr_sound ge e le m1 mb1 bs1 ae1 ptr (Vptr b ofs) Hbsmax Hg1 Hubp ltac:(assumption)) as Hgp.
      pose proof (abs_eval_expr_sound ge e le m1 mb1 bs1 ae1 rhs v_wr Hbsmax Hg1 Hubr ltac:(assumption)) as Hgr.
      assert (Hm2 : mem_bounds_ok bs1 m).
      { split; [exact Hbsmax | intros b' o' Ho'; eapply Mem.perm_store_1; [eassumption | apply Hpm1; exact Ho']]. }
      assert (Hms2 : mem_slots_ok mb1 bs1 slots m).
      { eapply abs_store_preserves_slots; eauto. }
      assert (Hvb2 : temp_env_valid_blocks m le) by (eapply temp_env_valid_blocks_store; eauto).
      assert (Hmv2 : mem_ptrs_valid m).
      { eapply mem_ptrs_valid_store; [exact Hmv1 | | eassumption].
        intros b' o' ->; eapply eval_expr_pure_temp_valid_block;
          [exact Hvb1 | eapply abs_expr_ub_free_pure_temp; exact Hubr | eassumption]. }
      destruct (check_edge_sound mb1 bs1 inv ae1 pc le Hnd Hg1) as [ae [Elu Hg]].
      exists mb1, bs1, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIAlloc *)
      repeat match goal with H : context [if ?c then _ else VErr _] |- _ => destruct c eqn:Hgd; [|discriminate] end.
      repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[Hvid Hbsz] Hal] Hmax] Hfr].
      apply Z.gtb_gt in Hvid; apply Z.ltb_lt in Hbsz; apply Z.ltb_lt in Hal; apply Z.leb_le in Hmax.
      set (live := ae_used_bases ae1 var_id ++ slots_used_bases slots).
      assert (Hfresh : base_id > 0 -> ~ In base_id live).
      { intro Hbp; rewrite (proj2 (Z.gtb_gt _ _) Hbp) in Hfr; simpl in Hfr.
        apply andb_true_iff in Hfr; destruct Hfr as [Hfa Hfs].
        intro Hinl; apply in_app_iff in Hinl; destruct Hinl as [Hinl1 | Hinl2];
          [exact (ae_base_fresh_not_in_used _ _ _ Hfa Hinl1) | exact (slots_base_fresh_not_in_used _ _ Hfs Hinl2)]. }
      assert (Hne_live : forall bid, In bid live -> fst (mb1 bid) <> b_new).
      { intros bid Hinl Heq; apply in_app_iff in Hinl; destruct Hinl as [Hinl1 | Hinl2].
        - unfold ae_used_bases in Hinl1; apply in_flat_map in Hinl1; destruct Hinl1 as [[k _] [_ Hk]].
          destruct (Z.leb k 0) eqn:Ek0; [contradiction|]; destruct (Z.eqb k var_id) eqn:Ekv; [contradiction|].
          apply Z.leb_gt in Ek0; destruct (ae_get ae1 k) eqn:Eg; simpl in Hk; try contradiction.
          destruct Hk as [<- | []].
          destruct (Hg1 k ltac:(lia) ltac:(rewrite Eg; discriminate)) as [v0 [Hpt Hgv]].
          rewrite Eg in Hgv; destruct Hgv as [ofs0 [Hv0 _]]; subst v0.
          rewrite Heq in Hpt; exact (Mem.fresh_block_alloc _ _ _ _ _ ltac:(eassumption) (Hvb1 k b_new ofs0 ltac:(lia) Hpt)).
        - unfold slots_used_bases in Hinl2; apply in_flat_map in Hinl2; destruct Hinl2 as [s [Hins Hinb]].
          destruct (Hms1 s Hins) as [v0 [Hld Hgv]].
          destruct Hinb as [<- | Hinv].
          + pose proof (Mem.load_valid_access _ _ _ _ _ Hld) as Hva.
            pose proof (Mem.valid_access_valid_block m1 _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ Hva (perm_any_N _))) as Hvb_s.
            rewrite Heq in Hvb_s; exact (Mem.fresh_block_alloc _ _ _ _ _ ltac:(eassumption) Hvb_s).
          + destruct (ms_av s); simpl in Hinv, Hgv; try contradiction.
            destruct Hinv as [<- | []]; destruct Hgv as [ofs0 [Hv0 _]]; subst v0.
            rewrite Heq in Hld; exact (Mem.fresh_block_alloc _ _ _ _ _ ltac:(eassumption) (mem_ptrs_valid_load _ _ _ _ _ _ Hmv1 Hld)). }
      set (mb2 := mb_alloc_update mb1 live base_id b_new byte_size (Mem.nextblock m)).
      set (bs2 := fun b => if eq_block b b_new then byte_size else bs1 b).
      assert (Hinj2 : mb_injective mb2) by (apply mb_alloc_update_injective; assumption).
      assert (Hg2 : gamma_env mb2 bs2
                      (ae_set ae1 var_id (if Z.gtb base_id 0 then AVPtr base_id 0 0 byte_size else AVPtrBound 0 0 byte_size align))
                      (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le1)).
      { eapply gamma_env_alloc_step; [exact Hvid | exact Hbsz | exact Hal | exact Hfresh | | exact Hg1 | exact Hvb1 | eassumption].
        intros bid Hin; apply in_app_iff; left; exact Hin. }
      assert (Hm2 : mem_bounds_ok bs2 m) by (eapply mem_bounds_ok_alloc; [exact Hm1 | lia | eassumption]).
      assert (Hms2 : mem_slots_ok mb2 bs2 slots m).
      { eapply mem_slots_ok_alloc; [exact Hfresh | | exact Hms1 | exact Hmv1 | eassumption].
        intros bid Hin; apply in_app_iff; right; exact Hin. }
      assert (Hvb2 : temp_env_valid_blocks m (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le1)).
      { apply temp_env_valid_blocks_set; [eapply temp_env_valid_blocks_alloc; [exact Hvb1 | eassumption] | exact Hvid|].
        intros b' o' Heq; injection Heq as <- _; eapply Mem.valid_new_block; eassumption. }
      assert (Hmv2 : mem_ptrs_valid m) by (eapply mem_ptrs_valid_alloc; [exact Hmv1 | eassumption]).
      destruct (check_edge_sound mb2 bs2 inv _ pc _ Hnd Hg2) as [ae [Elu Hg]].
      exists mb2, bs2, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIExternPure *)
      destruct (forallb (abs_expr_ub_free ae1) args); [|discriminate].
      destruct (check_edge_sound mb1 bs1 inv ae1 pc le Hnd Hg1) as [ae [Elu Hg]].
      exists mb1, bs1, ae; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
Qed.

Theorem check_cfg_fixpoint_inductive : forall fe ge e f inv mb bs le0 m0 pc le m,
  mb_injective mb ->
  check_cfg_fixpoint f inv = VOk tt ->
  gamma_env mb bs (cg_entry_env f) le0 ->
  mem_bounds_ok bs m0 ->
  temp_env_valid_blocks m0 le0 ->
  mem_ptrs_valid m0 ->
  cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
  exists mb' bs' ae,
    mb_injective mb' /\
    inv_lookup inv pc = Some ae /\
    gamma_env mb' bs' ae le /\
    mem_bounds_ok bs' m /\
    temp_env_valid_blocks m le /\
    mem_ptrs_valid m.
Proof.
  intros fe ge e f inv mb bs le0 m0 pc le m Hinj Hchk Hg0 Hm0 Hvb0 Hmv0 Hreach.
  destruct (check_cfg_fixpoint_ext_inductive fe ge e f nil nil inv mb bs le0 m0 pc le m
              Hinj (fun _ H => False_ind _ H) Hchk Hg0 Hm0 (fun _ H => False_ind _ H) Hvb0 Hmv0 Hreach)
    as [mb' [bs' [ae [Hinj' [Elu [Hg [Hm [_ [Hvb Hmv]]]]]]]]].
  exists mb', bs', ae; split; [|split; [|split; [|split; [|split]]]]; assumption.
Qed.

Theorem check_cfg_fixpoint_no_bounds_alarm : forall fe ge e f slots callees inv mb bs le0 m0 pc le m pvar esz next,
  mb_injective mb ->
  (forall s, In s slots -> is_supported_mem_btype (ms_ty s) = true) ->
  check_cfg_fixpoint_ext f slots callees inv = VOk tt ->
  gamma_env mb bs (cg_entry_env f) le0 ->
  mem_bounds_ok bs m0 ->
  mem_slots_ok mb bs slots m0 ->
  temp_env_valid_blocks m0 le0 ->
  mem_ptrs_valid m0 ->
  cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
  In (mk_cfg_node pc (CIBoundsCheck pvar esz next)) (cg_nodes f) ->
  exists bs' b ofs,
    mem_bounds_ok bs' m /\
    Maps.PTree.get (pos_of_z pvar) le = Some (Vptr b ofs) /\
    0 < esz /\ 0 <= Ptrofs.unsigned ofs /\ Ptrofs.unsigned ofs + esz <= bs' b.
Proof.
  intros fe ge e f slots callees inv mb bs le0 m0 pc le m pvar esz next Hinj Hssup Hchk Hg0 Hm0 Hms0 Hvb0 Hmv0 Hreach Hin.
  destruct (check_cfg_fixpoint_ext_inductive fe ge e f slots callees inv mb bs le0 m0 pc le m
              Hinj Hssup Hchk Hg0 Hm0 Hms0 Hvb0 Hmv0 Hreach) as [mb' [bs' [ae [_ [Elu [Hg [Hm _]]]]]]].
  unfold check_cfg_fixpoint_ext in Hchk.
  destruct (check_edge inv (cg_entry_env f) (cg_entry f)) as [[]|]; [|discriminate].
  pose proof (check_cfg_nodes_ext_in slots callees inv (cg_nodes f) _ Hchk Hin) as Hnd.
  unfold check_cfg_node_ext in Hnd; simpl in Hnd; rewrite Elu in Hnd.
  destruct (Z.gtb pvar 0 && abs_ptr_deref_safe (ae_get ae pvar) esz) eqn:Hs; [|discriminate].
  apply andb_true_iff in Hs; destruct Hs as [Hpos Hbs]. apply Z.gtb_gt in Hpos.
  destruct (ae_get ae pvar) as [| | | | |bid ol oh sz|ol oh rem al| | | | | | |] eqn:Ev; try discriminate.
  - destruct (Hg pvar ltac:(lia) ltac:(rewrite Ev; discriminate)) as [v0 [_ Hbot]]; rewrite Ev in Hbot; contradiction.
  - destruct (Hg pvar ltac:(lia) ltac:(rewrite Ev; discriminate)) as [v0 [Hpt Hgv]]; rewrite Ev in Hgv.
    destruct Hgv as [ofs [-> [_ [Hbsb Hrng]]]]. simpl in Hbs.
    repeat rewrite andb_true_iff in Hbs; destruct Hbs as [[[H1 H2] H3] H4].
    apply Z.ltb_lt in H1; apply Z.leb_le in H2; apply Z.leb_le in H3; apply Z.leb_le in H4.
    exists bs', (fst (mb' bid)), ofs; split; [exact Hm | split; [exact Hpt | split; [lia | split; lia]]].
  - destruct (Hg pvar ltac:(lia) ltac:(rewrite Ev; discriminate)) as [v0 [Hpt Hgv]]; rewrite Ev in Hgv.
    destruct Hgv as [b [ofs [-> [Hz [Hrng [Hrem _]]]]]]. simpl in Hbs.
    repeat rewrite andb_true_iff in Hbs; destruct Hbs as [[[[[H1 H2] H3] H4] _] _].
    apply Z.ltb_lt in H1; apply Z.leb_le in H2; apply Z.leb_le in H3; apply Z.leb_le in H4.
    exists bs', b, ofs; split; [exact Hm | split; [exact Hpt | split; [lia | split; lia]]].
Qed.

Theorem check_cfg_fixpoint_load_safe : forall fe ge e f slots callees inv mb bs le0 m0 pc le m dst ptr elem_ty next vptr,
  mb_injective mb ->
  (forall s, In s slots -> is_supported_mem_btype (ms_ty s) = true) ->
  check_cfg_fixpoint_ext f slots callees inv = VOk tt ->
  gamma_env mb bs (cg_entry_env f) le0 ->
  mem_bounds_ok bs m0 ->
  mem_slots_ok mb bs slots m0 ->
  temp_env_valid_blocks m0 le0 ->
  mem_ptrs_valid m0 ->
  cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
  In (mk_cfg_node pc (CILoad dst ptr elem_ty next)) (cg_nodes f) ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) vptr ->
  exists b ofs vl,
    vptr = Vptr b ofs /\
    Mem.valid_access m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Readable /\
    Mem.load (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) = Some vl.
Proof.
  intros fe ge e f slots callees inv mb bs le0 m0 pc le m dst ptr elem_ty next vptr
         Hinj Hssup Hchk Hg0 Hm0 Hms0 Hvb0 Hmv0 Hreach Hin Hev.
  destruct (check_cfg_fixpoint_ext_inductive fe ge e f slots callees inv mb bs le0 m0 pc le m
              Hinj Hssup Hchk Hg0 Hm0 Hms0 Hvb0 Hmv0 Hreach) as [mb' [bs' [ae [_ [Elu [Hg [Hm _]]]]]]].
  unfold check_cfg_fixpoint_ext in Hchk.
  destruct (check_edge inv (cg_entry_env f) (cg_entry f)) as [[]|]; [|discriminate].
  pose proof (check_cfg_nodes_ext_in slots callees inv (cg_nodes f) _ Hchk Hin) as Hnd.
  unfold check_cfg_node_ext in Hnd; simpl in Hnd; rewrite Elu in Hnd.
  destruct (Z.gtb dst 0 && is_supported_mem_btype elem_ty && abs_expr_ub_free ae ptr &&
            match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
            abs_ptr_expr_aligned_ok ae ptr (btype_elem_size elem_ty) (btype_elem_align elem_ty)) eqn:Hgd; [|discriminate].
  repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[_ Hsup] Hubp] _] Hal].
  eapply abs_load_valid_access; eauto.
Qed.

Theorem check_cfg_fixpoint_store_safe : forall fe ge e f slots callees inv mb bs le0 m0 pc le m ptr rhs elem_ty next vptr v_wr,
  mb_injective mb ->
  (forall s, In s slots -> is_supported_mem_btype (ms_ty s) = true) ->
  check_cfg_fixpoint_ext f slots callees inv = VOk tt ->
  gamma_env mb bs (cg_entry_env f) le0 ->
  mem_bounds_ok bs m0 ->
  mem_slots_ok mb bs slots m0 ->
  temp_env_valid_blocks m0 le0 ->
  mem_ptrs_valid m0 ->
  cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
  In (mk_cfg_node pc (CIStore ptr rhs elem_ty next)) (cg_nodes f) ->
  Clight.eval_expr ge e le m (to_clight_expr ptr) vptr ->
  exists bs' b ofs m',
    vptr = Vptr b ofs /\
    Mem.valid_access m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Writable /\
    Mem.store (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) v_wr = Some m' /\
    mem_bounds_ok bs' m'.
Proof.
  intros fe ge e f slots callees inv mb bs le0 m0 pc le m ptr rhs elem_ty next vptr v_wr
         Hinj Hssup Hchk Hg0 Hm0 Hms0 Hvb0 Hmv0 Hreach Hin Hev.
  destruct (check_cfg_fixpoint_ext_inductive fe ge e f slots callees inv mb bs le0 m0 pc le m
              Hinj Hssup Hchk Hg0 Hm0 Hms0 Hvb0 Hmv0 Hreach) as [mb' [bs' [ae [_ [Elu [Hg [Hm _]]]]]]].
  unfold check_cfg_fixpoint_ext in Hchk.
  destruct (check_edge inv (cg_entry_env f) (cg_entry f)) as [[]|]; [|discriminate].
  pose proof (check_cfg_nodes_ext_in slots callees inv (cg_nodes f) _ Hchk Hin) as Hnd.
  unfold check_cfg_node_ext in Hnd; simpl in Hnd; rewrite Elu in Hnd.
  destruct (is_supported_mem_btype elem_ty && abs_expr_ub_free ae ptr && abs_expr_ub_free ae rhs &&
            match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
            abs_ptr_expr_aligned_ok ae ptr (btype_elem_size elem_ty) (btype_elem_align elem_ty) &&
            av_le (abs_eval_expr ae rhs) (av_of_loaded_btype elem_ty) &&
            slots_preserved_by_store slots (abs_eval_expr ae ptr) (abs_eval_expr ae rhs) elem_ty) eqn:Hgd; [|discriminate].
  repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[[[Hsup Hubp] _] _] Hal] _] _].
  destruct (abs_store_valid_access ge e le m mb' bs' ae ptr elem_ty vptr v_wr Hm Hg Hsup Hubp Hal Hev)
    as [b [ofs [m' [Hv [Hvw [Hst Hm']]]]]].
  exists bs', b, ofs, m'; split; [exact Hv | split; [exact Hvw | split; [exact Hst | exact Hm']]].
Qed.

Theorem check_cfg_module_sound : forall entries e,
  check_cfg_module entries = VOk tt ->
  In e entries ->
  exists verified,
    check_cfg_fixpoint_ext (cme_func e) (cme_slots e) verified (cme_inv e) = VOk tt /\
    check_param_reqs (cg_entry_env (cme_func e)) (cme_params e) (cs_arg_reqs (cme_summary e)) = true /\
    check_return_summary (cme_inv e) (cs_ret_av (cme_summary e)) (cg_nodes (cme_func e)) = true.
Proof.
  intros entries e Hmod Hin.
  unfold check_cfg_module in Hmod.
  assert (Hgen : forall verified entries,
    check_cfg_module_aux verified entries = VOk tt ->
    In e entries ->
    exists v',
      check_cfg_fixpoint_ext (cme_func e) (cme_slots e) v' (cme_inv e) = VOk tt /\
      check_param_reqs (cg_entry_env (cme_func e)) (cme_params e) (cs_arg_reqs (cme_summary e)) = true /\
      check_return_summary (cme_inv e) (cs_ret_av (cme_summary e)) (cg_nodes (cme_func e)) = true).
  { intros ver ents. revert ver. induction ents as [|hd tl IH]; intros ver Haux Hin'; [contradiction|].
    simpl in Haux.
    destruct (Z.eqb (cs_id (cme_summary hd)) (cme_id hd) &&
              check_param_reqs (cg_entry_env (cme_func hd)) (cme_params hd) (cs_arg_reqs (cme_summary hd)) &&
              check_return_summary (cme_inv hd) (cs_ret_av (cme_summary hd)) (cg_nodes (cme_func hd)) &&
              (negb (cs_preserves_slots (cme_summary hd)) || cfg_is_slot_preserving ver (cg_nodes (cme_func hd)))) eqn:Hg; [|discriminate].
    destruct (check_cfg_fixpoint_ext (cme_func hd) (cme_slots hd) ver (cme_inv hd)) as [[]|] eqn:Hfp; [|discriminate].
    destruct Hin' as [Heq | Htl].
    - subst hd. repeat rewrite andb_true_iff in Hg. destruct Hg as [[[_ Hp] Hr] _].
      exists ver; repeat split; assumption.
    - eapply IH; eassumption. }
  eapply Hgen; eassumption.
Qed.

Theorem check_cfg_fixpoint_switch_safe : forall fe ge e f slots callees inv mb bs le0 m0 pc le m scrut cases default_pc vs,
  mb_injective mb ->
  (forall s, In s slots -> is_supported_mem_btype (ms_ty s) = true) ->
  check_cfg_fixpoint_ext f slots callees inv = VOk tt ->
  gamma_env mb bs (cg_entry_env f) le0 ->
  mem_bounds_ok bs m0 ->
  mem_slots_ok mb bs slots m0 ->
  temp_env_valid_blocks m0 le0 ->
  mem_ptrs_valid m0 ->
  cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
  In (mk_cfg_node pc (CISwitch scrut cases default_pc)) (cg_nodes f) ->
  Clight.eval_expr ge e le m (to_clight_expr scrut) vs ->
  exists mb' bs' k,
    Cop.sem_switch_arg vs (to_ctype (clight_typeof scrut)) = Some k /\
    exists dst_ae,
      inv_lookup inv (select_switch_target k cases default_pc) = Some dst_ae /\
      gamma_env mb' bs' dst_ae le.
Proof.
  intros fe ge e f slots callees inv mb bs le0 m0 pc le m scrut cases default_pc vs
         Hinj Hssup Hchk Hg0 Hm0 Hms0 Hvb0 Hmv0 Hreach Hin Hev.
  destruct (check_cfg_fixpoint_ext_inductive fe ge e f slots callees inv mb bs le0 m0 pc le m
              Hinj Hssup Hchk Hg0 Hm0 Hms0 Hvb0 Hmv0 Hreach) as [mb' [bs' [ae [_ [Elu [Hg [Hm _]]]]]]].
  unfold check_cfg_fixpoint_ext in Hchk.
  destruct (check_edge inv (cg_entry_env f) (cg_entry f)) as [[]|]; [|discriminate].
  pose proof (check_cfg_nodes_ext_in slots callees inv (cg_nodes f) _ Hchk Hin) as Hnd.
  unfold check_cfg_node_ext in Hnd; simpl in Hnd; rewrite Elu in Hnd.
  destruct (abs_expr_ub_free ae scrut &&
            match clight_typeof scrut, abs_eval_expr ae scrut with
            | BTint _ BSigned false, v => av_is_i32_safe v
            | BTint _ BUnsigned false, v => av_is_u32_safe v
            | BTlong BSigned false, v => av_is_i64_safe v
            | BTlong BUnsigned false, v => av_is_u64_safe v
            | _, _ => false
            end) eqn:Hgd; [|discriminate].
  apply andb_true_iff in Hgd; destruct Hgd as [Hubs Htys].
  unfold vbind in Hnd.
  destruct (check_switch_cases inv ae scrut cases) as [[]|] eqn:Ecs; [|discriminate].
  pose proof (abs_eval_expr_sound ge e le m mb' bs' ae scrut vs (proj1 Hm) Hg Hubs Hev) as Hgvs.
  assert (Hsw : exists k, Cop.sem_switch_arg vs (to_ctype (clight_typeof scrut)) = Some k).
  { destruct (clight_typeof scrut) as [|sz sg vol|sg vol| | | | | |]; try discriminate;
      [ destruct sg, vol; try discriminate;
        destruct (abs_eval_expr ae scrut); simpl in Htys, Hgvs; try contradiction; try discriminate;
        destruct Hgvs as [n [-> _]]; exists (Int.unsigned n);
        cbn [to_ctype to_intsize to_signedness to_attr]; unfold Cop.sem_switch_arg, Cop.classify_switch; destruct sz; reflexivity
      | destruct sg, vol; try discriminate;
        destruct (abs_eval_expr ae scrut); simpl in Htys, Hgvs; try contradiction; try discriminate;
        destruct Hgvs as [n [-> _]]; exists (Int64.unsigned n);
        cbn [to_ctype to_signedness to_attr]; unfold Cop.sem_switch_arg, Cop.classify_switch; reflexivity ]. }
  destruct Hsw as [k Hswk].
  exists mb', bs', k; split; [exact Hswk |].
  eapply check_switch_sound; eassumption.
Qed.
