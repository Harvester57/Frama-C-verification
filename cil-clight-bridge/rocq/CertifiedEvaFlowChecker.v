(** * CertifiedEvaFlowChecker: Flow-sensitive scalarized memory-slot alias
      refinement CFG fixpoint checker and direct CompCert 3.18 soundness proofs.

      Extends `CertifiedEvaChecker` with per-PC flow-sensitive memory slots
      tracking both abstract values (`fs_av`) and live temp-variable aliases
      (`fs_alias`). Branch refinements on an aliased temp immediately tighten
      the corresponding memory slot's abstract value, and exact stores perform
      strong updates while disjoint stores preserve both values and aliases. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values AST Memory Events.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaDomain CertifiedEvaBinopSound CertifiedEvaShiftSound
  CertifiedEvaExprSound CertifiedEvaMemSound CertifiedEvaAllocSound CertifiedEvaChecker.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Flow-sensitive memory slots and per-PC invariant map                   *)
(* ========================================================================= *)

Record flow_slot : Type := mk_flow_slot {
  fs_base : Z;
  fs_off : Z;
  fs_ty : btype;
  fs_av : abs_val;
  fs_alias : option Z;
}.

Definition flow_state : Type := abs_env * list flow_slot.
Definition flow_inv_map : Type := list (Z * flow_state).

Fixpoint flow_inv_lookup (inv : flow_inv_map) (pc : Z) : option flow_state :=
  match inv with
  | nil => None
  | (k, st) :: tl => if Z.eqb k pc then Some st else flow_inv_lookup tl pc
  end.

Fixpoint lookup_flow_slot (fslots : list flow_slot) (bid off : Z) (ty : btype)
  : option flow_slot :=
  match fslots with
  | nil => None
  | s :: tl =>
      if Z.eqb (fs_base s) bid && Z.eqb (fs_off s) off && btype_eqb (fs_ty s) ty then
        Some s
      else lookup_flow_slot tl bid off ty
  end.

Definition flow_alias_le (a1 a2 : option Z) : bool :=
  match a2 with
  | None => true
  | Some t2 =>
      match a1 with
      | Some t1 => Z.eqb t1 t2
      | None => false
      end
  end.

Fixpoint flow_slots_le (fs1 fs2 : list flow_slot) : bool :=
  match fs2 with
  | nil => true
  | s2 :: tl =>
      match lookup_flow_slot fs1 (fs_base s2) (fs_off s2) (fs_ty s2) with
      | Some s1 =>
          av_le (fs_av s1) (fs_av s2) &&
          flow_alias_le (fs_alias s1) (fs_alias s2) &&
          flow_slots_le fs1 tl
      | None => false
      end
  end.

Definition check_flow_edge (inv : flow_inv_map) (ae : abs_env) (fs : list flow_slot)
  (dst_pc : Z) : validation_result unit :=
  match flow_inv_lookup inv dst_pc with
  | None => VErr (ControlFlowMismatch 501)
  | Some (dst_ae, dst_fs) =>
      if ae_le ae dst_ae && flow_slots_le fs dst_fs then VOk tt
      else VErr (ControlFlowMismatch 502)
  end.

(* ========================================================================= *)
(* 2. Flow-slot transfer functions (alias tracking, refinement, strong store)*)
(* ========================================================================= *)

Definition clear_slot_alias (dst : Z) (s : flow_slot) : flow_slot :=
  match fs_alias s with
  | Some t =>
      if Z.eqb t dst then mk_flow_slot (fs_base s) (fs_off s) (fs_ty s) (fs_av s) None
      else s
  | None => s
  end.

Definition clear_flow_alias (dst : Z) (fslots : list flow_slot) : list flow_slot :=
  map (clear_slot_alias dst) fslots.

Definition set_slot_load_alias (dst bid off : Z) (elem_ty : btype)
  (s : flow_slot) : flow_slot :=
  if Z.eqb (fs_base s) bid && Z.eqb (fs_off s) off && btype_eqb (fs_ty s) elem_ty then
    mk_flow_slot (fs_base s) (fs_off s) (fs_ty s) (fs_av s) (Some dst)
  else clear_slot_alias dst s.

Definition record_flow_load_alias (dst : Z) (ptr_av : abs_val) (elem_ty : btype)
  (fslots : list flow_slot) : list flow_slot :=
  match ptr_av with
  | AVPtr bid ol oh _ =>
      if Z.eqb ol oh then map (set_slot_load_alias dst bid ol elem_ty) fslots
      else clear_flow_alias dst fslots
  | _ => clear_flow_alias dst fslots
  end.

Definition flow_load_result_av (fslots : list flow_slot) (ptr_av : abs_val)
  (elem_ty : btype) : abs_val :=
  match ptr_av with
  | AVBot => AVBot
  | AVPtr bid ol oh _ =>
      if Z.eqb ol oh then
        match lookup_flow_slot fslots bid ol elem_ty with
        | Some fs => fs_av fs
        | None => av_of_loaded_btype elem_ty
        end
      else av_of_loaded_btype elem_ty
  | _ => av_of_loaded_btype elem_ty
  end.

Definition refine_flow_slot_from_env (ae' : abs_env) (s : flow_slot) : flow_slot :=
  match fs_alias s with
  | Some tid =>
      let av' := ae_get ae' tid in
      if av_le av' (fs_av s) then
        mk_flow_slot (fs_base s) (fs_off s) (fs_ty s) av' (Some tid)
      else s
  | None => s
  end.

Definition refine_flow_slots_from_env (ae' : abs_env) (fslots : list flow_slot)
  : list flow_slot :=
  map (refine_flow_slot_from_env ae') fslots.

Definition update_flow_slot_by_store (ptr_av rhs_av : abs_val) (elem_ty : btype)
  (s : flow_slot) : option flow_slot :=
  let esz := btype_elem_size elem_ty in
  let ssz := btype_elem_size (fs_ty s) in
  match ptr_av with
  | AVBot => Some s
  | AVPtr bid ol oh _ =>
      if negb (Z.eqb bid (fs_base s)) then Some s
      else if Z.leb (oh + esz) (fs_off s) || Z.leb (fs_off s + ssz) ol then Some s
      else
        let ptr_rhs_ok :=
          match elem_ty, rhs_av with
          | BTpointer _ false, (AVBot | AVPtr _ _ _ _ | AVPtrBound _ _ _ _ | AVNull | AVPtrOpt _ _ _ _ | AVTop) => true
          | BTpointer _ false, _ => false
          | _, _ => true
          end in
        if Z.eqb ol oh && Z.eqb ol (fs_off s) &&
           btype_eqb elem_ty (fs_ty s) &&
           ptr_rhs_ok &&
           av_le rhs_av (av_of_loaded_btype elem_ty) then
          Some (mk_flow_slot (fs_base s) (fs_off s) (fs_ty s) rhs_av None)
        else None
  | AVPtrBound ol oh _ _ =>
      if Z.leb (oh + esz) (fs_off s) || Z.leb (fs_off s + ssz) ol then Some s
      else None
  | _ => None
  end.

Fixpoint update_flow_slots_by_store_list (fslots : list flow_slot) (ptr_av rhs_av : abs_val)
  (elem_ty : btype) : list flow_slot :=
  match fslots with
  | nil => nil
  | s :: tl =>
      match update_flow_slot_by_store ptr_av rhs_av elem_ty s with
      | Some s' => s' :: update_flow_slots_by_store_list tl ptr_av rhs_av elem_ty
      | None => update_flow_slots_by_store_list tl ptr_av rhs_av elem_ty
      end
  end.

Definition update_flow_slots_by_store (fslots : list flow_slot) (ptr_av rhs_av : abs_val)
  (elem_ty : btype) : list flow_slot :=
  let updated := update_flow_slots_by_store_list fslots ptr_av rhs_av elem_ty in
  match ptr_av with
  | AVPtr bid ol oh _ =>
      let ptr_rhs_ok :=
        match elem_ty, rhs_av with
        | BTpointer _ false, (AVBot | AVPtr _ _ _ _ | AVPtrBound _ _ _ _ | AVNull | AVPtrOpt _ _ _ _ | AVTop) => true
        | BTpointer _ false, _ => false
        | _, _ => true
        end in
      if Z.eqb ol oh && ptr_rhs_ok && av_le rhs_av (av_of_loaded_btype elem_ty) &&
         match lookup_flow_slot updated bid ol elem_ty with None => true | Some _ => false end
      then mk_flow_slot bid ol elem_ty rhs_av None :: updated
      else updated
  | _ => updated
  end.

Fixpoint check_flow_switch_cases (inv : flow_inv_map) (ae : abs_env) (fs : list flow_slot)
  (scrut : clight_expr) (cases : list (Z * Z)) : validation_result unit :=
  match cases with
  | nil => VOk tt
  | (k, dst_pc) :: tl =>
      let ae_k := refine_switch_case ae scrut k in
      let fs_k := refine_flow_slots_from_env ae_k fs in
      vbind (check_flow_edge inv ae_k fs_k dst_pc)
            (fun _ => check_flow_switch_cases inv ae fs scrut tl)
  end.

(* ========================================================================= *)
(* 3. Flow-sensitive CFG node, fixpoint, and module checkers                 *)
(* ========================================================================= *)

Definition flow_slots_base_fresh (fslots : list flow_slot) (bid : Z) : bool :=
  forallb (fun s => negb (Z.eqb (fs_base s) bid) && negb (av_uses_base bid (fs_av s))) fslots.

Definition flow_slots_used_bases (fslots : list flow_slot) : list Z :=
  flat_map (fun s => fs_base s :: av_base_list (fs_av s)) fslots.

Definition check_cfg_node_flow (callees : list callee_summary)
  (inv : flow_inv_map) (nd : cfg_node) : validation_result unit :=
  match flow_inv_lookup inv (cn_pc nd) with
  | None => VErr (ControlFlowMismatch 503)
  | Some (ae, fs) =>
      match cn_instr nd with
      | CISkip next =>
          check_flow_edge inv ae fs next
      | CISet dst rhs next =>
          if Z.gtb dst 0 && abs_expr_ub_free ae rhs then
            check_flow_edge inv (ae_set ae dst (abs_eval_expr ae rhs))
              (clear_flow_alias dst fs) next
          else VErr (TypeOrSignednessMismatch 510)
      | CIBranchLt vid bound t_next f_next =>
          if Z.gtb vid 0 && av_is_i32_safe (ae_get ae vid) then
            let cur := ae_get ae vid in
            let ae_t := ae_set ae vid (refine_lt_true cur bound) in
            let ae_f := ae_set ae vid (refine_lt_false cur bound) in
            let fs_t := refine_flow_slots_from_env ae_t fs in
            let fs_f := refine_flow_slots_from_env ae_f fs in
            vbind (check_flow_edge inv ae_t fs_t t_next)
                  (fun _ => check_flow_edge inv ae_f fs_f f_next)
          else VErr (ControlFlowMismatch 511)
      | CIBranchCmp op lhs rhs t_next f_next =>
          if is_cmp_binop op && abs_expr_ub_free ae lhs && abs_expr_ub_free ae rhs &&
             abs_int_binop_ub_free op (clight_typeof lhs) (clight_typeof rhs)
               (BTint BI32 BSigned false) (abs_eval_expr ae lhs) (abs_eval_expr ae rhs) then
            let can_refine :=
              btype_eqb (clight_typeof lhs) (clight_typeof rhs) &&
              is_num_btype (clight_typeof lhs) &&
              match clight_typeof lhs with
              | BTint (BI8 | BI16 | BIBool) _ false =>
                  (match abs_eval_expr ae lhs with AVUInt _ h1 => Z.leb h1 i32_max | _ => true end) &&
                  (match abs_eval_expr ae rhs with AVUInt _ h2 => Z.leb h2 i32_max | _ => true end)
              | _ => true
              end in
            let ae_t := if can_refine then refine_env_cmp ae op lhs rhs else ae in
            let ae_f := if can_refine then refine_env_cmp ae (negate_cmp_op op) lhs rhs else ae in
            let fs_t := refine_flow_slots_from_env ae_t fs in
            let fs_f := refine_flow_slots_from_env ae_f fs in
            vbind (check_flow_edge inv ae_t fs_t t_next)
                  (fun _ => check_flow_edge inv ae_f fs_f f_next)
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
            let fs_t := refine_flow_slots_from_env ae_t fs in
            let fs_f := refine_flow_slots_from_env ae_f fs in
            vbind (check_flow_edge inv ae_t fs_t t_next)
                  (fun _ => check_flow_edge inv ae_f fs_f f_next)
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
            vbind (check_flow_switch_cases inv ae fs scrut cases)
                  (fun _ => check_flow_edge inv ae_def fs_def default_pc)
          else VErr (TypeOrSignednessMismatch 526)
      | CIBoundsCheck pvar esz next =>
          if Z.gtb pvar 0 && abs_ptr_deref_safe (ae_get ae pvar) esz then
            check_flow_edge inv ae fs next
          else VErr (ControlFlowMismatch 512)
      | CILoad dst ptr elem_ty next =>
          if Z.gtb dst 0 && is_supported_mem_btype elem_ty &&
             abs_expr_ub_free ae ptr &&
             match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
             abs_ptr_expr_aligned_ok ae ptr (btype_elem_size elem_ty) (btype_elem_align elem_ty) then
            let ptr_av := abs_eval_expr ae ptr in
            let res_av := flow_load_result_av fs ptr_av elem_ty in
            let fs' := record_flow_load_alias dst ptr_av elem_ty fs in
            check_flow_edge inv (ae_set ae dst res_av) fs' next
          else VErr (ControlFlowMismatch 517)
      | CIStore ptr rhs elem_ty next =>
          if is_supported_mem_btype elem_ty &&
             abs_expr_ub_free ae ptr && abs_expr_ub_free ae rhs &&
             match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
             abs_ptr_expr_aligned_ok ae ptr (btype_elem_size elem_ty) (btype_elem_align elem_ty) &&
             av_le (abs_eval_expr ae rhs) (av_of_loaded_btype elem_ty) then
            let fs' := update_flow_slots_by_store fs (abs_eval_expr ae ptr) (abs_eval_expr ae rhs) elem_ty in
            check_flow_edge inv ae fs' next
          else VErr (ControlFlowMismatch 518)
      | CIAlloc var_id base_id byte_size align next =>
          if Z.gtb var_id 0 && Z.ltb 0 byte_size && Z.ltb 0 align &&
             Z.leb byte_size u64_max &&
             (negb (Z.gtb base_id 0) ||
              (ae_base_fresh ae var_id base_id && flow_slots_base_fresh fs base_id)) then
            let av :=
              if Z.gtb base_id 0 then AVPtr base_id 0 0 byte_size
              else AVPtrBound 0 0 byte_size align in
            check_flow_edge inv (ae_set ae var_id av) (clear_flow_alias var_id fs) next
          else VErr (ControlFlowMismatch 519)
      | CIExternPure args next =>
          if forallb (abs_expr_ub_free ae) args then check_flow_edge inv ae fs next
          else VErr (TypeOrSignednessMismatch 520)
      | CICall ret_dst callee_id args next =>
          match lookup_callee_summary callees callee_id with
          | None => VErr (ControlFlowMismatch 521)
          | Some cs =>
              if check_call_args ae args (cs_arg_reqs cs) then
                let fs_base := if cs_preserves_slots cs then fs else nil in
                match ret_dst, cs_ret_av cs with
                | None, _ => check_flow_edge inv ae fs_base next
                | Some d, Some rav =>
                    if Z.gtb d 0 then
                      check_flow_edge inv (ae_set ae d rav) (clear_flow_alias d fs_base) next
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

Fixpoint check_cfg_nodes_flow (callees : list callee_summary)
  (inv : flow_inv_map) (nds : list cfg_node) : validation_result unit :=
  match nds with
  | nil => VOk tt
  | nd :: tl =>
      vbind (check_cfg_node_flow callees inv nd)
            (fun _ => check_cfg_nodes_flow callees inv tl)
  end.

Definition flow_slots_supported (fs : list flow_slot) : bool :=
  forallb (fun s => is_supported_mem_btype (fs_ty s)) fs.

Definition flow_inv_slots_supported (inv : flow_inv_map) : bool :=
  forallb (fun p => flow_slots_supported (snd (snd p))) inv.

Definition check_cfg_fixpoint_flow (f : cfg_func) (init_slots : list flow_slot)
  (callees : list callee_summary) (inv : flow_inv_map) : validation_result unit :=
  if flow_inv_slots_supported inv then
    vbind (check_flow_edge inv (cg_entry_env f) init_slots (cg_entry f))
          (fun _ => check_cfg_nodes_flow callees inv (cg_nodes f))
  else VErr (ControlFlowMismatch 527).

Record cfg_flow_module_entry : Type := mk_cfg_flow_mod_entry {
  cfme_id : Z;
  cfme_params : list Z;
  cfme_func : cfg_func;
  cfme_init_slots : list flow_slot;
  cfme_inv : flow_inv_map;
  cfme_summary : callee_summary;
}.

Fixpoint check_flow_return_summary (inv : flow_inv_map) (ret_av : option abs_val)
  (nds : list cfg_node) : bool :=
  match nds with
  | nil => true
  | nd :: tl =>
      let ok_nd :=
        match cn_instr nd with
        | CIReturn expr =>
            match flow_inv_lookup inv (cn_pc nd), ret_av with
            | Some (ae, _), Some rav => av_le (abs_eval_expr ae expr) rav
            | _, _ => false
            end
        | _ => true
        end in
      ok_nd && check_flow_return_summary inv ret_av tl
  end.

Fixpoint check_cfg_module_flow_aux (verified : list callee_summary)
  (entries : list cfg_flow_module_entry) : validation_result unit :=
  match entries with
  | nil => VOk tt
  | e :: tl =>
      let cs := cfme_summary e in
      if Z.eqb (cs_id cs) (cfme_id e) &&
         check_param_reqs (cg_entry_env (cfme_func e)) (cfme_params e) (cs_arg_reqs cs) &&
         check_flow_return_summary (cfme_inv e) (cs_ret_av cs) (cg_nodes (cfme_func e)) &&
         (negb (cs_preserves_slots cs) || cfg_is_slot_preserving verified (cg_nodes (cfme_func e)))
      then
        vbind (check_cfg_fixpoint_flow (cfme_func e) (cfme_init_slots e) verified (cfme_inv e))
              (fun _ => check_cfg_module_flow_aux (cs :: verified) tl)
      else VErr (ControlFlowMismatch 525)
  end.

Definition check_cfg_module_flow (entries : list cfg_flow_module_entry) : validation_result unit :=
  check_cfg_module_flow_aux nil entries.

(* ========================================================================= *)
(* 4. Flow-slot concretization & transfer soundness lemmas                   *)
(* ========================================================================= *)

Definition gamma_flow_slot (mb : Z -> block * Z) (bs : block -> Z)
  (m : mem) (le : Clight.temp_env) (s : flow_slot) : Prop :=
  exists v,
    Mem.load (chunk_of_btype (fs_ty s)) m (fst (mb (fs_base s))) (fs_off s) = Some v /\
    gamma_val mb bs (fs_av s) v /\
    match fs_alias s with
    | None => True
    | Some tid => tid > 0 /\ Maps.PTree.get (pos_of_z tid) le = Some v
    end.

Definition gamma_flow_slots (mb : Z -> block * Z) (bs : block -> Z)
  (m : mem) (le : Clight.temp_env) (fslots : list flow_slot) : Prop :=
  forall s, In s fslots -> gamma_flow_slot mb bs m le s.

Lemma lookup_flow_slot_in : forall fs bid off ty s,
  lookup_flow_slot fs bid off ty = Some s ->
  In s fs /\ fs_base s = bid /\ fs_off s = off /\ fs_ty s = ty.
Proof.
  induction fs as [|hd tl IH]; intros bid off ty s Hlu; simpl in Hlu; [discriminate|].
  destruct (Z.eqb (fs_base hd) bid && Z.eqb (fs_off hd) off && btype_eqb (fs_ty hd) ty) eqn:E.
  - injection Hlu as ->.
    repeat rewrite andb_true_iff in E; destruct E as [[Eb Eo] Et].
    apply Z.eqb_eq in Eb; apply Z.eqb_eq in Eo; apply btype_eqb_eq in Et.
    repeat split; [left; reflexivity | exact Eb | exact Eo | exact Et].
  - destruct (IH bid off ty s Hlu) as [Hin [Eb [Eo Et]]].
    repeat split; [right; exact Hin | exact Eb | exact Eo | exact Et].
Qed.

Lemma flow_slots_le_sound : forall mb bs m le fs1 fs2,
  flow_slots_le fs1 fs2 = true ->
  gamma_flow_slots mb bs m le fs1 ->
  gamma_flow_slots mb bs m le fs2.
Proof.
  intros mb bs m le fs1 fs2. induction fs2 as [|s2 tl IH]; intros Hle Hg s Hin.
  - contradiction.
  - simpl in Hle.
    destruct (lookup_flow_slot fs1 (fs_base s2) (fs_off s2) (fs_ty s2)) as [s1|] eqn:Elu; [|discriminate].
    repeat rewrite andb_true_iff in Hle; destruct Hle as [[Hav Hal] Htl].
    destruct Hin as [<- | Htl_in].
    + destruct (lookup_flow_slot_in fs1 _ _ _ _ Elu) as [Hin1 [Eb [Eo Et]]].
      destruct (Hg s1 Hin1) as [v [Hld [Hgv Hali]]].
      exists v. rewrite <- Eb, <- Eo, <- Et. split; [exact Hld |].
      split; [eapply av_le_sound; [exact Hav | exact Hgv] |].
      unfold flow_alias_le in Hal.
      destruct (fs_alias s2) as [t2|]; [|exact I].
      destruct (fs_alias s1) as [t1|]; [|discriminate].
      apply Z.eqb_eq in Hal; subst t1. exact Hali.
    + apply IH; assumption.
Qed.

Lemma check_flow_edge_sound : forall mb bs inv ae fs dst_pc le m,
  check_flow_edge inv ae fs dst_pc = VOk tt ->
  gamma_env mb bs ae le ->
  gamma_flow_slots mb bs m le fs ->
  exists dst_ae dst_fs,
    flow_inv_lookup inv dst_pc = Some (dst_ae, dst_fs) /\
    gamma_env mb bs dst_ae le /\
    gamma_flow_slots mb bs m le dst_fs.
Proof.
  intros mb bs inv ae fs dst_pc le m Hce Hge Hgf.
  unfold check_flow_edge in Hce.
  destruct (flow_inv_lookup inv dst_pc) as [[dst_ae dst_fs]|] eqn:Elu; [|discriminate].
  destruct (ae_le ae dst_ae && flow_slots_le fs dst_fs) eqn:Ele; [|discriminate].
  apply andb_true_iff in Ele; destruct Ele as [He Hf].
  exists dst_ae, dst_fs. split; [reflexivity | split; [eapply ae_le_sound; eauto | eapply flow_slots_le_sound; eauto]].
Qed.

Lemma pos_of_z_neq : forall a b,
  a > 0 -> b > 0 -> a <> b -> pos_of_z a <> pos_of_z b.
Proof.
  intros a b Ha Hb Hne Heq. apply Hne.
  unfold pos_of_z in Heq. destruct a; destruct b; simpl in *; try lia; congruence.
Qed.

Lemma clear_slot_alias_sound : forall mb bs m le dst v_new s,
  dst > 0 ->
  gamma_flow_slot mb bs m le s ->
  gamma_flow_slot mb bs m (Maps.PTree.set (pos_of_z dst) v_new le) (clear_slot_alias dst s).
Proof.
  intros mb bs m le dst v_new s Hdst [v [Hld [Hgv Hali]]].
  unfold clear_slot_alias. destruct (fs_alias s) as [t|] eqn:Ea.
  - destruct (Z.eqb t dst) eqn:Eeq.
    + exists v; simpl; repeat split; try assumption; exact I.
    + apply Z.eqb_neq in Eeq. destruct Hali as [Ht Hpt].
      exists v; repeat split; try assumption.
      rewrite Ea; split; [exact Ht |].
      rewrite Maps.PTree.gso by (apply pos_of_z_neq; lia). exact Hpt.
  - exists v; repeat split; try assumption. rewrite Ea; exact I.
Qed.

Lemma clear_flow_alias_sound : forall mb bs m le dst v_new fs,
  dst > 0 ->
  gamma_flow_slots mb bs m le fs ->
  gamma_flow_slots mb bs m (Maps.PTree.set (pos_of_z dst) v_new le) (clear_flow_alias dst fs).
Proof.
  intros mb bs m le dst v_new fs Hdst Hgf s Hin.
  unfold clear_flow_alias in Hin. apply in_map_iff in Hin.
  destruct Hin as [s0 [<- Hin0]].
  apply clear_slot_alias_sound; [exact Hdst | apply Hgf; exact Hin0].
Qed.

Lemma record_flow_load_alias_sound : forall mb bs m le dst ptr_av elem_ty b ofs vl fs,
  dst > 0 ->
  gamma_flow_slots mb bs m le fs ->
  gamma_val mb bs ptr_av (Vptr b ofs) ->
  Mem.load (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) = Some vl ->
  gamma_flow_slots mb bs m (Maps.PTree.set (pos_of_z dst) vl le)
    (record_flow_load_alias dst ptr_av elem_ty fs).
Proof.
  intros mb bs m le dst ptr_av elem_ty b ofs vl fs Hdst Hgf Hgp Hld.
  unfold record_flow_load_alias.
  destruct ptr_av as [| | | | |bid ol oh sz| | | | | | | |]; try (apply clear_flow_alias_sound; assumption).
  destruct (Z.eqb ol oh) eqn:Eo; [| apply clear_flow_alias_sound; assumption].
  apply Z.eqb_eq in Eo.
  destruct Hgp as [ofs0 [Heq [_ [_ Hro]]]]; injection Heq as -> ->.
  assert (Hofs : Ptrofs.unsigned ofs0 = ol) by lia.
  rewrite Hofs in Hld.
  intros s Hin. apply in_map_iff in Hin. destruct Hin as [s0 [<- Hin0]].
  unfold set_slot_load_alias.
  destruct (Z.eqb (fs_base s0) bid && Z.eqb (fs_off s0) ol && btype_eqb (fs_ty s0) elem_ty) eqn:Em.
  - repeat rewrite andb_true_iff in Em; destruct Em as [[Eb Eoff] Et].
    apply Z.eqb_eq in Eb; apply Z.eqb_eq in Eoff; apply btype_eqb_eq in Et.
    destruct (Hgf s0 Hin0) as [v0 [Hld0 [Hgv0 _]]].
    rewrite Eb, Eoff, Et in Hld0. rewrite Hld in Hld0; injection Hld0 as <-.
    exists vl; simpl; rewrite Eb, Eoff, Et; repeat split; try assumption.
    rewrite Maps.PTree.gss; reflexivity.
  - apply clear_slot_alias_sound; [exact Hdst | apply Hgf; exact Hin0].
Qed.

Lemma refine_flow_slots_from_env_sound : forall mb bs m le ae' fs,
  gamma_env mb bs ae' le ->
  gamma_flow_slots mb bs m le fs ->
  gamma_flow_slots mb bs m le (refine_flow_slots_from_env ae' fs).
Proof.
  intros mb bs m le ae' fs Hge Hgf s Hin.
  unfold refine_flow_slots_from_env in Hin. apply in_map_iff in Hin.
  destruct Hin as [s0 [<- Hin0]].
  destruct (Hgf s0 Hin0) as [v [Hld [Hgv Hali]]].
  unfold refine_flow_slot_from_env.
  destruct (fs_alias s0) as [tid|] eqn:Ea; [| exists v; repeat split; try assumption; rewrite Ea; exact I].
  destruct (av_le (ae_get ae' tid) (fs_av s0)) eqn:Ele;
    [| exists v; repeat split; try assumption; rewrite Ea; exact Hali].
  destruct Hali as [Htid Hpt].
  exists v; simpl; repeat split; try assumption.
  destruct (ae_get ae' tid) eqn:Eget; try exact I;
    destruct (Hge tid Htid ltac:(rewrite Eget; discriminate)) as [v0 [Hpt0 Hgv0]];
    rewrite Hpt in Hpt0; injection Hpt0 as <-; rewrite Eget in Hgv0; exact Hgv0.
Qed.

Lemma val_load_result_gamma_self : forall ty mb bs rhs_av v,
  is_supported_mem_btype ty = true ->
  (match ty, rhs_av with
   | BTpointer _ false, (AVBot | AVPtr _ _ _ _ | AVPtrBound _ _ _ _ | AVNull | AVPtrOpt _ _ _ _ | AVTop) => True
   | BTpointer _ false, _ => False
   | _, _ => True
   end) ->
  av_le rhs_av (av_of_loaded_btype ty) = true ->
  gamma_val mb bs rhs_av v ->
  gamma_val mb bs rhs_av (Val.load_result (chunk_of_btype ty) v).
Proof.
  intros ty mb bs rhs_av v Hsup Hps Hle Hg.
  destruct ty as [|sz sg vol|sg vol|fsz vol|et vol| | | |]; simpl in Hsup; try discriminate;
    try (destruct fsz); destruct vol; try discriminate.
  - rewrite (val_load_result_exact (BTint sz sg false) mb bs rhs_av v eq_refl I Hle Hg); exact Hg.
  - rewrite (val_load_result_exact (BTlong sg false) mb bs rhs_av v eq_refl I Hle Hg); exact Hg.
  - rewrite (val_load_result_exact (BTfloat BF32 false) mb bs rhs_av v eq_refl I Hle Hg); exact Hg.
  - rewrite (val_load_result_exact (BTfloat BF64 false) mb bs rhs_av v eq_refl I Hle Hg); exact Hg.
  - destruct rhs_av; simpl in Hps, Hg; try contradiction; try exact I.
    + destruct Hg as [ofs [-> Hrest]].
      change (Val.load_result (chunk_of_btype (BTpointer et false)) (Vptr (fst (mb base_id)) ofs))
        with (Vptr (fst (mb base_id)) ofs).
      exists ofs; split; [reflexivity | exact Hrest].
    + destruct Hg as [b [ofs [-> Hrest]]].
      change (Val.load_result (chunk_of_btype (BTpointer et false)) (Vptr b ofs))
        with (Vptr b ofs).
      exists b, ofs; split; [reflexivity | exact Hrest].
    + subst v. change (Val.load_result (chunk_of_btype (BTpointer et false)) (Vlong Int64.zero)) with (Vlong Int64.zero); reflexivity.
    + destruct Hg as [-> | [b [ofs [-> Hrest]]]].
      * change (Val.load_result (chunk_of_btype (BTpointer et false)) (Vlong Int64.zero)) with (Vlong Int64.zero); left; reflexivity.
      * change (Val.load_result (chunk_of_btype (BTpointer et false)) (Vptr b ofs)) with (Vptr b ofs); right; exists b, ofs; split; [reflexivity | exact Hrest].
Qed.

Lemma update_flow_slots_by_store_list_sound : forall mb bs m m' le fs ptr_av rhs_av ty b ofs v_wr,
  mb_injective mb ->
  is_supported_mem_btype ty = true ->
  flow_slots_supported fs = true ->
  gamma_flow_slots mb bs m le fs ->
  gamma_val mb bs ptr_av (Vptr b ofs) ->
  gamma_val mb bs rhs_av v_wr ->
  Mem.store (chunk_of_btype ty) m b (Ptrofs.unsigned ofs) v_wr = Some m' ->
  gamma_flow_slots mb bs m' le (update_flow_slots_by_store_list fs ptr_av rhs_av ty).
Proof.
  intros mb bs m m' le fs ptr_av rhs_av ty b ofs v_wr Hinj Hsup Hfsup Hgf Hgp Hgr Hst.
  pose proof (chunk_size_align_eq ty Hsup) as [Hsz_ty _].
  induction fs as [|s tl IH]; intros s' Hin; [contradiction|].
  simpl in Hfsup; apply andb_true_iff in Hfsup; destruct Hfsup as [Hssup Htsup].
  simpl in Hin.
  destruct (update_flow_slot_by_store ptr_av rhs_av ty s) as [su|] eqn:Eup;
    [destruct Hin as [<- | Htl] | apply IH; [exact Htsup | intros x Hx; apply Hgf; right; exact Hx | exact Hin]].
  - (* Head slot survived update *)
    pose proof (Hgf s (or_introl eq_refl)) as [v0 [Hld0 [Hgv0 Hali0]]].
    pose proof (chunk_size_align_eq (fs_ty s) Hssup) as [Hsz_s _].
    unfold update_flow_slot_by_store in Eup.
    destruct ptr_av as [| | | | |bid ol oh sz|ol oh rem al| | | | | | |]; simpl in Hgp; try contradiction; try discriminate.
    + (* AVPtr *)
      destruct Hgp as [ofs0 [Heq [_ [_ Hro]]]]; injection Heq as -> ->.
      destruct (negb (Z.eqb bid (fs_base s))) eqn:Ebase.
      * injection Eup as <-.
        apply negb_true_iff in Ebase; apply Z.eqb_neq in Ebase.
        exists v0; repeat split; try assumption.
        rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hld0 | left; intro Hc; apply Ebase; apply Hinj; symmetry; exact Hc].
      * apply negb_false_iff in Ebase; apply Z.eqb_eq in Ebase.
        destruct (Z.leb (oh + btype_elem_size ty) (fs_off s) ||
                  Z.leb (fs_off s + btype_elem_size (fs_ty s)) ol) eqn:Edisj.
        -- injection Eup as <-.
           exists v0; repeat split; try assumption.
           rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hld0 | right].
           apply orb_true_iff in Edisj; destruct Edisj as [E1|E2];
             [apply Z.leb_le in E1; right | apply Z.leb_le in E2; left]; lia.
        -- match goal with
           | H : (if ?c then Some _ else None) = Some _ |- _ =>
               destruct c eqn:Eex; [injection H as <- | discriminate]
           end.
           repeat rewrite andb_true_iff in Eex; destruct Eex as [[[[Eol Eoff] Ety] Hpr] Hle].
           apply Z.eqb_eq in Eol; apply Z.eqb_eq in Eoff; apply btype_eqb_eq in Ety.
           exists (Val.load_result (chunk_of_btype ty) v_wr); simpl.
           rewrite <- Ebase, <- Ety, <- Eoff.
           assert (Hofs_eq : Ptrofs.unsigned ofs0 = ol) by lia.
           rewrite <- Hofs_eq.
           split; [eapply Mem.load_store_same; exact Hst | split; [| exact I]].
           eapply val_load_result_gamma_self; [exact Hsup | | exact Hle | exact Hgr].
           destruct ty as [| | | |? v0f| | | |]; try exact I; destruct v0f; try exact I;
             destruct rhs_av; simpl in Hpr; try exact I; discriminate.
    + (* AVPtrBound disjoint offset *)
      destruct Hgp as [b0 [ofs0 [Heq [_ [Hro _]]]]]; injection Heq as -> ->.
      destruct (Z.leb (oh + btype_elem_size ty) (fs_off s) ||
                Z.leb (fs_off s + btype_elem_size (fs_ty s)) ol) eqn:Edisj; [|discriminate].
      injection Eup as <-.
      exists v0; repeat split; try assumption.
      rewrite (Mem.load_store_other _ _ _ _ _ _ Hst); [exact Hld0 | right].
      apply orb_true_iff in Edisj; destruct Edisj as [E1|E2];
        [apply Z.leb_le in E1; right | apply Z.leb_le in E2; left]; lia.
  - apply IH; [exact Htsup | intros x Hx; apply Hgf; right; exact Hx | exact Htl].
Qed.

Lemma update_flow_slots_by_store_sound : forall mb bs m m' le fs ptr_av rhs_av ty b ofs v_wr,
  mb_injective mb ->
  is_supported_mem_btype ty = true ->
  flow_slots_supported fs = true ->
  gamma_flow_slots mb bs m le fs ->
  gamma_val mb bs ptr_av (Vptr b ofs) ->
  gamma_val mb bs rhs_av v_wr ->
  Mem.store (chunk_of_btype ty) m b (Ptrofs.unsigned ofs) v_wr = Some m' ->
  gamma_flow_slots mb bs m' le (update_flow_slots_by_store fs ptr_av rhs_av ty).
Proof.
  intros mb bs m m' le fs ptr_av rhs_av ty b ofs v_wr Hinj Hsup Hfsup Hgf Hgp Hgr Hst.
  pose proof (update_flow_slots_by_store_list_sound mb bs m m' le fs ptr_av rhs_av ty b ofs v_wr
                Hinj Hsup Hfsup Hgf Hgp Hgr Hst) as Hlist.
  unfold update_flow_slots_by_store.
  destruct ptr_av as [| | | | |bid ol oh sz| | | | | | | |]; try exact Hlist.
  match goal with
  | |- gamma_flow_slots _ _ _ _ (if ?c then _ else _) => destruct c eqn:Eadd; [| exact Hlist]
  end.
  repeat rewrite andb_true_iff in Eadd; destruct Eadd as [[[Eol Hpr] Hle] _].
  apply Z.eqb_eq in Eol.
  intros s' [<- | Htl]; [| apply Hlist; exact Htl].
  simpl in Hgp; destruct Hgp as [ofs0 [Heq [_ [_ Hro]]]]; injection Heq as -> ->.
  assert (Hofs_eq : Ptrofs.unsigned ofs0 = ol) by lia.
  exists (Val.load_result (chunk_of_btype ty) v_wr); simpl.
  rewrite <- Hofs_eq; split; [eapply Mem.load_store_same; exact Hst | split; [| exact I]].
  eapply val_load_result_gamma_self; [exact Hsup | | exact Hle | exact Hgr].
  destruct ty as [| | | |? v0f| | | |]; try exact I; destruct v0f; try exact I;
    destruct rhs_av; simpl in Hpr; try exact I; discriminate.
Qed.

Lemma flow_inv_slots_supported_lookup : forall inv pc ae fs,
  flow_inv_slots_supported inv = true ->
  flow_inv_lookup inv pc = Some (ae, fs) ->
  flow_slots_supported fs = true.
Proof.
  induction inv as [|[k st] tl IH]; intros pc ae fs Hall Hlu; simpl in *; [discriminate|].
  apply andb_true_iff in Hall; destruct Hall as [Hhd Htl].
  destruct (Z.eqb k pc) eqn:E.
  - injection Hlu as ->. exact Hhd.
  - eapply IH; eassumption.
Qed.

Lemma check_cfg_nodes_flow_in : forall callees inv nds nd,
  check_cfg_nodes_flow callees inv nds = VOk tt ->
  In nd nds ->
  check_cfg_node_flow callees inv nd = VOk tt.
Proof.
  intros callees inv nds nd. induction nds as [|h tl IH]; intros Hc Hin; [contradiction|].
  simpl in Hc; unfold vbind in Hc.
  destruct (check_cfg_node_flow callees inv h) as [[]|] eqn:Eh; [|discriminate].
  destruct Hin as [-> | Htl]; [exact Eh | apply IH; assumption].
Qed.

Lemma check_flow_switch_sound : forall ge e le m mb bs inv ae fs scrut cases default_pc vs k,
  gamma_env mb bs ae le ->
  gamma_flow_slots mb bs m le fs ->
  Clight.eval_expr ge e le m (to_clight_expr scrut) vs ->
  Cop.sem_switch_arg vs (to_ctype (clight_typeof scrut)) = Some k ->
  check_flow_switch_cases inv ae fs scrut cases = VOk tt ->
  check_flow_edge inv (refine_switch_default ae scrut cases)
    (refine_flow_slots_from_env (refine_switch_default ae scrut cases) fs) default_pc = VOk tt ->
  exists dst_ae dst_fs,
    flow_inv_lookup inv (select_switch_target k cases default_pc) = Some (dst_ae, dst_fs) /\
    gamma_env mb bs dst_ae le /\
    gamma_flow_slots mb bs m le dst_fs.
Proof.
  intros ge e le m mb bs inv ae fs scrut cases default_pc vs k Hge Hgf Hev Hsw Hcs Hdef.
  assert (Hcase_or_def :
    (exists dst, select_switch_target k cases default_pc = dst /\ In (k, dst) cases) \/
    (select_switch_target k cases default_pc = default_pc /\ forall c d, In (c, d) cases -> c <> k)).
  { clear. induction cases as [|[c0 d0] r IHr]; simpl; [right; split; [reflexivity | intros; contradiction]|].
    destruct (Z.eqb c0 k) eqn:E0.
    - apply Z.eqb_eq in E0; subst c0. left; exists d0; split; [reflexivity | left; reflexivity].
    - apply Z.eqb_neq in E0. destruct IHr as [[d [Hs Hin]] | [Hs Hall]].
      + left; exists d; split; [exact Hs | right; exact Hin].
      + right; split; [exact Hs | intros c d [Heq|Hin]; [injection Heq as <- <-; exact E0 | eapply Hall; exact Hin]]. }
  destruct Hcase_or_def as [[dst [Hsel Hin]] | [Hsel Hall]].
  - rewrite Hsel.
    assert (Hedge : check_flow_edge inv (refine_switch_case ae scrut k)
                      (refine_flow_slots_from_env (refine_switch_case ae scrut k) fs) dst = VOk tt).
    { clear -Hcs Hin. induction cases as [|[c0 d0] r IHr]; [contradiction|].
      simpl in Hcs; unfold vbind in Hcs.
      destruct (check_flow_edge inv (refine_switch_case ae scrut c0)
                  (refine_flow_slots_from_env (refine_switch_case ae scrut c0) fs) d0) as [[]|] eqn:E0; [|discriminate].
      destruct Hin as [Heq | Hr]; [injection Heq as -> ->; exact E0 | apply IHr; assumption]. }
    pose proof (refine_switch_case_sound ge e le m mb bs ae scrut vs k Hge Hev Hsw) as Hgk.
    eapply check_flow_edge_sound; [exact Hedge | exact Hgk | apply refine_flow_slots_from_env_sound; assumption].
  - rewrite Hsel.
    assert (Hgdef : forall cs ae0,
      gamma_env mb bs ae0 le ->
      (forall c d, In (c, d) cs -> c <> k) ->
      gamma_env mb bs (refine_switch_default ae0 scrut cs) le).
    { induction cs as [|[c0 d0] r IHr]; intros ae0 Ha0 Hn0; simpl; [exact Ha0|].
      apply IHr; [eapply refine_switch_default_step; try eassumption; eapply Hn0; left; reflexivity
                 | intros c d Hcd; eapply Hn0; right; exact Hcd]. }
    pose proof (Hgdef cases ae Hge Hall) as Hgd.
    eapply check_flow_edge_sound; [exact Hdef | exact Hgd | apply refine_flow_slots_from_env_sound; assumption].
Qed.

Lemma flow_slots_base_fresh_not_in_used : forall fslots bid,
  flow_slots_base_fresh fslots bid = true ->
  ~ In bid (flow_slots_used_bases fslots).
Proof.
  intros fslots bid Hf Hin.
  unfold flow_slots_used_bases in Hin; apply in_flat_map in Hin.
  destruct Hin as [s [Hins Hinb]].
  unfold flow_slots_base_fresh in Hf; rewrite forallb_forall in Hf.
  specialize (Hf s Hins); apply andb_true_iff in Hf; destruct Hf as [H1 H2].
  destruct Hinb as [<- | Hinv].
  - rewrite Z.eqb_refl in H1; discriminate.
  - destruct (fs_av s); simpl in Hinv, H2; try contradiction.
    destruct Hinv as [<- | []]; rewrite Z.eqb_refl in H2; discriminate.
Qed.

Lemma gamma_flow_slots_alloc_step : forall mb live bs fs m le var_id base_id byte_size m' b_new,
  var_id > 0 ->
  (base_id > 0 -> ~ In base_id live) ->
  (forall bid, In bid (flow_slots_used_bases fs) -> In bid live) ->
  gamma_flow_slots mb bs m le fs ->
  mem_ptrs_valid m ->
  Mem.alloc m 0 byte_size = (m', b_new) ->
  let mb' := mb_alloc_update mb live base_id b_new byte_size (Mem.nextblock m') in
  let bs' := fun b => if eq_block b b_new then byte_size else bs b in
  gamma_flow_slots mb' bs' m' (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le)
    (clear_flow_alias var_id fs).
Proof.
  intros mb live bs fs m le var_id base_id byte_size m' b_new
         Hvid Hfresh Hsub Hfs Hmv Halloc mb' bs' s' Hin'.
  apply in_map_iff in Hin'; destruct Hin' as [s [<- Hins]].
  destruct (Hfs s Hins) as [v [Hld [Hgv Hali]]].
  assert (Hmb_s : mb' (fs_base s) = mb (fs_base s)).
  { apply mb_alloc_update_live; [exact Hfresh | apply Hsub].
    unfold flow_slots_used_bases; apply in_flat_map; exists s; split; [exact Hins | left; reflexivity]. }
  pose proof (Mem.load_valid_access _ _ _ _ _ Hld) as Hva.
  pose proof (Mem.valid_access_valid_block m _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ Hva (perm_any_N _))) as Hvb.
  assert (Hld' : Mem.load (chunk_of_btype (fs_ty s)) m' (fst (mb' (fs_base s))) (fs_off s) = Some v).
  { rewrite Hmb_s; erewrite Mem.load_alloc_unchanged; [exact Hld | exact Halloc | exact Hvb]. }
  assert (Hgv' : gamma_val mb' bs' (fs_av s) v).
  { eapply gamma_val_alloc_preserve; [| | |exact Hgv].
    - intros bid Hinb; apply mb_alloc_update_live; [exact Hfresh | apply Hsub].
      unfold flow_slots_used_bases; apply in_flat_map; exists s; split; [exact Hins | right; exact Hinb].
    - intros b Hne; unfold bs'; destruct (eq_block b b_new) as [Heq | _]; [exfalso; exact (Hne Heq) | reflexivity].
    - intros b ofs Hv; subst v; intro Heq; subst b.
      exact (Mem.fresh_block_alloc _ _ _ _ _ Halloc (mem_ptrs_valid_load _ _ _ _ _ _ Hmv Hld)). }
  unfold clear_slot_alias, gamma_flow_slot; destruct (fs_alias s) as [t|] eqn:Eal; simpl.
  - destruct (Z.eqb t var_id) eqn:Et; simpl.
    + exists v; split; [exact Hld' | split; [exact Hgv' | exact I]].
    + apply Z.eqb_neq in Et; destruct Hali as [Ht Hpt].
      exists v; split; [exact Hld' | split; [exact Hgv' | rewrite Eal; split; [exact Ht|]]].
      rewrite Maps.PTree.gso by (intro Heq; apply Et; apply pos_of_z_inj; lia || assumption); exact Hpt.
  - exists v; split; [exact Hld' | split; [exact Hgv' | rewrite Eal; exact I]].
Qed.

(* ========================================================================= *)
(* 5. Main inductive soundness and unified safety theorems                   *)
(* ========================================================================= *)

Theorem check_cfg_fixpoint_flow_inductive :
  forall fe ge e f init_slots callees inv mb bs le0 m0 pc le m,
    mb_injective mb ->
    check_cfg_fixpoint_flow f init_slots callees inv = VOk tt ->
    gamma_env mb bs (cg_entry_env f) le0 ->
    gamma_flow_slots mb bs m0 le0 init_slots ->
    mem_bounds_ok bs m0 ->
    temp_env_valid_blocks m0 le0 ->
    mem_ptrs_valid m0 ->
    cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
    exists mb' bs' ae fs,
      mb_injective mb' /\
      flow_inv_lookup inv pc = Some (ae, fs) /\
      gamma_env mb' bs' ae le /\
      gamma_flow_slots mb' bs' m le fs /\
      mem_bounds_ok bs' m /\
      temp_env_valid_blocks m le /\
      mem_ptrs_valid m.
Proof.
  intros fe ge e f init_slots callees inv mb bs le0 m0 pc le m Hinj Hchk Hg0 Hfs0 Hm0 Hvb0 Hmv0 Hreach.
  unfold check_cfg_fixpoint_flow in Hchk.
  destruct (flow_inv_slots_supported inv) eqn:Hinv_sup; [|discriminate].
  unfold vbind in Hchk.
  destruct (check_flow_edge inv (cg_entry_env f) init_slots (cg_entry f)) as [[]|] eqn:Hent; [|discriminate].
  remember (cg_entry f, le0, m0) as s0 eqn:Hs0.
  remember (pc, le, m) as s1 eqn:Hs1.
  revert pc le m Hs1.
  induction Hreach as [| sa sb Hreach IH Hstep]; intros pc le m Hs1.
  - subst s0. injection Hs1 as <- <- <-.
    destruct (check_flow_edge_sound mb bs inv _ _ _ _ _ Hent Hg0 Hfs0) as [ae [fs [Elu [Hge Hgf]]]].
    exists mb, bs, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
  - destruct sa as [[pc1 le1] m1].
    destruct (IH pc1 le1 m1 eq_refl) as [mb1 [bs1 [ae1 [fs1 [Hinj1 [Elu1 [Hg1 [Hfs1 [Hm1 [Hvb1 Hmv1]]]]]]]]]].
    pose proof (flow_inv_slots_supported_lookup inv pc1 ae1 fs1 Hinv_sup Elu1) as Hfs1_sup.
    subst sb; inversion Hstep; subst;
      try (match goal with Hin : In (mk_cfg_node _ _) (cg_nodes f) |- _ =>
             pose proof (check_cfg_nodes_flow_in callees inv (cg_nodes f) _ Hchk Hin) as Hnd;
             unfold check_cfg_node_flow in Hnd; simpl in Hnd; rewrite Elu1 in Hnd end).
    + (* CISkip *)
      destruct (check_flow_edge_sound mb1 bs1 inv ae1 fs1 pc le m Hnd Hg1 Hfs1) as [ae [fs [Elu [Hge Hgf]]]].
      exists mb1, bs1, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CISet *)
      destruct (Z.gtb dst 0 && abs_expr_ub_free ae1 rhs) eqn:Hgd; [|discriminate].
      apply andb_true_iff in Hgd; destruct Hgd as [Hpos Hub].
      apply Z.gtb_gt in Hpos.
      match goal with
      | Hex : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (KSSet dst rhs)) _ _ _ _ |- _ =>
          inversion Hex; subst
      end.
      assert (Hg_set : gamma_env mb1 bs1 (ae_set ae1 dst (abs_eval_expr ae1 rhs)) (Maps.PTree.set (pos_of_z dst) v le1)).
      { apply gamma_env_set; [exact Hg1 | exact Hpos | eapply abs_eval_expr_sound; [exact (proj1 Hm1) | exact Hg1 | exact Hub | eassumption]]. }
      pose proof (clear_flow_alias_sound mb1 bs1 m le1 dst v fs1 Hpos Hfs1) as Hfs_set.
      assert (Hvb2 : temp_env_valid_blocks m (Maps.PTree.set (pos_of_z dst) v le1)).
      { apply temp_env_valid_blocks_set; [exact Hvb1 | exact Hpos|].
        intros b0 o0 ->; eapply eval_expr_pure_temp_valid_block;
          [exact Hvb1 | eapply abs_expr_ub_free_pure_temp; exact Hub | eassumption]. }
      destruct (check_flow_edge_sound mb1 bs1 inv _ _ pc _ _ Hnd Hg_set Hfs_set) as [ae [fs [Elu [Hge Hgf]]]].
      exists mb1, bs1, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIBranchLt true *)
      destruct (Z.gtb vid 0 && av_is_i32_safe (ae_get ae1 vid)) eqn:Hg; [|discriminate].
      apply andb_true_iff in Hg; destruct Hg as [Hpos Hsafe]. apply Z.gtb_gt in Hpos.
      unfold vbind in Hnd.
      destruct (check_flow_edge inv (ae_set ae1 vid (refine_lt_true (ae_get ae1 vid) bound)) _ pc) as [[]|] eqn:Et; [|discriminate].
      assert (Hgpost : gamma_env mb1 bs1 (ae_set ae1 vid (refine_lt_true (ae_get ae1 vid) bound)) le).
      { eapply gamma_env_refine_existing; [exact Hpos | exact Hg1 | eassumption |].
        destruct (ae_get ae1 vid) eqn:Ev; simpl in Hsafe; try discriminate.
        - destruct (Hg1 vid Hpos ltac:(rewrite Ev; discriminate)) as [v0 [_ Hbot]]; rewrite Ev in Hbot; contradiction.
        - destruct (Hg1 vid Hpos ltac:(rewrite Ev; discriminate)) as [v0 [Hpt Hgv]]; rewrite Ev in Hgv.
          destruct Hgv as [n0 [Hv0 Hrn]].
          match goal with [ Hpt0 : Maps.PTree.get (pos_of_z vid) _ = Some (Vint _) |- _ ] => rewrite Hpt0 in Hpt end.
          inversion Hpt as [Heqv]; rewrite Hv0 in Heqv; inversion Heqv; subst.
          unfold refine_lt_true.
          destruct (Z.leb lo (Z.min hi (bound - 1))) eqn:Er; simpl;
            [eexists; split; [reflexivity | lia] | apply Z.leb_gt in Er; lia]. }
      pose proof (refine_flow_slots_from_env_sound mb1 bs1 m le _ fs1 Hgpost Hfs1) as Hfs_post.
      destruct (check_flow_edge_sound mb1 bs1 inv _ _ pc _ _ Et Hgpost Hfs_post) as [ae [fs [Elu [Hge Hgf]]]].
      exists mb1, bs1, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIBranchLt false *)
      destruct (Z.gtb vid 0 && av_is_i32_safe (ae_get ae1 vid)) eqn:Hg; [|discriminate].
      apply andb_true_iff in Hg; destruct Hg as [Hpos Hsafe]. apply Z.gtb_gt in Hpos.
      unfold vbind in Hnd.
      destruct (check_flow_edge inv (ae_set ae1 vid (refine_lt_true (ae_get ae1 vid) bound)) _ t_next) as [[]|] eqn:Et; [|discriminate].
      assert (Hgpost : gamma_env mb1 bs1 (ae_set ae1 vid (refine_lt_false (ae_get ae1 vid) bound)) le).
      { eapply gamma_env_refine_existing; [exact Hpos | exact Hg1 | eassumption |].
        destruct (ae_get ae1 vid) eqn:Ev; simpl in Hsafe; try discriminate.
        - destruct (Hg1 vid Hpos ltac:(rewrite Ev; discriminate)) as [v0 [_ Hbot]]; rewrite Ev in Hbot; contradiction.
        - destruct (Hg1 vid Hpos ltac:(rewrite Ev; discriminate)) as [v0 [Hpt Hgv]]; rewrite Ev in Hgv.
          destruct Hgv as [n0 [Hv0 Hrn]].
          match goal with [ Hpt0 : Maps.PTree.get (pos_of_z vid) _ = Some (Vint _) |- _ ] => rewrite Hpt0 in Hpt end.
          inversion Hpt as [Heqv]; rewrite Hv0 in Heqv; inversion Heqv; subst.
          unfold refine_lt_false.
          destruct (Z.leb (Z.max lo bound) hi) eqn:Er; simpl;
            [eexists; split; [reflexivity | lia] | apply Z.leb_gt in Er; lia]. }
      pose proof (refine_flow_slots_from_env_sound mb1 bs1 m le _ fs1 Hgpost Hfs1) as Hfs_post.
      destruct (check_flow_edge_sound mb1 bs1 inv _ _ pc _ _ Hnd Hgpost Hfs_post) as [ae [fs [Elu [Hge Hgf]]]].
      exists mb1, bs1, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIBranchCmp *)
      cbv zeta in Hnd.
      destruct (is_cmp_binop op && abs_expr_ub_free ae1 lhs && abs_expr_ub_free ae1 rhs &&
                abs_int_binop_ub_free op (clight_typeof lhs) (clight_typeof rhs)
                  (BTint BI32 BSigned false) (abs_eval_expr ae1 lhs) (abs_eval_expr ae1 rhs)) eqn:Hgd; [|discriminate].
      repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[Hcmp Hub1] Hub2] Hbo].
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
      assert (Hged : check_flow_edge inv ae_post (refine_flow_slots_from_env ae_post fs1) (if b then t_next else f_next) = VOk tt).
      { unfold ae_post, op'; unfold vbind in Hnd;
        destruct (check_flow_edge inv (if can_refine then refine_env_cmp ae1 op lhs rhs else ae1) _ t_next) as [[]|] eqn:Et; try discriminate;
        destruct b; assumption. }
      assert (Hgpost : gamma_env mb1 bs1 ae_post le).
      { unfold ae_post. destruct can_refine eqn:Ecr; [|exact Hg1].
        unfold can_refine in Ecr; repeat rewrite andb_true_iff in Ecr; destruct Ecr as [[Hteq Hint] Hsm].
        apply btype_eqb_eq in Hteq.
        pose proof (abs_eval_expr_sound ge e le m mb1 bs1 ae1 lhs v1 (proj1 Hm1) Hg1 Hub1 ltac:(assumption)) as Hgv1.
        pose proof (abs_eval_expr_sound ge e le m mb1 bs1 ae1 rhs v2 (proj1 Hm1) Hg1 Hub2 ltac:(assumption)) as Hgv2.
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
      pose proof (refine_flow_slots_from_env_sound mb1 bs1 m le ae_post fs1 Hgpost Hfs1) as Hfs_post.
      destruct (check_flow_edge_sound mb1 bs1 inv ae_post _ _ le m Hged Hgpost Hfs_post) as [ae [fs [Elu [Hge Hgf]]]].
      exists mb1, bs1, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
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
      pose proof (abs_eval_expr_sound ge e le m mb1 bs1 ae1 cond vc (proj1 Hm1) Hg1 Hubc ltac:(assumption)) as Hgvc.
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
           end) in *.
      assert (Hgpost : gamma_env mb1 bs1 ae_post le).
      { unfold ae_post.
        destruct cond; try (destruct b; exact Hg1).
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
      assert (Hged : check_flow_edge inv ae_post (refine_flow_slots_from_env ae_post fs1) (if b then t_next else f_next) = VOk tt).
      { unfold ae_post; cbv zeta in Hnd; unfold vbind in Hnd;
        destruct (check_flow_edge inv _ _ t_next) as [[]|] eqn:Et; try discriminate;
        destruct b; assumption. }
      pose proof (refine_flow_slots_from_env_sound mb1 bs1 m le ae_post fs1 Hgpost Hfs1) as Hfs_post.
      destruct (check_flow_edge_sound mb1 bs1 inv ae_post _ _ le m Hged Hgpost Hfs_post) as [ae [fs [Elu [Hge Hgf]]]].
      exists mb1, bs1, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CISwitch *)
      cbv zeta in Hnd.
      destruct (abs_expr_ub_free ae1 scrut &&
                match clight_typeof scrut, abs_eval_expr ae1 scrut with
                | BTint _ BSigned false, v => av_is_i32_safe v
                | BTint _ BUnsigned false, v => av_is_u32_safe v
                | BTlong BSigned false, v => av_is_i64_safe v
                | BTlong BUnsigned false, v => av_is_u64_safe v
                | _, _ => false
                end) eqn:Hgd; [|discriminate].
      unfold vbind in Hnd.
      destruct (check_flow_switch_cases inv ae1 fs1 scrut cases) as [[]|] eqn:Ecs; [|discriminate].
      destruct (check_flow_switch_sound ge e le m mb1 bs1 inv ae1 fs1 scrut cases default_pc vs k
                  Hg1 Hfs1 ltac:(assumption) ltac:(assumption) Ecs Hnd) as [ae [fs [Elu [Hge Hgf]]]].
      exists mb1, bs1, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIBoundsCheck *)
      destruct (Z.gtb pvar 0 && abs_ptr_deref_safe (ae_get ae1 pvar) esz) eqn:Hgd; [|discriminate].
      destruct (check_flow_edge_sound mb1 bs1 inv ae1 fs1 pc le m Hnd Hg1 Hfs1) as [ae [fs [Elu [Hge Hgf]]]].
      exists mb1, bs1, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CILoad *)
      cbv zeta in Hnd.
      destruct (Z.gtb dst 0 && is_supported_mem_btype elem_ty &&
                abs_expr_ub_free ae1 ptr &&
                match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
                abs_ptr_expr_aligned_ok ae1 ptr (btype_elem_size elem_ty) (btype_elem_align elem_ty)) eqn:Hgd; [|discriminate].
      repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[Hpos Hsup] Hub] _] _].
      apply Z.gtb_gt in Hpos.
      pose proof (abs_eval_expr_sound ge e le1 m mb1 bs1 ae1 ptr (Vptr b ofs) (proj1 Hm1) Hg1 Hub ltac:(assumption)) as Hgp.
      assert (Hgvl : gamma_val mb1 bs1 (flow_load_result_av fs1 (abs_eval_expr ae1 ptr) elem_ty) vl).
      { unfold flow_load_result_av.
        destruct (abs_eval_expr ae1 ptr) as [| | | | |bid ol oh sz| | | | | | | |]; simpl in Hgp; try contradiction;
          try (eapply mem_load_typed_bounds; eassumption).
        destruct (Z.eqb ol oh) eqn:Eo; [| eapply mem_load_typed_bounds; eassumption].
        apply Z.eqb_eq in Eo.
        destruct (lookup_flow_slot fs1 bid ol elem_ty) as [fs_hit|] eqn:Esl;
          [| eapply mem_load_typed_bounds; eassumption].
        destruct (lookup_flow_slot_in fs1 _ _ _ _ Esl) as [Hin_s [Eb [Eoff Et]]].
        destruct (Hfs1 fs_hit Hin_s) as [v0 [Hld0 [Hgv0 _]]].
        destruct Hgp as [ofs0 [Heq [_ [_ Hro]]]]; injection Heq as -> ->.
        assert (Hofs_eq : Ptrofs.unsigned ofs0 = ol) by lia.
        rewrite Eb, Eoff, Et in Hld0. rewrite Hofs_eq in *.
        match goal with Hl : Mem.load _ _ _ _ = Some vl |- _ => rewrite Hl in Hld0; injection Hld0 as <- end.
        exact Hgv0. }
      pose proof (gamma_env_set mb1 bs1 ae1 le1 dst _ vl Hg1 Hpos Hgvl) as Hg_set.
      pose proof (record_flow_load_alias_sound mb1 bs1 m le1 dst (abs_eval_expr ae1 ptr) elem_ty b ofs vl fs1
                    Hpos Hfs1 Hgp ltac:(assumption)) as Hfs_set.
      assert (Hvb2 : temp_env_valid_blocks m (Maps.PTree.set (pos_of_z dst) vl le1)).
      { apply temp_env_valid_blocks_set; [exact Hvb1 | exact Hpos|].
        intros b' o' ->; eapply mem_ptrs_valid_load; [exact Hmv1 | eassumption]. }
      destruct (check_flow_edge_sound mb1 bs1 inv _ _ pc _ _ Hnd Hg_set Hfs_set) as [ae [fs [Elu [Hge Hgf]]]].
      exists mb1, bs1, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIStore *)
      cbv zeta in Hnd.
      destruct (is_supported_mem_btype elem_ty &&
                abs_expr_ub_free ae1 ptr && abs_expr_ub_free ae1 rhs &&
                match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
                abs_ptr_expr_aligned_ok ae1 ptr (btype_elem_size elem_ty) (btype_elem_align elem_ty) &&
                av_le (abs_eval_expr ae1 rhs) (av_of_loaded_btype elem_ty)) eqn:Hgd; [|discriminate].
      repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[[Hsup Hubp] Hubr] _] _] _].
      pose proof (abs_eval_expr_sound ge e le m1 mb1 bs1 ae1 ptr (Vptr b ofs) (proj1 Hm1) Hg1 Hubp ltac:(assumption)) as Hgp.
      pose proof (abs_eval_expr_sound ge e le m1 mb1 bs1 ae1 rhs v_wr (proj1 Hm1) Hg1 Hubr ltac:(assumption)) as Hgr.
      pose proof (update_flow_slots_by_store_sound mb1 bs1 m1 m le fs1 (abs_eval_expr ae1 ptr)
                    (abs_eval_expr ae1 rhs) elem_ty b ofs v_wr Hinj1 Hsup Hfs1_sup Hfs1 Hgp Hgr ltac:(assumption)) as Hfs'.
      assert (Hm' : mem_bounds_ok bs1 m).
      { destruct Hm1 as [Hbmax Hperm]; split; [exact Hbmax | intros b0 o0 Ho0; eapply Mem.perm_store_1; [eassumption | apply Hperm; exact Ho0]]. }
      assert (Hvb2 : temp_env_valid_blocks m le) by (eapply temp_env_valid_blocks_store; eauto).
      assert (Hmv2 : mem_ptrs_valid m).
      { eapply mem_ptrs_valid_store; [exact Hmv1 | | eassumption].
        intros b' o' ->; eapply eval_expr_pure_temp_valid_block;
          [exact Hvb1 | eapply abs_expr_ub_free_pure_temp; exact Hubr | eassumption]. }
      destruct (check_flow_edge_sound mb1 bs1 inv ae1 _ pc le m Hnd Hg1 Hfs') as [ae [fs [Elu [Hge Hgf]]]].
      exists mb1, bs1, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIAlloc *)
      cbv zeta in Hnd.
      repeat match goal with H : context [if ?c then _ else VErr _] |- _ => destruct c eqn:Hgd; [|discriminate] end.
      repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[Hvid Hbsz] Hal] Hmax] Hfr].
      apply Z.gtb_gt in Hvid; apply Z.ltb_lt in Hbsz; apply Z.ltb_lt in Hal; apply Z.leb_le in Hmax.
      set (live := ae_used_bases ae1 var_id ++ flow_slots_used_bases fs1).
      assert (Hfresh : base_id > 0 -> ~ In base_id live).
      { intro Hbp; rewrite (proj2 (Z.gtb_gt _ _) Hbp) in Hfr; simpl in Hfr.
        apply andb_true_iff in Hfr; destruct Hfr as [Hfa Hfs].
        intro Hinl; apply in_app_iff in Hinl; destruct Hinl as [Hinl1 | Hinl2];
          [exact (ae_base_fresh_not_in_used _ _ _ Hfa Hinl1) | exact (flow_slots_base_fresh_not_in_used _ _ Hfs Hinl2)]. }
      assert (Hne_live : forall bid, In bid live -> fst (mb1 bid) <> b_new).
      { intros bid Hinl Heq; apply in_app_iff in Hinl; destruct Hinl as [Hinl1 | Hinl2].
        - unfold ae_used_bases in Hinl1; apply in_flat_map in Hinl1; destruct Hinl1 as [[k _] [_ Hk]].
          destruct (Z.leb k 0) eqn:Ek0; [contradiction|]; destruct (Z.eqb k var_id) eqn:Ekv; [contradiction|].
          apply Z.leb_gt in Ek0; destruct (ae_get ae1 k) eqn:Eg; simpl in Hk; try contradiction.
          destruct Hk as [<- | []].
          destruct (Hg1 k ltac:(lia) ltac:(rewrite Eg; discriminate)) as [v0 [Hpt Hgv]].
          rewrite Eg in Hgv; destruct Hgv as [ofs0 [Hv0 _]]; subst v0.
          rewrite Heq in Hpt; exact (Mem.fresh_block_alloc _ _ _ _ _ ltac:(eassumption) (Hvb1 k b_new ofs0 ltac:(lia) Hpt)).
        - unfold flow_slots_used_bases in Hinl2; apply in_flat_map in Hinl2; destruct Hinl2 as [s [Hins Hinb]].
          destruct (Hfs1 s Hins) as [v0 [Hld [Hgv _]]].
          destruct Hinb as [<- | Hinv].
          + pose proof (Mem.load_valid_access _ _ _ _ _ Hld) as Hva.
            pose proof (Mem.valid_access_valid_block m1 _ _ _ (Mem.valid_access_implies _ _ _ _ _ _ Hva (perm_any_N _))) as Hvb_s.
            rewrite Heq in Hvb_s; exact (Mem.fresh_block_alloc _ _ _ _ _ ltac:(eassumption) Hvb_s).
          + destruct (fs_av s); simpl in Hinv, Hgv; try contradiction.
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
      assert (Hfs2 : gamma_flow_slots mb2 bs2 m (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le1)
                       (clear_flow_alias var_id fs1)).
      { eapply gamma_flow_slots_alloc_step; [exact Hvid | exact Hfresh | | exact Hfs1 | exact Hmv1 | eassumption].
        intros bid Hin; apply in_app_iff; right; exact Hin. }
      assert (Hm2 : mem_bounds_ok bs2 m) by (eapply mem_bounds_ok_alloc; [exact Hm1 | lia | eassumption]).
      assert (Hvb2 : temp_env_valid_blocks m (Maps.PTree.set (pos_of_z var_id) (Vptr b_new Ptrofs.zero) le1)).
      { apply temp_env_valid_blocks_set; [eapply temp_env_valid_blocks_alloc; [exact Hvb1 | eassumption] | exact Hvid|].
        intros b' o' Heq; injection Heq as <- _; eapply Mem.valid_new_block; eassumption. }
      assert (Hmv2 : mem_ptrs_valid m) by (eapply mem_ptrs_valid_alloc; [exact Hmv1 | eassumption]).
      destruct (check_flow_edge_sound mb2 bs2 inv _ _ pc _ _ Hnd Hg2 Hfs2) as [ae [fs [Elu [Hge Hgf]]]].
      exists mb2, bs2, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
    + (* CIExternPure *)
      destruct (forallb (abs_expr_ub_free ae1) args) eqn:Hgd; [|discriminate].
      destruct (check_flow_edge_sound mb1 bs1 inv ae1 fs1 pc le m Hnd Hg1 Hfs1) as [ae [fs [Elu [Hge Hgf]]]].
      exists mb1, bs1, ae, fs; split; [|split; [|split; [|split; [|split; [|split]]]]]; assumption.
Qed.

Theorem check_cfg_fixpoint_flow_sound :
  forall fe ge e f init_slots callees inv mb bs le0 m0 pc le m,
    mb_injective mb ->
    check_cfg_fixpoint_flow f init_slots callees inv = VOk tt ->
    gamma_env mb bs (cg_entry_env f) le0 ->
    gamma_flow_slots mb bs m0 le0 init_slots ->
    mem_bounds_ok bs m0 ->
    temp_env_valid_blocks m0 le0 ->
    mem_ptrs_valid m0 ->
    cfg_reachable fe ge e f (cg_entry f, le0, m0) (pc, le, m) ->
    (exists mb' bs' ae fs,
       mb_injective mb' /\
       flow_inv_lookup inv pc = Some (ae, fs) /\
       gamma_env mb' bs' ae le /\
       gamma_flow_slots mb' bs' m le fs /\
       mem_bounds_ok bs' m /\
       temp_env_valid_blocks m le /\
       mem_ptrs_valid m /\
       (forall pvar esz next,
          In (mk_cfg_node pc (CIBoundsCheck pvar esz next)) (cg_nodes f) ->
          exists b ofs,
            Maps.PTree.get (pos_of_z pvar) le = Some (Vptr b ofs) /\
            0 <= Ptrofs.unsigned ofs /\
            Ptrofs.unsigned ofs + esz <= bs' b)) /\
    (forall dst ptr elem_ty next vptr,
       In (mk_cfg_node pc (CILoad dst ptr elem_ty next)) (cg_nodes f) ->
       Clight.eval_expr ge e le m (to_clight_expr ptr) vptr ->
       exists b ofs v_loaded,
         vptr = Vptr b ofs /\
         Mem.valid_access m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Readable /\
         Mem.load (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) = Some v_loaded) /\
    (forall ptr rhs elem_ty next vptr v_wr,
       In (mk_cfg_node pc (CIStore ptr rhs elem_ty next)) (cg_nodes f) ->
       Clight.eval_expr ge e le m (to_clight_expr ptr) vptr ->
       exists bs' b ofs m',
         vptr = Vptr b ofs /\
         Mem.valid_access m (chunk_of_btype elem_ty) b (Ptrofs.unsigned ofs) Writable /\
         Mem.store (chunk_of_btype elem_ty) m b (Ptrofs.unsigned ofs) v_wr = Some m' /\
         mem_bounds_ok bs' m') /\
    (forall scrut cases default_pc vs,
       In (mk_cfg_node pc (CISwitch scrut cases default_pc)) (cg_nodes f) ->
       Clight.eval_expr ge e le m (to_clight_expr scrut) vs ->
       exists k, Cop.sem_switch_arg vs (to_ctype (clight_typeof scrut)) = Some k).
Proof.
  intros fe ge e f init_slots callees inv mb bs le0 m0 pc le m Hinj Hchk Hg0 Hfs0 Hm0 Hvb0 Hmv0 Hreach.
  destruct (check_cfg_fixpoint_flow_inductive fe ge e f init_slots callees inv mb bs le0 m0 pc le m
              Hinj Hchk Hg0 Hfs0 Hm0 Hvb0 Hmv0 Hreach) as [mb' [bs' [ae [fs [Hinj' [Elu [Hge [Hgf [Hmb [Hvb Hmv]]]]]]]]]].
  unfold check_cfg_fixpoint_flow in Hchk.
  destruct (flow_inv_slots_supported inv); [|discriminate].
  unfold vbind in Hchk.
  destruct (check_flow_edge inv (cg_entry_env f) init_slots (cg_entry f)) as [[]|]; [|discriminate].
  split; [|split; [|split]].
  - exists mb', bs', ae, fs; split; [exact Hinj' | split; [exact Elu | split; [exact Hge | split; [exact Hgf | split; [exact Hmb | split; [exact Hvb | split; [exact Hmv|]]]]]]].
    intros pvar esz next Hin.
    pose proof (check_cfg_nodes_flow_in callees inv (cg_nodes f) _ Hchk Hin) as Hnd.
    unfold check_cfg_node_flow in Hnd; simpl in Hnd; rewrite Elu in Hnd.
    destruct (Z.gtb pvar 0 && abs_ptr_deref_safe (ae_get ae pvar) esz) eqn:Hgd; [|discriminate].
    apply andb_true_iff in Hgd; destruct Hgd as [Hpos Hsf]. apply Z.gtb_gt in Hpos.
    destruct (ae_get ae pvar) as [| | | | |bid ol oh sz|ol oh rem al| | | | | | |] eqn:Ev; simpl in Hsf; try discriminate.
    + destruct (Hge pvar Hpos ltac:(rewrite Ev; discriminate)) as [v [_ Hgv]]; rewrite Ev in Hgv; contradiction.
    + repeat rewrite andb_true_iff in Hsf; destruct Hsf as [[[Hesz Hz] Hoh] Hhi].
      apply Z.leb_le in Hz; apply Z.leb_le in Hhi.
      destruct (Hge pvar Hpos ltac:(rewrite Ev; discriminate)) as [v [Hpt Hgv]]; rewrite Ev in Hgv.
      destruct Hgv as [ofs [-> [_ [Hbs Hro]]]].
      exists (fst (mb' bid)), ofs; repeat split; [exact Hpt | lia | lia].
    + repeat rewrite andb_true_iff in Hsf; destruct Hsf as [[[[[Hesz Hz] Hoh] Hrem] Hal] _].
      apply Z.leb_le in Hz; apply Z.leb_le in Hrem.
      destruct (Hge pvar Hpos ltac:(rewrite Ev; discriminate)) as [v [Hpt Hgv]]; rewrite Ev in Hgv.
      destruct Hgv as [b [ofs [-> [_ [Hro [Hrem_b _]]]]]].
      exists b, ofs; repeat split; [exact Hpt | lia | lia].
  - (* Load safety *)
    intros dst ptr elem_ty next vptr Hin Hevp.
    pose proof (check_cfg_nodes_flow_in callees inv (cg_nodes f) _ Hchk Hin) as Hnd.
    unfold check_cfg_node_flow in Hnd; simpl in Hnd; rewrite Elu in Hnd; cbv zeta in Hnd.
    destruct (Z.gtb dst 0 && is_supported_mem_btype elem_ty &&
              abs_expr_ub_free ae ptr &&
              match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
              abs_ptr_expr_aligned_ok ae ptr (btype_elem_size elem_ty) (btype_elem_align elem_ty)) eqn:Hgd; [|discriminate].
    repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[_ Hsup] Hub] Hpt] Hal].
    eapply abs_load_valid_access; eassumption.
  - (* Store safety *)
    intros ptr rhs elem_ty next vptr v_wr Hin Hevp.
    pose proof (check_cfg_nodes_flow_in callees inv (cg_nodes f) _ Hchk Hin) as Hnd.
    unfold check_cfg_node_flow in Hnd; simpl in Hnd; rewrite Elu in Hnd; cbv zeta in Hnd.
    destruct (is_supported_mem_btype elem_ty &&
              abs_expr_ub_free ae ptr && abs_expr_ub_free ae rhs &&
              match clight_typeof ptr with BTpointer _ false => true | _ => false end &&
              abs_ptr_expr_aligned_ok ae ptr (btype_elem_size elem_ty) (btype_elem_align elem_ty) &&
              av_le (abs_eval_expr ae rhs) (av_of_loaded_btype elem_ty)) eqn:Hgd; [|discriminate].
    repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[[[Hsup Hubp] _] Hpt] Hal] _].
    destruct (abs_store_valid_access ge e le m mb' bs' ae ptr elem_ty vptr v_wr Hmb Hge Hsup Hubp Hal Hevp)
      as [b [ofs [m' [Hv [Hvw [Hst Hm']]]]]].
    exists bs', b, ofs, m'; split; [exact Hv | split; [exact Hvw | split; [exact Hst | exact Hm']]].
  - (* Switch safety *)
    intros scrut cases default_pc vs Hin Hevs.
    pose proof (check_cfg_nodes_flow_in callees inv (cg_nodes f) _ Hchk Hin) as Hnd.
    unfold check_cfg_node_flow in Hnd; simpl in Hnd; rewrite Elu in Hnd; cbv zeta in Hnd.
    destruct (abs_expr_ub_free ae scrut &&
              match clight_typeof scrut, abs_eval_expr ae scrut with
              | BTint _ BSigned false, v => av_is_i32_safe v
              | BTint _ BUnsigned false, v => av_is_u32_safe v
              | BTlong BSigned false, v => av_is_i64_safe v
              | BTlong BUnsigned false, v => av_is_u64_safe v
              | _, _ => false
              end) eqn:Hgd; [|discriminate].
    apply andb_true_iff in Hgd; destruct Hgd as [Hubs Hty].
    pose proof (abs_eval_expr_sound ge e le m mb' bs' ae scrut vs (proj1 Hmb) Hge Hubs Hevs) as Hgv.
    destruct (clight_typeof scrut) as [|sz sg vol|sg vol| | | | | |]; try discriminate;
      [ destruct sg, vol; try discriminate;
        destruct (abs_eval_expr ae scrut); simpl in Hty, Hgv; try contradiction; try discriminate;
        destruct Hgv as [n [-> _]];
        cbn [to_ctype to_intsize to_signedness to_attr];
        unfold Cop.sem_switch_arg, Cop.classify_switch; destruct sz; simpl; eexists; reflexivity
      | destruct sg, vol; try discriminate;
        destruct (abs_eval_expr ae scrut); simpl in Hty, Hgv; try contradiction; try discriminate;
        destruct Hgv as [n [-> _]];
        cbn [to_ctype to_signedness to_attr];
        unfold Cop.sem_switch_arg, Cop.classify_switch; simpl; eexists; reflexivity ].
Qed.

Lemma check_cfg_module_flow_aux_sound : forall verified entries,
  check_cfg_module_flow_aux verified entries = VOk tt ->
  forall e, In e entries ->
    exists pref,
      check_param_reqs (cg_entry_env (cfme_func e)) (cfme_params e) (cs_arg_reqs (cfme_summary e)) = true /\
      check_flow_return_summary (cfme_inv e) (cs_ret_av (cfme_summary e)) (cg_nodes (cfme_func e)) = true /\
      (cs_preserves_slots (cfme_summary e) = true ->
       cfg_is_slot_preserving (pref ++ verified) (cg_nodes (cfme_func e)) = true) /\
      check_cfg_fixpoint_flow (cfme_func e) (cfme_init_slots e) (pref ++ verified) (cfme_inv e) = VOk tt.
Proof.
  intros verified entries. revert verified.
  induction entries as [|hd tl IH]; intros verified Hchk e Hin; [contradiction|].
  simpl in Hchk.
  destruct (Z.eqb (cs_id (cfme_summary hd)) (cfme_id hd) &&
            check_param_reqs (cg_entry_env (cfme_func hd)) (cfme_params hd) (cs_arg_reqs (cfme_summary hd)) &&
            check_flow_return_summary (cfme_inv hd) (cs_ret_av (cfme_summary hd)) (cg_nodes (cfme_func hd)) &&
            (negb (cs_preserves_slots (cfme_summary hd)) || cfg_is_slot_preserving verified (cg_nodes (cfme_func hd)))) eqn:Hgd; [|discriminate].
  repeat rewrite andb_true_iff in Hgd; destruct Hgd as [[[Hid Hpr] Hret] Hsp].
  unfold vbind in Hchk.
  destruct (check_cfg_fixpoint_flow (cfme_func hd) (cfme_init_slots hd) verified (cfme_inv hd)) as [[]|] eqn:Hfp; [|discriminate].
  destruct Hin as [<- | Htl].
  - exists nil; simpl; repeat split; try assumption.
    intro Hp; rewrite Hp in Hsp; simpl in Hsp; exact Hsp.
  - destruct (IH (cfme_summary hd :: verified) Hchk e Htl) as [pref [Hpr' [Hret' [Hsp' Hfp']]]].
    exists (pref ++ [cfme_summary hd]); rewrite <- app_assoc; simpl; repeat split; assumption.
Qed.

Theorem check_cfg_module_flow_sound : forall entries,
  check_cfg_module_flow entries = VOk tt ->
  forall e, In e entries ->
    exists pref,
      check_param_reqs (cg_entry_env (cfme_func e)) (cfme_params e) (cs_arg_reqs (cfme_summary e)) = true /\
      check_flow_return_summary (cfme_inv e) (cs_ret_av (cfme_summary e)) (cg_nodes (cfme_func e)) = true /\
      (cs_preserves_slots (cfme_summary e) = true ->
       cfg_is_slot_preserving pref (cg_nodes (cfme_func e)) = true) /\
      check_cfg_fixpoint_flow (cfme_func e) (cfme_init_slots e) pref (cfme_inv e) = VOk tt.
Proof.
  intros entries Hchk e Hin.
  destruct (check_cfg_module_flow_aux_sound nil entries Hchk e Hin) as [pref [H1 [H2 [H3 H4]]]].
  rewrite app_nil_r in H3, H4. exists pref; repeat split; assumption.
Qed.
