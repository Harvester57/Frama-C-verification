(** * CertifiedEvaLowerWitnesses: Concrete negative refutations and positive /
      fail-closed executable witness theorems for CertifiedEvaLower.

    Every theorem in this module is purely constructive and closed under the
    global environment (zero Reals, zero CompCert Events, zero extra assumptions).

    WITNESS stem=lower_drops_branch class=soundness
    WITNESS stem=lower_misses_addr_taken class=soundness
    WITNESS stem=lower_colliding_temp class=soundness
    WITNESS stem=lower_loop_ok class=positive
    WITNESS stem=lower_array_struct_ok class=positive
    WITNESS stem=lower_switch_ok class=positive
    WITNESS stem=lower_rejects_asm class=fail_closed
    WITNESS stem=lower_rejects_goto class=fail_closed
    WITNESS stem=lower_rejects_break_outside_loop class=fail_closed
    WITNESS stem=lower_rejects_continue_outside_loop class=fail_closed
    WITNESS stem=lower_rejects_volatile class=fail_closed
    WITNESS stem=lower_rejects_duplicate_switch_default class=fail_closed
*)

From Stdlib Require Import ZArith Lia Bool List.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep
  CertifiedEvaDomain CertifiedEvaChecker CertifiedEvaLower.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Pure constructive CFG operational semantics (zero Events / Reals)      *)
(* ========================================================================= *)

Definition pure_env : Type := Z -> option Z.
Definition pure_mem : Type := Z -> option Z.

Definition env_empty : pure_env := fun _ => None.
Definition mem_empty : pure_mem := fun _ => None.

Definition env_upd (e : pure_env) (k v : Z) : pure_env :=
  fun x => if Z.eqb x k then Some v else e x.

Definition mem_upd (m : pure_mem) (addr v : Z) : pure_mem :=
  fun a => if Z.eqb a addr then Some v else m a.

Fixpoint lookup_cfg_node (nodes : list cfg_node) (pc : Z) : option cfg_instr :=
  match nodes with
  | nil => None
  | nd :: tl =>
      if Z.eqb (cn_pc nd) pc then Some (cn_instr nd)
      else lookup_cfg_node tl pc
  end.

Fixpoint pure_eval_expr (env : pure_env) (e : clight_expr) : option Z :=
  match e with
  | KEConstInt v _ => Some v
  | KEConstLong v _ => Some v
  | KETemp tid _ => env tid
  | KECast a _ => pure_eval_expr env a
  | KEUnop BNeg a _ =>
      match pure_eval_expr env a with
      | Some v => Some (- v)
      | None => None
      end
  | KEUnop BNotbool a _ =>
      match pure_eval_expr env a with
      | Some v => Some (if Z.eqb v 0 then 1 else 0)
      | None => None
      end
  | KEBinop op a b _ =>
      match pure_eval_expr env a, pure_eval_expr env b with
      | Some va, Some vb =>
          match op with
          | BAdd => Some (va + vb)
          | BSub => Some (va - vb)
          | BMul => Some (va * vb)
          | BEq => Some (if Z.eqb va vb then 1 else 0)
          | BNe => Some (if Z.eqb va vb then 0 else 1)
          | BLt => Some (if Z.ltb va vb then 1 else 0)
          | BLe => Some (if Z.leb va vb then 1 else 0)
          | BGt => Some (if Z.gtb va vb then 1 else 0)
          | BGe => Some (if Z.geb va vb then 1 else 0)
          | _ => None
          end
      | _, _ => None
      end
  | _ => None
  end.

Definition pure_eval_cmp (op : bbinop) (va vb : Z) : option bool :=
  match op with
  | BEq => Some (Z.eqb va vb)
  | BNe => Some (negb (Z.eqb va vb))
  | BLt => Some (Z.ltb va vb)
  | BLe => Some (Z.leb va vb)
  | BGt => Some (Z.gtb va vb)
  | BGe => Some (Z.geb va vb)
  | _ => None
  end.

Fixpoint switch_target_lookup (cases : list (Z * Z)) (v def_pc : Z) : Z :=
  match cases with
  | nil => def_pc
  | (k, pc) :: tl => if Z.eqb k v then pc else switch_target_lookup tl v def_pc
  end.

Inductive pure_cfg_step (cfg : cfg_func) :
    Z * pure_env * pure_mem -> Z * pure_env * pure_mem -> Prop :=
  | PCS_Skip : forall pc nxt env mem,
      lookup_cfg_node (cg_nodes cfg) pc = Some (CISkip nxt) ->
      pure_cfg_step cfg (pc, env, mem) (nxt, env, mem)
  | PCS_Set : forall pc dst rhs nxt env mem v,
      lookup_cfg_node (cg_nodes cfg) pc = Some (CISet dst rhs nxt) ->
      pure_eval_expr env rhs = Some v ->
      pure_cfg_step cfg (pc, env, mem) (nxt, env_upd env dst v, mem)
  | PCS_BranchBool_T : forall pc cond t_pc f_pc env mem v,
      lookup_cfg_node (cg_nodes cfg) pc = Some (CIBranchBool cond t_pc f_pc) ->
      pure_eval_expr env cond = Some v ->
      v <> 0 ->
      pure_cfg_step cfg (pc, env, mem) (t_pc, env, mem)
  | PCS_BranchBool_F : forall pc cond t_pc f_pc env mem,
      lookup_cfg_node (cg_nodes cfg) pc = Some (CIBranchBool cond t_pc f_pc) ->
      pure_eval_expr env cond = Some 0 ->
      pure_cfg_step cfg (pc, env, mem) (f_pc, env, mem)
  | PCS_BranchCmp_T : forall pc op lhs rhs t_pc f_pc env mem va vb,
      lookup_cfg_node (cg_nodes cfg) pc = Some (CIBranchCmp op lhs rhs t_pc f_pc) ->
      pure_eval_expr env lhs = Some va ->
      pure_eval_expr env rhs = Some vb ->
      pure_eval_cmp op va vb = Some true ->
      pure_cfg_step cfg (pc, env, mem) (t_pc, env, mem)
  | PCS_BranchCmp_F : forall pc op lhs rhs t_pc f_pc env mem va vb,
      lookup_cfg_node (cg_nodes cfg) pc = Some (CIBranchCmp op lhs rhs t_pc f_pc) ->
      pure_eval_expr env lhs = Some va ->
      pure_eval_expr env rhs = Some vb ->
      pure_eval_cmp op va vb = Some false ->
      pure_cfg_step cfg (pc, env, mem) (f_pc, env, mem)
  | PCS_Switch : forall pc scrut cases def_pc env mem v,
      lookup_cfg_node (cg_nodes cfg) pc = Some (CISwitch scrut cases def_pc) ->
      pure_eval_expr env scrut = Some v ->
      pure_cfg_step cfg (pc, env, mem)
        (switch_target_lookup cases v def_pc, env, mem)
  | PCS_Load : forall pc dst ptr ty nxt env mem addr v,
      lookup_cfg_node (cg_nodes cfg) pc = Some (CILoad dst ptr ty nxt) ->
      pure_eval_expr env ptr = Some addr ->
      mem addr = Some v ->
      pure_cfg_step cfg (pc, env, mem) (nxt, env_upd env dst v, mem)
  | PCS_Store : forall pc ptr rhs ty nxt env mem addr v,
      lookup_cfg_node (cg_nodes cfg) pc = Some (CIStore ptr rhs ty nxt) ->
      pure_eval_expr env ptr = Some addr ->
      pure_eval_expr env rhs = Some v ->
      pure_cfg_step cfg (pc, env, mem) (nxt, env, mem_upd mem addr v).

Inductive pure_cfg_reach (cfg : cfg_func) :
    Z * pure_env * pure_mem -> Z * pure_env * pure_mem -> Prop :=
  | PCR_Refl : forall s,
      pure_cfg_reach cfg s s
  | PCR_Step : forall s1 s2 s3,
      pure_cfg_step cfg s1 s2 ->
      pure_cfg_reach cfg s2 s3 ->
      pure_cfg_reach cfg s1 s3.

Definition pure_cfg_reaches_return (cfg : cfg_func)
  (env0 : pure_env) (mem0 : pure_mem) (rv : Z) : Prop :=
  exists pc env mem e,
    pure_cfg_reach cfg (cg_entry cfg, env0, mem0) (pc, env, mem) /\
    lookup_cfg_node (cg_nodes cfg) pc = Some (CIReturn e) /\
    pure_eval_expr env e = Some rv.

(* ========================================================================= *)
(* 2. Shared types, configurations, and structural inspection helpers        *)
(* ========================================================================= *)

Definition t_i32s : btype := BTint BI32 BSigned false.
Definition t_i32s_vol : btype := BTint BI32 BSigned true.
Definition t_u64 : btype := BTlong BUnsigned false.
Definition t_ptr_i32s : btype := BTpointer t_i32s false.

Definition comp_pair : comp_desc :=
  mk_comp_desc 10 true false 8 4
    [ mk_field_desc 1 t_i32s 0 false;
      mk_field_desc 2 t_i32s 4 false ].

Definition cfg_std : lower_config :=
  mk_lower_config x86_64_linux_cil_machdep nil nil nil nil.

Definition cfg_with_struct : lower_config :=
  mk_lower_config x86_64_linux_cil_machdep [comp_pair] nil nil nil.

Fixpoint has_switch_node (nodes : list cfg_node) : bool :=
  match nodes with
  | nil => false
  | nd :: tl =>
      match cn_instr nd with
      | CISwitch _ _ _ => true
      | _ => has_switch_node tl
      end
  end.

Fixpoint has_load_from_reg (nodes : list cfg_node) (reg : Z) : bool :=
  match nodes with
  | nil => false
  | nd :: tl =>
      match cn_instr nd with
      | CILoad _ (KETemp tid _) _ _ =>
          if Z.eqb tid reg then true else has_load_from_reg tl reg
      | _ => has_load_from_reg tl reg
      end
  end.

Fixpoint has_store_from_reg (nodes : list cfg_node) (reg : Z) : bool :=
  match nodes with
  | nil => false
  | nd :: tl =>
      match cn_instr nd with
      | CIStore (KETemp tid _) _ _ _ =>
          if Z.eqb tid reg then true else has_store_from_reg tl reg
      | _ => has_store_from_reg tl reg
      end
  end.

(* ========================================================================= *)
(* 3. Negative witness 1: Naive lowering drops KSIf else-branch              *)
(* ========================================================================= *)

Fixpoint buggy_lower_stmt_drop_else (cfg : lower_config) (mem_vars : list Z)
  (entry_pc next_pc : Z) (break_pc cont_pc : option Z)
  (s : clight_stmt) (st : lower_state) : validation_result lower_state :=
  match s with
  | KSIf cond t_br _ =>
      vbind (lower_expr cfg mem_vars cond st)
        (fun '(kc, loads, st1) =>
           let '(br_pc, st2) := emit_loads entry_pc loads st1 in
           let '(t_pc, st3) := alloc_pc st2 in
           (* BUG: drops the else branch and routes false straight to next_pc *)
           let st4 := emit_branch br_pc kc t_pc next_pc st3 in
           buggy_lower_stmt_drop_else cfg mem_vars t_pc next_pc break_pc cont_pc t_br st4)
  | _ => lower_stmt cfg mem_vars entry_pc next_pc break_pc cont_pc s st
  end.

Definition buggy_lower_drop_else (cfg : lower_config) (entry_env : abs_env)
  (kf : clight_function) : validation_result cfg_func :=
  let mem_vars := collect_mem_vars (lc_global_vars cfg) kf in
  let fbase := fresh_tmp_base (lc_global_vars cfg) kf in
  let init_st := mk_lower_state 2 fbase [mk_cfg_node 1 CIReturnVoid] in
  vbind (buggy_lower_stmt_drop_else cfg mem_vars 0 1 None None (kf_body kf) init_st)
    (fun st' => VOk (mk_cfg_func 0 entry_env (ls_nodes st'))).

Definition fn_branch : clight_function :=
  mk_clight_function 1 t_i32s [(1, t_i32s)] nil nil
    (KSIf (KEVar 1 t_i32s)
      (KSReturn (Some (KEConstInt 7 t_i32s)))
      (KSReturn (Some (KEConstInt 42 t_i32s)))).

Theorem refute_lower_drops_branch :
  match buggy_lower_drop_else cfg_std nil fn_branch with
  | VOk cfg =>
      forall env0 mem0, ~ pure_cfg_reaches_return cfg env0 mem0 42
  | VErr _ => False
  end.
Proof.
  remember (buggy_lower_drop_else cfg_std nil fn_branch) as res eqn:Eres.
  vm_compute in Eres. subst res.
  intros env0 mem0 [pc [env [mem [e [Hreach [Hnode Heval]]]]]].
  inversion Hreach as [|s1 s2 s3 Hstep Hreach1]; subst.
  - cbn in Hnode. discriminate.
  - inversion Hstep; subst;
      match goal with
      | Hlu : lookup_cfg_node _ _ = Some _ |- _ => cbn in Hlu; try discriminate; inversion Hlu; subst
      end.
    + inversion Hreach1 as [|s2' s3' s4' Hstep1 Hreach2]; subst.
      * cbn in Hnode. inversion Hnode; subst. cbn in Heval. discriminate.
      * inversion Hstep1; subst;
          match goal with
          | Hlu' : lookup_cfg_node _ _ = Some _ |- _ => cbn in Hlu'; discriminate
          end.
    + inversion Hreach1 as [|s2' s3' s4' Hstep1 Hreach2]; subst.
      * cbn in Hnode. discriminate.
      * inversion Hstep1; subst;
          match goal with
          | Hlu' : lookup_cfg_node _ _ = Some _ |- _ => cbn in Hlu'; discriminate
          end.
Qed.

Theorem verified_lower_preserves_both_branches :
  match lower_clight_function cfg_std nil fn_branch with
  | VOk cfg =>
      pure_cfg_reaches_return cfg (env_upd env_empty (var_cfg_id 1) 1) mem_empty 7 /\
      pure_cfg_reaches_return cfg (env_upd env_empty (var_cfg_id 1) 0) mem_empty 42
  | VErr _ => False
  end.
Proof.
  change (
    match lower_clight_function cfg_std nil fn_branch with
    | VOk cfg =>
        pure_cfg_reaches_return cfg (env_upd env_empty 3 1) mem_empty 7 /\
        pure_cfg_reaches_return cfg (env_upd env_empty 3 0) mem_empty 42
    | VErr _ => False
    end).
  remember (lower_clight_function cfg_std nil fn_branch) as res eqn:Eres.
  vm_compute in Eres. subst res.
  split.
  - exists 2, (env_upd env_empty 3 1), mem_empty, (KEConstInt 7 t_i32s).
    repeat split; try reflexivity.
    eapply PCR_Step.
    + eapply PCS_BranchBool_T with (v := 1); [reflexivity | reflexivity | lia].
    + apply PCR_Refl.
  - exists 3, (env_upd env_empty 3 0), mem_empty, (KEConstInt 42 t_i32s).
    repeat split; try reflexivity.
    eapply PCR_Step.
    + eapply PCS_BranchBool_F; [reflexivity | reflexivity].
    + apply PCR_Refl.
Qed.

(* ========================================================================= *)
(* 4. Negative witness 2: Naive lowering misses address-taken scalar x       *)
(* ========================================================================= *)

(* Buggy lowering ignores collect_addr_taken_stmt (empty mem_vars), keeping
   local scalar x in register var_cfg_id 1 while fabricating &x as a constant
   address 1000 + vid. Stores through *p update memory while reads of x return
   the stale register value. *)
Definition buggy_lower_expr_no_addr (cfg : lower_config) (e : clight_expr)
  (st : lower_state)
  : validation_result (clight_expr * list (Z * clight_expr * btype) * lower_state) :=
  match e with
  | KEAddrof (KEVar vid _) (BTpointer et false) =>
      VOk (KEConstInt (1000 + vid) (BTpointer et false), nil, st)
  | _ => lower_expr cfg nil e st
  end.

Fixpoint buggy_lower_stmt_no_addr (cfg : lower_config)
  (entry_pc next_pc : Z) (s : clight_stmt) (st : lower_state)
  : validation_result lower_state :=
  match s with
  | KSSeq s1 s2 =>
      let '(mid, st1) := alloc_pc st in
      vbind (buggy_lower_stmt_no_addr cfg entry_pc mid s1 st1)
        (fun st2 => buggy_lower_stmt_no_addr cfg mid next_pc s2 st2)
  | KSAssign (KEVar vid ty) rhs =>
      vbind (buggy_lower_expr_no_addr cfg rhs st)
        (fun '(kr, loads, st1) =>
           let '(after, st2) := emit_loads entry_pc loads st1 in
           VOk (emit_node after (CISet (var_cfg_id vid) (cast_for_assign kr ty) next_pc) st2))
  | _ => lower_stmt cfg nil entry_pc next_pc None None s st
  end.

Definition buggy_lower_no_addr_taken (cfg : lower_config) (entry_env : abs_env)
  (kf : clight_function) : validation_result cfg_func :=
  let fbase := fresh_tmp_base (lc_global_vars cfg) kf in
  let init_st := mk_lower_state 2 fbase [mk_cfg_node 1 CIReturnVoid] in
  vbind (buggy_lower_stmt_no_addr cfg 0 1 (kf_body kf) init_st)
    (fun st' => VOk (mk_cfg_func 0 entry_env (ls_nodes st'))).

(* x = 10; p = &x; *p = 99; return x; *)
Definition fn_addr_taken : clight_function :=
  mk_clight_function 2 t_i32s nil [(1, t_i32s); (2, t_ptr_i32s)] nil
    (KSSeq (KSAssign (KEVar 1 t_i32s) (KEConstInt 10 t_i32s))
      (KSSeq (KSAssign (KEVar 2 t_ptr_i32s)
                (KEAddrof (KEVar 1 t_i32s) t_ptr_i32s))
        (KSSeq (KSAssign (KEDeref (KEVar 2 t_ptr_i32s) t_i32s)
                  (KEConstInt 99 t_i32s))
          (KSReturn (Some (KEVar 1 t_i32s)))))).

Local Ltac step_deterministic_refute :=
  repeat match goal with
  | H : pure_cfg_reach _ _ _ |- _ =>
      let Hst := fresh "Hst" in
      let Hr := fresh "Hr" in
      inversion H as [|? ? ? Hst Hr]; subst; clear H;
      [ unfold env_upd, mem_upd, env_empty, mem_empty in *;
        cbn in *; try discriminate
      | inversion Hst; subst;
        repeat (unfold env_upd, mem_upd, env_empty, mem_empty in *;
                cbn in *; try discriminate;
                match goal with
                | Heq : Some _ = Some _ |- _ => inversion Heq; subst; clear Heq
                end) ]
  end.

Theorem refute_lower_misses_addr_taken :
  lower_lval_addr cfg_std nil (KEVar 1 t_i32s) (mk_lower_state 2 6 nil) =
    VErr (TypeOrSignednessMismatch 638) /\
  match buggy_lower_no_addr_taken cfg_std nil fn_addr_taken with
  | VOk cfg =>
      pure_cfg_reaches_return cfg env_empty mem_empty 10 /\
      ~ pure_cfg_reaches_return cfg env_empty mem_empty 99
  | VErr _ => False
  end.
Proof.
  split; [reflexivity|].
  remember (buggy_lower_no_addr_taken cfg_std nil fn_addr_taken) as res eqn:Eres.
  vm_compute in Eres. subst res.
  split.
  - exists 4,
      (env_upd (env_upd env_empty 3 10) 5 1001),
      (mem_upd mem_empty 1001 99),
      (KETemp 3 t_i32s).
    repeat split; try reflexivity.
    eapply PCR_Step; [eapply PCS_Set; reflexivity|].
    eapply PCR_Step; [eapply PCS_Set; reflexivity|].
    eapply PCR_Step; [eapply PCS_Store; reflexivity|].
    apply PCR_Refl.
  - intros [pc [env [mem [e [Hreach [Hnode Heval]]]]]].
    step_deterministic_refute.
    inversion Hnode; subst. cbn in Heval. discriminate.
Qed.

Theorem verified_lower_tracks_addr_taken :
  is_mem_var (collect_addr_taken_stmt (kf_body fn_addr_taken)) 1 = true /\
  match lower_clight_function cfg_std nil fn_addr_taken with
  | VOk cfg =>
      has_load_from_reg (cg_nodes cfg) (var_cfg_id 1) = true /\
      has_store_from_reg (cg_nodes cfg) (var_cfg_id 2) = true /\
      pure_cfg_reaches_return cfg (env_upd env_empty (var_cfg_id 1) 1001) mem_empty 99 /\
      ~ pure_cfg_reaches_return cfg (env_upd env_empty (var_cfg_id 1) 1001) mem_empty 10
  | VErr _ => False
  end.
Proof.
  split; [reflexivity|].
  change (var_cfg_id 1) with 3.
  change (var_cfg_id 2) with 5.
  remember (lower_clight_function cfg_std nil fn_addr_taken) as res eqn:Eres.
  vm_compute in Eres. subst res.
  repeat split; try reflexivity.
  - exists 5,
      (env_upd (env_upd (env_upd env_empty 3 1001) 5 1001) 6 99),
      (mem_upd (mem_upd mem_empty 1001 10) 1001 99),
      (KETemp 6 t_i32s).
    repeat split; try reflexivity.
    eapply PCR_Step; [eapply PCS_Store; reflexivity|].
    eapply PCR_Step; [eapply PCS_Set; reflexivity|].
    eapply PCR_Step; [eapply PCS_Store; reflexivity|].
    eapply PCR_Step; [eapply PCS_Load; reflexivity|].
    apply PCR_Refl.
  - intros [pc [env [mem [e [Hreach [Hnode Heval]]]]]].
    step_deterministic_refute.
    inversion Hnode; subst. cbn in Heval. discriminate.
Qed.

(* ========================================================================= *)
(* 5. Negative witness 3: Colliding hoisted load temp clobbers live temp t1  *)
(* ========================================================================= *)

(* Buggy lowering starts hoisted-load temp allocation at 2 instead of
   fresh_tmp_base = 2 * max_id + 2, colliding with tmp_cfg_id 1 = 2. *)
Definition buggy_lower_colliding_tmp (cfg : lower_config) (entry_env : abs_env)
  (kf : clight_function) : validation_result cfg_func :=
  let mem_vars := collect_mem_vars (lc_global_vars cfg) kf in
  let init_st := mk_lower_state 2 2 [mk_cfg_node 1 CIReturnVoid] in
  vbind (lower_stmt cfg mem_vars 0 1 None None (kf_body kf) init_st)
    (fun st' => VOk (mk_cfg_func 0 entry_env (ls_nodes st'))).

(* t1 = 123; t2 = *p; return t1; *)
Definition fn_temp_live : clight_function :=
  mk_clight_function 3 t_i32s [(1, t_ptr_i32s)] nil [(1, t_i32s); (2, t_i32s)]
    (KSSeq (KSSet 1 (KEConstInt 123 t_i32s))
      (KSSeq (KSSet 2 (KEDeref (KEVar 1 t_ptr_i32s) t_i32s))
        (KSReturn (Some (KETemp 1 t_i32s))))).

Definition env_ptr_p : pure_env := env_upd env_empty (var_cfg_id 1) 2000.
Definition mem_ptr_p : pure_mem := mem_upd mem_empty 2000 7.

Theorem refute_lower_colliding_temp :
  match buggy_lower_colliding_tmp cfg_std nil fn_temp_live with
  | VOk cfg =>
      pure_cfg_reaches_return cfg env_ptr_p mem_ptr_p 7 /\
      ~ pure_cfg_reaches_return cfg env_ptr_p mem_ptr_p 123
  | VErr _ => False
  end.
Proof.
  unfold env_ptr_p, mem_ptr_p. change (var_cfg_id 1) with 3.
  remember (buggy_lower_colliding_tmp cfg_std nil fn_temp_live) as res eqn:Eres.
  vm_compute in Eres. subst res.
  split.
  - exists 3,
      (env_upd (env_upd (env_upd (env_upd env_empty 3 2000) 2 123) 2 7) 4 7),
      (mem_upd mem_empty 2000 7),
      (KETemp 2 t_i32s).
    repeat split; try reflexivity.
    eapply PCR_Step; [eapply PCS_Set; reflexivity|].
    eapply PCR_Step; [eapply PCS_Load; reflexivity|].
    eapply PCR_Step; [eapply PCS_Set; reflexivity|].
    apply PCR_Refl.
  - intros [pc [env [mem [e [Hreach [Hnode Heval]]]]]].
    step_deterministic_refute.
    inversion Hnode; subst. cbn in Heval. discriminate.
Qed.

Theorem verified_lower_fresh_temp_disjoint :
  (forall id ft,
     id <= max_id_func nil fn_temp_live ->
     ft >= fresh_tmp_base nil fn_temp_live ->
     var_cfg_id id <> ft /\ tmp_cfg_id id <> ft) /\
  match lower_clight_function cfg_std nil fn_temp_live with
  | VOk cfg =>
      pure_cfg_reaches_return cfg env_ptr_p mem_ptr_p 123 /\
      ~ pure_cfg_reaches_return cfg env_ptr_p mem_ptr_p 7
  | VErr _ => False
  end.
Proof.
  split.
  - intros id ft Hle Hge.
    destruct (var_tmp_fresh_disjoint id id (max_id_func nil fn_temp_live)
                (fresh_tmp_base nil fn_temp_live) ft eq_refl) as [_ [Hv Ht]].
    split; [apply Hv; assumption | apply Ht; assumption].
  - unfold env_ptr_p, mem_ptr_p. change (var_cfg_id 1) with 3.
    remember (lower_clight_function cfg_std nil fn_temp_live) as res eqn:Eres.
    vm_compute in Eres. subst res.
    split.
    + exists 3,
        (env_upd (env_upd (env_upd (env_upd env_empty 3 2000) 2 123) 6 7) 4 7),
        (mem_upd mem_empty 2000 7),
        (KETemp 2 t_i32s).
      repeat split; try reflexivity.
      eapply PCR_Step; [eapply PCS_Set; reflexivity|].
      eapply PCR_Step; [eapply PCS_Load; reflexivity|].
      eapply PCR_Step; [eapply PCS_Set; reflexivity|].
      apply PCR_Refl.
    + intros [pc [env [mem [e [Hreach [Hnode Heval]]]]]].
      step_deterministic_refute.
      inversion Hnode; subst. cbn in Heval. discriminate.
Qed.

(* ========================================================================= *)
(* 6. Positive executable witness theorems                                   *)
(* ========================================================================= *)

(* Loop: i = 0; sum = 0; for (; ; i = i + 1) { if (i >= 10) break; sum = sum + i; } return sum; *)
Definition fn_loop : clight_function :=
  mk_clight_function 10 t_i32s nil [(1, t_i32s); (2, t_i32s)] nil
    (KSSeq (KSAssign (KEVar 1 t_i32s) (KEConstInt 0 t_i32s))
      (KSSeq (KSAssign (KEVar 2 t_i32s) (KEConstInt 0 t_i32s))
        (KSSeq
          (KSLoop
            (KSSeq
              (KSIf (KEBinop BGe (KEVar 1 t_i32s) (KEConstInt 10 t_i32s) t_i32s)
                KSBreak KSSkip)
              (KSAssign (KEVar 2 t_i32s)
                (KEBinop BAdd (KEVar 2 t_i32s) (KEVar 1 t_i32s) t_i32s)))
            (KSAssign (KEVar 1 t_i32s)
              (KEBinop BAdd (KEVar 1 t_i32s) (KEConstInt 1 t_i32s) t_i32s)))
          (KSReturn (Some (KEVar 2 t_i32s)))))).

Theorem witness_lower_loop_ok :
  match lower_clight_function cfg_std nil fn_loop with
  | VOk cfg => cg_entry cfg = 0 /\ (0 < List.length (cg_nodes cfg))%nat
  | VErr _ => False
  end.
Proof.
  vm_compute. split; [reflexivity | lia].
Qed.

(* Struct (offsets 0 and 4), KEField read/write, KEAddrof, KEDeref, array, KESizeof *)
Definition fn_array_struct : clight_function :=
  mk_clight_function 11 t_i32s nil
    [(1, BTstruct 10 false); (2, t_ptr_i32s); (3, BTarray t_i32s 4 false); (4, t_u64)] nil
    (KSSeq (KSAssign (KEField (KEVar 1 (BTstruct 10 false)) 1 t_i32s) (KEConstInt 10 t_i32s))
      (KSSeq (KSAssign (KEField (KEVar 1 (BTstruct 10 false)) 2 t_i32s) (KEConstInt 20 t_i32s))
        (KSSeq (KSAssign (KEVar 2 t_ptr_i32s)
                  (KEAddrof (KEField (KEVar 1 (BTstruct 10 false)) 2 t_i32s) t_ptr_i32s))
          (KSSeq (KSAssign (KEDeref (KEVar 3 (BTarray t_i32s 4 false)) t_i32s)
                    (KEBinop BAdd
                      (KEDeref (KEVar 2 t_ptr_i32s) t_i32s)
                      (KEField (KEVar 1 (BTstruct 10 false)) 1 t_i32s)
                      t_i32s))
            (KSSeq (KSAssign (KEVar 4 t_u64) (KESizeof (BTstruct 10 false) t_u64))
              (KSReturn (Some (KEDeref (KEVar 2 t_ptr_i32s) t_i32s)))))))).

Theorem witness_lower_array_struct_ok :
  match lower_clight_function cfg_with_struct nil fn_array_struct with
  | VOk cfg => cg_entry cfg = 0 /\ (0 < List.length (cg_nodes cfg))%nat
  | VErr _ => False
  end.
Proof.
  vm_compute. split; [reflexivity | lia].
Qed.

(* Switch with multiple cases, fallthrough (case 0 -> case 1), break, and default *)
Definition fn_switch : clight_function :=
  mk_clight_function 12 t_i32s [(1, t_i32s)] [(2, t_i32s)] nil
    (KSSeq
      (KSSwitch (KEVar 1 t_i32s)
        [ (Some 0, KSSkip);
          (Some 1, KSSeq (KSAssign (KEVar 2 t_i32s) (KEConstInt 10 t_i32s)) KSBreak);
          (Some 2, KSSeq (KSAssign (KEVar 2 t_i32s) (KEConstInt 20 t_i32s)) KSBreak);
          (None, KSAssign (KEVar 2 t_i32s) (KEConstInt 99 t_i32s)) ])
      (KSReturn (Some (KEVar 2 t_i32s)))).

Theorem witness_lower_switch_ok :
  match lower_clight_function cfg_std nil fn_switch with
  | VOk cfg =>
      cg_entry cfg = 0 /\ has_switch_node (cg_nodes cfg) = true
  | VErr _ => False
  end.
Proof.
  vm_compute. split; reflexivity.
Qed.

(* ========================================================================= *)
(* 7. Fail-closed executable rejection witness theorems                      *)
(* ========================================================================= *)

Definition fn_reject_asm : clight_function :=
  mk_clight_function 20 BTvoid nil nil nil (KSAsm 77).

Theorem witness_lower_rejects_asm :
  lower_clight_function cfg_std nil fn_reject_asm = VErr (UnsupportedAsmOrGnuExt 77).
Proof.
  vm_compute. reflexivity.
Qed.

Definition fn_reject_goto : clight_function :=
  mk_clight_function 21 BTvoid nil nil nil (KSGoto 88).

Theorem witness_lower_rejects_goto :
  lower_clight_function cfg_std nil fn_reject_goto = VErr (ControlFlowMismatch 88).
Proof.
  vm_compute. reflexivity.
Qed.

Definition fn_reject_break : clight_function :=
  mk_clight_function 22 BTvoid nil nil nil KSBreak.

Theorem witness_lower_rejects_break_outside_loop :
  lower_clight_function cfg_std nil fn_reject_break = VErr (ControlFlowMismatch 601).
Proof.
  vm_compute. reflexivity.
Qed.

Definition fn_reject_continue : clight_function :=
  mk_clight_function 23 BTvoid nil nil nil KSContinue.

Theorem witness_lower_rejects_continue_outside_loop :
  lower_clight_function cfg_std nil fn_reject_continue = VErr (ControlFlowMismatch 602).
Proof.
  vm_compute. reflexivity.
Qed.

Definition fn_reject_vol_load : clight_function :=
  mk_clight_function 24 BTvoid nil nil [(1, t_i32s)]
    (KSVolatileLoad 1 (KEConstInt 0 t_ptr_i32s) t_i32s_vol).

Definition fn_reject_vol_var : clight_function :=
  mk_clight_function 25 t_i32s nil [(1, t_i32s_vol)] nil
    (KSReturn (Some (KEVar 1 t_i32s_vol))).

Theorem witness_lower_rejects_volatile :
  lower_clight_function cfg_std nil fn_reject_vol_load = VErr (VolatileMismatch 643) /\
  lower_clight_function cfg_std nil fn_reject_vol_var = VErr (VolatileMismatch 624).
Proof.
  vm_compute. split; reflexivity.
Qed.

Definition fn_reject_dup_default : clight_function :=
  mk_clight_function 26 BTvoid [(1, t_i32s)] nil nil
    (KSSwitch (KEVar 1 t_i32s)
      [ (Some 1, KSBreak);
        (None, KSSkip);
        (None, KSSkip) ]).

Theorem witness_lower_rejects_duplicate_switch_default :
  lower_clight_function cfg_std nil fn_reject_dup_default = VErr (ControlFlowMismatch 603).
Proof.
  vm_compute. reflexivity.
Qed.
