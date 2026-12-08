(* NegativeWitnesses: for every confirmed defect, a refutation of the
   upstream model (refute_buggy_<stem>) and the specification met by the
   fixed model (fixed_<stem>_satisfies_spec). The stems match
   diff/live/manifest.json and the GitHub issues #299-#310. *)

From Stdlib Require Import ZArith List Bool Lia String Ascii QArith.
From WpBackendVerified Require Import WbSequent WbTactics WbWhy3Export WbProofStatus WbCfg.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* #299 tac_nested_step_global (soundness)                              *)
(* ------------------------------------------------------------------ *)

(* x0 > 0 is the branch condition; the model takes x0 = 0, x1 = 6, x2 = 7. *)
Definition nw_cond : form := FLt (TCst 0) (TVar 0).

Definition nw_model : model :=
  mkModel (fun x => if Nat.eqb x 1 then 6 else if Nat.eqb x 2 then 7 else 0)
          (fun _ z => z) (fun _ _ => false) (fun _ z => z).

(* Wp.rewrite on x1 = x2, a hypothesis of the then-branch only. *)
Definition sq_rw : sequent :=
  (SCons (SBranch nw_cond (SCons (SHave (FEq (TVar 1) (TVar 2))) SNil) SNil) SNil,
   FEq (TVar 1) (TVar 2)).
Definition sq_rw_sub : sequent :=
  (SCons (SBranch nw_cond (SCons (SHave (FEq (TVar 2) (TVar 2))) SNil) SNil) SNil,
   FEq (TVar 2) (TVar 2)).

Lemma sq_rw_step : tac_rewrite_upstream true 1 sq_rw = Some [sq_rw_sub].
Proof. reflexivity. Qed.

Lemma sq_rw_sub_holds : holds [] sq_rw_sub.
Proof.
  intros m. unfold refutes. simpl. rewrite Z.eqb_refl. simpl. apply andb_false_r.
Qed.

Lemma sq_rw_refuted : refutes [] nw_model sq_rw = true.
Proof. reflexivity. Qed.

(* Wp.absurd / Wp.contrapose on x1 <= 5, a then-branch hypothesis, with
   5 < x1 at top level. *)
Definition hs_ab (n : step) : seq :=
  SCons (SHave (FLt (TCst 5) (TVar 1)))
        (SCons (SBranch nw_cond (SCons n SNil) SNil) SNil).
Definition sq_ab : sequent := (hs_ab (SHave (FLe (TVar 1) (TCst 5))), FFalse).
Definition sq_ab_sub : sequent := (hs_ab (SHave FTrue), FNot (FLe (TVar 1) (TCst 5))).
Definition sq_cp_sub : sequent :=
  (hs_ab (SHave (FNot FFalse)), FNot (FLe (TVar 1) (TCst 5))).

Lemma sq_ab_step : tac_absurd_upstream 2 sq_ab = Some [sq_ab_sub].
Proof. reflexivity. Qed.

Lemma sq_cp_step : tac_contrapose_upstream 2 sq_ab = Some [sq_cp_sub].
Proof. reflexivity. Qed.

Lemma hs_ab_sub_holds : forall n, holds [] (hs_ab n, FNot (FLe (TVar 1) (TCst 5))).
Proof.
  intros n m. unfold refutes. simpl.
  destruct (Z.ltb_spec 5 (mv m 1)); destruct (Z.leb_spec (mv m 1) 5); try lia; simpl;
    try reflexivity; apply andb_false_r.
Qed.

Lemma sq_ab_refuted : refutes [] nw_model sq_ab = true.
Proof. reflexivity. Qed.

Lemma unsound_of : forall t sq sub m,
  t sq = Some [sub] -> holds [] sub -> refutes [] m sq = true -> ~ tactical_sound t.
Proof.
  intros t sq sub m Ht Hs Hr H.
  assert (Hall : forall s', In s' [sub] -> holds [] s') by (intros s' [<-|[]]; exact Hs).
  pose proof (H [] sq [sub] Ht Hall m) as Hm. rewrite Hr in Hm. discriminate.
Qed.

Theorem refute_buggy_tac_nested_step_global :
  ~ tactical_sound (tac_rewrite_upstream true 1) /\
  ~ tactical_sound (tac_absurd_upstream 2) /\
  ~ tactical_sound (tac_contrapose_upstream 2).
Proof.
  split; [|split].
  - exact (unsound_of _ _ _ _ sq_rw_step sq_rw_sub_holds sq_rw_refuted).
  - exact (unsound_of _ _ _ _ sq_ab_step (hs_ab_sub_holds _) sq_ab_refuted).
  - exact (unsound_of _ _ _ _ sq_cp_step (hs_ab_sub_holds _) sq_ab_refuted).
Qed.

Theorem fixed_tac_nested_step_global_satisfies_spec : forall dir k,
  local_sound (tac_rewrite dir k) /\ local_sound (tac_absurd k) /\
  local_sound (tac_contrapose k).
Proof.
  intros dir k. split; [|split].
  - apply tac_rewrite_local_sound.
  - apply tac_absurd_local_sound.
  - apply tac_contrapose_local_sound.
Qed.

(* ------------------------------------------------------------------ *)
(* #300 tac_split_forall_if (precision)                                 *)
(* ------------------------------------------------------------------ *)

(* forall x. (x < 0 ? true : P(x)) |- P(1), on the carrier {-1, 1}. *)
Definition sp_c : form := FLt (TVar 0) (TCst 0).
Definition sq_split : sequent :=
  (SCons (SHave (FAll 0 (FIf sp_c FTrue (FPred 0 (TVar 0))))) SNil, FPred 0 (TCst 1)).
Definition sq_split_sub : sequent :=
  (SCons (SHave (FAnd (FEx 0 (FImp sp_c FTrue))
                      (FEx 0 (FImp (FNot sp_c) (FPred 0 (TVar 0)))))) SNil,
   FPred 0 (TCst 1)).
Definition sp_dom : list Z := [-1; 1].

Lemma sq_split_step : tac_split_forall_if_upstream 0 sq_split = Some [sq_split_sub].
Proof. reflexivity. Qed.

Lemma sq_split_holds : holds sp_dom sq_split.
Proof. intros m. unfold refutes. simpl. destruct (mp m 0 1); reflexivity. Qed.

Lemma sq_split_sub_refuted : refutes sp_dom nw_model sq_split_sub = true.
Proof. reflexivity. Qed.

Theorem refute_buggy_tac_split_forall_if :
  ~ tactical_complete (tac_split_forall_if_upstream 0).
Proof.
  intros H.
  pose proof (H sp_dom sq_split [sq_split_sub] sq_split_step sq_split_holds
                sq_split_sub (or_introl eq_refl) nw_model) as Hm.
  rewrite sq_split_sub_refuted in Hm. discriminate.
Qed.

Theorem fixed_tac_split_forall_if_satisfies_spec : forall k,
  tactical_complete (tac_split_forall_if k) /\ local_sound (tac_split_forall_if k).
Proof.
  intros k. split; [apply tac_split_forall_if_complete|apply tac_split_forall_if_local_sound].
Qed.

(* ------------------------------------------------------------------ *)
(* #301 logic_overload_collision (soundness)                             *)
(* ------------------------------------------------------------------ *)

Theorem refute_buggy_logic_overload_collision :
  export_call print_upstream overload_db overload_defs sym_f_int 5
  <> Some (overload_defs sym_f_int 5).
Proof. vm_compute. discriminate. Qed.

Theorem fixed_logic_overload_collision_satisfies_spec : forall l x,
  In l overload_db ->
  export_call print_fixed overload_db overload_defs l x = Some (overload_defs l x).
Proof.
  intros l x Hl. apply export_call_fixed_spec; [|assumption].
  intros l' [<-|[<-|[<-|[]]]]; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* #302 why3_builtin_theory_clash (crash)                                *)
(* ------------------------------------------------------------------ *)

Theorem refute_buggy_why3_builtin_theory_clash :
  import_upstream [] [th_int_minmax; th_real_minmax] = None.
Proof. reflexivity. Qed.

Theorem fixed_why3_builtin_theory_clash_satisfies_spec :
  (exists s, import_fixed [] [th_int_minmax; th_real_minmax] = Some s) /\
  (forall ths, NoDup (map th_name ths) -> exists s, import_fixed [] ths = Some s).
Proof.
  split.
  - eexists. reflexivity.
  - intros ths Hnd. apply import_fixed_total; [assumption|]. intros q th [].
Qed.

(* ------------------------------------------------------------------ *)
(* #303 why3_trigger_set_typo (crash)                                    *)
(* ------------------------------------------------------------------ *)

Definition tg_set : trigger := TgSet (TgVar 0) (TgVar 1) (TgVar 2).

Theorem refute_buggy_why3_trigger_set_typo :
  export_triggers_upstream (std_lib []) [0%nat; 1%nat; 2%nat] [tg_set] = None.
Proof. reflexivity. Qed.

Theorem fixed_why3_trigger_set_typo_satisfies_spec :
  export_triggers_fixed (std_lib []) [0%nat; 1%nat; 2%nat] [tg_set]
  = Some [WApp3 set_symbol_fixed (WVar 0) (WVar 1) (WVar 2)] /\
  (forall user bound ts,
     (forall t f, In t ts -> In f (tg_funs t) -> In f user) ->
     exists ws, export_triggers_fixed (std_lib user) bound ts = Some ws).
Proof. split; [reflexivity|exact export_triggers_fixed_total]. Qed.

(* ------------------------------------------------------------------ *)
(* #304 why3_trigger_unbound_var (crash)                                 *)
(* ------------------------------------------------------------------ *)

(* \forall y; {:P(y):} ... once y is eliminated: only x0 stays bound. *)
Definition tg_unbound : trigger := TgFun "P"%string (TgVar 1).

Theorem refute_buggy_why3_trigger_unbound_var :
  export_triggers_upstream (std_lib ["P"%string]) [0%nat] [tg_unbound] = None.
Proof. reflexivity. Qed.

Theorem fixed_why3_trigger_unbound_var_satisfies_spec :
  export_triggers_fixed (std_lib ["P"%string]) [0%nat] [tg_unbound] = Some [] /\
  (forall lib bound ts ws, export_triggers_fixed lib bound ts = Some ws ->
     List.length ws = List.length (filter (scoped bound) ts)).
Proof. split; [reflexivity|exact export_triggers_fixed_scoped]. Qed.

(* ------------------------------------------------------------------ *)
(* #305 cfloat_hex_literal (soundness)                                   *)
(* ------------------------------------------------------------------ *)

Theorem refute_buggy_cfloat_hex_literal :
  hex_lit = list_ascii_of_string "0x1.8p1f"%string /\
  parse_upstream hex_lit = Some (0 # 1)%Q /\
  exists q, hex_value 1 ["1"%char] ["8"%char] false ["1"%char] = Some q /\ (q == 3)%Q.
Proof.
  split; [exact hex_lit_text|split; [exact parse_upstream_hex_lit|exact hex_lit_value]].
Qed.

Theorem fixed_cfloat_hex_literal_satisfies_spec :
  (exists q, parse_fixed hex_lit = Some q /\ (q == 3)%Q) /\
  (forall neg hm hf eneg ed sfx,
     hm <> [] -> forallb is_hex hm = true -> forallb is_hex hf = true ->
     ed <> [] -> forallb is_dec ed = true -> In sfx hex_sfx ->
     parse_fixed (render_hex neg hm hf eneg ed sfx) = hex_value (sgn neg) hm hf eneg ed).
Proof. split; [exact parse_fixed_hex_lit|exact parse_fixed_hex_spec]. Qed.

Open Scope nat_scope.

(* ------------------------------------------------------------------ *)
(* #306 multi_behavior_shared_proof (soundness)                          *)
(* ------------------------------------------------------------------ *)

Theorem refute_buggy_multi_behavior_shared_proof :
  goals_sound bhv_holds bhv_goals /\ status_upstream 0 bhv_goals = true /\
  In 1%nat bhv_selected /\ bhv_holds 0 1 = false.
Proof.
  split; [exact bhv_goals_sound|split; [exact bhv_upstream_valid|exact bhv_fails_in_B]].
Qed.

Theorem fixed_multi_behavior_shared_proof_satisfies_spec :
  status_fixed 0 bhv_selected bhv_goals = false /\
  (forall holds gs pid bhvs, goals_sound holds gs -> status_fixed pid bhvs gs = true ->
     forall b, In b bhvs -> holds pid b = true).
Proof. split; [exact bhv_fixed_unknown|exact status_fixed_sound]. Qed.

(* ------------------------------------------------------------------ *)
(* #307 session_script_json_crash (crash)                                *)
(* ------------------------------------------------------------------ *)

Theorem refute_buggy_session_script_json_crash :
  load_upstream (Some script_bad) = OCrash /\ load_upstream (Some script_ctl) = OFallback.
Proof. split; [exact script_bad_crashes|exact script_ctl_falls_back]. Qed.

Theorem fixed_session_script_json_crash_satisfies_spec :
  (forall file, load_fixed file <> OCrash) /\
  (forall file, load_upstream file <> OCrash -> load_fixed file = load_upstream file).
Proof. split; [exact load_fixed_total|exact load_fixed_agrees_total]. Qed.

(* ------------------------------------------------------------------ *)
(* #308 cfg_asm_goto_edges (soundness)                                   *)
(* ------------------------------------------------------------------ *)

Theorem refute_buggy_cfg_asm_goto_edges :
  path (succ_fixed g_asm) 0 2 /\ dead_upstream g_asm 0 2 = true.
Proof. split; [exact g_asm_reaches_L|exact g_asm_upstream_dead]. Qed.

Theorem fixed_cfg_asm_goto_edges_satisfies_spec :
  dead_fixed g_asm 0 2 = false /\
  (forall g entry n, dead_fixed g entry n = true -> ~ path (succ_fixed g) entry n) /\
  (forall g n, no_asm_goto g = true -> succ_upstream g n = succ_fixed g n).
Proof.
  split; [exact g_asm_fixed_live|split; [exact dead_fixed_sound|exact succ_upstream_agrees]].
Qed.

(* ------------------------------------------------------------------ *)
(* #309 cfg_goto_cycle_terminates (soundness)                            *)
(* ------------------------------------------------------------------ *)

Theorem refute_buggy_cfg_goto_cycle_terminates :
  terminates_upstream g_spin = true /\ forall k, pathn (succ_fixed g_spin) k 0 0.
Proof. split; [exact g_spin_upstream_terminates|exact g_spin_diverges]. Qed.

Theorem fixed_cfg_goto_cycle_terminates_satisfies_spec :
  terminates_fixed g_spin 0 = false /\ terminates_fixed g_line 0 = true /\
  (forall g entry, terminates_fixed g entry = true ->
     forall k n, pathn (succ_fixed g) k entry n -> (k < List.length g)%nat).
Proof.
  split; [exact g_spin_fixed_rejects|split; [exact g_line_fixed_terminates|exact terminates_fixed_sound]].
Qed.

(* ------------------------------------------------------------------ *)
(* #310 cfg_init_constructor (soundness)                                 *)
(* ------------------------------------------------------------------ *)

Theorem refute_buggy_cfg_init_constructor :
  In 0%nat (init_hyp_upstream ctor_globals ctor_ctors) /\
  run_ctors ctor_init ctor_ctors 0 <> ctor_init 0.
Proof. split; [exact ctor_upstream_assumes_x|rewrite ctor_x_at_main; discriminate]. Qed.

Theorem fixed_cfg_init_constructor_satisfies_spec :
  init_hyp_fixed ctor_globals ctor_ctors = [] /\
  (forall init globals cs x, In x (init_hyp_fixed globals cs) -> run_ctors init cs x = init x).
Proof. split; [exact ctor_fixed_drops_x|exact init_hyp_fixed_sound]. Qed.
