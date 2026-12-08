(* NegativeWitnesses: refutations of the live WP backend defects.

   For every defect confirmed live on Frama-C 35.0~~dev (commit 438c6df4c2)
   by ../diff/run_diff.sh, this file proves a pair:
   - refute_buggy_<stem>*: the faithful model of the upstream code
     violates its specification (stated as a negation);
   - fixed_<stem>_satisfies_spec: the verified model satisfies it.
   The stems match diff/live/manifest.json and GitHub issues #299-#310.

   Catalogue (one line per defect; parsed by verify.sh gate 6):

   WITNESS stem=tac_nested_step_global class=bug lines=plugins/wp/src/TacRewrite.ml:21-55,plugins/wp/src/TacChoice.ml:58-69,plugins/wp/src/TacChoice.ml:72-97,plugins/wp/src/Conditions.ml:1778-1805,plugins/wp/src/ProofScript.ml:49-55,plugins/wp/src/Tactical.ml:425-437 diff=bug_tac_nested_step_global
   WITNESS stem=tac_split_forall_if class=bug lines=plugins/wp/src/TacSplit.ml:311-332 diff=bug_tac_split_forall_if
   WITNESS stem=logic_overload_collision class=bug lines=plugins/wp/src/LogicUsage.ml:137-155 diff=bug_logic_overload_collision
   WITNESS stem=why3_builtin_theory_clash class=bug lines=src/lib/qed/symbol.ml:133-139,plugins/wp/src/ExportWhy3.ml,plugins/wp/src/LogicBuiltins.ml diff=bug_why3_builtin_theory_clash
   WITNESS stem=why3_trigger_set_typo class=bug lines=plugins/wp/src/ExportWhy3.ml:198 diff=bug_why3_trigger_set_typo
   WITNESS stem=why3_trigger_unbound_var class=bug lines=plugins/wp/src/ExportWhy3.ml:186-193,plugins/wp/src/LogicCompiler.ml:432-437 diff=bug_why3_trigger_unbound_var
   WITNESS stem=cfloat_hex_literal class=bug lines=plugins/wp/src/Cfloat.ml:133-176 diff=bug_cfloat_hex_literal
   WITNESS stem=multi_behavior_shared_proof class=bug lines=plugins/wp/src/wpPropId.ml:1127-1151,plugins/wp/src/wpo.ml:636-697,plugins/wp/src/cfgCalculus.ml:52-62,plugins/wp/src/cfgWP.ml:1589-1625 diff=bug_multi_behavior_shared_proof
   WITNESS stem=session_script_json_crash class=bug lines=plugins/wp/src/ProofSession.ml:62-66,plugins/wp/src/ProverScript.ml:541,plugins/wp/src/ProverScript.ml:647 diff=bug_session_script_json_crash
   WITNESS stem=cfg_asm_goto_edges class=bug lines=src/kernel/services/analysis/interpreted_automata.ml:796-805,plugins/wp/src/cfgInfos.ml:47-51,plugins/wp/src/cfgInfos.ml:465-477 diff=bug_cfg_asm_goto_edges
   WITNESS stem=cfg_goto_cycle_terminates class=bug lines=plugins/wp/src/cfgInfos.ml:540-544,plugins/wp/src/cfgInfos.ml:297 diff=bug_cfg_goto_cycle_terminates
   WITNESS stem=cfg_init_constructor class=bug lines=plugins/wp/src/cfgInit.ml:30-42 diff=bug_cfg_init_constructor
   WITNESS stem=bitwised_mask_wrap class=cand lines=plugins/wp/src/TacBitwised.ml diff=none

   The cand entry is a rejected candidate: the 63-bit mask of TacBitwised
   wraps for n >= 62, but the tactic stays sound (bitwised_mask_wraps,
   tac_bitwised_upstream_local_sound).

   Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith List Bool Lia String Ascii QArith.
From WpBackendVerified Require Import WbSequent WbTactics WbWhy3Export WbProofStatus WbCfg.
From WpBackendVerified Require WbTacticsInt.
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

Theorem refute_buggy_tac_nested_step_global_rewrite :
  ~ tactical_sound (tac_rewrite_upstream true 1).
Proof. exact (unsound_of _ _ _ _ sq_rw_step sq_rw_sub_holds sq_rw_refuted). Qed.

Theorem refute_buggy_tac_nested_step_global_absurd :
  ~ tactical_sound (tac_absurd_upstream 2).
Proof. exact (unsound_of _ _ _ _ sq_ab_step (hs_ab_sub_holds _) sq_ab_refuted). Qed.

Theorem refute_buggy_tac_nested_step_global_contrapose :
  ~ tactical_sound (tac_contrapose_upstream 2).
Proof. exact (unsound_of _ _ _ _ sq_cp_step (hs_ab_sub_holds _) sq_ab_refuted). Qed.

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
  ~ (forall l x, In l overload_db ->
     export_call print_upstream overload_db overload_defs l x = Some (overload_defs l x)).
Proof.
  intros H. specialize (H sym_f_int 5 (or_introl eq_refl)). vm_compute in H. discriminate.
Qed.

Theorem fixed_logic_overload_collision_satisfies_spec :
  (forall l x, In l overload_db ->
     export_call print_fixed overload_db overload_defs l x = Some (overload_defs l x)) /\
  (forall db defs l x,
     (forall l', In l' db -> no_quote (lname l') = true) -> In l db ->
     export_call print_fixed db defs l x = Some (defs l x)) /\
  (forall db defs l x, ~ In l db -> export_call print_fixed db defs l x = None).
Proof.
  split; [|split; [exact export_call_fixed_spec|apply export_call_unregistered_none]].
  intros l x Hl. apply export_call_fixed_spec; [|assumption].
  intros l' [<-|[<-|[<-|[]]]]; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* #302 why3_builtin_theory_clash (crash)                                *)
(* ------------------------------------------------------------------ *)

Theorem refute_buggy_why3_builtin_theory_clash :
  ~ (exists s, import_upstream [] [th_int_minmax; th_real_minmax] = Some s).
Proof. intros [s H]. vm_compute in H. discriminate. Qed.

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
  ~ (exists ws, export_triggers_upstream (std_lib []) [0%nat; 1%nat; 2%nat] [tg_set] = Some ws).
Proof. intros [ws H]. vm_compute in H. discriminate. Qed.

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
  ~ (exists ws, export_triggers_upstream (std_lib ["P"%string]) [0%nat] [tg_unbound] = Some ws).
Proof. intros [ws H]. vm_compute in H. discriminate. Qed.

Theorem fixed_why3_trigger_unbound_var_satisfies_spec :
  export_triggers_fixed (std_lib ["P"%string]) [0%nat] [tg_unbound] = Some [] /\
  (forall lib bound ts ws, export_triggers_fixed lib bound ts = Some ws ->
     List.length ws = List.length (filter (scoped bound) ts) /\
     Forall2 (fun t w => cc_trigger set_symbol_fixed lib bound t = Some w)
             (filter (scoped bound) ts) ws /\
     (forall w, In w ws -> wterm_ok lib bound w)).
Proof. split; [reflexivity|exact export_triggers_fixed_scoped]. Qed.

(* ------------------------------------------------------------------ *)
(* #305 cfloat_hex_literal (soundness)                                   *)
(* ------------------------------------------------------------------ *)

(* hex_lit is the text 0x1.8p1f (hex_lit_text), of C99 value 3
   (hex_lit_value); the upstream parser reads 0. *)
Theorem refute_buggy_cfloat_hex_literal :
  ~ (forall neg hm hf eneg ed sfx,
       hm ++ hf <> [] -> forallb is_hex hm = true -> forallb is_hex hf = true ->
       ed <> [] -> forallb is_dec ed = true -> In sfx hex_sfx ->
       parse_upstream (render_hex neg hm hf eneg ed sfx) = hex_value (sgn neg) hm hf eneg ed).
Proof.
  intros H.
  specialize (H false ["1"%char] ["8"%char] false ["1"%char] ["f"%char]).
  assert (E : parse_upstream hex_lit = hex_value 1 ["1"%char] ["8"%char] false ["1"%char]).
  { apply H; try discriminate; try reflexivity. right. left. reflexivity. }
  rewrite parse_upstream_hex_lit in E. vm_compute in E. discriminate.
Qed.

Theorem fixed_cfloat_hex_literal_satisfies_spec :
  (exists q, parse_fixed hex_lit = Some q /\ (q == 3)%Q) /\
  (forall neg hm hf eneg ed sfx,
     hm ++ hf <> [] -> forallb is_hex hm = true -> forallb is_hex hf = true ->
     ed <> [] -> forallb is_dec ed = true -> In sfx hex_sfx ->
     parse_fixed (render_hex neg hm hf eneg ed sfx) = hex_value (sgn neg) hm hf eneg ed) /\
  (forall neg dm df eneg ed sfx,
     dm ++ df <> [] -> forallb is_dec dm = true -> forallb is_dec df = true ->
     ed <> [] -> forallb is_dec ed = true -> In sfx hex_sfx ->
     parse_fixed (render_dec neg dm df eneg ed sfx) = dec_value (sgn neg) dm df eneg ed).
Proof.
  split; [exact parse_fixed_hex_lit|split; [exact parse_fixed_hex_spec|exact parse_fixed_dec_spec]].
Qed.

Open Scope nat_scope.

(* ------------------------------------------------------------------ *)
(* #306 multi_behavior_shared_proof (soundness)                          *)
(* ------------------------------------------------------------------ *)

Theorem refute_buggy_multi_behavior_shared_proof :
  ~ (forall holds gs pid bhvs, goals_sound holds gs -> status_upstream pid gs = true ->
       forall b, In b bhvs -> holds pid b = true).
Proof.
  intros H. destruct bhv_fails_in_B as [Hin Hf].
  rewrite (H bhv_holds bhv_goals 0 bhv_selected bhv_goals_sound bhv_upstream_valid 1 Hin) in Hf.
  discriminate.
Qed.

Theorem fixed_multi_behavior_shared_proof_satisfies_spec :
  status_fixed 0 bhv_selected bhv_goals = false /\
  (forall holds gs pid bhvs, goals_sound holds gs -> status_fixed pid bhvs gs = true ->
     forall b, In b bhvs -> holds pid b = true).
Proof. split; [exact bhv_fixed_unknown|exact status_fixed_sound]. Qed.

(* ------------------------------------------------------------------ *)
(* #307 session_script_json_crash (crash)                                *)
(* ------------------------------------------------------------------ *)

(* The control script {} is a Script Error (script_ctl_falls_back). *)
Theorem refute_buggy_session_script_json_crash :
  ~ (forall file, load_upstream file <> OCrash).
Proof. intros H. exact (H (Some script_bad) script_bad_crashes). Qed.

Theorem fixed_session_script_json_crash_satisfies_spec :
  (forall file, load_fixed file <> OCrash) /\
  (forall file, load_upstream file <> OCrash -> load_fixed file = load_upstream file).
Proof. split; [exact load_fixed_total|exact load_fixed_agrees_total]. Qed.

(* ------------------------------------------------------------------ *)
(* #308 cfg_asm_goto_edges (soundness)                                   *)
(* ------------------------------------------------------------------ *)

Theorem refute_buggy_cfg_asm_goto_edges :
  ~ (forall g entry n, dead_upstream g entry n = true -> ~ path (succ_fixed g) entry n).
Proof. intros H. exact (H g_asm 0 2 g_asm_upstream_dead g_asm_reaches_L). Qed.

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
  ~ (forall g entry, terminates_upstream g = true ->
       exists bound, forall k n, pathn (succ_fixed g) k entry n -> k < bound).
Proof.
  intros H. destruct (H g_spin 0 g_spin_upstream_terminates) as [bound Hb].
  pose proof (Hb bound 0 (g_spin_diverges bound)). lia.
Qed.

Theorem fixed_cfg_goto_cycle_terminates_satisfies_spec :
  terminates_fixed g_spin 0 = false /\ terminates_fixed g_line 0 = true /\
  (forall g entry, terminates_fixed g entry = true ->
     forall k n, pathn (succ_fixed g) k entry n -> (k <= List.length g)%nat).
Proof.
  split; [exact g_spin_fixed_rejects|split; [exact g_line_fixed_terminates|exact terminates_fixed_sound]].
Qed.

(* ------------------------------------------------------------------ *)
(* #310 cfg_init_constructor (soundness)                                 *)
(* ------------------------------------------------------------------ *)

Theorem refute_buggy_cfg_init_constructor :
  ~ (forall init globals cs x,
       In x (init_hyp_upstream globals cs) -> run_ctors init cs x = init x).
Proof.
  intros H. pose proof (H ctor_init ctor_globals ctor_ctors 0 ctor_upstream_assumes_x) as E.
  rewrite ctor_x_at_main in E. discriminate.
Qed.

Theorem fixed_cfg_init_constructor_satisfies_spec :
  init_hyp_fixed ctor_globals ctor_ctors = [] /\
  (forall init globals cs x, In x (init_hyp_fixed globals cs) -> run_ctors init cs x = init x).
Proof. split; [exact ctor_fixed_drops_x|exact init_hyp_fixed_sound]. Qed.

(* ------------------------------------------------------------------ *)
(* Rejected candidate: TacBitwised mask wrap-around                      *)
(* ------------------------------------------------------------------ *)

Theorem companion_bitwised_mask_wrap_sound :
  WbTacticsInt.mask_upstream 62 <> WbTacticsInt.mask_exact 62 /\
  forall n, local_sound (WbTacticsInt.tac_bitwised_upstream n).
Proof.
  split; [exact (proj1 WbTacticsInt.bitwised_mask_wraps)|].
  exact WbTacticsInt.tac_bitwised_upstream_local_sound.
Qed.
