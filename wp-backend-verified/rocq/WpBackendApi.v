(* WpBackendApi: the extracted interface of WpBackend_core.

   Total, first-order entry points over the models (association lists
   instead of functions, strings instead of character lists), pairing
   every verified operation with its faithful _upstream counterpart for
   the 12 confirmed defects (#299-#310), plus the soundness-only pipeline
   models of WbPipeline (cache, assigns frame). The differential harness
   (../diff) drives them; every verified entry point has an api_*_spec
   theorem. *)

From Stdlib Require Import ZArith List Bool Lia String Ascii QArith.
From WpBackendVerified Require Import WbCfg WbProofStatus WbWhy3Export WbTacticsInt WbTactics WbSequent.
From WpBackendVerified Require WbPipeline.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Models and the local-soundness check                                 *)
(* ------------------------------------------------------------------ *)

(* A first-order model: variables, function tables, predicate
   extensions and array tables; missing entries read 0 / false. *)
Record amodel : Type := mkAModel {
  am_vars : list (nat * Z);
  am_funs : list ((nat * Z) * Z);
  am_preds : list (nat * Z);
  am_arrays : list ((nat * Z) * Z)
}.

Definition lookup_z (l : list (nat * Z)) (x : nat) : Z :=
  match find (fun e => Nat.eqb (fst e) x) l with Some e => snd e | None => 0 end.

Definition lookup_z2 (l : list ((nat * Z) * Z)) (f : nat) (z : Z) : Z :=
  match find (fun e => Nat.eqb (fst (fst e)) f && Z.eqb (snd (fst e)) z) l with
  | Some e => snd e
  | None => 0
  end.

Definition model_of (am : amodel) : model :=
  mkModel (lookup_z (am_vars am)) (lookup_z2 (am_funs am))
          (fun p z => existsb (fun e => Nat.eqb (fst e) p && Z.eqb (snd e) z) (am_preds am))
          (lookup_z2 (am_arrays am)).

Definition api_refutes (dom : list Z) (am : amodel) (sq : sequent) : bool :=
  refutes dom (model_of am) sq.

(* A model refuting the goal refutes one of the sub-goals. *)
Definition api_local_check (dom : list Z) (am : amodel) (sq : sequent)
  (res : option (list sequent)) : bool :=
  match res with
  | None => true
  | Some subs => implb (api_refutes dom am sq) (existsb (api_refutes dom am) subs)
  end.

Theorem api_refutes_spec : forall dom am sq,
  (api_refutes dom am sq = true <->
   seq_eval dom (model_of am) (fst sq) = true /\ feval dom (model_of am) (snd sq) = false).
Proof.
  intros dom am [hs g]. unfold api_refutes, refutes. simpl.
  rewrite andb_true_iff, negb_true_iff. tauto.
Qed.

Theorem api_local_check_spec : forall dom am sq subs,
  api_local_check dom am sq (Some subs) = true <->
  (api_refutes dom am sq = true -> exists s', In s' subs /\ api_refutes dom am s' = true).
Proof.
  intros dom am sq subs. unfold api_local_check.
  destruct (api_refutes dom am sq) eqn:Hr; simpl.
  - rewrite existsb_exists. split; [intros H _; exact H|intros H; exact (H eq_refl)].
  - split; [intros _ E; discriminate|intros _; reflexivity].
Qed.

Lemma local_check_of : forall t, local_sound t ->
  forall dom am sq, api_local_check dom am sq (t sq) = true.
Proof.
  intros t H dom am sq. unfold api_local_check.
  destruct (t sq) as [subs|] eqn:E; [|reflexivity].
  unfold api_refutes. destruct (refutes dom (model_of am) sq) eqn:R; [|reflexivity].
  simpl. destruct (H dom sq subs (model_of am) E R) as [s' [Hin Hr]].
  apply existsb_exists. exists s'. auto.
Qed.

(* ------------------------------------------------------------------ *)
(* Tacticals (#299, #300)                                               *)
(* ------------------------------------------------------------------ *)

Definition api_tac_rewrite (dir : bool) (k : nat) (sq : sequent) := tac_rewrite dir k sq.
Definition api_tac_rewrite_upstream (dir : bool) (k : nat) (sq : sequent) :=
  tac_rewrite_upstream dir k sq.
Definition api_tac_absurd (k : nat) (sq : sequent) := tac_absurd k sq.
Definition api_tac_absurd_upstream (k : nat) (sq : sequent) := tac_absurd_upstream k sq.
Definition api_tac_contrapose (k : nat) (sq : sequent) := tac_contrapose k sq.
Definition api_tac_contrapose_upstream (k : nat) (sq : sequent) := tac_contrapose_upstream k sq.
Definition api_tac_split_forall_if (k : nat) (sq : sequent) := tac_split_forall_if k sq.
Definition api_tac_split_forall_if_upstream (k : nat) (sq : sequent) :=
  tac_split_forall_if_upstream k sq.
Definition api_tac_bitwised (n : Z) (sq : sequent) := tac_bitwised n sq.
Definition api_tac_bitwised_upstream (n : Z) (sq : sequent) := tac_bitwised_upstream n sq.
Definition api_tac_shift (e : term) (sq : sequent) := tac_shift e sq.
Definition api_tac_modmask (e : term) (sq : sequent) := tac_modmask e sq.
Definition api_tac_bittest (n : term) (k : Z) (pos : nat) (sq : sequent) := tac_bittest n k pos sq.
Definition api_tac_array (pos : nat) (e : term) (sq : sequent) := tac_array pos e sq.
Definition api_tac_cut (p : form) (pos : nat) (sq : sequent) := tac_cut p pos sq.
Definition api_tac_clear (k : nat) (sq : sequent) := tac_clear k sq.
Definition api_tac_choice (left : bool) (sq : sequent) := tac_choice left sq.
Definition api_tac_split_branch (k : nat) (sq : sequent) := tac_split_branch k sq.
Definition api_tac_absurd_goal (sq : sequent) := tac_absurd_goal sq.

Theorem api_tac_rewrite_spec : forall dir k dom am sq,
  api_local_check dom am sq (api_tac_rewrite dir k sq) = true.
Proof. intros. apply (local_check_of (tac_rewrite dir k)), tac_rewrite_local_sound. Qed.

Theorem api_tac_absurd_spec : forall k dom am sq,
  api_local_check dom am sq (api_tac_absurd k sq) = true.
Proof. intros. apply (local_check_of (tac_absurd k)), tac_absurd_local_sound. Qed.

Theorem api_tac_contrapose_spec : forall k dom am sq,
  api_local_check dom am sq (api_tac_contrapose k sq) = true.
Proof. intros. apply (local_check_of (tac_contrapose k)), tac_contrapose_local_sound. Qed.

Theorem api_tac_split_forall_if_spec : forall k,
  (forall dom am sq, api_local_check dom am sq (api_tac_split_forall_if k sq) = true) /\
  tactical_complete (tac_split_forall_if k).
Proof.
  intros k. split; [|apply tac_split_forall_if_complete].
  intros. apply (local_check_of (tac_split_forall_if k)), tac_split_forall_if_local_sound.
Qed.

Theorem api_tac_bitwised_spec : forall n dom am sq,
  api_local_check dom am sq (api_tac_bitwised n sq) = true.
Proof. intros. apply (local_check_of (tac_bitwised n)), tac_bitwised_local_sound. Qed.

Theorem api_tac_shift_spec : forall e dom am sq,
  api_local_check dom am sq (api_tac_shift e sq) = true.
Proof. intros. apply (local_check_of (tac_shift e)), tac_shift_local_sound. Qed.

Theorem api_tac_modmask_spec : forall e dom am sq,
  api_local_check dom am sq (api_tac_modmask e sq) = true.
Proof. intros. apply (local_check_of (tac_modmask e)), tac_modmask_local_sound. Qed.

Theorem api_tac_bittest_spec : forall n k pos dom am sq,
  api_local_check dom am sq (api_tac_bittest n k pos sq) = true.
Proof. intros. apply (local_check_of (tac_bittest n k pos)), tac_bittest_local_sound. Qed.

Theorem api_tac_array_spec : forall pos e dom am sq,
  api_local_check dom am sq (api_tac_array pos e sq) = true.
Proof. intros. apply (local_check_of (tac_array pos e)), tac_array_local_sound. Qed.

Theorem api_tac_cut_spec : forall p pos dom am sq,
  api_local_check dom am sq (api_tac_cut p pos sq) = true.
Proof. intros. apply (local_check_of (tac_cut p pos)), tac_cut_local_sound. Qed.

Theorem api_tac_clear_spec : forall k dom am sq,
  api_local_check dom am sq (api_tac_clear k sq) = true.
Proof. intros. apply (local_check_of (tac_clear k)), tac_clear_local_sound. Qed.

Theorem api_tac_choice_spec : forall left dom am sq,
  api_local_check dom am sq (api_tac_choice left sq) = true.
Proof. intros. apply (local_check_of (tac_choice left)), tac_choice_local_sound. Qed.

Theorem api_tac_split_branch_spec : forall k dom am sq,
  api_local_check dom am sq (api_tac_split_branch k sq) = true.
Proof. intros. apply (local_check_of (tac_split_branch k)), tac_split_branch_local_sound. Qed.

Theorem api_tac_absurd_goal_spec : forall dom am sq,
  api_local_check dom am sq (api_tac_absurd_goal sq) = true.
Proof. intros. apply (local_check_of tac_absurd_goal), tac_absurd_goal_local_sound. Qed.

(* ------------------------------------------------------------------ *)
(* Why3 export (#301-#305)                                              *)
(* ------------------------------------------------------------------ *)

(* A logic database: (ACSL name, unique id); symbol uid denotes
   x -> 1000 * uid + x. *)
Definition db_of (db : list (string * nat)) : list lsym :=
  map (fun e => mkLsym (fst e) (snd e)) db.

Definition api_defs (l : lsym) (x : Z) : Z := Z.of_nat (luid l) * 1000 + x.

Definition api_why3_name (db : list (string * nat)) (name : string) (uid : nat) : string :=
  print_fixed (logic_wid (db_of db) (mkLsym name uid)).
Definition api_why3_name_upstream (db : list (string * nat)) (name : string) (uid : nat)
  : string :=
  print_upstream (logic_wid (db_of db) (mkLsym name uid)).

Definition api_export_call (db : list (string * nat)) (name : string) (uid : nat) (x : Z)
  : option Z :=
  export_call print_fixed (db_of db) api_defs (mkLsym name uid) x.
Definition api_export_call_upstream (db : list (string * nat)) (name : string) (uid : nat)
  (x : Z) : option Z :=
  export_call print_upstream (db_of db) api_defs (mkLsym name uid) x.

Lemma db_of_no_quote : forall db,
  (forall e, In e db -> no_quote (fst e) = true) ->
  forall l, In l (db_of db) -> no_quote (lname l) = true.
Proof.
  intros db H l Hl. unfold db_of in Hl. apply in_map_iff in Hl.
  destruct Hl as [e [<- He]]. apply H. assumption.
Qed.

Lemma db_of_in : forall db a u, In (a, u) db -> In (mkLsym a u) (db_of db).
Proof. intros db a u H. unfold db_of. apply (in_map (fun e => mkLsym (fst e) (snd e)) _ _ H). Qed.

Theorem api_why3_name_spec : forall db a ua b ub,
  (forall e, In e db -> no_quote (fst e) = true) ->
  In (a, ua) db -> In (b, ub) db ->
  api_why3_name db a ua = api_why3_name db b ub -> (a, ua) = (b, ub).
Proof.
  intros db a ua b ub Hq Ha Hb H.
  pose proof (print_fixed_names_distinct (db_of db) _ _ (db_of_no_quote db Hq)
                (db_of_in _ _ _ Ha) (db_of_in _ _ _ Hb) H) as E.
  injection E. intros -> ->. reflexivity.
Qed.

Theorem api_defs_spec : forall l x,
  api_defs l x = Z.of_nat (luid l) * 1000 + x /\
  (forall l', luid l <> luid l' -> api_defs l 0 <> api_defs l' 0).
Proof.
  intros l x. split; [reflexivity|].
  intros l' Hne E. unfold api_defs in E. lia.
Qed.

Theorem api_export_call_spec : forall db name uid x,
  ((forall e, In e db -> no_quote (fst e) = true) -> In (name, uid) db ->
   api_export_call db name uid x = Some (api_defs (mkLsym name uid) x)) /\
  (~ In (name, uid) db -> api_export_call db name uid x = None).
Proof.
  intros db name uid x. split.
  - intros Hq H. apply export_call_fixed_spec;
      [apply db_of_no_quote; assumption|apply db_of_in; assumption].
  - intros Hni. apply export_call_unregistered_none. intros Hin.
    unfold db_of in Hin. apply in_map_iff in Hin.
    destruct Hin as [[a u] [E Hdb]]. injection E as -> ->. exact (Hni Hdb).
Qed.

Definition ths_of (ths : list (string * list string)) : list theory :=
  map (fun e => mkTheory (fst e) (snd e)) ths.

Definition api_import (ths : list (string * list string)) : bool :=
  match import_fixed [] (ths_of ths) with Some _ => true | None => false end.
Definition api_import_upstream (ths : list (string * list string)) : bool :=
  match import_upstream [] (ths_of ths) with Some _ => true | None => false end.

Theorem api_import_spec : forall ths, NoDup (map fst ths) -> api_import ths = true.
Proof.
  intros ths H. unfold api_import.
  destruct (import_fixed_total (ths_of ths) []) as [s E].
  - unfold ths_of. rewrite map_map. exact H.
  - intros q th [].
  - rewrite E. reflexivity.
Qed.

Definition api_export_triggers (user : list string) (bound : list nat) (ts : list trigger)
  : option (list wterm) :=
  export_triggers_fixed (std_lib user) bound ts.
Definition api_export_triggers_upstream (user : list string) (bound : list nat)
  (ts : list trigger) : option (list wterm) :=
  export_triggers_upstream (std_lib user) bound ts.

Theorem api_export_triggers_spec : forall user bound ts,
  (forall t f, In t ts -> In f (tg_funs t) -> In f user) ->
  (exists ws, api_export_triggers user bound ts = Some ws) /\
  (forall ws, api_export_triggers user bound ts = Some ws ->
     List.length ws = List.length (filter (scoped bound) ts) /\
     Forall2 (fun t w => cc_trigger set_symbol_fixed (std_lib user) bound t = Some w)
             (filter (scoped bound) ts) ws /\
     (forall w, In w ws -> wterm_ok (std_lib user) bound w)).
Proof.
  intros user bound ts H. split.
  - apply export_triggers_fixed_total. assumption.
  - intros ws. apply export_triggers_fixed_scoped.
Qed.

Definition qpair (q : Q) : Z * Z := (Qnum q, Zpos (Qden q)).

Definition api_parse_literal (s : string) : option (Z * Z) :=
  option_map qpair (parse_fixed (list_ascii_of_string s)).
Definition api_parse_literal_upstream (s : string) : option (Z * Z) :=
  option_map qpair (parse_upstream (list_ascii_of_string s)).

Theorem api_parse_literal_spec :
  (forall neg hm hf eneg ed sfx,
     hm ++ hf <> [] -> forallb is_hex hm = true -> forallb is_hex hf = true ->
     ed <> [] -> forallb is_dec ed = true -> In sfx hex_sfx ->
     api_parse_literal (string_of_list_ascii (render_hex neg hm hf eneg ed sfx))
     = option_map qpair (hex_value (sgn neg) hm hf eneg ed)) /\
  (forall neg dm df eneg ed sfx,
     dm ++ df <> [] -> forallb is_dec dm = true -> forallb is_dec df = true ->
     ed <> [] -> forallb is_dec ed = true -> In sfx hex_sfx ->
     api_parse_literal (string_of_list_ascii (render_dec neg dm df eneg ed sfx))
     = option_map qpair (dec_value (sgn neg) dm df eneg ed)).
Proof.
  split; intros; unfold api_parse_literal; rewrite list_ascii_of_string_of_list_ascii.
  - rewrite parse_fixed_hex_spec by assumption. reflexivity.
  - rewrite parse_fixed_dec_spec by assumption. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Proof status and scripts (#306, #307)                                 *)
(* ------------------------------------------------------------------ *)

Definition goals_of (gs : list ((nat * nat) * bool)) : list goal :=
  map (fun e => mkGoal (fst (fst e)) (snd (fst e)) (snd e)) gs.

Definition api_status (pid : nat) (bhvs : list nat) (gs : list ((nat * nat) * bool)) : bool :=
  status_fixed pid bhvs (goals_of gs).
Definition api_status_upstream (pid : nat) (bhvs : list nat) (gs : list ((nat * nat) * bool))
  : bool :=
  status_upstream pid (goals_of gs).

Theorem api_status_spec : forall holds pid bhvs gs,
  goals_sound holds (goals_of gs) -> api_status pid bhvs gs = true ->
  forall b, In b bhvs -> holds pid b = true.
Proof. intros. eapply status_fixed_sound; eassumption. Qed.

(* 0: uncaught exception, 1: script replayed, 2: default provers. *)
Definition outcome_code (o : outcome) : nat :=
  match o with OCrash => 0 | OScript _ => 1 | OFallback => 2 end.

Definition api_load_script (file : option string) : nat :=
  outcome_code (load_fixed (option_map list_ascii_of_string file)).
Definition api_load_script_upstream (file : option string) : nat :=
  outcome_code (load_upstream (option_map list_ascii_of_string file)).

Definition api_parse_json (s : string) : bool :=
  match parse_json (list_ascii_of_string s) with Some _ => true | None => false end.

Theorem api_load_script_spec : forall file,
  api_load_script file <> 0%nat /\
  (api_load_script_upstream file <> 0%nat -> api_load_script file = api_load_script_upstream file).
Proof.
  intros file. unfold api_load_script, api_load_script_upstream. split.
  - pose proof (load_fixed_total (option_map list_ascii_of_string file)) as H.
    destruct (load_fixed _); [contradiction|discriminate|discriminate].
  - intros H. rewrite load_fixed_agrees_total; [reflexivity|].
    intros E. rewrite E in H. contradiction.
Qed.

Theorem api_parse_json_spec :
  (forall s, api_parse_json s = true -> api_load_script (Some s) = api_load_script_upstream (Some s)) /\
  (forall j, wf_json j = true -> api_parse_json (string_of_list_ascii (render_json j)) = true).
Proof.
  split.
  - intros s H. unfold api_parse_json in H. unfold api_load_script, api_load_script_upstream.
    simpl. destruct (parse_json (list_ascii_of_string s)); [reflexivity|discriminate].
  - intros j Hw. unfold api_parse_json. rewrite list_ascii_of_string_of_list_ascii.
    rewrite parse_json_roundtrip by exact Hw. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* CFG (#308-#310)                                                       *)
(* ------------------------------------------------------------------ *)

Definition cfg_of (g : list (nkind * list nat)) : cfg := map (fun e => mkNode (fst e) (snd e)) g.

Definition api_dead (g : list (nkind * list nat)) (entry n : nat) : bool :=
  dead_fixed (cfg_of g) entry n.
Definition api_dead_upstream (g : list (nkind * list nat)) (entry n : nat) : bool :=
  dead_upstream (cfg_of g) entry n.

Theorem api_dead_spec : forall g entry n,
  (api_dead g entry n = true -> ~ path (succ_fixed (cfg_of g)) entry n) /\
  (cfg_in_bounds (cfg_of g) -> (entry < List.length g)%nat ->
   ~ path (succ_fixed (cfg_of g)) entry n -> api_dead g entry n = true).
Proof.
  intros g entry n. split; [apply dead_fixed_sound|].
  intros Hb He Hnp. apply dead_fixed_complete; [exact Hb|unfold cfg_of; rewrite length_map; exact He|exact Hnp].
Qed.

Definition api_terminates (g : list (nkind * list nat)) (entry : nat) : bool :=
  terminates_fixed (cfg_of g) entry.
Definition api_terminates_upstream (g : list (nkind * list nat)) (entry : nat) : bool :=
  terminates_upstream (cfg_of g).

Theorem api_terminates_spec : forall g entry,
  api_terminates g entry = true <->
  (forall k n, pathn (succ_fixed (cfg_of g)) k entry n -> (k <= List.length g)%nat).
Proof.
  intros g entry. split.
  - intros H k n P. pose proof (terminates_fixed_sound _ _ H k n P) as Hk.
    unfold cfg_of in Hk. rewrite length_map in Hk. exact Hk.
  - intros H. apply terminates_fixed_complete. intros k n P.
    unfold cfg_of. rewrite length_map. exact (H k n P).
Qed.

Definition api_init_hyp (globals : list nat) (cs : list (list (nat * Z))) : list nat :=
  init_hyp_fixed globals cs.
Definition api_init_hyp_upstream (globals : list nat) (cs : list (list (nat * Z))) : list nat :=
  init_hyp_upstream globals cs.

Definition api_run_ctors (init : list (nat * Z)) (cs : list (list (nat * Z))) (x : nat) : Z :=
  run_ctors (lookup_z init) cs x.

Theorem api_run_ctors_spec : forall init cs x,
  written cs x = false -> api_run_ctors init cs x = lookup_z init x.
Proof. intros init cs x Hw. apply run_ctors_other. exact Hw. Qed.

Theorem api_init_hyp_spec : forall init globals cs x,
  (In x (api_init_hyp globals cs) -> api_run_ctors init cs x = lookup_z init x) /\
  (In x (api_init_hyp globals cs) <-> In x globals /\ written cs x = false).
Proof.
  intros init globals cs x. split.
  - intros Hin. apply init_hyp_fixed_sound with (globals := globals). exact Hin.
  - apply init_hyp_fixed_iff.
Qed.

(* ------------------------------------------------------------------ *)
(* Pipeline (no defect): prover cache, assigns frame                     *)
(* ------------------------------------------------------------------ *)

Definition cmode_of (n : nat) : WbPipeline.cmode :=
  match n with
  | O => WbPipeline.MNoCache
  | 1%nat => WbPipeline.MUpdate
  | 2%nat => WbPipeline.MReplay
  | 3%nat => WbPipeline.MRebuild
  | 4%nat => WbPipeline.MOffline
  | _ => WbPipeline.MCleanup
  end.

Definition api_cache_get (mode : nat) (db : list (WbPipeline.ckey * WbPipeline.centry))
  (prover task : nat) (timeout steplimit : Z) (run : WbPipeline.verdict) : WbPipeline.verdict :=
  WbPipeline.get_result (cmode_of mode) db (prover, task) timeout steplimit run.

Theorem api_cache_get_spec : forall mode db prover task timeout steplimit run,
  api_cache_get mode db prover task timeout steplimit run = WbPipeline.VValid ->
  run = WbPipeline.VValid \/
  exists e, In ((prover, task), e) db /\ WbPipeline.c_verdict e = WbPipeline.VValid /\
            (cmode_of mode = WbPipeline.MOffline \/
             (WbPipeline.c_time e <= timeout /\ WbPipeline.c_steps e <= steplimit)).
Proof. intros. apply WbPipeline.get_result_valid_sound. assumption. Qed.

Definition api_assigns_ok (a : list nat) (ws : list (nat * Z)) : bool := WbPipeline.assigns_ok a ws.

Definition api_exec_writes (h0 : list (nat * Z)) (ws : list (nat * Z)) (l : nat) : Z :=
  WbPipeline.exec_writes (lookup_z h0) ws l.

Theorem api_exec_writes_spec : forall h0 ws l,
  forallb (fun w => negb (Nat.eqb (fst w) l)) ws = true ->
  api_exec_writes h0 ws l = lookup_z h0 l.
Proof. intros h0 ws l H. apply WbPipeline.exec_writes_other. exact H. Qed.

Theorem api_assigns_ok_spec : forall a ws h0 l,
  api_assigns_ok a ws = true -> ~ In l a -> api_exec_writes h0 ws l = lookup_z h0 l.
Proof. intros. apply WbPipeline.assigns_frame with (a := a); assumption. Qed.
