(* TracesDomain.v: Verified Eva Traces abstract domain operations, transfer
   functions, Mem_exec hooks, soundness proofs wrt gamma_trace, and faithful
   _upstream defect models matching Frama-C 34.0~beta traces_domain.ml. *)

From Stdlib Require Import Bool List ZArith Lia.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.
From TracesVerified Require Import TracesTypes TracesGraph.
Import ListNotations.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Lattice elements and inclusion                                          *)
(* -------------------------------------------------------------------------- *)

Definition traces_bottom : trace_state := TsBottom.

Definition traces_top : trace_state := TsTop.

Definition traces_empty : trace_state :=
  TsGraph (mk_trace_record node_start (LBase node_start graph_empty) 1 false [] []).

Definition is_declared_call (s : trace_state) : bool :=
  match s with
  | TsGraph r => tr_call_declared r
  | _ => false
  end.

Definition traces_is_included (s1 s2 : trace_state) : bool :=
  match s1, s2 with
  | TsBottom, _ => true
  | _, TsTop => true
  | TsTop, _ => false
  | TsGraph _, TsBottom => false
  | TsGraph r1, TsGraph r2 =>
      Z.eqb (tr_start r1) (tr_start r2) &&
      loops_is_included (tr_current r1) (tr_current r2)
  end.

Theorem traces_bottom_empty : forall tr, ~ gamma_trace traces_bottom tr.
Proof.
  intros tr H. exact H.
Qed.

Theorem traces_top_universal : forall tr, gamma_trace traces_top tr.
Proof.
  intros tr. exact I.
Qed.

Theorem traces_empty_nil : gamma_trace traces_empty [].
Proof.
  simpl. apply GP_Refl.
Qed.

Theorem traces_is_included_refl : forall s, traces_is_included s s = true.
Proof.
  intros [|r|]; simpl; try reflexivity.
  rewrite Z.eqb_refl, loops_is_included_refl. reflexivity.
Qed.

Theorem traces_is_included_bottom : forall s, traces_is_included traces_bottom s = true.
Proof.
  intros s. reflexivity.
Qed.

Theorem traces_is_included_top : forall s, traces_is_included s traces_top = true.
Proof.
  intros [|r|]; reflexivity.
Qed.

Theorem traces_is_included_sound : forall s1 s2 tr,
  traces_is_included s1 s2 = true ->
  gamma_trace s1 tr ->
  gamma_trace s2 tr.
Proof.
  intros [|r1|] [|r2|] tr Hinc Hg; simpl in *;
    try contradiction; try discriminate; try exact I.
  apply andb_true_iff in Hinc as [Hs Hl].
  apply Z.eqb_eq in Hs. rewrite <- Hs.
  eapply loops_is_included_sound; [exact Hl | exact Hg].
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. Lattice join, widen, narrow                                             *)
(* -------------------------------------------------------------------------- *)

Definition traces_join (s1 s2 : trace_state) : trace_state :=
  match s1, s2 with
  | TsBottom, s => s
  | s, TsBottom => s
  | TsTop, _ => TsTop
  | _, TsTop => TsTop
  | TsGraph r1, TsGraph r2 =>
      if traces_is_included s1 s2 then s2
      else if traces_is_included s2 s1 then s1
      else if negb (Z.eqb (tr_start r1) (tr_start r2)) then TsTop
      else if negb (Bool.eqb (tr_call_declared r1) (tr_call_declared r2)) then TsTop
      else
        let nxt := Z.max (tr_next_id r1) (tr_next_id r2) in
        match loops_join nxt (tr_current r1) (tr_current r2) with
        | None => TsTop
        | Some (l', nxt') =>
            TsGraph (mk_trace_record
                       (tr_start r1) l' nxt'
                       (tr_call_declared r1)
                       (tr_globals r1)
                       (tr_main_formals r1))
        end
  end.

Theorem traces_join_sound_l : forall s1 s2 tr,
  gamma_trace s1 tr ->
  gamma_trace (traces_join s1 s2) tr.
Proof.
  intros [|r1|] [|r2|] tr Hg; simpl in *; try contradiction; try exact Hg; try exact I.
  destruct (Z.eqb (tr_start r1) (tr_start r2) &&
            loops_is_included (tr_current r1) (tr_current r2)) eqn:H12.
  - apply andb_true_iff in H12 as [Hs Hl].
    apply Z.eqb_eq in Hs. simpl. rewrite <- Hs.
    eapply loops_is_included_sound; [exact Hl | exact Hg].
  - destruct (Z.eqb (tr_start r2) (tr_start r1) &&
              loops_is_included (tr_current r2) (tr_current r1)) eqn:H21.
    + exact Hg.
    + destruct (negb (Z.eqb (tr_start r1) (tr_start r2))); [exact I|].
      destruct (negb (Bool.eqb (tr_call_declared r1) (tr_call_declared r2))); [exact I|].
      destruct (loops_join (Z.max (tr_next_id r1) (tr_next_id r2))
                  (tr_current r1) (tr_current r2)) as [[l' nxt']|] eqn:Hj; [|exact I].
      simpl. eapply loops_join_sound_l; [exact Hj | exact Hg].
Qed.

Theorem traces_join_sound_r : forall s1 s2 tr,
  gamma_trace s2 tr ->
  gamma_trace (traces_join s1 s2) tr.
Proof.
  intros [|r1|] [|r2|] tr Hg; simpl in *; try contradiction; try exact Hg; try exact I.
  destruct (Z.eqb (tr_start r1) (tr_start r2) &&
            loops_is_included (tr_current r1) (tr_current r2)) eqn:H12.
  - exact Hg.
  - destruct (Z.eqb (tr_start r2) (tr_start r1) &&
              loops_is_included (tr_current r2) (tr_current r1)) eqn:H21.
    + apply andb_true_iff in H21 as [Hs Hl].
      apply Z.eqb_eq in Hs. simpl. rewrite <- Hs.
      eapply loops_is_included_sound; [exact Hl | exact Hg].
    + destruct (negb (Z.eqb (tr_start r1) (tr_start r2))) eqn:Hs; [exact I|].
      apply negb_false_iff in Hs. apply Z.eqb_eq in Hs.
      destruct (negb (Bool.eqb (tr_call_declared r1) (tr_call_declared r2))); [exact I|].
      destruct (loops_join (Z.max (tr_next_id r1) (tr_next_id r2))
                  (tr_current r1) (tr_current r2)) as [[l' nxt']|] eqn:Hj; [|exact I].
      simpl. rewrite Hs. eapply loops_join_sound_r; [exact Hj | exact Hg].
Qed.

Definition add_loop_to_record (sid : Z) (r : trace_record) (base_loops : loops)
  : trace_record :=
  let s := Z.max (tr_next_id r) 1 in
  let l' := LOpenLoop sid s graph_empty s graph_empty base_loops in
  mk_trace_record (tr_start r) l' (s + 1) (tr_call_declared r)
    (tr_globals r) (tr_main_formals r).

Definition traces_widen (unroll_mode : bool) (sid : Z) (s1 s2 : trace_state) : trace_state :=
  let s := traces_join s1 s2 in
  if negb unroll_mode then s
  else
    match s with
    | TsBottom => TsBottom
    | TsTop => TsTop
    | TsGraph r =>
        match tr_current r with
        | LBase _ _ => TsTop
        | LOpenLoop sid' _ _ _ _ _ =>
            if Z.eqb sid sid' then TsGraph r else TsTop
        | LUnrollLoop sid' outer =>
            if Z.eqb sid sid' then TsGraph (add_loop_to_record sid r outer)
            else TsTop
        end
    end.

Lemma traces_widen_over_join : forall unroll_mode sid s1 s2 tr,
  gamma_trace (traces_join s1 s2) tr ->
  gamma_trace (traces_widen unroll_mode sid s1 s2) tr.
Proof.
  intros unroll_mode sid s1 s2 tr Hg.
  unfold traces_widen.
  destruct (negb unroll_mode); [exact Hg|].
  destruct (traces_join s1 s2) as [|r|] eqn:Hj; simpl in *; try exact Hg.
  destruct (tr_current r) as [c g | sid' s last c g outer | sid' outer] eqn:Hc;
    try exact I.
  - destruct (Z.eqb sid sid'); [simpl; rewrite Hc; exact Hg | exact I].
  - destruct (Z.eqb sid sid'); [|exact I].
    simpl. exists tr, [], []. repeat split.
    + rewrite app_nil_r. reflexivity.
    + exact Hg.
    + apply GP_Refl.
    + apply GP_Refl.
Qed.

Theorem traces_widen_sound_l : forall unroll_mode sid s1 s2 tr,
  gamma_trace s1 tr ->
  gamma_trace (traces_widen unroll_mode sid s1 s2) tr.
Proof.
  intros unroll_mode sid s1 s2 tr Hg.
  apply traces_widen_over_join. apply traces_join_sound_l. exact Hg.
Qed.

Theorem traces_widen_sound_r : forall unroll_mode sid s1 s2 tr,
  gamma_trace s2 tr ->
  gamma_trace (traces_widen unroll_mode sid s1 s2) tr.
Proof.
  intros unroll_mode sid s1 s2 tr Hg.
  apply traces_widen_over_join. apply traces_join_sound_r. exact Hg.
Qed.

Definition traces_narrow (s1 s2 : trace_state) : trace_state :=
  match s1, s2 with
  | TsBottom, _ => TsBottom
  | _, TsBottom => TsBottom
  | TsTop, s => s
  | s, TsTop => s
  | TsGraph _, TsGraph _ =>
      if traces_is_included s2 s1 then s2 else s1
  end.

Theorem traces_narrow_sound : forall s1 s2 tr,
  gamma_trace s1 tr ->
  gamma_trace s2 tr ->
  gamma_trace (traces_narrow s1 s2) tr.
Proof.
  intros [|r1|] [|r2|] tr H1 H2; simpl in *; try contradiction; try exact H1; try exact H2.
  destruct (Z.eqb (tr_start r2) (tr_start r1) &&
            loops_is_included (tr_current r2) (tr_current r1));
    [exact H2 | exact H1].
Qed.

Theorem traces_narrow_le_l : forall s1 s2,
  traces_is_included (traces_narrow s1 s2) s1 = true.
Proof.
  intros [|r1|] [|r2|]; simpl; try reflexivity;
    try (rewrite Z.eqb_refl, loops_is_included_refl; reflexivity).
  destruct (Z.eqb (tr_start r2) (tr_start r1) &&
            loops_is_included (tr_current r2) (tr_current r1)) eqn:Hinc.
  - simpl. exact Hinc.
  - simpl. rewrite Z.eqb_refl, loops_is_included_refl. reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. Core transition insertion and Eva transfer functions                    *)
(* -------------------------------------------------------------------------- *)

Definition traces_add_trans (t : transition) (s : trace_state) : trace_state :=
  match s with
  | TsBottom => TsBottom
  | TsTop => TsTop
  | TsGraph r =>
      if tr_call_declared r then TsGraph r
      else
        let '(l', nxt') := loops_add_trans (tr_next_id r) t (tr_current r) in
        TsGraph (mk_trace_record (tr_start r) l' nxt' false
                   (tr_globals r) (tr_main_formals r))
  end.

Definition traces_add_event (ev : trace_event) (s : trace_state) : trace_state :=
  traces_add_trans (TrEvent ev) s.

Theorem traces_add_event_sound : forall ev s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_add_event ev s) (tr ++ [ev]).
Proof.
  intros ev [|r|] tr Hdecl Hg; simpl in *; try contradiction; try exact I.
  unfold traces_add_event, traces_add_trans.
  rewrite Hdecl.
  destruct (loops_add_trans (tr_next_id r) (TrEvent ev) (tr_current r)) as [l' nxt'] eqn:Hadd.
  simpl. eapply loops_add_event_sound; [exact Hadd | exact Hg].
Qed.

Theorem traces_add_event_preserves_declared : forall ev s,
  is_declared_call (traces_add_event ev s) = is_declared_call s.
Proof.
  intros ev [|r|]; simpl; try reflexivity.
  destruct (tr_call_declared r) eqn:Hd; simpl; [exact Hd|].
  destruct (loops_add_trans (tr_next_id r) (TrEvent ev) (tr_current r)); reflexivity.
Qed.

(* Standard Eva statement transfers *)
Definition traces_assign (ki lv ty e : Z) (s : trace_state) : trace_state :=
  traces_add_event (EvAssign ki lv ty e) s.

Definition traces_assume (sid e : Z) (pos : bool) (s : trace_state) : trace_state :=
  traces_add_event (EvAssume sid e pos) s.

Definition traces_enter_scope (kind : scope_kind) (vars : list Z) (s : trace_state)
  : trace_state :=
  match s with
  | TsBottom => TsBottom
  | TsTop => TsTop
  | TsGraph r =>
      match kind with
      | SkGlobal =>
          TsGraph (mk_trace_record (tr_start r) (tr_current r) (tr_next_id r)
                     (tr_call_declared r) (vars ++ tr_globals r) (tr_main_formals r))
      | SkFormal _ true =>
          TsGraph (mk_trace_record (tr_start r) (tr_current r) (tr_next_id r)
                     (tr_call_declared r) (tr_globals r) (vars ++ tr_main_formals r))
      | SkFormal _ false => TsGraph r
      | SkLocal kf | SkResult kf =>
          traces_add_event (EvEnterScope kf vars) (TsGraph r)
      end
  end.

Definition traces_leave_scope (kf : Z) (vars : list Z) (s : trace_state) : trace_state :=
  traces_add_event (EvLeaveScope kf vars) s.

Definition traces_logic_assign (s : trace_state) : trace_state :=
  traces_add_event (EvMsg msg_logic_assign) s.

Definition traces_init_var (s : trace_state) : trace_state :=
  traces_add_event (EvMsg msg_init_var) s.

Definition traces_init_var_type (s : trace_state) : trace_state :=
  traces_add_event (EvMsg msg_init_var_type) s.

Definition traces_builtin (s : trace_state) : trace_state :=
  traces_add_event (EvMsg msg_builtin) s.

Definition traces_spec (s : trace_state) : trace_state :=
  traces_add_event (EvMsg msg_spec) s.

Theorem traces_assign_sound : forall ki lv ty e s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_assign ki lv ty e s) (tr ++ [EvAssign ki lv ty e]).
Proof.
  intros. apply traces_add_event_sound; assumption.
Qed.

Theorem traces_assume_sound : forall sid e pos s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_assume sid e pos s) (tr ++ [EvAssume sid e pos]).
Proof.
  intros. apply traces_add_event_sound; assumption.
Qed.

Theorem traces_leave_scope_sound : forall kf vars s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_leave_scope kf vars s) (tr ++ [EvLeaveScope kf vars]).
Proof.
  intros. apply traces_add_event_sound; assumption.
Qed.

Theorem traces_enter_scope_local_sound : forall kf vars s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_enter_scope (SkLocal kf) vars s) (tr ++ [EvEnterScope kf vars]).
Proof.
  intros kf vars [|r|] tr Hdecl Hg; try contradiction; try exact I.
  change (gamma_trace (traces_add_event (EvEnterScope kf vars) (TsGraph r))
            (tr ++ [EvEnterScope kf vars])).
  apply traces_add_event_sound; assumption.
Qed.

Theorem traces_enter_scope_meta_sound : forall vars s tr,
  gamma_trace s tr ->
  gamma_trace (traces_enter_scope SkGlobal vars s) tr.
Proof.
  intros vars [|r|] tr Hg; simpl in *; exact Hg.
Qed.

Theorem traces_logic_assign_sound : forall s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_logic_assign s) (tr ++ [EvMsg msg_logic_assign]).
Proof.
  intros. apply traces_add_event_sound; assumption.
Qed.

Theorem traces_init_var_sound : forall s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_init_var s) (tr ++ [EvMsg msg_init_var]).
Proof.
  intros. apply traces_add_event_sound; assumption.
Qed.

Theorem traces_builtin_sound : forall s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_builtin s) (tr ++ [EvMsg msg_builtin]).
Proof.
  intros. apply traces_add_event_sound; assumption.
Qed.

Theorem traces_spec_sound : forall s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_spec s) (tr ++ [EvMsg msg_spec]).
Proof.
  intros. apply traces_add_event_sound; assumption.
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. Interprocedural calls (defined, declared, recursive)                    *)
(* -------------------------------------------------------------------------- *)

(* Call argument descriptor: (formal_var, typ_id, concrete_expr_id). *)
Definition call_arg : Type := (Z * Z * Z)%type.

Definition start_call_def_events (ki kf : Z) (args : list call_arg) : concrete_trace :=
  [EvMsg msg_start_call; EvEnterScope kf (map (fun '(f, _, _) => f) args)] ++
  map (fun '(f, ty, ex) => EvAssign ki f ty ex) args.

Definition start_call_decl_events (kf : Z) (args : list call_arg) (ret : option Z)
  : concrete_trace :=
  (match ret with
   | Some v => [EvEnterScope kf [v]]
   | None => []
   end) ++
  [EvCallDeclared kf (map (fun '(_, _, ex) => ex) args) ret].

Fixpoint fold_arg_assigns (ki : Z) (args : list call_arg) (s : trace_state) : trace_state :=
  match args with
  | [] => s
  | (f, ty, ex) :: rest =>
      fold_arg_assigns ki rest (traces_assign ki f ty ex s)
  end.

Lemma fold_arg_assigns_sound : forall ki args s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (fold_arg_assigns ki args s)
    (tr ++ map (fun '(f, ty, ex) => EvAssign ki f ty ex) args).
Proof.
  intros ki args.
  induction args as [|[[f ty] ex] rest IH]; intros s tr Hdecl Hg; simpl.
  - rewrite app_nil_r. exact Hg.
  - replace (tr ++ EvAssign ki f ty ex :: map (fun '(f0, ty0, ex0) => EvAssign ki f0 ty0 ex0) rest)
      with ((tr ++ [EvAssign ki f ty ex]) ++ map (fun '(f0, ty0, ex0) => EvAssign ki f0 ty0 ex0) rest)
      by (rewrite <- app_assoc; reflexivity).
    apply IH.
    + unfold traces_assign. rewrite traces_add_event_preserves_declared. exact Hdecl.
    + apply traces_assign_sound; assumption.
Qed.

Definition set_call_declared (flag : bool) (s : trace_state) : trace_state :=
  match s with
  | TsBottom => TsBottom
  | TsTop => TsTop
  | TsGraph r =>
      TsGraph (mk_trace_record (tr_start r) (tr_current r) (tr_next_id r)
                 flag (tr_globals r) (tr_main_formals r))
  end.

Definition traces_start_call
  (is_def : bool) (kf ki : Z) (args : list call_arg) (ret : option Z)
  (_is_recursive : bool) (s : trace_state) : trace_state :=
  if is_def then
    let s1 := traces_add_event (EvMsg msg_start_call) s in
    let formals := map (fun '(f, _, _) => f) args in
    let s2 := traces_add_event (EvEnterScope kf formals) s1 in
    fold_arg_assigns ki args s2
  else
    let s1 :=
      match ret with
      | Some v => traces_add_event (EvEnterScope kf [v]) s
      | None => s
      end in
    let exps := map (fun '(_, _, ex) => ex) args in
    let s2 := traces_add_event (EvCallDeclared kf exps ret) s1 in
    set_call_declared true s2.

Definition traces_finalize_call
  (_kf : Z) (_is_recursive : bool) (_pre post : trace_state) : trace_state :=
  match post with
  | TsBottom => TsBottom
  | TsTop => TsTop
  | TsGraph r =>
      if tr_call_declared r then
        set_call_declared false (TsGraph r)
      else
        traces_add_event (EvMsg msg_finalize_call) (TsGraph r)
  end.

Theorem traces_start_call_def_sound : forall kf ki args ret is_rec s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_start_call true kf ki args ret is_rec s)
    (tr ++ start_call_def_events ki kf args).
Proof.
  intros kf ki args ret is_rec s tr Hdecl Hg.
  unfold traces_start_call, start_call_def_events.
  rewrite app_assoc.
  replace (tr ++ [EvMsg msg_start_call; EvEnterScope kf (map (fun '(f, _, _) => f) args)])
    with ((tr ++ [EvMsg msg_start_call]) ++ [EvEnterScope kf (map (fun '(f, _, _) => f) args)])
    by (rewrite <- app_assoc; reflexivity).
  apply fold_arg_assigns_sound.
  - rewrite !traces_add_event_preserves_declared. exact Hdecl.
  - apply traces_add_event_sound.
    + rewrite traces_add_event_preserves_declared. exact Hdecl.
    + apply traces_add_event_sound; assumption.
Qed.

Theorem traces_start_call_decl_sound : forall kf ki args ret is_rec s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_start_call false kf ki args ret is_rec s)
    (tr ++ start_call_decl_events kf args ret).
Proof.
  intros kf ki args ret is_rec s tr Hdecl Hg.
  unfold traces_start_call, start_call_decl_events.
  assert (Hset : forall st t, gamma_trace st t -> gamma_trace (set_call_declared true st) t).
  { intros [|r|] t Ht; simpl in *; exact Ht. }
  apply Hset.
  destruct ret as [v|].
  - rewrite app_assoc.
    apply traces_add_event_sound.
    + rewrite traces_add_event_preserves_declared. exact Hdecl.
    + apply traces_add_event_sound; assumption.
  - simpl. apply traces_add_event_sound; assumption.
Qed.

Theorem traces_finalize_call_def_sound : forall kf is_rec pre post tr,
  is_declared_call post = false ->
  gamma_trace post tr ->
  gamma_trace (traces_finalize_call kf is_rec pre post) (tr ++ [EvMsg msg_finalize_call]).
Proof.
  intros kf is_rec pre [|r|] tr Hdecl Hg; try contradiction; try exact I.
  unfold traces_finalize_call. simpl in Hdecl. rewrite Hdecl.
  apply traces_add_event_sound; assumption.
Qed.

Theorem traces_finalize_call_decl_sound : forall kf is_rec pre post tr,
  is_declared_call post = true ->
  gamma_trace post tr ->
  gamma_trace (traces_finalize_call kf is_rec pre post) tr.
Proof.
  intros kf is_rec pre [|r|] tr Hdecl Hg; simpl in *; try discriminate.
  rewrite Hdecl. simpl. exact Hg.
Qed.

(* -------------------------------------------------------------------------- *)
(* 5. Loop lifecycle: enter_loop, incr_loop_counter, leave_loop               *)
(* -------------------------------------------------------------------------- *)

Definition traces_enter_loop (unroll_mode : bool) (sid : Z) (s : trace_state)
  : trace_state :=
  match traces_add_event (EvMsg msg_enter_loop) s with
  | TsBottom => TsBottom
  | TsTop => TsTop
  | TsGraph r =>
      if unroll_mode then
        TsGraph (mk_trace_record (tr_start r)
                   (LUnrollLoop sid (tr_current r))
                   (tr_next_id r)
                   (tr_call_declared r)
                   (tr_globals r)
                   (tr_main_formals r))
      else
        TsGraph (add_loop_to_record sid r (tr_current r))
  end.

Definition traces_incr_loop_counter (sid : Z) (s : trace_state) : trace_state :=
  match s with
  | TsBottom => TsBottom
  | TsTop => TsTop
  | TsGraph r =>
      match tr_current r with
      | LBase _ _ => TsTop
      | LUnrollLoop _ _ => TsGraph r
      | LOpenLoop sid' s_node last c g outer =>
          if negb (Z.eqb sid sid') then TsTop
          else
            let g_closed := graph_add_edge c TrEps s_node g in
            let last' := graph_join last g_closed in
            let l' := LOpenLoop sid' s_node last' s_node graph_empty outer in
            TsGraph (mk_trace_record (tr_start r) l' (tr_next_id r)
                       (tr_call_declared r) (tr_globals r) (tr_main_formals r))
      end
  end.

Definition traces_leave_loop (sid : Z) (s : trace_state) : trace_state :=
  match s with
  | TsBottom => TsBottom
  | TsTop => TsTop
  | TsGraph r =>
      match tr_current r with
      | LBase _ _ => TsTop
      | LUnrollLoop sid' outer =>
          if negb (Z.eqb sid sid') then TsTop
          else
            let popped :=
              TsGraph (mk_trace_record (tr_start r) outer (tr_next_id r)
                         (tr_call_declared r) (tr_globals r) (tr_main_formals r)) in
            traces_add_event (EvMsg msg_leave_loop) popped
      | LOpenLoop sid' s_node last c g outer =>
          if negb (Z.eqb sid sid') then TsTop
          else
            let '(l1, nxt1) :=
              if graph_is_empty last then (outer, tr_next_id r)
              else loops_add_trans (tr_next_id r) (TrLoop sid' s_node last) outer in
            let '(l2, nxt2) := loops_append_subgraph nxt1 s_node c g l1 in
            let closed :=
              TsGraph (mk_trace_record (tr_start r) l2 nxt2
                         (tr_call_declared r) (tr_globals r) (tr_main_formals r)) in
            traces_add_event (EvMsg msg_leave_loop) closed
      end
  end.

Theorem traces_enter_loop_sound : forall unroll_mode sid s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_enter_loop unroll_mode sid s) (tr ++ [EvMsg msg_enter_loop]).
Proof.
  intros unroll_mode sid s tr Hdecl Hg.
  unfold traces_enter_loop.
  pose proof (traces_add_event_sound (EvMsg msg_enter_loop) s tr Hdecl Hg) as Hadd.
  destruct (traces_add_event (EvMsg msg_enter_loop) s) as [|r|]; simpl in *;
    try contradiction; try exact I.
  destruct unroll_mode; simpl.
  - exact Hadd.
  - exists (tr ++ [EvMsg msg_enter_loop]), [], []. repeat split.
    + rewrite app_nil_r. reflexivity.
    + exact Hadd.
    + apply GP_Refl.
    + apply GP_Refl.
Qed.

Theorem traces_incr_loop_counter_sound : forall sid s tr,
  gamma_trace s tr ->
  gamma_trace (traces_incr_loop_counter sid s) tr.
Proof.
  intros sid [|r|] tr Hg; simpl in *; try contradiction; try exact I.
  destruct (tr_current r) as [c g | sid' s_node last c g outer | sid' outer] eqn:Hc;
    simpl in *; try exact I.
  - destruct (negb (Z.eqb sid sid')); [exact I|].
    simpl.
    destruct Hg as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
    exists tr_out, (tr_loop ++ tr_cur), []. repeat split.
    + rewrite Heq, app_nil_r, app_assoc. reflexivity.
    + exact Hout.
    + eapply graph_path_app.
      * apply graph_path_join_l. exact Hlp.
      * apply graph_path_join_r.
        rewrite <- (app_nil_r tr_cur).
        eapply graph_path_app.
        -- apply graph_path_add_edge. exact Hcur.
        -- eapply GP_StepEps; [apply graph_add_edge_In; left; reflexivity | apply GP_Refl].
    + apply GP_Refl.
  - rewrite Hc. simpl. exact Hg.
Qed.

Theorem traces_leave_loop_sound : forall sid s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_leave_loop sid s) (tr ++ [EvMsg msg_leave_loop]).
Proof.
  intros sid [|r|] tr Hdecl Hg; try contradiction; try exact I.
  unfold traces_leave_loop. simpl in Hdecl, Hg.
  destruct (tr_current r) as [c g | sid' s_node last c g outer | sid' outer] eqn:Hc;
    try exact I.
  - destruct (negb (Z.eqb sid sid')); [exact I|].
    simpl in Hg.
    destruct Hg as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
    assert (Hl1 : exists l1 nxt1,
      (if graph_is_empty last then (outer, tr_next_id r)
       else loops_add_trans (tr_next_id r) (TrLoop sid' s_node last) outer) = (l1, nxt1) /\
      gamma_loops (tr_start r) l1 (tr_out ++ tr_loop)).
    { destruct last as [|e0 rest] eqn:Hlast; simpl.
      - apply graph_path_empty_inv in Hlp as [_ Htl]. subst tr_loop.
        exists outer, (tr_next_id r). split; [reflexivity | rewrite app_nil_r; exact Hout].
      - destruct (loops_add_trans (tr_next_id r) (TrLoop sid' s_node (e0 :: rest)) outer)
          as [l1 nxt1] eqn:Hadd.
        exists l1, nxt1. split; [reflexivity|].
        eapply loops_add_loop_trans_sound; [exact Hadd | exact Hout | exact Hlp]. }
    destruct Hl1 as [l1 [nxt1 [Heql1 Hgl1]]].
    rewrite Heql1.
    destruct (loops_append_subgraph nxt1 s_node c g l1) as [l2 nxt2] eqn:Happ.
    apply traces_add_event_sound; [simpl; exact Hdecl|].
    simpl. rewrite Heq, app_assoc.
    eapply loops_append_subgraph_sound; [exact Happ | exact Hgl1 | exact Hcur].
  - destruct (negb (Z.eqb sid sid')); [exact I|].
    apply traces_add_event_sound; [simpl; exact Hdecl | simpl in *; exact Hg].
Qed.

(* -------------------------------------------------------------------------- *)
(* 6. Mem_exec hooks: relate, filter, reuse, overwrite                        *)
(* -------------------------------------------------------------------------- *)

Definition traces_relate (_bases : ModelTypes.base_set) (_s : trace_state)
  : ModelTypes.base_set := CvalTypes.BSFin [].

Definition traces_filter (_bases : ModelTypes.base_set) (s : trace_state)
  : trace_state := s.

Definition traces_reuse (_bases : ModelTypes.base_set)
  (current_input previous_output : trace_state) : trace_state :=
  match current_input, previous_output with
  | TsBottom, _ => TsBottom
  | TsTop, _ => TsTop
  | _, TsBottom => TsBottom
  | _, TsTop => TsTop
  | TsGraph _, TsGraph _ => previous_output
  end.

Definition traces_overwrite (_bases : ModelTypes.base_set)
  (on_state _by_state : trace_state) : trace_state := on_state.

Theorem traces_relate_empty : forall bases s b,
  ~ ModelTypes.bs_mem b (traces_relate bases s).
Proof.
  intros bases s b H. simpl in H. exact H.
Qed.

Theorem traces_filter_sound : forall bases s tr,
  gamma_trace s tr <-> gamma_trace (traces_filter bases s) tr.
Proof.
  intros. split; intro H; exact H.
Qed.

Theorem traces_reuse_sound :
  forall bases cur_in prev_in prev_out (F : trace_state -> trace_state) tr,
    traces_filter bases cur_in = traces_filter bases prev_in ->
    prev_out = F prev_in ->
    (F TsTop = TsTop) ->
    (F TsBottom = TsBottom) ->
    gamma_trace (F cur_in) tr ->
    gamma_trace (traces_reuse bases cur_in prev_out) tr.
Proof.
  intros bases cur_in prev_in prev_out F tr Hfilt Hprev Htop Hbot Hg.
  unfold traces_filter in Hfilt. subst cur_in prev_out.
  destruct prev_in as [|r|]; simpl in *.
  - rewrite Hbot in Hg. exact Hg.
  - destruct (F (TsGraph r)); simpl in *; exact Hg.
  - rewrite Htop in Hg. exact I.
Qed.

(* -------------------------------------------------------------------------- *)
(* 6b. Invariant preservation for is_declared_call = false                    *)
(* -------------------------------------------------------------------------- *)

Theorem traces_join_preserves_declared : forall s1 s2,
  is_declared_call s1 = false ->
  is_declared_call s2 = false ->
  is_declared_call (traces_join s1 s2) = false.
Proof.
  intros [|r1|] [|r2|] H1 H2; simpl in *; try reflexivity; try exact H1; try exact H2.
  destruct (Z.eqb (tr_start r1) (tr_start r2) &&
            loops_is_included (tr_current r1) (tr_current r2)); [exact H2|].
  destruct (Z.eqb (tr_start r2) (tr_start r1) &&
            loops_is_included (tr_current r2) (tr_current r1)); [exact H1|].
  destruct (negb (Z.eqb (tr_start r1) (tr_start r2))); [reflexivity|].
  destruct (negb (Bool.eqb (tr_call_declared r1) (tr_call_declared r2))); [reflexivity|].
  destruct (loops_join (Z.max (tr_next_id r1) (tr_next_id r2))
              (tr_current r1) (tr_current r2)) as [[l' nxt']|]; [simpl; exact H1 | reflexivity].
Qed.

Theorem traces_widen_preserves_declared : forall m sid s1 s2,
  is_declared_call s1 = false ->
  is_declared_call s2 = false ->
  is_declared_call (traces_widen m sid s1 s2) = false.
Proof.
  intros m sid s1 s2 H1 H2.
  unfold traces_widen.
  pose proof (traces_join_preserves_declared s1 s2 H1 H2) as Hj.
  destruct (negb m); [exact Hj|].
  destruct (traces_join s1 s2) as [|r|]; simpl in *; try reflexivity.
  destruct (tr_current r); try reflexivity.
  - destruct (Z.eqb sid sid0); [simpl; exact Hj | reflexivity].
  - destruct (Z.eqb sid sid0); [simpl; exact Hj | reflexivity].
Qed.

Theorem traces_enter_scope_preserves_declared : forall kind vars s,
  is_declared_call s = false ->
  is_declared_call (traces_enter_scope kind vars s) = false.
Proof.
  intros kind vars [|r|] H; try reflexivity.
  destruct kind as [| kf [|] | kf | kf]; unfold traces_enter_scope;
    try (simpl in *; exact H);
    rewrite traces_add_event_preserves_declared; exact H.
Qed.

Theorem traces_start_call_def_preserves_declared : forall kf ki args ret is_rec s,
  is_declared_call s = false ->
  is_declared_call (traces_start_call true kf ki args ret is_rec s) = false.
Proof.
  intros kf ki args ret is_rec s H.
  unfold traces_start_call.
  assert (Hfold : forall l st,
    is_declared_call st = false -> is_declared_call (fold_arg_assigns ki l st) = false).
  { induction l as [|[[f ty] ex] rest IH]; intros st Hst; simpl; [exact Hst|].
    apply IH. unfold traces_assign. rewrite traces_add_event_preserves_declared. exact Hst. }
  apply Hfold. rewrite !traces_add_event_preserves_declared. exact H.
Qed.

Theorem traces_finalize_call_preserves_declared : forall kf is_rec pre post,
  is_declared_call (traces_finalize_call kf is_rec pre post) = false.
Proof.
  intros kf is_rec pre [|r|]; try reflexivity.
  unfold traces_finalize_call.
  destruct (tr_call_declared r) eqn:Hd; [reflexivity|].
  rewrite traces_add_event_preserves_declared. simpl. exact Hd.
Qed.

Theorem traces_enter_loop_preserves_declared : forall m sid s,
  is_declared_call s = false ->
  is_declared_call (traces_enter_loop m sid s) = false.
Proof.
  intros m sid s H. unfold traces_enter_loop.
  pose proof (traces_add_event_preserves_declared (EvMsg msg_enter_loop) s) as He.
  rewrite H in He.
  destruct (traces_add_event (EvMsg msg_enter_loop) s) as [|r|]; simpl in *; try reflexivity.
  destruct m; simpl; exact He.
Qed.

Theorem traces_incr_loop_counter_preserves_declared : forall sid s,
  is_declared_call s = false ->
  is_declared_call (traces_incr_loop_counter sid s) = false.
Proof.
  intros sid [|r|] H; simpl in *; try reflexivity.
  destruct (tr_current r); simpl; try reflexivity; try exact H.
  destruct (negb (Z.eqb sid sid0)); simpl; [reflexivity | exact H].
Qed.

Theorem traces_leave_loop_preserves_declared : forall sid s,
  is_declared_call s = false ->
  is_declared_call (traces_leave_loop sid s) = false.
Proof.
  intros sid [|r|] H; try reflexivity.
  unfold traces_leave_loop. simpl in H.
  destruct (tr_current r) as [c g | sid' s_node last c g outer | sid' outer];
    try reflexivity.
  - destruct (negb (Z.eqb sid sid')); [reflexivity|].
    destruct (if graph_is_empty last then (outer, tr_next_id r)
              else loops_add_trans (tr_next_id r) (TrLoop sid' s_node last) outer) as [l1 nxt1].
    destruct (loops_append_subgraph nxt1 s_node c g l1) as [l2 nxt2].
    rewrite traces_add_event_preserves_declared. simpl. exact H.
  - destruct (negb (Z.eqb sid sid')); [reflexivity|].
    rewrite traces_add_event_preserves_declared. simpl. exact H.
Qed.

(* -------------------------------------------------------------------------- *)
(* 7. Faithful _upstream defect models (traces_domain.ml)                     *)
(* -------------------------------------------------------------------------- *)

(* Upstream epsilon_path (traces_domain.ml:278-290):
   1) Guards recursion with [u <=? v], breaking when a reused node has dst < src.
   2) Treats ANY [EvMsg _] transition (start_call, logic_assign, etc.) as epsilon. *)
Fixpoint graph_epsilon_path_upstream_aux (fuel : nat) (u v : node) (g : graph) : bool :=
  if Z.eqb u v then true
  else
    match fuel with
    | O => false
    | S fuel' =>
        if Z.leb u v then
          existsb
            (fun e =>
               match e with
               | (src, TrEps, dst) =>
                   Z.eqb src u && graph_epsilon_path_upstream_aux fuel' dst v g
               | (src, TrEvent (EvMsg _), dst) =>
                   Z.eqb src u && graph_epsilon_path_upstream_aux fuel' dst v g
               | _ => false
               end)
            g
        else false
    end.

Definition graph_epsilon_path_upstream (u v : node) (g : graph) : bool :=
  graph_epsilon_path_upstream_aux (S (List.length g)) u v g.

(* Upstream Loops.is_included (traces_domain.ml:352-377):
   1) Base(c1, g1) <= Base(c2, g2) checks ONLY epsilon_path c1 c2 g2, ignoring g1!
   2) OpenLoop checks g1 <= last2 U g2 (mixing completed & current iteration).
   3) UnrollLoop <= OpenLoop ignores epsilon_path s2 c2 g2. *)
Fixpoint loops_is_included_upstream (l1 l2 : loops) : bool :=
  match l1, l2 with
  | LBase c1 _, LBase c2 g2 =>
      graph_epsilon_path_upstream c1 c2 g2
  | LOpenLoop sid1 s1 last1 c1 g1 o1, LOpenLoop sid2 s2 last2 c2 g2 o2 =>
      let g2' := graph_join last2 g2 in
      Z.eqb sid1 sid2 && Z.eqb s1 s2 &&
      loops_is_included_upstream o1 o2 &&
      graph_is_included last1 last2 &&
      graph_is_included g1 g2' &&
      graph_epsilon_path_upstream c1 c2 g2'
  | LUnrollLoop sid1 o1, LUnrollLoop sid2 o2 =>
      Z.eqb sid1 sid2 && loops_is_included_upstream o1 o2
  | LUnrollLoop sid1 o1, LOpenLoop sid2 _ _ _ _ o2 =>
      Z.eqb sid1 sid2 && loops_is_included_upstream o1 o2
  | _, _ => false
  end.

(* Upstream represents top as sentinel record Base(node_dumb=-1, empty) and
   Traces.is_included (lines 674-681) does NOT check for top! *)
Definition traces_top_sentinel_loops : loops := LBase node_dumb graph_empty.

Definition loops_of_state_upstream (s : trace_state) : node * loops :=
  match s with
  | TsTop => (node_start, traces_top_sentinel_loops)
  | TsGraph r => (tr_start r, tr_current r)
  | TsBottom => (node_dumb, traces_top_sentinel_loops)
  end.

Definition traces_is_included_upstream (s1 s2 : trace_state) : bool :=
  match s1, s2 with
  | TsBottom, _ => true
  | _, TsBottom => false
  | _, _ =>
      let '(st1, l1) := loops_of_state_upstream s1 in
      let '(st2, l2) := loops_of_state_upstream s2 in
      Z.eqb st1 st2 && loops_is_included_upstream l1 l2
  end.

(* Upstream join_loops (traces_domain.ml:471-509):
   1) OpenLoop with s1 <> s2 drops s2's loop ("take arbitrarily one of them")!
   2) OpenLoop + UnrollLoop keeps OpenLoop without joining s1 and c1! *)
Fixpoint loops_join_upstream (nxt : node) (l1 l2 : loops) : option (loops * node) :=
  match l1, l2 with
  | LBase c1 g1, LBase c2 g2 =>
      let g := graph_join g1 g2 in
      let '(n, g', nxt') := join_path nxt g c1 c2 in
      Some (LBase n g', nxt')
  | LOpenLoop sid1 s1 last1 c1 g1 o1, LOpenLoop sid2 s2 last2 c2 g2 o2 =>
      if negb (Z.eqb sid1 sid2) then None
      else if negb (Z.eqb s1 s2) then
        match loops_join_upstream nxt o1 o2 with
        | None => None
        | Some (o', nxt1) => Some (LOpenLoop sid1 s1 last1 c1 g1 o', nxt1)
        end
      else
        match loops_join_upstream nxt o1 o2 with
        | None => None
        | Some (o', nxt1) =>
            let last' := graph_join last1 last2 in
            let g := graph_join g1 g2 in
            let '(c', g', nxt2) := join_path nxt1 g c1 c2 in
            Some (LOpenLoop sid1 s1 last' c' g' o', nxt2)
        end
  | LUnrollLoop sid1 o1, LUnrollLoop sid2 o2 =>
      if negb (Z.eqb sid1 sid2) then None
      else
        match loops_join_upstream nxt o1 o2 with
        | None => None
        | Some (o', nxt1) => Some (LUnrollLoop sid1 o', nxt1)
        end
  | LOpenLoop sid1 s1 last1 c1 g1 o1, LUnrollLoop sid2 o2 =>
      if negb (Z.eqb sid1 sid2) then None
      else
        match loops_join_upstream nxt o1 o2 with
        | None => None
        | Some (o', nxt1) => Some (LOpenLoop sid1 s1 last1 c1 g1 o', nxt1)
        end
  | LUnrollLoop sid1 o1, LOpenLoop sid2 s2 last2 c2 g2 o2 =>
      if negb (Z.eqb sid1 sid2) then None
      else
        match loops_join_upstream nxt o1 o2 with
        | None => None
        | Some (o', nxt1) => Some (LOpenLoop sid2 s2 last2 c2 g2 o', nxt1)
        end
  | _, _ => None
  end.

(* Upstream Traces.join (traces_domain.ml:689-708):
   Returns [None] to model fatal abort / [assert false]. *)
Definition traces_join_upstream (s1 s2 : trace_state) : option trace_state :=
  match s1, s2 with
  | TsBottom, s => Some s
  | s, TsBottom => Some s
  | TsTop, _ => Some TsTop
  | _, TsTop => Some TsTop
  | TsGraph r1, TsGraph r2 =>
      if negb (Bool.eqb (tr_call_declared r1) (tr_call_declared r2)) then None
      else if traces_is_included_upstream s1 s2 then Some s2
      else if traces_is_included_upstream s2 s1 then Some s1
      else if negb (Z.eqb (tr_start r1) (tr_start r2)) ||
              negb (zlist_eqb (tr_globals r1) (tr_globals r2)) ||
              negb (zlist_eqb (tr_main_formals r1) (tr_main_formals r2)) then None
      else
        let nxt := Z.max (tr_next_id r1) (tr_next_id r2) in
        match loops_join_upstream nxt (tr_current r1) (tr_current r2) with
        | None => Some TsTop
        | Some (l', nxt') =>
            Some (TsGraph (mk_trace_record
                             (tr_start r1) l' nxt'
                             (tr_call_declared r1)
                             (tr_globals r1)
                             (tr_main_formals r1)))
        end
  end.

(* Upstream Traces.widen (traces_domain.ml:726-768):
   Ignores c1; crashes (None = assert false) on Base (incl. Top) or mismatched stmt. *)
Definition traces_widen_upstream (unroll_mode : bool) (sid : Z) (_s1 s2 : trace_state)
  : option trace_state :=
  if negb unroll_mode then Some s2
  else
    match s2 with
    | TsBottom => Some TsBottom
    | TsTop => None
    | TsGraph r =>
        match tr_current r with
        | LBase _ _ => None
        | LOpenLoop sid' _ _ _ _ _ =>
            if Z.eqb sid sid' then Some (TsGraph r) else None
        | LUnrollLoop sid' outer =>
            if Z.eqb sid sid' then Some (TsGraph (add_loop_to_record sid r outer))
            else None
        end
    end.

(* Upstream Traces.narrow (traces_domain.ml:770): returns c2 unconditionally. *)
Definition traces_narrow_upstream (_s1 s2 : trace_state) : trace_state := s2.

(* Upstream incr_loop_counter (traces_domain.ml:1217-1234):
   1) Crashes (None = assert false) on Base / Top.
   2) Omits back-edge (c, TrEps, s_node) when merging g into last! *)
Definition traces_incr_loop_counter_upstream (s : trace_state) : option trace_state :=
  match s with
  | TsBottom => Some TsBottom
  | TsTop => None
  | TsGraph r =>
      match tr_current r with
      | LBase _ _ => None
      | LUnrollLoop _ _ => Some (TsGraph r)
      | LOpenLoop sid' s_node last _c g outer =>
          let last' := graph_join last g in
          let l' := LOpenLoop sid' s_node last' s_node graph_empty outer in
          Some (TsGraph (mk_trace_record (tr_start r) l' (tr_next_id r)
                           (tr_call_declared r) (tr_globals r) (tr_main_formals r)))
      end
  end.

(* Upstream leave_loop + copy_edges (traces_domain.ml:646-672, 1236-1255):
   1) Crashes (None = assert false) on Base / Top or mismatched stmt.
   2) copy_edges never adds starting node [s_node] to [cache], so when
      [old_current_node = s_node] (and no edge loops back to [s_node]),
      [Node.Hashtbl.find cache old_current_node] raises [Not_found] (None)! *)
Definition has_edge_to (target : node) (g : graph) : bool :=
  existsb (fun e => Z.eqb (snd e) target) g.

Definition traces_leave_loop_upstream (sid : Z) (s : trace_state) : option trace_state :=
  match s with
  | TsBottom => Some TsBottom
  | TsTop => None
  | TsGraph r =>
      match tr_current r with
      | LBase _ _ => None
      | LUnrollLoop _sid' outer =>
          Some (TsGraph (mk_trace_record (tr_start r) outer (tr_next_id r)
                           (tr_call_declared r) (tr_globals r) (tr_main_formals r)))
      | LOpenLoop sid' s_node last c g outer =>
          if negb (Z.eqb sid sid') then None
          else if Z.eqb c s_node && negb (has_edge_to s_node g) then None
          else
            let '(l1, nxt1) :=
              if graph_is_empty last then (outer, tr_next_id r)
              else loops_add_trans (tr_next_id r) (TrLoop sid' s_node last) outer in
            let '(l2, nxt2) := loops_append_subgraph nxt1 s_node c g l1 in
            let closed :=
              TsGraph (mk_trace_record (tr_start r) l2 nxt2
                         (tr_call_declared r) (tr_globals r) (tr_main_formals r)) in
            Some (traces_add_event (EvMsg msg_leave_loop) closed)
      end
  end.

(* Upstream enter_loop on Top (traces_domain.ml:1210-1215):
   wraps sentinel Base(-1, empty) in OpenLoop/UnrollLoop, losing Top status! *)
Definition traces_enter_loop_upstream (unroll_mode : bool) (sid : Z) (s : trace_state)
  : trace_state :=
  match s with
  | TsBottom => TsBottom
  | TsTop =>
      let r_sent := mk_trace_record node_start traces_top_sentinel_loops 1 false [] [] in
      if unroll_mode then
        TsGraph (mk_trace_record node_start
                   (LUnrollLoop sid traces_top_sentinel_loops) 1 false [] [])
      else
        TsGraph (add_loop_to_record sid r_sent traces_top_sentinel_loops)
  | TsGraph _ => traces_enter_loop unroll_mode sid s
  end.

(* Upstream Mem_exec reuse (domain_builder.ml:80): blindly returns previous_output. *)
Definition traces_reuse_upstream (_bases : ModelTypes.base_set) (_cur_in prev_out : trace_state)
  : trace_state := prev_out.

(* -------------------------------------------------------------------------- *)
(* 8. Extended verified fixes and upstream models for GH #76, #77, #80, etc.  *)
(* -------------------------------------------------------------------------- *)

(* 8a. Loop nesting depth bound for recursive -eva-traces-unify-loop (GH #76) *)
Fixpoint transition_loop_depth (t : transition) : nat :=
  match t with
  | TrEvent _ => 0%nat
  | TrEps => 0%nat
  | TrLoop _ _ body =>
      S ((fix graph_depth (l : list (node * transition * node)) : nat :=
            match l with
            | [] => 0%nat
            | (_, tr, _) :: rest =>
                Nat.max (transition_loop_depth tr) (graph_depth rest)
            end) body)
  end.

Fixpoint graph_loop_depth (g : graph) : nat :=
  match g with
  | [] => 0%nat
  | (_, tr, _) :: rest => Nat.max (transition_loop_depth tr) (graph_loop_depth rest)
  end.

Fixpoint loops_loop_depth (ls : loops) : nat :=
  match ls with
  | LBase _ g => graph_loop_depth g
  | LOpenLoop _ _ last _ g outer =>
      Nat.max (Nat.max (graph_loop_depth last) (graph_loop_depth g))
        (loops_loop_depth outer)
  | LUnrollLoop _ outer => loops_loop_depth outer
  end.

Definition state_loop_depth (s : trace_state) : nat :=
  match s with
  | TsBottom => 0%nat
  | TsTop => 0%nat
  | TsGraph r => loops_loop_depth (tr_current r)
  end.

(* Fixed bounded widening: widens to TsTop once nested loop depth exceeds max_depth. *)
Definition traces_widen_bounded (max_depth : nat) (unroll_mode : bool) (sid : Z)
  (s1 s2 : trace_state) : trace_state :=
  let s := traces_widen unroll_mode sid s1 s2 in
  if Nat.ltb max_depth (state_loop_depth s) then TsTop else s.

Theorem traces_widen_bounded_sound_l : forall max_d m sid s1 s2 tr,
  gamma_trace s1 tr ->
  gamma_trace (traces_widen_bounded max_d m sid s1 s2) tr.
Proof.
  intros max_d m sid s1 s2 tr Hg. unfold traces_widen_bounded.
  destruct (Nat.ltb max_d (state_loop_depth (traces_widen m sid s1 s2)));
    [exact I | apply traces_widen_sound_l; exact Hg].
Qed.

Theorem traces_widen_bounded_sound_r : forall max_d m sid s1 s2 tr,
  gamma_trace s2 tr ->
  gamma_trace (traces_widen_bounded max_d m sid s1 s2) tr.
Proof.
  intros max_d m sid s1 s2 tr Hg. unfold traces_widen_bounded.
  destruct (Nat.ltb max_d (state_loop_depth (traces_widen m sid s1 s2)));
    [exact I | apply traces_widen_sound_r; exact Hg].
Qed.

Theorem traces_widen_bounded_depth : forall max_d m sid s1 s2,
  (state_loop_depth (traces_widen_bounded max_d m sid s1 s2) <= max_d)%nat.
Proof.
  intros max_d m sid s1 s2. unfold traces_widen_bounded.
  destruct (Nat.ltb max_d (state_loop_depth (traces_widen m sid s1 s2))) eqn:Hlt.
  - simpl. lia.
  - apply Nat.ltb_ge in Hlt. exact Hlt.
Qed.

(* Upstream unify-loop widen (traces_domain.ml:757-768,1223-1229):
   embeds previous loop body without depth bound or widening of [last]. *)
Definition traces_widen_unify_upstream (sid : Z) (_s1 s2 : trace_state) : trace_state :=
  match s2 with
  | TsGraph r =>
      match tr_current r with
      | LOpenLoop sid' s_node last c g outer =>
          if Z.eqb sid sid' then
            let nested := graph_add_edge s_node (TrLoop sid' s_node last) (s_node + 1) last in
            TsGraph (mk_trace_record (tr_start r)
                       (LOpenLoop sid' s_node nested c g outer)
                       (tr_next_id r) (tr_call_declared r)
                       (tr_globals r) (tr_main_formals r))
          else s2
      | _ => s2
      end
  | _ => s2
  end.

(* 8b. Recursive call argument evaluation before EnterScope shadowing (GH #77) *)
Definition start_call_safe_def_events (ki kf : Z) (args : list call_arg) : concrete_trace :=
  [EvMsg msg_start_call] ++
  map (fun '(f, ty, ex) => EvAssign ki f ty ex) args ++
  [EvEnterScope kf (map (fun '(f, _, _) => f) args)].

Definition traces_start_call_safe
  (is_def : bool) (kf ki : Z) (args : list call_arg) (ret : option Z)
  (use_spec_fallback : bool) (s : trace_state) : trace_state :=
  if is_def && negb use_spec_fallback then
    let s1 := traces_add_event (EvMsg msg_start_call) s in
    let s2 := fold_arg_assigns ki args s1 in
    let formals := map (fun '(f, _, _) => f) args in
    traces_add_event (EvEnterScope kf formals) s2
  else
    traces_start_call false kf ki args ret true s.

Theorem traces_start_call_safe_def_sound : forall kf ki args ret s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_start_call_safe true kf ki args ret false s)
    (tr ++ start_call_safe_def_events ki kf args).
Proof.
  intros kf ki args ret s tr Hdecl Hg.
  unfold traces_start_call_safe, start_call_safe_def_events.
  assert (Hfold_decl : forall l st,
    is_declared_call st = false -> is_declared_call (fold_arg_assigns ki l st) = false).
  { induction l as [|[[f ty] ex] rest IH]; intros st Hst; simpl; [exact Hst|].
    apply IH. unfold traces_assign. rewrite traces_add_event_preserves_declared. exact Hst. }
  rewrite !app_assoc. simpl (true && negb false).
  apply traces_add_event_sound.
  - apply Hfold_decl. rewrite traces_add_event_preserves_declared. exact Hdecl.
  - apply fold_arg_assigns_sound.
    + rewrite traces_add_event_preserves_declared. exact Hdecl.
    + apply traces_add_event_sound; assumption.
Qed.

Theorem traces_start_call_safe_spec_fallback_sound : forall is_def kf ki args ret s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_start_call_safe is_def kf ki args ret true s)
    (tr ++ start_call_decl_events kf args ret).
Proof.
  intros is_def kf ki args ret s tr Hdecl Hg.
  unfold traces_start_call_safe. rewrite andb_false_r.
  apply traces_start_call_decl_sound; assumption.
Qed.

(* Upstream start_call (traces_domain.ml:1140-1154):
   ignores recursive spec fallback and emits EnterScope before Assign,
   shadowing caller formals on recursive calls. *)
Definition traces_start_call_upstream
  (is_def : bool) (kf ki : Z) (args : list call_arg) (ret : option Z)
  (_use_spec_fallback : bool) (s : trace_state) : trace_state :=
  traces_start_call is_def kf ki args ret false s.

(* 8c. Safe post_analysis export (GH #80: Bottom/Top/open-loop fatal crash) *)
Inductive post_analysis_result : Type :=
| PaOk (g : graph)
| PaSkipped
| PaFatalCrash.

Definition traces_post_analysis (want_export : bool) (s : trace_state)
  : post_analysis_result :=
  if negb want_export then PaSkipped
  else
    match s with
    | TsBottom => PaSkipped
    | TsTop => PaSkipped
    | TsGraph r =>
        match tr_current r with
        | LBase _ g => PaOk g
        | _ => PaSkipped
        end
    end.

Definition traces_post_analysis_upstream (want_export : bool) (s : trace_state)
  : post_analysis_result :=
  if negb want_export then PaSkipped
  else
    match s with
    | TsBottom => PaFatalCrash
    | TsTop => PaFatalCrash
    | TsGraph r =>
        match tr_current r with
        | LBase _ g => PaOk g
        | _ => PaFatalCrash
        end
    end.

Theorem traces_post_analysis_no_crash : forall want_export s,
  traces_post_analysis want_export s <> PaFatalCrash.
Proof.
  intros [|] [|r|]; unfold traces_post_analysis; simpl; try discriminate.
  destruct (tr_current r); discriminate.
Qed.

(* 8d. Optional-stmt assume (traces_domain.ml:1137 Option.get crash) *)
Definition traces_assume_opt (osid : option Z) (e : Z) (pos : bool) (s : trace_state)
  : trace_state :=
  match osid with
  | Some sid => traces_assume sid e pos s
  | None => traces_assume (-1) e pos s
  end.

Definition traces_assume_upstream (osid : option Z) (e : Z) (pos : bool) (s : trace_state)
  : option trace_state :=
  match osid with
  | Some sid => Some (traces_assume sid e pos s)
  | None => None
  end.

Theorem traces_assume_opt_sound : forall osid e pos s tr,
  is_declared_call s = false ->
  gamma_trace s tr ->
  gamma_trace (traces_assume_opt osid e pos s)
    (tr ++ [EvAssume (match osid with Some sid => sid | None => -1 end) e pos]).
Proof.
  intros [sid|] e pos s tr Hdecl Hg; simpl; apply traces_assume_sound; assumption.
Qed.

(* 8e. Sound overwrite joining concurrent interference traces (traces_domain.ml:1271) *)
Definition traces_overwrite_join (_bases : ModelTypes.base_set)
  (on_state by_state : trace_state) : trace_state :=
  traces_join on_state by_state.

Definition traces_overwrite_upstream (_bases : ModelTypes.base_set)
  (on_state _by_state : trace_state) : trace_state :=
  on_state.

Theorem traces_overwrite_join_sound_l : forall bases on_s by_s tr,
  gamma_trace on_s tr ->
  gamma_trace (traces_overwrite_join bases on_s by_s) tr.
Proof.
  intros bases on_s by_s tr Hg. apply traces_join_sound_l. exact Hg.
Qed.

Theorem traces_overwrite_join_sound_r : forall bases on_s by_s tr,
  gamma_trace by_s tr ->
  gamma_trace (traces_overwrite_join bases on_s by_s) tr.
Proof.
  intros bases on_s by_s tr Hg. apply traces_join_sound_r. exact Hg.
Qed.
