From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From SpecializedPluginsVerified Require Import SpBase.
Import ListNotations.
Open Scope Z_scope.

(** * SpAcslImporter: Verified external ACSL binding, merging, and loop unrolling.

    Covers Stage 46 defects SP-15..SP-17:
    - SP-15: -acsl-import-unroll-loop-conditions breaks [continue] inside
             [for] loops by routing [continue] past the increment statement.
    - SP-16: \at(x, Pre/Init) ignores label and TU scoping, capturing
             shadowing locals at Pre, formals at Init, and foreign-TU
             static globals at Init.
    - SP-17: Unhandled crashes on duplicate terminates/decreases clauses
             and leaked C statement labels in funspecs; non-termination on
             cyclic include directives; silent annotation drops on [call 0]
             and unmatched [indirect_call]. *)

(** ** Section 1: for-loop condition unrolling semantics (SP-15) *)

Inductive loop_stmt : Type :=
  | SSkip
  | SAssign (x : loc) (e : expr)
  | SSeq (s1 s2 : loop_stmt)
  | SIf (cond : expr) (st sf : loop_stmt)
  | SContinue
  | SBreak
  | SFor (init : loop_stmt) (cond : expr) (inc : loop_stmt) (body : loop_stmt)
  | SDoWhile (body : loop_stmt) (cond : expr).

Inductive exec_res : Type :=
  | RNormal (s : store)
  | RContinue (s : store)
  | RBreak (s : store)
  | ROutOfFuel.

Definition eval_pure (e : expr) (s : store) : Z :=
  eval_expr (fun _ => false) s s e.

Fixpoint eval_step
  (k_loop : loop_stmt -> store -> exec_res) (st : loop_stmt) (s : store)
  : exec_res :=
  match st with
  | SSkip => RNormal s
  | SAssign x e => RNormal (store_upd s x (eval_pure e s))
  | SContinue => RContinue s
  | SBreak => RBreak s
  | SSeq s1 s2 =>
      match eval_step k_loop s1 s with
      | RNormal s1' => eval_step k_loop s2 s1'
      | r => r
      end
  | SIf c st1 st2 =>
      if Z.eqb (eval_pure c s) 0 then eval_step k_loop st2 s
      else eval_step k_loop st1 s
  | SFor init c inc body =>
      match eval_step k_loop init s with
      | RNormal s1 =>
          if Z.eqb (eval_pure c s1) 0 then RNormal s1
          else
            match eval_step k_loop body s1 with
            | RNormal s2 | RContinue s2 =>
                match eval_step k_loop inc s2 with
                | RNormal s3 =>
                    if Z.eqb (eval_pure c s3) 0 then RNormal s3
                    else k_loop (SFor SSkip c inc body) s3
                | r => r
                end
            | RBreak s2 => RNormal s2
            | ROutOfFuel => ROutOfFuel
            end
      | r => r
      end
  | SDoWhile body c =>
      match eval_step k_loop body s with
      | RNormal s2 | RContinue s2 =>
          if Z.eqb (eval_pure c s2) 0 then RNormal s2
          else k_loop (SDoWhile body c) s2
      | RBreak s2 => RNormal s2
      | ROutOfFuel => ROutOfFuel
      end
  end.

Fixpoint eval_stmt (fuel : nat) (st : loop_stmt) (s : store) : exec_res :=
  match fuel with
  | O => ROutOfFuel
  | S fuel' => eval_step (eval_stmt fuel') st s
  end.

Fixpoint stmt_is_simple (st : loop_stmt) : bool :=
  match st with
  | SSkip => true
  | SAssign _ _ => true
  | SSeq s1 s2 => stmt_is_simple s1 && stmt_is_simple s2
  | SIf _ s1 s2 => stmt_is_simple s1 && stmt_is_simple s2
  | SContinue | SBreak | SFor _ _ _ _ | SDoWhile _ _ => false
  end.

Fixpoint stmt_inc_wf (st : loop_stmt) : bool :=
  match st with
  | SSkip | SAssign _ _ | SContinue | SBreak => true
  | SSeq s1 s2 => stmt_inc_wf s1 && stmt_inc_wf s2
  | SIf _ s1 s2 => stmt_inc_wf s1 && stmt_inc_wf s2
  | SFor init _ inc body =>
      stmt_inc_wf init && stmt_is_simple inc && stmt_inc_wf body
  | SDoWhile body _ => stmt_inc_wf body
  end.

(** Place [inc] on every unnested [continue] path of [body]. *)
Fixpoint rewrite_continue (inc : loop_stmt) (st : loop_stmt) : loop_stmt :=
  match st with
  | SSkip => SSkip
  | SAssign x e => SAssign x e
  | SContinue => SSeq inc SContinue
  | SBreak => SBreak
  | SSeq s1 s2 => SSeq (rewrite_continue inc s1) (rewrite_continue inc s2)
  | SIf c s1 s2 => SIf c (rewrite_continue inc s1) (rewrite_continue inc s2)
  | SFor init c inc' body => SFor (rewrite_continue inc init) c inc' body
  | SDoWhile body c => SDoWhile body c
  end.

(** Verified [for]-loop condition unrolling: preserves [continue -> inc -> cond]. *)
Definition acsl_unroll_for (st : loop_stmt) : loop_stmt :=
  match st with
  | SFor init c inc body =>
      if stmt_is_simple inc then
        SSeq init
          (SIf c
            (SDoWhile (SSeq (rewrite_continue inc body) inc) c)
            SSkip)
      else st
  | _ => st
  end.

(** Upstream buggy [for]-loop condition unrolling: [continue] inside [do-while]
    skips [inc] and jumps directly to [while (c)]. *)
Definition acsl_unroll_for_upstream (st : loop_stmt) : loop_stmt :=
  match st with
  | SFor init c inc body =>
      SSeq init (SIf c (SDoWhile (SSeq body inc) c) SSkip)
  | _ => st
  end.

Lemma eval_step_simple : forall k_loop st s,
  stmt_is_simple st = true ->
  exists s', eval_step k_loop st s = RNormal s'.
Proof.
  intros k_loop st. induction st; intros s H; simpl in *; try discriminate.
  - exists s. reflexivity.
  - exists (store_upd s x (eval_pure e s)). reflexivity.
  - apply andb_true_iff in H. destruct H as [H1 H2].
    destruct (IHst1 s H1) as [s1 Hs1]. rewrite Hs1.
    apply IHst2. exact H2.
  - apply andb_true_iff in H. destruct H as [H1 H2].
    destruct (Z.eqb (eval_pure cond s) 0); [apply IHst2 | apply IHst1]; assumption.
Qed.

Lemma eval_stmt_for_skip_no_continue : forall fuel c inc body s s',
  stmt_is_simple inc = true ->
  eval_stmt fuel (SFor SSkip c inc body) s <> RContinue s'.
Proof.
  induction fuel as [| f IH]; intros c inc body s s' Hinc; simpl; [discriminate |].
  destruct (Z.eqb (eval_pure c s) 0); [discriminate |].
  destruct (eval_step (eval_stmt f) body s) as [s2 | s2 | s2 |]; try discriminate.
  - destruct (eval_step_simple (eval_stmt f) inc s2 Hinc) as [s3 Hs3].
    rewrite Hs3.
    destruct (Z.eqb (eval_pure c s3) 0); [discriminate | apply IH; exact Hinc].
  - destruct (eval_step_simple (eval_stmt f) inc s2 Hinc) as [s3 Hs3].
    rewrite Hs3.
    destruct (Z.eqb (eval_pure c s3) 0); [discriminate | apply IH; exact Hinc].
Qed.

Lemma eval_stmt_dowhile_no_continue : forall fuel body c s s',
  eval_stmt fuel (SDoWhile body c) s <> RContinue s'.
Proof.
  induction fuel as [| f IH]; intros body c s s'; simpl; [discriminate |].
  destruct (eval_step (eval_stmt f) body s) as [s2 | s2 | s2 |]; try discriminate.
  - destruct (Z.eqb (eval_pure c s2) 0); [discriminate | apply IH].
  - destruct (Z.eqb (eval_pure c s2) 0); [discriminate | apply IH].
Qed.

Lemma eval_step_rewrite_continue : forall fuel inc body s,
  stmt_is_simple inc = true ->
  stmt_inc_wf body = true ->
  eval_step (eval_stmt fuel) (rewrite_continue inc body) s =
  match eval_step (eval_stmt fuel) body s with
  | RNormal s' => RNormal s'
  | RContinue s' =>
      match eval_step (eval_stmt fuel) inc s' with
      | RNormal s'' => RContinue s''
      | r => r
      end
  | RBreak s' => RBreak s'
  | ROutOfFuel => ROutOfFuel
  end.
Proof.
  intros fuel inc body. induction body; intros s Hinc Hwf; simpl in *.
  - reflexivity.
  - reflexivity.
  - apply andb_true_iff in Hwf. destruct Hwf as [Hw1 Hw2].
    rewrite IHbody1 by assumption.
    destruct (eval_step (eval_stmt fuel) body1 s) as [s1 | s1 | s1 |].
    + apply IHbody2; assumption.
    + destruct (eval_step_simple (eval_stmt fuel) inc s1 Hinc) as [s1' Hs1'].
      rewrite Hs1'. reflexivity.
    + reflexivity.
    + reflexivity.
  - apply andb_true_iff in Hwf. destruct Hwf as [Hw1 Hw2].
    destruct (Z.eqb (eval_pure cond s) 0);
      [apply IHbody2 | apply IHbody1]; assumption.
  - destruct (eval_step_simple (eval_stmt fuel) inc s Hinc) as [s' Hs'].
    rewrite Hs'. reflexivity.
  - reflexivity.
  - rewrite !andb_true_iff in Hwf. destruct Hwf as [[Hwi Hwinc] Hwb].
    rewrite IHbody1 by assumption.
    destruct (eval_step (eval_stmt fuel) body1 s) as [s1 | s1 | s1 |].
    + destruct (Z.eqb (eval_pure cond s1) 0); [reflexivity |].
      destruct (eval_step (eval_stmt fuel) body3 s1) as [s2 | s2 | s2 |];
        try reflexivity.
      * destruct (eval_step_simple (eval_stmt fuel) body2 s2 Hwinc) as [s3 Hs3].
        rewrite Hs3.
        destruct (Z.eqb (eval_pure cond s3) 0); [reflexivity |].
        destruct (eval_stmt fuel (SFor SSkip cond body2 body3) s3) eqn:Hrec;
          try reflexivity.
        exfalso. eapply eval_stmt_for_skip_no_continue; eauto.
      * destruct (eval_step_simple (eval_stmt fuel) body2 s2 Hwinc) as [s3 Hs3].
        rewrite Hs3.
        destruct (Z.eqb (eval_pure cond s3) 0); [reflexivity |].
        destruct (eval_stmt fuel (SFor SSkip cond body2 body3) s3) eqn:Hrec;
          try reflexivity.
        exfalso. eapply eval_stmt_for_skip_no_continue; eauto.
    + destruct (eval_step_simple (eval_stmt fuel) inc s1 Hinc) as [s1' Hs1'].
      rewrite Hs1'. reflexivity.
    + reflexivity.
    + reflexivity.
  - destruct (eval_step (eval_stmt fuel) body s) as [s2 | s2 | s2 |];
      try reflexivity.
    + destruct (Z.eqb (eval_pure cond s2) 0); [reflexivity |].
      destruct (eval_stmt fuel (SDoWhile body cond) s2) eqn:Hrec;
        try reflexivity.
      exfalso. eapply eval_stmt_dowhile_no_continue; eauto.
    + destruct (Z.eqb (eval_pure cond s2) 0); [reflexivity |].
      destruct (eval_stmt fuel (SDoWhile body cond) s2) eqn:Hrec;
        try reflexivity.
      exfalso. eapply eval_stmt_dowhile_no_continue; eauto.
Qed.

Lemma unroll_for_loop_equiv : forall fuel c inc body s,
  stmt_is_simple inc = true ->
  stmt_inc_wf body = true ->
  Z.eqb (eval_pure c s) 0 = false ->
  eval_stmt fuel (SDoWhile (SSeq (rewrite_continue inc body) inc) c) s =
  eval_stmt fuel (SFor SSkip c inc body) s.
Proof.
  induction fuel as [| f IH]; intros c inc body s Hinc Hwf Hc; simpl.
  - reflexivity.
  - rewrite Hc.
    rewrite eval_step_rewrite_continue by assumption.
    destruct (eval_step (eval_stmt f) body s) as [s2 | s2 | s2 |].
    + destruct (eval_step_simple (eval_stmt f) inc s2 Hinc) as [s3 Hs3].
      rewrite Hs3.
      destruct (Z.eqb (eval_pure c s3) 0) eqn:Hc3; [reflexivity |].
      apply IH; assumption.
    + destruct (eval_step_simple (eval_stmt f) inc s2 Hinc) as [s3 Hs3].
      rewrite Hs3.
      destruct (Z.eqb (eval_pure c s3) 0) eqn:Hc3; [reflexivity |].
      apply IH; assumption.
    + reflexivity.
    + reflexivity.
Qed.

Theorem acsl_importer_unroll_for_sound :
  forall fuel st s,
    stmt_inc_wf st = true ->
    eval_stmt fuel (acsl_unroll_for st) s = eval_stmt fuel st s.
Proof.
  intros fuel st s Hwf.
  destruct st; simpl in *; try reflexivity.
  rewrite !andb_true_iff in Hwf. destruct Hwf as [[Hwi Hinc] Hwb].
  rewrite Hinc.
  destruct fuel as [| f]; simpl; [reflexivity |].
  destruct (eval_step (eval_stmt f) st1 s) as [s1 | s1 | s1 |]; try reflexivity.
  destruct (Z.eqb (eval_pure cond s1) 0) eqn:Hc; [reflexivity |].
  pose proof (unroll_for_loop_equiv (S f) cond st2 st3 s1 Hinc Hwb Hc) as Heq.
  simpl in Heq. rewrite Hc in Heq. exact Heq.
Qed.

(** SP-15 negative witness:
    for (i = 0; i < 10; i++) { if (i == 5) continue; sum += i; }
    Terminates with sum = 40 under original and verified unrolling,
    but diverges (ROutOfFuel for every fuel) under upstream unrolling. *)
Definition sp15_var_i : loc := 0.
Definition sp15_var_sum : loc := 1.

Definition sp15_for_loop : loop_stmt :=
  SFor
    (SSeq (SAssign sp15_var_sum (EConst 0)) (SAssign sp15_var_i (EConst 0)))
    (EBinop BLt (EVar sp15_var_i) (EConst 10))
    (SAssign sp15_var_i (EBinop BAdd (EVar sp15_var_i) (EConst 1)))
    (SIf
      (EBinop BEq (EVar sp15_var_i) (EConst 5))
      SContinue
      (SAssign sp15_var_sum (EBinop BAdd (EVar sp15_var_sum) (EVar sp15_var_i)))).

Lemma sp15_upstream_dowhile_diverges : forall fuel s,
  s sp15_var_i = 5 ->
  eval_stmt fuel
    (SDoWhile
      (SSeq
        (SIf (EBinop BEq (EVar sp15_var_i) (EConst 5)) SContinue
          (SAssign sp15_var_sum (EBinop BAdd (EVar sp15_var_sum) (EVar sp15_var_i))))
        (SAssign sp15_var_i (EBinop BAdd (EVar sp15_var_i) (EConst 1))))
      (EBinop BLt (EVar sp15_var_i) (EConst 10)))
    s = ROutOfFuel.
Proof.
  induction fuel as [| f IH]; intros s Hi; simpl; [reflexivity |].
  unfold eval_pure, eval_expr, read_loc, eval_binop. simpl.
  rewrite Hi. simpl. rewrite Hi. simpl. apply IH. exact Hi.
Qed.

Theorem sp15_unroll_for_upstream_diverges_witness :
  let s0 : store := fun _ => 0 in
  (exists s_end,
     eval_stmt 15 sp15_for_loop s0 = RNormal s_end /\
     eval_stmt 15 (acsl_unroll_for sp15_for_loop) s0 = RNormal s_end /\
     s_end sp15_var_sum = 40 /\
     s_end sp15_var_i = 10) /\
  (forall fuel,
     eval_stmt fuel (acsl_unroll_for_upstream sp15_for_loop) s0 = ROutOfFuel).
Proof.
  cbv zeta. split.
  - remember (eval_stmt 15 sp15_for_loop (fun _ => 0)) as res eqn:Hres.
    assert (Hval : exists s_end, res = RNormal s_end /\
                   s_end sp15_var_sum = 40 /\ s_end sp15_var_i = 10).
    { subst res. vm_compute. eexists. repeat split; reflexivity. }
    destruct Hval as [s_end [Hr [Hsum Hi]]].
    exists s_end. repeat split.
    + exact Hr.
    + rewrite acsl_importer_unroll_for_sound by reflexivity.
      rewrite <- Hres. exact Hr.
    + exact Hsum.
    + exact Hi.
  - intro fuel.
    destruct fuel as [| [| [| [| [| [| f]]]]]]; try reflexivity.
    simpl eval_stmt. unfold eval_step. simpl.
    apply sp15_upstream_dowhile_diverges. reflexivity.
Qed.

(** ** Section 2: Label- and TU-scoped variable resolution (SP-16) *)

Definition var_name := Z.
Definition var_id := Z.

Inductive acsl_label : Type :=
  | LblInit
  | LblPre
  | LblHere
  | LblOld
  | LblPost
  | LblCStmt (sid : stmt_id).

Inductive acsl_linkage : Type :=
  | LinkStatic
  | LinkExtern.

Record acsl_global : Type := mkAcslGlobal {
  ag_tu : tu_id;
  ag_name : var_name;
  ag_link : acsl_linkage;
  ag_vid : var_id;
}.

Record acsl_local : Type := mkAcslLocal {
  al_name : var_name;
  al_vid : var_id;
}.

Record acsl_fun_env : Type := mkAcslFunEnv {
  af_tu : tu_id;
  af_formals : list acsl_local;
  af_locals : list acsl_local;
  af_c_labels : list stmt_id;
}.

Fixpoint lookup_local (xs : list acsl_local) (name : var_name) : option var_id :=
  match xs with
  | [] => None
  | l :: tl =>
      if Z.eqb (al_name l) name then Some (al_vid l)
      else lookup_local tl name
  end.

Fixpoint lookup_static_tu
  (gs : list acsl_global) (tu : tu_id) (name : var_name) : option var_id :=
  match gs with
  | [] => None
  | g :: tl =>
      match ag_link g with
      | LinkStatic =>
          if Z.eqb (ag_tu g) tu && Z.eqb (ag_name g) name then Some (ag_vid g)
          else lookup_static_tu tl tu name
      | LinkExtern => lookup_static_tu tl tu name
      end
  end.

Fixpoint lookup_extern
  (gs : list acsl_global) (name : var_name) : option var_id :=
  match gs with
  | [] => None
  | g :: tl =>
      match ag_link g with
      | LinkExtern =>
          if Z.eqb (ag_name g) name then Some (ag_vid g)
          else lookup_extern tl name
      | LinkStatic => lookup_extern tl name
      end
  end.

Definition lookup_global_tu
  (gs : list acsl_global) (tu : tu_id) (name : var_name) : option var_id :=
  match lookup_static_tu gs tu name with
  | Some vid => Some vid
  | None => lookup_extern gs name
  end.

(** Upstream Program-scope search ignores TU and static linkage. *)
Fixpoint lookup_global_any_upstream
  (gs : list acsl_global) (name : var_name) : option var_id :=
  match gs with
  | [] => None
  | g :: tl =>
      if Z.eqb (ag_name g) name then Some (ag_vid g)
      else lookup_global_any_upstream tl name
  end.

(** Verified label- and TU-aware variable resolution:
    - LblInit: current TU globals only (statics before externs; never formals,
               never locals, never foreign TU statics).
    - LblPre:  formals, then current TU globals (never locals, never foreign statics).
    - Other labels: locals (only when not in a funspec), formals, then current TU globals. *)
Definition acsl_resolve_var
  (in_funspec : bool) (gs : list acsl_global) (fn : acsl_fun_env)
  (lbl : acsl_label) (name : var_name) : option var_id :=
  match lbl with
  | LblInit => lookup_global_tu gs (af_tu fn) name
  | LblPre =>
      match lookup_local (af_formals fn) name with
      | Some vid => Some vid
      | None => lookup_global_tu gs (af_tu fn) name
      end
  | LblCStmt _ =>
      if in_funspec then None
      else
        match lookup_local (af_locals fn) name with
        | Some vid => Some vid
        | None =>
            match lookup_local (af_formals fn) name with
            | Some vid => Some vid
            | None => lookup_global_tu gs (af_tu fn) name
            end
        end
  | LblHere | LblOld | LblPost =>
      if in_funspec then
        match lookup_local (af_formals fn) name with
        | Some vid => Some vid
        | None => lookup_global_tu gs (af_tu fn) name
        end
      else
        match lookup_local (af_locals fn) name with
        | Some vid => Some vid
        | None =>
            match lookup_local (af_formals fn) name with
            | Some vid => Some vid
            | None => lookup_global_tu gs (af_tu fn) name
            end
        end
  end.

(** Upstream buggy resolution:
    - in_funspec: discards ?label (binds Init to formals: ACSL-3).
    - annot Pre: searches Block_scope(first_stmt), capturing locals (ACSL-2).
    - annot Init: searches global Program scope, capturing foreign statics (ACSL-4). *)
Definition acsl_resolve_var_upstream
  (in_funspec : bool) (gs : list acsl_global) (fn : acsl_fun_env)
  (lbl : acsl_label) (name : var_name) : option var_id :=
  if in_funspec then
    match lookup_local (af_formals fn) name with
    | Some vid => Some vid
    | None => lookup_global_tu gs (af_tu fn) name
    end
  else
    match lbl with
    | LblInit => lookup_global_any_upstream gs name
    | LblPre | LblHere | LblOld | LblPost | LblCStmt _ =>
        match lookup_local (af_locals fn) name with
        | Some vid => Some vid
        | None =>
            match lookup_local (af_formals fn) name with
            | Some vid => Some vid
            | None => lookup_global_tu gs (af_tu fn) name
            end
        end
    end.

(** Declarative C/ACSL visibility predicates. *)
Definition is_visible_global
  (gs : list acsl_global) (tu : tu_id) (name : var_name) (vid : var_id) : Prop :=
  exists g,
    In g gs /\
    ag_name g = name /\
    ag_vid g = vid /\
    (ag_link g = LinkExtern \/ (ag_link g = LinkStatic /\ ag_tu g = tu)).

Definition is_in_locals
  (xs : list acsl_local) (name : var_name) (vid : var_id) : Prop :=
  exists l, In l xs /\ al_name l = name /\ al_vid l = vid.

Lemma lookup_local_spec : forall xs name vid,
  lookup_local xs name = Some vid -> is_in_locals xs name vid.
Proof.
  induction xs as [| l tl IH]; intros name vid H; simpl in *; [discriminate |].
  destruct (Z.eqb (al_name l) name) eqn:Heq.
  - inversion H; subst. apply Z.eqb_eq in Heq.
    exists l. repeat split; try assumption; try reflexivity; left; reflexivity.
  - destruct (IH name vid H) as [l' [Hin [Hn Hv]]].
    exists l'. repeat split; try assumption; right; exact Hin.
Qed.

Lemma lookup_static_tu_spec : forall gs tu name vid,
  lookup_static_tu gs tu name = Some vid ->
  exists g, In g gs /\ ag_link g = LinkStatic /\ ag_tu g = tu /\
            ag_name g = name /\ ag_vid g = vid.
Proof.
  induction gs as [| g tl IH]; intros tu name vid H; simpl in *; [discriminate |].
  destruct (ag_link g) eqn:Hlnk.
  - destruct (Z.eqb (ag_tu g) tu && Z.eqb (ag_name g) name) eqn:Hm.
    + inversion H; subst. apply andb_true_iff in Hm.
      destruct Hm as [Htu Hn]. apply Z.eqb_eq in Htu. apply Z.eqb_eq in Hn.
      exists g. repeat split; try assumption; try reflexivity; left; reflexivity.
    + destruct (IH tu name vid H) as [g' [Hin [Hl [Htu [Hn Hv]]]]].
      exists g'. repeat split; try assumption; right; exact Hin.
  - destruct (IH tu name vid H) as [g' [Hin [Hl [Htu [Hn Hv]]]]].
    exists g'. repeat split; try assumption; right; exact Hin.
Qed.

Lemma lookup_extern_spec : forall gs name vid,
  lookup_extern gs name = Some vid ->
  exists g, In g gs /\ ag_link g = LinkExtern /\
            ag_name g = name /\ ag_vid g = vid.
Proof.
  induction gs as [| g tl IH]; intros name vid H; simpl in *; [discriminate |].
  destruct (ag_link g) eqn:Hlnk.
  - destruct (IH name vid H) as [g' [Hin [Hl [Hn Hv]]]].
    exists g'. repeat split; try assumption; right; exact Hin.
  - destruct (Z.eqb (ag_name g) name) eqn:Hm.
    + inversion H; subst. apply Z.eqb_eq in Hm.
      exists g. repeat split; try assumption; try reflexivity; left; reflexivity.
    + destruct (IH name vid H) as [g' [Hin [Hl [Hn Hv]]]].
      exists g'. repeat split; try assumption; right; exact Hin.
Qed.

Lemma lookup_global_tu_spec : forall gs tu name vid,
  lookup_global_tu gs tu name = Some vid ->
  is_visible_global gs tu name vid.
Proof.
  intros gs tu name vid H. unfold lookup_global_tu in H.
  destruct (lookup_static_tu gs tu name) eqn:Hs.
  - inversion H; subst.
    destruct (lookup_static_tu_spec gs tu name vid Hs) as [g [Hin [Hl [Htu [Hn Hv]]]]].
    exists g. repeat split; try assumption. right. split; assumption.
  - destruct (lookup_extern_spec gs name vid H) as [g [Hin [Hl [Hn Hv]]]].
    exists g. repeat split; try assumption. left. exact Hl.
Qed.

Definition valid_var_binding
  (in_funspec : bool) (gs : list acsl_global) (fn : acsl_fun_env)
  (lbl : acsl_label) (name : var_name) (vid : var_id) : Prop :=
  match lbl with
  | LblInit => is_visible_global gs (af_tu fn) name vid
  | LblPre =>
      is_in_locals (af_formals fn) name vid \/
      (lookup_local (af_formals fn) name = None /\
       is_visible_global gs (af_tu fn) name vid)
  | LblCStmt _ =>
      in_funspec = false /\
      (is_in_locals (af_locals fn) name vid \/
       is_in_locals (af_formals fn) name vid \/
       is_visible_global gs (af_tu fn) name vid)
  | LblHere | LblOld | LblPost =>
      if in_funspec then
        is_in_locals (af_formals fn) name vid \/
        is_visible_global gs (af_tu fn) name vid
      else
        is_in_locals (af_locals fn) name vid \/
        is_in_locals (af_formals fn) name vid \/
        is_visible_global gs (af_tu fn) name vid
  end.

Theorem acsl_importer_scope_sound :
  (forall in_funspec gs fn lbl name vid,
     acsl_resolve_var in_funspec gs fn lbl name = Some vid ->
     valid_var_binding in_funspec gs fn lbl name vid) /\
  (forall in_funspec gs tu fs1 fs2 ls1 ls2 cl1 cl2 name,
     acsl_resolve_var in_funspec gs (mkAcslFunEnv tu fs1 ls1 cl1) LblInit name =
     acsl_resolve_var in_funspec gs (mkAcslFunEnv tu fs2 ls2 cl2) LblInit name) /\
  (forall in_funspec gs tu fs ls1 ls2 cl1 cl2 name,
     acsl_resolve_var in_funspec gs (mkAcslFunEnv tu fs ls1 cl1) LblPre name =
     acsl_resolve_var in_funspec gs (mkAcslFunEnv tu fs ls2 cl2) LblPre name).
Proof.
  split; [| split; [intros; reflexivity | intros; reflexivity]].
  intros in_funspec gs fn lbl name vid H.
  destruct lbl; simpl in *.
  - apply lookup_global_tu_spec. exact H.
  - destruct (lookup_local (af_formals fn) name) eqn:Hf.
    + inversion H; subst. left. apply lookup_local_spec. exact Hf.
    + right. split; [reflexivity | apply lookup_global_tu_spec; exact H].
  - destruct in_funspec.
    + destruct (lookup_local (af_formals fn) name) eqn:Hf.
      * inversion H; subst. left. apply lookup_local_spec. exact Hf.
      * right. apply lookup_global_tu_spec. exact H.
    + destruct (lookup_local (af_locals fn) name) eqn:Hl.
      * inversion H; subst. left. apply lookup_local_spec. exact Hl.
      * destruct (lookup_local (af_formals fn) name) eqn:Hf.
        -- inversion H; subst. right. left. apply lookup_local_spec. exact Hf.
        -- right. right. apply lookup_global_tu_spec. exact H.
  - destruct in_funspec.
    + destruct (lookup_local (af_formals fn) name) eqn:Hf.
      * inversion H; subst. left. apply lookup_local_spec. exact Hf.
      * right. apply lookup_global_tu_spec. exact H.
    + destruct (lookup_local (af_locals fn) name) eqn:Hl.
      * inversion H; subst. left. apply lookup_local_spec. exact Hl.
      * destruct (lookup_local (af_formals fn) name) eqn:Hf.
        -- inversion H; subst. right. left. apply lookup_local_spec. exact Hf.
        -- right. right. apply lookup_global_tu_spec. exact H.
  - destruct in_funspec.
    + destruct (lookup_local (af_formals fn) name) eqn:Hf.
      * inversion H; subst. left. apply lookup_local_spec. exact Hf.
      * right. apply lookup_global_tu_spec. exact H.
    + destruct (lookup_local (af_locals fn) name) eqn:Hl.
      * inversion H; subst. left. apply lookup_local_spec. exact Hl.
      * destruct (lookup_local (af_formals fn) name) eqn:Hf.
        -- inversion H; subst. right. left. apply lookup_local_spec. exact Hf.
        -- right. right. apply lookup_global_tu_spec. exact H.
  - destruct in_funspec; [discriminate |].
    split; [reflexivity |].
    destruct (lookup_local (af_locals fn) name) eqn:Hl.
    + inversion H; subst. left. apply lookup_local_spec. exact Hl.
    + destruct (lookup_local (af_formals fn) name) eqn:Hf.
      * inversion H; subst. right. left. apply lookup_local_spec. exact Hf.
      * right. right. apply lookup_global_tu_spec. exact H.
Qed.

(** SP-16 negative witnesses (ACSL-2, ACSL-3, ACSL-4). *)
Theorem sp16_scope_upstream_unsound_witnesses :
  let g_ext := mkAcslGlobal 1 100 LinkExtern 10 in
  let g_a := mkAcslGlobal 1 200 LinkStatic 1 in
  let g_b := mkAcslGlobal 2 200 LinkStatic 2 in
  let fn_local := mkAcslFunEnv 1 [] [mkAcslLocal 100 20] [] in
  let fn_formal := mkAcslFunEnv 1 [mkAcslLocal 100 30] [] [] in
  let fn_tub := mkAcslFunEnv 2 [] [] [] in
  acsl_resolve_var false [g_ext] fn_local LblPre 100 = Some 10 /\
  acsl_resolve_var_upstream false [g_ext] fn_local LblPre 100 = Some 20 /\
  acsl_resolve_var true [g_ext] fn_formal LblInit 100 = Some 10 /\
  acsl_resolve_var_upstream true [g_ext] fn_formal LblInit 100 = Some 30 /\
  acsl_resolve_var false [g_a; g_b] fn_tub LblInit 200 = Some 2 /\
  acsl_resolve_var_upstream false [g_a; g_b] fn_tub LblInit 200 = Some 1.
Proof.
  cbv zeta. repeat split; reflexivity.
Qed.

(** ** Section 3: Funspec merging, cyclic includes, and markup validation (SP-17) *)

Inductive acsl_error : Type :=
  | ErrDuplicateTerminates
  | ErrDuplicateDecreases
  | ErrBodyLabelInFunspec (sid : stmt_id)
  | ErrIncludeCycle (fid : Z)
  | ErrInvalidCallIndex (n : Z)
  | ErrEmptyMarkupTarget.

Inductive acsl_result (A : Type) : Type :=
  | AcslOk (v : A)
  | AcslErr (e : acsl_error).

Arguments AcslOk {A} v.
Arguments AcslErr {A} e.

Inductive acsl_upstream_outcome (A : Type) : Type :=
  | UpOk (v : A)
  | UpCrash
  | UpDiverge.

Arguments UpOk {A} v.
Arguments UpCrash {A}.
Arguments UpDiverge {A}.

Record acsl_funspec : Type := mkAcslFunspec {
  fs_terminates : option Z;
  fs_decreases : option Z;
  fs_labels_used : list acsl_label;
  fs_assigns : zone;
}.

Definition acsl_label_allowed_in_funspec (lbl : acsl_label) : bool :=
  match lbl with
  | LblCStmt _ => false
  | LblInit | LblPre | LblHere | LblOld | LblPost => true
  end.

Fixpoint acsl_first_bad_funspec_label (lbls : list acsl_label) : option stmt_id :=
  match lbls with
  | [] => None
  | LblCStmt sid :: _ => Some sid
  | _ :: tl => acsl_first_bad_funspec_label tl
  end.

Lemma acsl_first_bad_funspec_label_none : forall lbls,
  acsl_first_bad_funspec_label lbls = None <->
  (forall lbl, In lbl lbls -> acsl_label_allowed_in_funspec lbl = true).
Proof.
  induction lbls as [| l tl IH]; simpl.
  - split; [intros _ lbl H; contradiction | intros _; reflexivity].
  - destruct l; simpl; try rewrite IH; split;
      try (intros H lbl [<- | Hin]; [reflexivity | apply H; exact Hin]);
      try (intros H lbl Hin; apply H; right; exact Hin).
    + intro H. discriminate.
    + intro H. specialize (H (LblCStmt sid) (or_introl eq_refl)). discriminate.
Qed.

Definition opt_merge_clause (o1 o2 : option Z) : option Z :=
  match o1, o2 with
  | Some v, None => Some v
  | None, Some v => Some v
  | _, _ => None
  end.

(** Verified funspec merge:
    - Rejects C statement labels in imported funspecs (ErrBodyLabelInFunspec).
    - Rejects duplicate terminates/decreases cleanly without crashing. *)
Definition acsl_merge_funspec
  (existing imported : acsl_funspec) : acsl_result acsl_funspec :=
  match acsl_first_bad_funspec_label (fs_labels_used imported) with
  | Some sid => AcslErr (ErrBodyLabelInFunspec sid)
  | None =>
      match fs_terminates existing, fs_terminates imported with
      | Some _, Some _ => AcslErr ErrDuplicateTerminates
      | _, _ =>
          match fs_decreases existing, fs_decreases imported with
          | Some _, Some _ => AcslErr ErrDuplicateDecreases
          | _, _ =>
              AcslOk (mkAcslFunspec
                (opt_merge_clause (fs_terminates existing) (fs_terminates imported))
                (opt_merge_clause (fs_decreases existing) (fs_decreases imported))
                (fs_labels_used existing ++ fs_labels_used imported)
                (z_union (fs_assigns existing) (fs_assigns imported)))
          end
      end
  end.

(** Upstream funspec merge crashes on duplicate terminates/decreases
    and silently accepts C statement labels into the funspec. *)
Definition acsl_merge_funspec_upstream
  (existing imported : acsl_funspec) : acsl_upstream_outcome acsl_funspec :=
  match fs_terminates existing, fs_terminates imported with
  | Some _, Some _ => UpCrash
  | _, _ =>
      match fs_decreases existing, fs_decreases imported with
      | Some _, Some _ => UpCrash
      | _, _ =>
          UpOk (mkAcslFunspec
            (opt_merge_clause (fs_terminates existing) (fs_terminates imported))
            (opt_merge_clause (fs_decreases existing) (fs_decreases imported))
            (fs_labels_used existing ++ fs_labels_used imported)
            (z_union (fs_assigns existing) (fs_assigns imported)))
      end
  end.

Theorem acsl_importer_funspec_label_wf :
  forall existing imported merged,
    (forall lbl, In lbl (fs_labels_used existing) ->
       acsl_label_allowed_in_funspec lbl = true) ->
    acsl_merge_funspec existing imported = AcslOk merged ->
    forall lbl, In lbl (fs_labels_used merged) ->
      acsl_label_allowed_in_funspec lbl = true.
Proof.
  intros existing imported merged Hex Hmerge lbl Hin.
  unfold acsl_merge_funspec in Hmerge.
  destruct (acsl_first_bad_funspec_label (fs_labels_used imported)) eqn:Hbad;
    [discriminate |].
  destruct (fs_terminates existing), (fs_terminates imported); try discriminate.
  all: destruct (fs_decreases existing), (fs_decreases imported); try discriminate.
  all: inversion Hmerge; subst; simpl in Hin;
       apply in_app_or in Hin; destruct Hin as [H1 | H2];
       [apply Hex; exact H1 |
        rewrite acsl_first_bad_funspec_label_none in Hbad; apply Hbad; exact H2].
Qed.

Theorem acsl_importer_merge_total :
  forall existing imported,
    (exists merged, acsl_merge_funspec existing imported = AcslOk merged /\
       z_subset (fs_assigns existing) (fs_assigns merged) = true /\
       z_subset (fs_assigns imported) (fs_assigns merged) = true) \/
    (exists err, acsl_merge_funspec existing imported = AcslErr err).
Proof.
  intros existing imported. unfold acsl_merge_funspec.
  destruct (acsl_first_bad_funspec_label (fs_labels_used imported)) as [sid |].
  - right. exists (ErrBodyLabelInFunspec sid). reflexivity.
  - destruct (fs_terminates existing), (fs_terminates imported).
    + right. exists ErrDuplicateTerminates. reflexivity.
    + destruct (fs_decreases existing), (fs_decreases imported);
        [right; eexists; reflexivity | left | left | left];
        (eexists; split; [reflexivity | split; [apply z_subset_union_l | apply z_subset_union_r]]).
    + destruct (fs_decreases existing), (fs_decreases imported);
        [right; eexists; reflexivity | left | left | left];
        (eexists; split; [reflexivity | split; [apply z_subset_union_l | apply z_subset_union_r]]).
    + destruct (fs_decreases existing), (fs_decreases imported);
        [right; eexists; reflexivity | left | left | left];
        (eexists; split; [reflexivity | split; [apply z_subset_union_l | apply z_subset_union_r]]).
Qed.

(** ** Cyclic include resolution (SP-17 / ACSL-7) *)

Fixpoint lookup_inc (g : list (Z * list Z)) (f : Z) : list Z :=
  match g with
  | [] => []
  | (k, cs) :: tl => if Z.eqb k f then cs else lookup_inc tl f
  end.

Lemma lookup_inc_nonempty_in_keys : forall g f,
  lookup_inc g f <> [] -> In f (map fst g).
Proof.
  induction g as [| [k cs] tl IH]; intros f H; simpl in *; [contradiction |].
  destruct (Z.eqb k f) eqn:Hkf.
  - left. apply Z.eqb_eq. exact Hkf.
  - right. apply IH. exact H.
Qed.

Fixpoint acsl_resolve_list
  (step : Z -> acsl_result (list Z)) (l : list Z) : acsl_result (list Z) :=
  match l with
  | [] => AcslOk []
  | c :: tl =>
      match step c with
      | AcslErr e => AcslErr e
      | AcslOk r1 =>
          match acsl_resolve_list step tl with
          | AcslErr e => AcslErr e
          | AcslOk r2 => AcslOk (r1 ++ r2)
          end
      end
  end.

Fixpoint acsl_resolve_includes_aux
  (fuel : nat) (g : list (Z * list Z)) (visited : zone) (f : Z)
  : acsl_result (list Z) :=
  if z_mem f visited then AcslErr (ErrIncludeCycle f)
  else
    match lookup_inc g f with
    | [] => AcslOk [f]
    | cs =>
        match fuel with
        | O => AcslErr (ErrIncludeCycle f)
        | S fuel' =>
            let vis' := z_add f visited in
            match acsl_resolve_list (acsl_resolve_includes_aux fuel' g vis') cs with
            | AcslErr e => AcslErr e
            | AcslOk rs => AcslOk (f :: rs)
            end
        end
    end.

Definition acsl_resolve_includes
  (g : list (Z * list Z)) (f : Z) : acsl_result (list Z) :=
  acsl_resolve_includes_aux (length g) g [] f.

(** Upstream include resolver has no visited set and diverges on cycles. *)
Fixpoint acsl_resolve_includes_upstream
  (fuel : nat) (g : list (Z * list Z)) (f : Z) : acsl_upstream_outcome (list Z) :=
  match fuel with
  | O => UpDiverge
  | S fuel' =>
      let fix go (l : list Z) : acsl_upstream_outcome (list Z) :=
        match l with
        | [] => UpOk []
        | c :: tl =>
            match acsl_resolve_includes_upstream fuel' g c with
            | UpOk r1 =>
                match go tl with
                | UpOk r2 => UpOk (r1 ++ r2)
                | UpCrash => UpCrash
                | UpDiverge => UpDiverge
                end
            | UpCrash => UpCrash
            | UpDiverge => UpDiverge
            end
        end
      in
      match go (lookup_inc g f) with
      | UpOk rs => UpOk (f :: rs)
      | UpCrash => UpCrash
      | UpDiverge => UpDiverge
      end
  end.

Inductive inc_path (g : list (Z * list Z)) : Z -> Z -> Prop :=
  | IP_Step : forall u v, In v (lookup_inc g u) -> inc_path g u v
  | IP_Trans : forall u v w,
      In v (lookup_inc g u) -> inc_path g v w -> inc_path g u w.

Lemma inc_path_trans_r : forall g u v w,
  inc_path g u v -> In w (lookup_inc g v) -> inc_path g u w.
Proof.
  intros g u v w Hp. induction Hp; intro Hw.
  - eapply IP_Trans; [exact H | apply IP_Step; exact Hw].
  - eapply IP_Trans; [exact H | apply IHHp; exact Hw].
Qed.

Definition unvisited_count (g : list (Z * list Z)) (visited : zone) : nat :=
  length (filter (fun x => negb (z_mem x visited)) (map fst g)).

Lemma filter_z_add_le : forall l visited f,
  (length (filter (fun x => negb (z_mem x (z_add f visited))) l) <=
   length (filter (fun x => negb (z_mem x visited)) l))%nat.
Proof.
  induction l as [| a tl IH]; intros visited f; simpl; [lia |].
  rewrite z_mem_add.
  destruct (Z.eqb a f); destruct (z_mem a visited); simpl;
    specialize (IH visited f); lia.
Qed.

Lemma filter_z_add_lt : forall l visited f,
  In f l ->
  z_mem f visited = false ->
  (length (filter (fun x => negb (z_mem x (z_add f visited))) l) <
   length (filter (fun x => negb (z_mem x visited)) l))%nat.
Proof.
  induction l as [| a tl IH]; intros visited f Hin Hnf; simpl in *;
    [contradiction |].
  rewrite z_mem_add.
  destruct (Z.eq_dec a f) as [-> | Hne].
  - rewrite Z.eqb_refl, Hnf. simpl.
    pose proof (filter_z_add_le tl visited f). lia.
  - assert (Haf : Z.eqb a f = false) by (apply Z.eqb_neq; exact Hne).
    rewrite Haf. simpl.
    destruct Hin as [Heq | Hin_tl]; [contradiction |].
    specialize (IH visited f Hin_tl Hnf).
    destruct (z_mem a visited); simpl; lia.
Qed.

Lemma unvisited_count_empty : forall g,
  unvisited_count g [] = length g.
Proof.
  intro g. unfold unvisited_count.
  induction g as [| [k cs] tl IH]; simpl; [reflexivity | f_equal; exact IH].
Qed.

Lemma acsl_resolve_includes_aux_sound :
  forall fuel g visited f,
    (unvisited_count g visited <= fuel)%nat ->
    (forall v, z_mem v visited = true -> inc_path g v f) ->
    match acsl_resolve_includes_aux fuel g visited f with
    | AcslOk rs => In f rs
    | AcslErr e => exists c, e = ErrIncludeCycle c /\ inc_path g c c
    end.
Proof.
  induction fuel as [| fuel' IH]; intros g visited f Hfuel Hinv; simpl.
  - destruct (z_mem f visited) eqn:Hmem.
    + exists f. split; [reflexivity | apply Hinv; exact Hmem].
    + destruct (lookup_inc g f) as [| c cs] eqn:Hlu.
      * left. reflexivity.
      * exfalso.
        assert (Hin : In f (map fst g)).
        { apply lookup_inc_nonempty_in_keys. rewrite Hlu. discriminate. }
        pose proof (filter_z_add_lt (map fst g) visited f Hin Hmem) as Hlt.
        unfold unvisited_count in Hfuel. lia.
  - destruct (z_mem f visited) eqn:Hmem.
    + exists f. split; [reflexivity | apply Hinv; exact Hmem].
    + destruct (lookup_inc g f) as [| c0 cs0] eqn:Hlu.
      * left. reflexivity.
      * assert (Hin_f : In f (map fst g)).
        { apply lookup_inc_nonempty_in_keys. rewrite Hlu. discriminate. }
        assert (Hfuel' : (unvisited_count g (z_add f visited) <= fuel')%nat).
        { unfold unvisited_count in *.
          pose proof (filter_z_add_lt (map fst g) visited f Hin_f Hmem). lia. }
        assert (Hgo :
          forall l,
            (forall c, In c l -> In c (lookup_inc g f)) ->
            match acsl_resolve_list (acsl_resolve_includes_aux fuel' g (z_add f visited)) l with
            | AcslOk _ => True
            | AcslErr e => exists c, e = ErrIncludeCycle c /\ inc_path g c c
            end).
        { induction l as [| c tl IHl]; intros Hsub; simpl; [exact I |].
          assert (Hcin : In c (lookup_inc g f)) by (apply Hsub; left; reflexivity).
          assert (Hinv_c : forall v, z_mem v (z_add f visited) = true -> inc_path g v c).
          { intros v Hv. rewrite z_mem_add, orb_true_iff in Hv.
            destruct Hv as [Hvf | Hv].
            - apply Z.eqb_eq in Hvf. subst. apply IP_Step. exact Hcin.
            - eapply inc_path_trans_r; [apply Hinv; exact Hv | exact Hcin]. }
          pose proof (IH g (z_add f visited) c Hfuel' Hinv_c) as Hc_res.
          destruct (acsl_resolve_includes_aux fuel' g (z_add f visited) c)
            as [r1 | e1].
          - specialize (IHl (fun x Hx => Hsub x (or_intror Hx))).
            destruct (acsl_resolve_list (acsl_resolve_includes_aux fuel' g (z_add f visited)) tl)
              as [r2 | e2]; [exact I | exact IHl].
          - exact Hc_res. }
        specialize (Hgo (c0 :: cs0) (fun x Hx => eq_ind_r (fun l => In x l) Hx Hlu)).
        simpl in Hgo. cbv zeta.
        destruct (acsl_resolve_includes_aux fuel' g (z_add f visited) c0) as [r1 | e1].
        -- destruct (acsl_resolve_list (acsl_resolve_includes_aux fuel' g (z_add f visited)) cs0)
             as [r2 | e2].
           ++ left. reflexivity.
           ++ exact Hgo.
        -- exact Hgo.
Qed.

Theorem acsl_importer_include_terminates :
  forall g f,
    (exists rs, acsl_resolve_includes g f = AcslOk rs /\ In f rs) \/
    (exists c, acsl_resolve_includes g f = AcslErr (ErrIncludeCycle c) /\
               inc_path g c c).
Proof.
  intros g f. unfold acsl_resolve_includes.
  pose proof (acsl_resolve_includes_aux_sound (length g) g [] f) as Hs.
  rewrite unvisited_count_empty in Hs.
  specialize (Hs (Nat.le_refl _) (fun v Hv => ltac:(discriminate))).
  destruct (acsl_resolve_includes_aux (length g) g [] f) as [rs | e].
  - left. exists rs. split; [reflexivity | exact Hs].
  - right. destruct Hs as [c [-> Hcyc]].
    exists c. split; [reflexivity | exact Hcyc].
Qed.

(** ** Statement markup validation (SP-17 / ACSL-8) *)

Inductive acsl_markup : Type :=
  | MkCall (idx : Z)
  | MkIndirectCall
  | MkStmtLabel (sid : stmt_id).

Record acsl_call_table : Type := mkAcslCallTable {
  ct_direct_calls : list (Z * stmt_id);
  ct_indirect_calls : list stmt_id;
  ct_labeled_stmts : list stmt_id;
}.

Fixpoint lookup_direct_calls
  (cs : list (Z * stmt_id)) (idx : Z) : list stmt_id :=
  match cs with
  | [] => []
  | (k, sid) :: tl =>
      if Z.eqb k idx then sid :: lookup_direct_calls tl idx
      else lookup_direct_calls tl idx
  end.

(** Verified markup resolver:
    - Rejects call index <= 0 (including [call 0]).
    - Rejects empty target sets (including [indirect_call] with 0 matches). *)
Definition acsl_resolve_markup
  (tbl : acsl_call_table) (mk : acsl_markup) : acsl_result (list stmt_id) :=
  match mk with
  | MkCall idx =>
      if idx <=? 0 then AcslErr (ErrInvalidCallIndex idx)
      else
        match lookup_direct_calls (ct_direct_calls tbl) idx with
        | [] => AcslErr ErrEmptyMarkupTarget
        | s :: tl => AcslOk (s :: tl)
        end
  | MkIndirectCall =>
      match ct_indirect_calls tbl with
      | [] => AcslErr ErrEmptyMarkupTarget
      | s :: tl => AcslOk (s :: tl)
      end
  | MkStmtLabel sid =>
      if z_mem sid (ct_labeled_stmts tbl) then AcslOk [sid]
      else AcslErr ErrEmptyMarkupTarget
  end.

(** Upstream markup resolver silently returns [AcslOk []] for [call 0] and
    for [indirect_call] when there are no indirect calls. *)
Definition acsl_resolve_markup_upstream
  (tbl : acsl_call_table) (mk : acsl_markup) : acsl_result (list stmt_id) :=
  match mk with
  | MkCall idx =>
      if Z.eqb idx 0 then AcslOk []
      else
        match lookup_direct_calls (ct_direct_calls tbl) idx with
        | [] => AcslErr ErrEmptyMarkupTarget
        | s :: tl => AcslOk (s :: tl)
        end
  | MkIndirectCall => AcslOk (ct_indirect_calls tbl)
  | MkStmtLabel sid =>
      if z_mem sid (ct_labeled_stmts tbl) then AcslOk [sid]
      else AcslErr ErrEmptyMarkupTarget
  end.

Theorem acsl_importer_no_silent_drop :
  forall tbl mk targets,
    acsl_resolve_markup tbl mk = AcslOk targets ->
    targets <> [] /\ (1 <= length targets)%nat.
Proof.
  intros tbl mk targets H.
  destruct mk; simpl in H.
  - destruct (idx <=? 0); [discriminate |].
    destruct (lookup_direct_calls (ct_direct_calls tbl) idx) as [| s tl];
      [discriminate |].
    inversion H; subst. simpl. split; [discriminate | lia].
  - destruct (ct_indirect_calls tbl) as [| s tl]; [discriminate |].
    inversion H; subst. simpl. split; [discriminate | lia].
  - destruct (z_mem sid (ct_labeled_stmts tbl)); [| discriminate].
    inversion H; subst. simpl. split; [discriminate | lia].
Qed.

(** SP-17 negative witnesses (ACSL-5, ACSL-6, ACSL-7, ACSL-8). *)
Theorem sp17_funspec_include_markup_upstream_witnesses :
  let fs_term := mkAcslFunspec (Some 1) None [] [] in
  let fs_bad_lbl := mkAcslFunspec None None [LblCStmt 42] [] in
  let fs_empty := mkAcslFunspec None None [] [] in
  let g_cyc := [(1, [1])] in
  let tbl_no_ind := mkAcslCallTable [(1, 10)] [] [10] in
  acsl_merge_funspec fs_term fs_term = AcslErr ErrDuplicateTerminates /\
  acsl_merge_funspec_upstream fs_term fs_term = UpCrash /\
  acsl_merge_funspec fs_empty fs_bad_lbl = AcslErr (ErrBodyLabelInFunspec 42) /\
  acsl_merge_funspec_upstream fs_empty fs_bad_lbl = UpOk fs_bad_lbl /\
  acsl_resolve_includes g_cyc 1 = AcslErr (ErrIncludeCycle 1) /\
  (forall fuel, acsl_resolve_includes_upstream fuel g_cyc 1 = UpDiverge) /\
  acsl_resolve_markup tbl_no_ind (MkCall 0) = AcslErr (ErrInvalidCallIndex 0) /\
  acsl_resolve_markup_upstream tbl_no_ind (MkCall 0) = AcslOk [] /\
  acsl_resolve_markup tbl_no_ind MkIndirectCall = AcslErr ErrEmptyMarkupTarget /\
  acsl_resolve_markup_upstream tbl_no_ind MkIndirectCall = AcslOk [].
Proof.
  cbv zeta. repeat split; try reflexivity.
  intro fuel. induction fuel as [| f IH]; simpl; [reflexivity |].
  rewrite IH. reflexivity.
Qed.
