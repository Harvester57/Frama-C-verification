(** * WpCfgCalculus: the weakest-precondition calculus and its soundness

    Model of plugins/wp/src/cfgCalculus.ml, cfgWP.ml, cfgAnnot.ml and
    StmtSemantics.ml on the structured statement language of [WpVcTypes]:
    - assignments and stores produce [PLet] state updates guarded by the
      write obligations of every enclosing frame (loop / function
      assigns);
    - loops follow the upstream rule (cfgCalculus.ml:262-301): establish
      the invariant, havoc the loop assigns, assume the invariant, prove
      the body against "invariant + variant decrease" (normal and
      [continue] exits), [break] exits to the continuation;
    - [switch] with C fallthrough: each case guarded by the first match,
      [default] by the failure of every case (cfgWP.ml:962-990);
    - calls: bind the formals, prove [requires], havoc the callee assigns
      and formals (the frame of [CfgAnnot.assigns_upper_bound]), assume
      [ensures] with [\old] read at the call site;
    - statement labels snapshot the state ([PSnap]).

    Main theorem [wp_sound]: if every function body satisfies its VC and
    the VC of a statement holds, then every terminating execution of it
    never fails (no assertion, invariant or variant violation), modifies
    only the locations allowed by the enclosing frames, and satisfies the
    postcondition of its outcome.  [wp_sound_function] specializes it to
    function contracts (postcondition and assigns). *)

From Stdlib Require Import ZArith Bool List Lia.
From WpVcVerified Require Import WpVcTypes WpSem WpLabelsLogic.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Visible labels and well-formed statements                                  *)
(* ========================================================================= *)

(** Labels an annotation may read inside the loop nest [K]. *)
Definition visible (K : list nat) (l : label) : bool :=
  match l with
  | LLoop k | LIter k => existsb (Nat.eqb k) K
  | LCallSite => false
  | _ => true
  end.

Definition uok (K : list nat) (p : pred) : bool := pok (visible K) false p.

Definition var_ok (K : list nat) (var : option term) : bool :=
  match var with None => true | Some t => tok (visible K) false t end.

Fixpoint wf (K : list nat) (s : stmt) : bool :=
  match s with
  | SSeq a b | SIf _ a b => wf K a && wf K b
  | SWhile k inv _ var _ b =>
      negb (existsb (Nat.eqb k) K) && uok (k :: K) inv && var_ok (k :: K) var &&
      nolabels b && wf (k :: K) b
  | SAssert p => uok K p
  | SLabel _ s => wf K s
  | SSwitch _ cs => wf_cases K cs
  | _ => true
  end
with wf_cases (K : list nat) (cs : cases) : bool :=
  match cs with
  | CNil => true
  | CCase _ s rest => wf K s && wf_cases K rest
  end.

(** Function contracts: [requires] reads no label and no [\result];
    [ensures] reads [Pre], [Post] and [\result]. *)
Definition ens_labels (l : label) : bool := label_eqb l LPre || label_eqb l LPost.

Definition wf_fd (fd : fdecl) : bool :=
  wf [] (f_body fd) && pok (fun _ => false) false (f_req fd) && pok ens_labels true (f_ens fd).

(* ========================================================================= *)
(* The calculus                                                               *)
(* ========================================================================= *)

Definition tc (e : expr) : term := term_of_expr e.
Definition ptrue_e (e : expr) : pred := PRel RNe (tc e) (TConst 0).
Definition pfalse_e (e : expr) : pred := PRel REq (tc e) (TConst 0).

Definition pin1 (a : aloc) (x : var) (t : term) : pred :=
  match a with
  | ALoc y j => if Nat.eqb x y then PRel REq t (TConst j) else PFalse
  | ARange y lo hi => if Nat.eqb x y then PAnd (PRel RLe (TConst lo) t) (PRel RLe t (TConst hi)) else PFalse
  | AAll y => if Nat.eqb x y then PTrue else PFalse
  end.

Fixpoint pin_alocs (A : list aloc) (x : var) (t : term) : pred :=
  match A with
  | [] => PFalse
  | a :: A' => POr (pin1 a x t) (pin_alocs A' x t)
  end.

(** Write obligation: the written cell belongs to every enclosing frame. *)
Fixpoint frames_pred (F : list (list aloc)) (x : var) (t : term) : pred :=
  match F with
  | [] => PTrue
  | A :: F' => PAnd (pin_alocs A x t) (frames_pred F' x t)
  end.

Definition frames_incl (F : list (list aloc)) (B : list aloc) : bool :=
  forallb (fun A => alocs_incl B A) F.

Definition seq_post (Q : post) (P : pred) : post := mkpost P (q_b Q) (q_c Q) (q_r Q).
Definition switch_post (Q : post) : post := mkpost (q_n Q) (q_n Q) (q_c Q) (q_r Q).
Definition inv_at (k : nat) (inv : pred) : pred := PSnap (LIter k) inv.
Definition body_post (k : nat) (inv : pred) (var : option term) (Q : post) : post :=
  let nxt := PAnd (var_dec k var) (inv_at k inv) in mkpost nxt (q_n Q) nxt (q_r Q).

(** [\old] in a callee postcondition is read at the call site. *)
Definition pre_cs (l : label) : label := if label_eqb l LPre then LCallSite else l.

Fixpoint build_switch (t : term) (ms : list (Z * pred)) (wd : pred) : pred :=
  match ms with
  | [] => wd
  | (z, w) :: ms' =>
      PAnd (PImp (PRel REq t (TConst z)) w) (PImp (PRel RNe t (TConst z)) (build_switch t ms' wd))
  end.

Fixpoint wp (fe : fenv) (F : list (list aloc)) (s : stmt) (Q : post) : pred :=
  match s with
  | SSkip => q_n Q
  | SAssign x e => PAnd (frames_pred F x (TConst 0)) (PLet x (TConst 0) (tc e) (q_n Q))
  | SStore x i e => PAnd (frames_pred F x (tc i)) (PLet x (tc i) (tc e) (q_n Q))
  | SSeq a b => wp fe F a (seq_post Q (wp fe F b Q))
  | SIf c a b => PAnd (PImp (ptrue_e c) (wp fe F a Q)) (PImp (pfalse_e c) (wp fe F b Q))
  | SWhile k inv A var c b =>
      if frames_incl F A then
        PSnap (LLoop k)
          (PAnd (inv_at k inv)
             (PHavoc A
                (PImp (inv_at k inv)
                   (PAnd (PImp (ptrue_e c) (PSnap (LIter k) (wp fe (A :: F) b (body_post k inv var Q))))
                         (PImp (pfalse_e c) (q_n Q))))))
      else PFalse
  | SBreak => q_b Q
  | SContinue => q_c Q
  | SReturn e => PSetRes (tc e) (q_r Q)
  | SAssert p => PAnd p (q_n Q)
  | SLabel n s => PSnap (LStmt n) (wp fe F s Q)
  | SSwitch e cs =>
      let '(_, ms, wd) := wp_cases fe F cs (switch_post Q) in build_switch (tc e) ms wd
  | SCall r f args =>
      match fe f with
      | None => PFalse
      | Some fd =>
          if frames_incl F (ALoc r 0 :: call_alocs fd) then
            PBind (f_formals fd) (map tc args)
              (PAnd (f_req fd)
                 (PSnap LCallSite
                    (PHavoc (call_alocs fd)
                       (PForallRes
                          (PImp (PSnap LPost (prelabel pre_cs (f_ens fd)))
                                (PLet r (TConst 0) TResult (q_n Q)))))))
          else PFalse
      end
  end
with wp_cases (fe : fenv) (F : list (list aloc)) (cs : cases) (Q : post) : pred * list (Z * pred) * pred :=
  match cs with
  | CNil => (q_n Q, [], q_n Q)
  | CCase v s rest =>
      let '(w, ms, wd) := wp_cases fe F rest Q in
      let w' := wp fe F s (seq_post Q w) in
      (w', match v with Some z => (z, w') :: ms | None => ms end,
           match v with None => w' | Some _ => wd end)
  end.

Definition wcases (fe : fenv) (F : list (list aloc)) (cs : cases) (Q : post) : pred :=
  let '(w, _, _) := wp_cases fe F cs Q in w.

(** Postcondition of a function body: [ensures] with [Post] snapshotted. *)
Definition fpost (fd : fdecl) : post :=
  let e := PSnap LPost (f_ens fd) in mkpost (PSetRes (TConst 0) e) PFalse PFalse e.

(** VC of a function: from [requires] at entry, the body meets [ensures]
    and writes only its assigns and formals. *)
Definition fvc (fe : fenv) (fd : fdecl) : pred :=
  PImp (f_req fd) (wp fe [call_alocs fd] (f_body fd) (fpost fd)).

Definition fenv_ok (fe : fenv) : Prop :=
  forall f fd, fe f = Some fd ->
    wf_fd fd = true /\ forall m1, psat (ctx_of (lset nolab LPre m1) m1) (fvc fe fd).

(* ========================================================================= *)
(* Auxiliary lemmas                                                           *)
(* ========================================================================= *)

Definition agree (K : list nat) (c : ctx) (le : lenv) : Prop :=
  forall l, l <> LHere -> visible K l = true -> c_lab c l = le l.

Definition frame_ok (F : list (list aloc)) (m m' : mem) : Prop :=
  forall A, In A F -> agree_out A m m'.

Lemma frame_ok_refl : forall F m, frame_ok F m m.
Proof. intros F m A _; apply agree_out_refl. Qed.

Lemma frame_ok_trans : forall F m1 m2 m3, frame_ok F m1 m2 -> frame_ok F m2 m3 -> frame_ok F m1 m3.
Proof. intros F m1 m2 m3 H1 H2 A HA; eapply agree_out_trans; [apply H1|apply H2]; exact HA. Qed.

Lemma frame_ok_incl : forall F B m m',
  frames_incl F B = true -> agree_out B m m' -> frame_ok F m m'.
Proof.
  intros F B m m' Hi Hb A HA. unfold frames_incl in Hi; rewrite forallb_forall in Hi.
  eapply agree_out_mono; [|exact Hb]. intros x i Hx; eapply alocs_incl_sound; [apply Hi; exact HA | exact Hx].
Qed.

Lemma pin1_sound : forall a x t c, psat c (pin1 a x t) -> in_aloc1 a x (teval c t) = true.
Proof.
  intros a x t c H; destruct a as [y j | y lo hi | y]; simpl in *;
    destruct (Nat.eqb x y); simpl in *; try contradiction.
  - apply Z.eqb_eq; exact H.
  - destruct H as [H1 H2]; apply andb_true_intro; split; apply Z.leb_le; assumption.
  - reflexivity.
Qed.

Lemma pin_alocs_sound : forall A x t c, psat c (pin_alocs A x t) -> in_alocs A x (teval c t) = true.
Proof.
  induction A as [|a A IH]; intros x t c H; cbn [pin_alocs psat] in H; [contradiction|].
  destruct H as [H|H].
  - rewrite in_alocs_cons, (pin1_sound a x t c H); reflexivity.
  - rewrite in_alocs_cons, (IH x t c H); apply orb_true_r.
Qed.

Lemma frames_pred_sound : forall F x t c m v,
  psat c (frames_pred F x t) -> frame_ok F m (upd m x (teval c t) v).
Proof.
  induction F as [|A F IH]; intros x t c m v H B HB; cbn [frames_pred psat In] in *; [contradiction|].
  destruct H as [H1 H2]. destruct HB as [HB|HB].
  - subst B; apply agree_out_upd, pin_alocs_sound, H1.
  - apply (IH x t c m v H2 B HB).
Qed.

Lemma visible_cons_K : forall k K l, visible K l = true -> visible (k :: K) l = true.
Proof. intros k K [] H; simpl in *; try rewrite H; try apply orb_true_r; auto. Qed.

Lemma agree_set_lab : forall K c le l m,
  agree K c le -> agree K (set_lab c l m) (lset le l m).
Proof.
  intros K c le l m H l' Hne Hv; unfold set_lab, lset; simpl.
  destruct (label_eqb l' l); [reflexivity | apply H; assumption].
Qed.

Lemma agree_set_mem : forall K c le m, agree K c le -> agree K (set_mem c m) le.
Proof. intros K c le m H; exact H. Qed.

Lemma agree_set_res : forall K c le v, agree K c le -> agree K (set_res c v) le.
Proof. intros K c le v H; exact H. Qed.

(** Setting an invisible label on either side preserves agreement. *)
Lemma agree_set_lab_l : forall K c le l m, visible K l = false -> agree K c le -> agree K (set_lab c l m) le.
Proof.
  intros K c le l m Hl H l' Hne Hv; unfold set_lab; simpl.
  destruct (label_eqb l' l) eqn:E; [apply label_eqb_spec in E; subst; congruence | apply H; assumption].
Qed.

Lemma agree_lset_r : forall K c le l m, visible K l = false -> agree K c le -> agree K c (lset le l m).
Proof.
  intros K c le l m Hl H l' Hne Hv; unfold lset.
  destruct (label_eqb l' l) eqn:E; [apply label_eqb_spec in E; subst; congruence | apply H; assumption].
Qed.

Lemma map_tc : forall c args, map (teval c) (map tc args) = map (eval (c_mem c)) args.
Proof.
  intros c args; induction args as [|a args IH]; simpl; [reflexivity|].
  unfold tc at 1; rewrite teval_term_of_expr, IH; reflexivity.
Qed.

Lemma post_of_seq : forall Q P o c, o <> ONormal -> post_of (seq_post Q P) o c <-> post_of Q o c.
Proof. intros Q P [] c H; simpl; tauto. Qed.

Lemma pre_cs_here_preserving : here_preserving pre_cs.
Proof.
  split; [reflexivity|]. intros l Hl; unfold pre_cs.
  destruct (label_eqb l LPre); [discriminate | exact Hl].
Qed.

(** Switch dispatch: the formula built from the case table selects the
    continuation of [select v cs]. *)
Fixpoint first_match (v : Z) (ms : list (Z * pred)) : option pred :=
  match ms with
  | [] => None
  | (z, w) :: ms' => if Z.eqb z v then Some w else first_match v ms'
  end.

Lemma build_switch_sound : forall t ms wd c,
  psat c (build_switch t ms wd) ->
  psat c (match first_match (teval c t) ms with Some w => w | None => wd end).
Proof.
  intros t ms wd c; induction ms as [|[z w] ms IH]; simpl; intros H; [exact H|].
  destruct H as [H1 H2]. destruct (Z.eqb_spec z (teval c t)).
  - apply H1; symmetry; exact e.
  - apply IH, H2; intro E; apply n; symmetry; exact E.
Qed.

Lemma wp_cases_table : forall fe F cs Q v,
  let '(w, ms, wd) := wp_cases fe F cs Q in
  w = wcases fe F cs Q /\
  wd = wcases fe F (select_default cs) Q /\
  match select_case v cs with
  | Some cs' => first_match v ms = Some (wcases fe F cs' Q)
  | None => first_match v ms = None
  end.
Proof.
  intros fe F cs Q v; induction cs as [|o s rest IH]; simpl.
  - unfold wcases; simpl; repeat split; reflexivity.
  - unfold wcases at 1; simpl.
    destruct (wp_cases fe F rest Q) as [[w ms] wd] eqn:E; simpl.
    destruct IH as (Hw & Hwd & Hm). destruct o as [z|]; simpl.
    + split; [reflexivity|]. split; [exact Hwd|].
      destruct (Z.eqb z v) eqn:Ez.
      * unfold wcases; simpl; rewrite E; reflexivity.
      * exact Hm.
    + split; [reflexivity|]. split.
      * unfold wcases; simpl; rewrite E; reflexivity.
      * exact Hm.
Qed.

Lemma switch_select_sound : forall fe F e cs Q c,
  psat c (wp fe F (SSwitch e cs) Q) ->
  psat c (wcases fe F (select (eval (c_mem c) e) cs) (switch_post Q)).
Proof.
  intros fe F e cs Q c H; simpl in H.
  pose proof (wp_cases_table fe F cs (switch_post Q) (eval (c_mem c) e)) as Ht.
  destruct (wp_cases fe F cs (switch_post Q)) as [[w ms] wd].
  destruct Ht as (_ & Hwd & Hm).
  apply build_switch_sound in H. unfold tc in H; rewrite teval_term_of_expr in H.
  unfold select. destruct (select_case (eval (c_mem c) e) cs) as [cs'|].
  - rewrite Hm in H; exact H.
  - rewrite Hm in H; subst wd; exact H.
Qed.

Lemma post_switch : forall Q o c, post_of (switch_post Q) o c -> post_of Q (switch_out o) c.
Proof. intros Q [] c H; simpl in *; exact H. Qed.

Lemma callee_le_pre : forall fe m1 body lc m2 o,
  exec fe (lset nolab LPre m1) m1 body lc m2 o -> lc LPre = Some m1.
Proof.
  intros fe m1 body lc m2 o Hx. rewrite (exec_le_other fe _ _ _ _ _ _ Hx LPre) by discriminate.
  unfold lset; simpl; reflexivity.
Qed.

(* ========================================================================= *)
(* Soundness                                                                  *)
(* ========================================================================= *)


Lemma agree_lset_back : forall K c le l m,
  visible K l = false -> agree K c (lset le l m) -> agree K c le.
Proof.
  intros K c le l m Hl H l' Hne Hv. rewrite H by assumption. unfold lset.
  destruct (label_eqb l' l) eqn:E; [apply label_eqb_spec in E; subst; congruence | reflexivity].
Qed.

Lemma loop_lab_agree : forall K k cl le,
  agree K cl le -> c_lab cl (LLoop k) = le (LLoop k) ->
  forall l, l <> LHere -> l <> LIter k -> visible (k :: K) l = true -> c_lab cl l = le l.
Proof.
  intros K k cl le H HL l Hne Hni Hv. destruct l; simpl in Hv; try (apply H; [exact Hne | reflexivity]).
  - apply orb_prop in Hv as [Hv|Hv].
    + apply Nat.eqb_eq in Hv; subst; exact HL.
    + apply H; [exact Hne | exact Hv].
  - apply orb_prop in Hv as [Hv|Hv].
    + apply Nat.eqb_eq in Hv; subst; contradiction.
    + apply H; [exact Hne | exact Hv].
  - discriminate.
Qed.

Lemma var_dec_ok : forall K k var, var_ok (k :: K) var = true -> pok (visible (k :: K)) false (var_dec k var) = true.
Proof.
  intros K k [t|] H; simpl in *; [|reflexivity].
  unfold lab_ok; simpl; rewrite Nat.eqb_refl, H; reflexivity.
Qed.

Lemma wcases_cons : forall fe F v s rest Q,
  wcases fe F (CCase v s rest) Q = wp fe F s (seq_post Q (wcases fe F rest Q)).
Proof.
  intros fe F v s rest Q; unfold wcases; simpl.
  destruct (wp_cases fe F rest Q) as [[w ms] wd]; reflexivity.
Qed.

Lemma select_case_wf : forall K v cs cs',
  wf_cases K cs = true -> select_case v cs = Some cs' -> wf_cases K cs' = true.
Proof.
  intros K v cs; induction cs as [|[z|] s rest IH]; intros cs' H Hs; simpl in *; try discriminate.
  - destruct (Z.eqb z v); [inversion Hs; subst; simpl; exact H|].
    apply andb_prop in H as [_ H]; eauto.
  - apply andb_prop in H as [_ H]; eauto.
Qed.

Lemma select_default_wf : forall K cs, wf_cases K cs = true -> wf_cases K (select_default cs) = true.
Proof.
  intros K cs; induction cs as [|[z|] s rest IH]; intros H; simpl in *; auto.
  apply andb_prop in H as [_ H]; auto.
Qed.

Lemma select_wf : forall K v cs, wf_cases K cs = true -> wf_cases K (select v cs) = true.
Proof.
  intros K v cs H; unfold select; destruct (select_case v cs) eqn:E;
    [eapply select_case_wf; eauto | apply select_default_wf; exact H].
Qed.

Lemma call_frame : forall fd r m m2 vs v,
  agree_out (call_alocs fd) (bind m (f_formals fd) vs) m2 ->
  agree_out (ALoc r 0 :: call_alocs fd) m (upd m2 r 0 v).
Proof.
  intros fd r m m2 vs v H.
  assert (Hc : forall x0 i0, in_alocs (call_alocs fd) x0 i0 = true ->
                             in_alocs (ALoc r 0 :: call_alocs fd) x0 i0 = true)
    by (intros x0 i0 Hin; rewrite in_alocs_cons, Hin; apply orb_true_r).
  eapply agree_out_trans; [eapply agree_out_trans|].
  - eapply agree_out_mono; [|apply (agree_out_bind (f_formals fd) vs m)].
    intros x0 i0 Hin; apply Hc; unfold call_alocs; apply incl_app_r; exact Hin.
  - eapply agree_out_mono; [|exact H]. exact Hc.
  - apply agree_out_upd; rewrite in_alocs_cons; simpl; rewrite Nat.eqb_refl; reflexivity.
Qed.

(** The callee VC at the bound formals, from the caller's [requires]. *)
Lemma callee_vc : forall fe f fd c m1, fenv_ok fe -> fe f = Some fd ->
  c_log c = log0 -> psat (set_mem c m1) (f_req fd) ->
  wf [] (f_body fd) = true /\ pok ens_labels true (f_ens fd) = true /\
  psat (ctx_of (lset nolab LPre m1) m1) (wp fe [call_alocs fd] (f_body fd) (fpost fd)).
Proof.
  intros fe f fd c m1 Hfe Hf Hg Hreq. destruct (Hfe f fd Hf) as [Hwf Hvc].
  unfold wf_fd in Hwf; apply andb_prop in Hwf as [Hwf He]; apply andb_prop in Hwf as [Hwb Hr].
  split; [exact Hwb|]. split; [exact He|]. apply (Hvc m1).
  apply (psat_ctx_ext (fun _ => false) false (f_req fd) (set_mem c m1)); simpl; auto; [discriminate|].
  intros l _ E; discriminate.
Qed.

Section Sound.
Variable fe : fenv.
Hypothesis Hfe : fenv_ok fe.

Definition P_exec (le : lenv) (m : mem) (s : stmt) (le' : lenv) (m' : mem) (o : outcome) : Prop :=
  forall K F Q c, wf K s = true -> c_mem c = m -> c_log c = log0 -> agree K c le ->
  psat c (wp fe F s Q) ->
  frame_ok F m m' /\
  exists c', c_mem c' = m' /\ c_log c' = log0 /\ agree K c' le' /\ post_of Q o c'.

Definition loop_body_f (F : list (list aloc)) (k : nat) (inv : pred) (A : list aloc)
    (var : option term) (c : expr) (b : stmt) (Q : post) : pred :=
  PImp (inv_at k inv)
       (PAnd (PImp (ptrue_e c) (PSnap (LIter k) (wp fe (A :: F) b (body_post k inv var Q))))
             (PImp (pfalse_e c) (q_n Q))).

Definition P_loop (le : lenv) (m : mem) (k : nat) (inv : pred) (var : option term) (c : expr)
    (b : stmt) (m' : mem) (o : outcome) : Prop :=
  forall K F Q A cl,
  wf K (SWhile k inv A var c b) = true -> c_log cl = log0 ->
  agree K cl le -> c_lab cl (LLoop k) = le (LLoop k) ->
  agree_out A (c_mem cl) m -> psat (set_mem cl m) (inv_at k inv) ->
  psat cl (PHavoc A (loop_body_f F k inv A var c b Q)) ->
  agree_out A (c_mem cl) m' /\
  exists c', c_mem c' = m' /\ c_log c' = log0 /\ agree K c' le /\ post_of Q o c'.

Definition P_cases (le : lenv) (m : mem) (cs : cases) (le' : lenv) (m' : mem) (o : outcome) : Prop :=
  forall K F Q c, wf_cases K cs = true -> c_mem c = m -> c_log c = log0 -> agree K c le ->
  psat c (wcases fe F cs Q) ->
  frame_ok F m m' /\
  exists c', c_mem c' = m' /\ c_log c' = log0 /\ agree K c' le' /\ post_of Q o c'.

(** Transfer of a loop-head invariant between the WP context and the
    execution label environment. *)
Lemma inv_transfer : forall K k inv c1 c2 m,
  uok (k :: K) inv = true -> c_log c1 = c_log c2 ->
  (forall l, l <> LHere -> l <> LIter k -> visible (k :: K) l = true -> c_lab c1 l = c_lab c2 l) ->
  psat (set_mem c1 m) (inv_at k inv) -> psat (set_mem c2 m) (inv_at k inv).
Proof.
  intros K k inv c1 c2 m Hok Hg HL H; unfold inv_at in *; simpl in *.
  apply (psat_ctx_ext (visible (k :: K)) false inv
           (set_lab (set_mem c1 m) (LIter k) m) (set_lab (set_mem c2 m) (LIter k) m) Hok);
    simpl; auto; [discriminate|].
  intros l Hne Hv. destruct (label_eqb l (LIter k)) eqn:E; [reflexivity|].
  apply HL; auto. apply label_eqb_false; exact E.
Qed.

Lemma loop_agree_iter : forall K k cl le m,
  agree K cl le -> c_lab cl (LLoop k) = le (LLoop k) ->
  agree (k :: K) (set_lab (set_mem cl m) (LIter k) m) (lset le (LIter k) m).
Proof.
  intros K k cl le m H HL l Hne Hv; unfold set_lab, lset; simpl.
  destruct (label_eqb l (LIter k)) eqn:E; [reflexivity|].
  destruct l; simpl in Hv; try (apply H; [exact Hne | reflexivity]).
  - apply orb_prop in Hv as [Hv|Hv].
    + apply Nat.eqb_eq in Hv; subst; exact HL.
    + apply H; [exact Hne | exact Hv].
  - apply orb_prop in Hv as [Hv|Hv].
    + apply Nat.eqb_eq in Hv; subst; rewrite label_eqb_refl in E; discriminate.
    + apply H; [exact Hne | exact Hv].
  - discriminate.
Qed.

Lemma agree_drop_k : forall K k c le, agree (k :: K) c le -> agree K c le.
Proof. intros K k c le H l Hne Hv; apply H; [exact Hne | apply visible_cons_K; exact Hv]. Qed.

Lemma agree_iter_back : forall K k c le m,
  negb (existsb (Nat.eqb k) K) = true ->
  agree K c (lset le (LIter k) m) -> agree K c le.
Proof.
  intros K k c le m Hk H l Hne Hv. rewrite H by assumption. unfold lset.
  destruct (label_eqb l (LIter k)) eqn:E; [|reflexivity].
  apply label_eqb_spec in E; subst; simpl in Hv. rewrite Hv in Hk; discriminate.
Qed.

Theorem wp_sound_mut :
  (forall le m s le' m' o, exec fe le m s le' m' o -> P_exec le m s le' m' o) /\
  (forall le m k inv var c b m' o, exec_loop fe le m k inv var c b m' o -> P_loop le m k inv var c b m' o) /\
  (forall le m cs le' m' o, exec_cases fe le m cs le' m' o -> P_cases le m cs le' m' o).
Proof.
  apply (exec_combined fe
    (fun le m s le' m' o _ => P_exec le m s le' m' o)
    (fun le m k inv var c b m' o _ => P_loop le m k inv var c b m' o)
    (fun le m cs le' m' o _ => P_cases le m cs le' m' o));
    unfold P_exec, P_loop, P_cases.
  (* X_Skip *)
  - intros le m K F Q c Hwf Hm Hg Ha H. split; [apply frame_ok_refl|]. exists c; auto.
  (* X_Assign *)
  - intros le m x e K F Q c Hwf Hm Hg Ha H. subst m. destruct H as [Hf Hl]. split.
    + exact (frames_pred_sound F x (TConst 0) c (c_mem c) _ Hf).
    + simpl in Hl; unfold tc in Hl; rewrite teval_term_of_expr in Hl.
      exists (set_mem c (upd (c_mem c) x 0 (eval (c_mem c) e))); split; [reflexivity|]; split; [exact Hg|]; split; [exact Ha|]; exact Hl.
  (* X_Store *)
  - intros le m x i e K F Q c Hwf Hm Hg Ha H. subst m. destruct H as [Hf Hl]. split.
    + pose proof (frames_pred_sound F x (tc i) c (c_mem c) (eval (c_mem c) e) Hf) as Hfr.
      unfold tc in Hfr; rewrite teval_term_of_expr in Hfr; exact Hfr.
    + simpl in Hl; unfold tc in Hl; rewrite !teval_term_of_expr in Hl.
      exists (set_mem c (upd (c_mem c) x (eval (c_mem c) i) (eval (c_mem c) e))); split; [reflexivity|]; split; [exact Hg|]; split; [exact Ha|]; exact Hl.
  (* X_SeqN *)
  - intros le m s1 s2 le1 m1 le2 m2 o _ IH1 _ IH2 K F Q c Hwf Hm Hg Ha H.
    simpl in Hwf; apply andb_prop in Hwf as [Hw1 Hw2].
    destruct (IH1 K F _ c Hw1 Hm Hg Ha H) as [Hf1 [c1 (Hm1 & Hg1 & Ha1 & Hp1)]].
    destruct (IH2 K F Q c1 Hw2 Hm1 Hg1 Ha1 Hp1) as [Hf2 R].
    split; [eapply frame_ok_trans; eauto | exact R].
  (* X_SeqA *)
  - intros le m s1 s2 le1 m1 o _ IH1 Hn K F Q c Hwf Hm Hg Ha H.
    simpl in Hwf; apply andb_prop in Hwf as [Hw1 _].
    destruct (IH1 K F _ c Hw1 Hm Hg Ha H) as [Hf1 [c1 (Hm1 & Hg1 & Ha1 & Hp1)]].
    split; [exact Hf1|]. exists c1; repeat split; auto. exact (proj1 (post_of_seq Q _ o c1 Hn) Hp1).
  (* X_If *)
  - intros le m ce s1 s2 le' m' o _ IH K F Q c Hwf Hm Hg Ha H.
    simpl in Hwf; apply andb_prop in Hwf as [Hw1 Hw2]. destruct H as [H1 H2].
    unfold ptrue_e, pfalse_e, tc in H1, H2; simpl in H1, H2; rewrite teval_term_of_expr, Hm in H1, H2.
    revert IH; destruct (Z.eqb_spec (eval m ce) 0) as [E|E]; intros IH.
    + exact (IH K F Q c Hw2 Hm Hg Ha (H2 E)).
    + exact (IH K F Q c Hw1 Hm Hg Ha (H1 E)).
  (* X_While *)
  - intros le m k inv A var ce b m' o _ IH K F Q c Hwf Hm Hg Ha H. subst m.
    simpl in H. destruct (frames_incl F A) eqn:Hi; [|contradiction]. destruct H as [Hinv Hhav].
    assert (Hk : visible K (LLoop k) = false).
    { simpl in Hwf; repeat (apply andb_prop in Hwf as [Hwf ?]). simpl.
      apply negb_true_iff in Hwf; exact Hwf. }
    destruct (IH K F Q A (set_lab c (LLoop k) (c_mem c)) Hwf Hg) as [HA [c' (Hm' & Hg' & Ha' & Hp')]].
    + apply agree_set_lab; exact Ha.
    + simpl; unfold lset; simpl; rewrite ?label_eqb_refl, ?Nat.eqb_refl; reflexivity.
    + apply agree_out_refl.
    + exact Hinv.
    + exact Hhav.
    + split; [eapply frame_ok_incl; eauto|]. exists c'; repeat split; auto.
      eapply agree_lset_back; eauto.
  (* X_Break *)
  - intros le m K F Q c Hwf Hm Hg Ha H. split; [apply frame_ok_refl|]. exists c; auto.
  (* X_Continue *)
  - intros le m K F Q c Hwf Hm Hg Ha H. split; [apply frame_ok_refl|]. exists c; auto.
  (* X_Return *)
  - intros le m e K F Q c Hwf Hm Hg Ha H. split; [apply frame_ok_refl|]. exists c; repeat split; auto.
    simpl in *; unfold tc in H; rewrite teval_term_of_expr, Hm in H; exact H.
  (* X_AssertOk *)
  - intros le m p _ K F Q c Hwf Hm Hg Ha H. split; [apply frame_ok_refl|]. exists c; repeat split; auto.
    destruct H as [_ H]; exact H.
  (* X_AssertFail *)
  - intros le m p Hn K F Q c Hwf Hm Hg Ha H. exfalso; apply Hn. destruct H as [H _].
    unfold sat_at. apply (psat_ctx_ext (visible K) false p c (ctx_of le m) Hwf); simpl;
      try (intro E; discriminate E); try assumption; try (intros l Hne Hv; apply Ha; assumption).
  (* X_Label *)
  - intros le m n s le' m' o _ IH K F Q c Hwf Hm Hg Ha H. simpl in Hwf, H. subst m.
    exact (IH K F Q (set_lab c (LStmt n) (c_mem c)) Hwf eq_refl Hg (agree_set_lab K c le (LStmt n) (c_mem c) Ha) H).
  (* X_Switch *)
  - intros le m e cs le' m' o _ IH K F Q c Hwf Hm Hg Ha H. simpl in Hwf.
    apply switch_select_sound in H. rewrite Hm in H.
    destruct (IH K F (switch_post Q) c (select_wf K _ cs Hwf) Hm Hg Ha H) as [Hf [c' (Hm' & Hg' & Ha' & Hp')]].
    split; [exact Hf|]. exists c'; repeat split; auto. apply post_switch; exact Hp'.
  (* X_Call *)
  - intros le m r f args fd lc m2 o v Hf Hx IH Hres K F Q c Hwf Hm Hg Ha H. subst m.
    simpl in H; rewrite Hf in H. destruct (frames_incl F (ALoc r 0 :: call_alocs fd)) eqn:Hi; [|contradiction].
    simpl in H; rewrite map_tc in H.
    set (m1 := bind (c_mem c) (f_formals fd) (map (eval (c_mem c)) args)) in *.
    destruct H as [Hreq Hrest].
    destruct (callee_vc fe f fd c m1 Hfe Hf Hg Hreq) as (Hwb & Hens_ok & Hvc).
    destruct (IH [] [call_alocs fd] (fpost fd) (ctx_of (lset nolab LPre m1) m1) Hwb eq_refl eq_refl
                (fun l _ _ => eq_refl) Hvc) as [Hfr [c2 (Hm2 & Hg2 & Ha2 & Hp2)]].
    assert (HA : agree_out (call_alocs fd) m1 m2) by (apply Hfr; left; reflexivity).
    assert (Hens : psat (set_res c2 v) (PSnap LPost (f_ens fd))).
    { destruct o; simpl in Hres; inversion Hres; subst; simpl in Hp2; first [contradiction | exact Hp2]. }
    simpl in Hrest. specialize (Hrest m2 HA v).
    set (Y := set_res (set_mem (set_lab (set_mem c m1) LCallSite m1) m2) v) in *.
    assert (Hpre : lc LPre = Some m1) by (eapply callee_le_pre; exact Hx).
    assert (Hens' : psat Y (PSnap LPost (prelabel pre_cs (f_ens fd)))).
    { simpl. apply (prelabel_sound pre_cs pre_cs_here_preserving ens_labels true (f_ens fd) _ Hens_ok).
      simpl in Hens.
      apply (psat_ctx_ext ens_labels true (f_ens fd) (set_lab (set_res c2 v) LPost (c_mem (set_res c2 v)))
               _ Hens_ok); simpl; try congruence; try (intros _; reflexivity);
        try (intros l Hne Hl; unfold ens_labels in Hl; apply orb_prop in Hl as [Hl|Hl];
             apply label_eqb_spec in Hl; subst l; simpl;
             [rewrite (Ha2 LPre ltac:(discriminate) eq_refl), Hpre; reflexivity | congruence]). }
    specialize (Hrest Hens'). simpl in Hrest.
    split.
    + eapply frame_ok_incl; [exact Hi|]. eapply call_frame; exact HA.
    + exists (set_mem Y (upd m2 r 0 v)); split; [reflexivity|]; split; [exact Hg|]; split; [|exact Hrest].
      apply agree_set_lab_l; [reflexivity | exact Ha].
  (* X_CallFail *)
  - intros le m r f args fd lc m2 Hf Hx IH K F Q c Hwf Hm Hg Ha H. subst m. exfalso.
    simpl in H; rewrite Hf in H. destruct (frames_incl F (ALoc r 0 :: call_alocs fd)); [|contradiction].
    simpl in H; rewrite map_tc in H. destruct H as [Hreq _].
    set (m1 := bind (c_mem c) (f_formals fd) (map (eval (c_mem c)) args)) in *.
    destruct (callee_vc fe f fd c m1 Hfe Hf Hg Hreq) as (Hwb & _ & Hvc).
    destruct (IH [] [call_alocs fd] (fpost fd) (ctx_of (lset nolab LPre m1) m1) Hwb eq_refl eq_refl
                (fun l _ _ => eq_refl) Hvc)
      as [_ [c2 (_ & _ & _ & Hp2)]].
    exact Hp2.
  (* L_InvFail *)
  - intros le m k inv var ce b Hn K F Q A cl Hwf Hg Ha HL Hfr Hinv Hhav. exfalso; apply Hn.
    simpl in Hwf; apply andb_prop in Hwf as [Hwf _]; apply andb_prop in Hwf as [Hwf _];
      apply andb_prop in Hwf as [Hwf _]; apply andb_prop in Hwf as [_ Hok].
    exact (inv_transfer K k inv cl (ctx_of le m) m Hok Hg (loop_lab_agree K k cl le Ha HL) Hinv).
  (* L_Exit *)
  - intros le m k inv var ce b _ He K F Q A cl Hwf Hg Ha HL Hfr Hinv Hhav.
    specialize (Hhav m Hfr Hinv). destruct Hhav as [_ H2].
    split; [exact Hfr|]. exists (set_mem cl m); repeat split; auto.
    apply H2. unfold pfalse_e, tc; simpl; rewrite teval_term_of_expr; exact He.
  (* L_Break *)
  - intros le m k inv var ce b lb m1 _ Hne Hx IH K F Q A cl Hwf Hg Ha HL Hfr Hinv Hhav.
    pose proof Hwf as Hwf0.
    simpl in Hwf; apply andb_prop in Hwf as [Hwf Hwb]; apply andb_prop in Hwf as [Hwf Hnl];
      apply andb_prop in Hwf as [Hwf _]; apply andb_prop in Hwf as [Hk _].
    specialize (Hhav m Hfr Hinv). destruct Hhav as [H1 _].
    assert (Hb := H1 ltac:(unfold ptrue_e, tc; simpl; rewrite teval_term_of_expr; exact Hne)).
    simpl in Hb.
    destruct (IH (k :: K) (A :: F) (body_post k inv var Q) (set_lab (set_mem cl m) (LIter k) m) Hwb eq_refl Hg
                (loop_agree_iter K k cl le m Ha HL) Hb) as [Hf [c' (Hm' & Hg' & Ha' & Hp')]].
    split; [eapply agree_out_trans; [exact Hfr | apply Hf; left; reflexivity]|].
    exists c'; repeat split; auto.
    rewrite (exec_nolabels_le fe _ _ _ _ _ _ Hx Hnl) in Ha'.
    eapply agree_iter_back; [exact Hk | eapply agree_drop_k; exact Ha'].
  (* L_Return *)
  - intros le m k inv var ce b lb m1 v _ Hne Hx IH K F Q A cl Hwf Hg Ha HL Hfr Hinv Hhav.
    simpl in Hwf; apply andb_prop in Hwf as [Hwf Hwb]; apply andb_prop in Hwf as [Hwf Hnl];
      apply andb_prop in Hwf as [Hwf _]; apply andb_prop in Hwf as [Hk _].
    specialize (Hhav m Hfr Hinv). destruct Hhav as [H1 _].
    assert (Hb := H1 ltac:(unfold ptrue_e, tc; simpl; rewrite teval_term_of_expr; exact Hne)).
    simpl in Hb.
    destruct (IH (k :: K) (A :: F) (body_post k inv var Q) (set_lab (set_mem cl m) (LIter k) m) Hwb eq_refl Hg
                (loop_agree_iter K k cl le m Ha HL) Hb) as [Hf [c' (Hm' & Hg' & Ha' & Hp')]].
    split; [eapply agree_out_trans; [exact Hfr | apply Hf; left; reflexivity]|].
    exists c'; repeat split; auto.
    rewrite (exec_nolabels_le fe _ _ _ _ _ _ Hx Hnl) in Ha'.
    eapply agree_iter_back; [exact Hk | eapply agree_drop_k; exact Ha'].
  (* L_BodyFail *)
  - intros le m k inv var ce b lb m1 _ Hne Hx IH K F Q A cl Hwf Hg Ha HL Hfr Hinv Hhav. exfalso.
    simpl in Hwf; apply andb_prop in Hwf as [Hwf Hwb].
    specialize (Hhav m Hfr Hinv). destruct Hhav as [H1 _].
    assert (Hb := H1 ltac:(unfold ptrue_e, tc; simpl; rewrite teval_term_of_expr; exact Hne)).
    simpl in Hb.
    destruct (IH (k :: K) (A :: F) (body_post k inv var Q) (set_lab (set_mem cl m) (LIter k) m) Hwb eq_refl Hg
                (loop_agree_iter K k cl le m Ha HL) Hb) as [_ [c' (_ & _ & _ & Hp')]].
    exact Hp'.
  (* L_VarFail *)
  - intros le m k inv var ce b lb m1 o _ Hne Hx IH Hco Hnv K F Q A cl Hwf Hg Ha HL Hfr Hinv Hhav. exfalso.
    simpl in Hwf; apply andb_prop in Hwf as [Hwf Hwb]; apply andb_prop in Hwf as [Hwf Hnl];
      apply andb_prop in Hwf as [_ Hvo].
    specialize (Hhav m Hfr Hinv). destruct Hhav as [H1 _].
    assert (Hb := H1 ltac:(unfold ptrue_e, tc; simpl; rewrite teval_term_of_expr; exact Hne)).
    simpl in Hb.
    destruct (IH (k :: K) (A :: F) (body_post k inv var Q) (set_lab (set_mem cl m) (LIter k) m) Hwb eq_refl Hg
                (loop_agree_iter K k cl le m Ha HL) Hb) as [_ [c' (Hm' & Hg' & Ha' & Hp')]].
    rewrite (exec_nolabels_le fe _ _ _ _ _ _ Hx Hnl) in Ha'.
    assert (Hd : psat c' (var_dec k var)) by (destruct o; simpl in Hco; try discriminate; destruct Hp'; assumption).
    apply Hnv. unfold sat_at.
    apply (psat_ctx_ext (visible (k :: K)) false (var_dec k var) c' _ (var_dec_ok K k var Hvo)); simpl;
      try (intro E; discriminate E); try assumption; try congruence;
      try (intros l Hne' Hv; apply Ha'; assumption).
  (* L_Iter *)
  - intros le m k inv var ce b lb m1 o m2 o2 _ Hne Hx IH Hco _ _ IHl K F Q A cl Hwf Hg Ha HL Hfr Hinv Hhav.
    pose proof Hwf as Hwf0.
    simpl in Hwf; apply andb_prop in Hwf as [Hwf Hwb]; apply andb_prop in Hwf as [Hwf Hnl];
      apply andb_prop in Hwf as [Hwf _]; apply andb_prop in Hwf as [_ Hok].
    pose proof Hhav as Hhav0.
    specialize (Hhav m Hfr Hinv). destruct Hhav as [H1 _].
    assert (Hb := H1 ltac:(unfold ptrue_e, tc; simpl; rewrite teval_term_of_expr; exact Hne)).
    simpl in Hb.
    destruct (IH (k :: K) (A :: F) (body_post k inv var Q) (set_lab (set_mem cl m) (LIter k) m) Hwb eq_refl Hg
                (loop_agree_iter K k cl le m Ha HL) Hb) as [Hf [c' (Hm' & Hg' & Ha' & Hp')]].
    rewrite (exec_nolabels_le fe _ _ _ _ _ _ Hx Hnl) in Ha'.
    assert (Hi : psat c' (inv_at k inv)) by (destruct o; simpl in Hco; try discriminate; destruct Hp'; assumption).
    apply (IHl K F Q A cl Hwf0 Hg Ha HL).
    + eapply agree_out_trans; [exact Hfr | apply Hf; left; reflexivity].
    + destruct c' as [mc Lc gc rc]; simpl in *; subst mc.
      apply (inv_transfer K k inv (mkctx m1 Lc gc rc) cl m1 Hok); simpl; [congruence| |exact Hi].
      intros l Hne' Hni Hv. pose proof (Ha' l Hne' Hv) as E1; simpl in E1; rewrite E1. unfold lset.
      destruct (label_eqb l (LIter k)) eqn:E; [apply label_eqb_spec in E; contradiction|].
      symmetry; apply (loop_lab_agree K k cl le Ha HL); assumption.
    + exact Hhav0.
  (* C_Nil *)
  - intros le m K F Q c Hwf Hm Hg Ha H. split; [apply frame_ok_refl|]. exists c; auto.
  (* C_ConsN *)
  - intros le m v s rest le1 m1 le2 m2 o _ IH1 _ IH2 K F Q c Hwf Hm Hg Ha H.
    simpl in Hwf; apply andb_prop in Hwf as [Hw1 Hw2]. rewrite wcases_cons in H.
    destruct (IH1 K F _ c Hw1 Hm Hg Ha H) as [Hf1 [c1 (Hm1 & Hg1 & Ha1 & Hp1)]].
    destruct (IH2 K F Q c1 Hw2 Hm1 Hg1 Ha1 Hp1) as [Hf2 R].
    split; [eapply frame_ok_trans; eauto | exact R].
  (* C_ConsA *)
  - intros le m v s rest le1 m1 o _ IH1 Hn K F Q c Hwf Hm Hg Ha H.
    simpl in Hwf; apply andb_prop in Hwf as [Hw1 _]. rewrite wcases_cons in H.
    destruct (IH1 K F _ c Hw1 Hm Hg Ha H) as [Hf1 [c1 (Hm1 & Hg1 & Ha1 & Hp1)]].
    split; [exact Hf1|]. exists c1; repeat split; auto. exact (proj1 (post_of_seq Q _ o c1 Hn) Hp1).
Qed.

(** Soundness of the WP calculus for statements. *)
Theorem wp_sound : forall le m s le' m' o K F Q c,
  exec fe le m s le' m' o -> wf K s = true -> c_mem c = m -> c_log c = log0 -> agree K c le ->
  psat c (wp fe F s Q) ->
  o <> OFail /\ frame_ok F m m' /\
  exists c', c_mem c' = m' /\ c_log c' = log0 /\ agree K c' le' /\ post_of Q o c'.
Proof.
  intros le m s le' m' o K F Q c Hx Hwf Hm Hg Ha H.
  destruct wp_sound_mut as [Hs _].
  destruct (Hs _ _ _ _ _ _ Hx K F Q c Hwf Hm Hg Ha H) as [Hf [c' (H1 & H2 & H3 & H4)]].
  split; [intro; subst o; exact H4|]. split; [exact Hf|]. exists c'; auto.
Qed.

(** Function contracts: a body called in a state satisfying [requires]
    never fails, writes only its assigns and formals, and its result
    satisfies [ensures] ([\old] = entry state, [Post] = exit state). *)
Theorem wp_sound_function : forall f fd m1 lc m2 o,
  fe f = Some fd -> sat_at (lset nolab LPre m1) m1 (f_req fd) ->
  exec fe (lset nolab LPre m1) m1 (f_body fd) lc m2 o ->
  o <> OFail /\ agree_out (call_alocs fd) m1 m2 /\
  forall v, result_of o = Some v ->
  exists c', c_mem c' = m2 /\ c_lab c' LPre = Some m1 /\ psat (set_res c' v) (PSnap LPost (f_ens fd)).
Proof.
  intros f fd m1 lc m2 o Hf Hreq Hx.
  destruct (callee_vc fe f fd (ctx_of (lset nolab LPre m1) m1) m1 Hfe Hf eq_refl Hreq) as (Hwb & _ & Hvc).
  destruct (wp_sound _ _ _ _ _ _ [] [call_alocs fd] (fpost fd) (ctx_of (lset nolab LPre m1) m1) Hx Hwb eq_refl eq_refl
              (fun l _ _ => eq_refl) Hvc) as (Hnf & Hfr & c' & Hm' & _ & Ha' & Hp').
  split; [exact Hnf|]. split; [apply Hfr; left; reflexivity|].
  intros v Hv. exists c'. split; [exact Hm'|]. split.
  - rewrite (Ha' LPre ltac:(discriminate) eq_refl). eapply callee_le_pre; exact Hx.
  - destruct o; simpl in Hv; inversion Hv; subst; simpl in Hp'; exact Hp'.
Qed.

End Sound.
