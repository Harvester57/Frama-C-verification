(* TracesTypes.v: Core types, decidable equality, and representation for the
   verified Frama-C 34.0~beta Eva Traces abstract domain (traces_domain.ml). *)

From Stdlib Require Import Bool List ZArith Lia.
Import ListNotations.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Node and identifier types (all Z, extracting to Zarith_shim.z)          *)
(* -------------------------------------------------------------------------- *)

Definition node : Type := Z.
Definition node_start : node := 0.
Definition node_dumb : node := -1.

(* Canonical message codes for Eva lifecycle transitions. *)
Definition msg_join : Z := 0.
Definition msg_enter_loop : Z := 1.
Definition msg_leave_loop : Z := 2.
Definition msg_start_call : Z := 3.
Definition msg_finalize_call : Z := 4.
Definition msg_init_var : Z := 5.
Definition msg_init_var_type : Z := 6.
Definition msg_logic_assign : Z := 7.
Definition msg_builtin : Z := 8.
Definition msg_spec : Z := 9.

(* -------------------------------------------------------------------------- *)
(* 2. Concrete execution trace alphabet                                       *)
(* -------------------------------------------------------------------------- *)

Inductive trace_event : Type :=
| EvAssign (ki : Z) (lv : Z) (ty : Z) (e : Z)
| EvAssume (sid : Z) (e : Z) (pos : bool)
| EvEnterScope (kf : Z) (vars : list Z)
| EvLeaveScope (kf : Z) (vars : list Z)
| EvCallDeclared (kf : Z) (args : list Z) (ret : option Z)
| EvMsg (m : Z).

Definition concrete_trace : Type := list trace_event.

Fixpoint zlist_eqb (l1 l2 : list Z) : bool :=
  match l1, l2 with
  | [], [] => true
  | x1 :: r1, x2 :: r2 => Z.eqb x1 x2 && zlist_eqb r1 r2
  | _, _ => false
  end.

Definition zopt_eqb (o1 o2 : option Z) : bool :=
  match o1, o2 with
  | None, None => true
  | Some x1, Some x2 => Z.eqb x1 x2
  | _, _ => false
  end.

Definition trace_event_eqb (e1 e2 : trace_event) : bool :=
  match e1, e2 with
  | EvAssign ki1 lv1 ty1 ex1, EvAssign ki2 lv2 ty2 ex2 =>
      Z.eqb ki1 ki2 && Z.eqb lv1 lv2 && Z.eqb ty1 ty2 && Z.eqb ex1 ex2
  | EvAssume s1 ex1 b1, EvAssume s2 ex2 b2 =>
      Z.eqb s1 s2 && Z.eqb ex1 ex2 && Bool.eqb b1 b2
  | EvEnterScope kf1 vs1, EvEnterScope kf2 vs2 =>
      Z.eqb kf1 kf2 && zlist_eqb vs1 vs2
  | EvLeaveScope kf1 vs1, EvLeaveScope kf2 vs2 =>
      Z.eqb kf1 kf2 && zlist_eqb vs1 vs2
  | EvCallDeclared kf1 args1 r1, EvCallDeclared kf2 args2 r2 =>
      Z.eqb kf1 kf2 && zlist_eqb args1 args2 && zopt_eqb r1 r2
  | EvMsg m1, EvMsg m2 =>
      Z.eqb m1 m2
  | _, _ => false
  end.

Lemma zlist_eqb_spec : forall l1 l2, zlist_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [|x1 r1 IH]; intros [|x2 r2]; simpl; split; intro H; try congruence.
  - apply andb_true_iff in H as [Hx Hr].
    apply Z.eqb_eq in Hx. apply IH in Hr. subst. reflexivity.
  - inversion H; subst. apply andb_true_iff; split.
    + apply Z.eqb_refl.
    + apply IH; reflexivity.
Qed.

Lemma zopt_eqb_spec : forall o1 o2, zopt_eqb o1 o2 = true <-> o1 = o2.
Proof.
  intros [x1|] [x2|]; simpl; split; intro H; try congruence.
  - apply Z.eqb_eq in H. subst. reflexivity.
  - inversion H; subst. apply Z.eqb_refl.
Qed.

Theorem trace_event_eqb_spec : forall e1 e2,
  trace_event_eqb e1 e2 = true <-> e1 = e2.
Proof.
  intros e1 e2; destruct e1, e2; simpl; split; intro H; try congruence.
  - apply andb_true_iff in H as [H1 H2].
    apply andb_true_iff in H1 as [H3 H4].
    apply andb_true_iff in H3 as [H5 H6].
    apply Z.eqb_eq in H5, H6, H4, H2. subst. reflexivity.
  - inversion H; subst. repeat rewrite Z.eqb_refl. reflexivity.
  - apply andb_true_iff in H as [H1 H2].
    apply andb_true_iff in H1 as [H3 H4].
    apply Z.eqb_eq in H3, H4. apply Bool.eqb_prop in H2. subst. reflexivity.
  - inversion H; subst. rewrite !Z.eqb_refl, Bool.eqb_reflx. reflexivity.
  - apply andb_true_iff in H as [Hk Hv].
    apply Z.eqb_eq in Hk. apply zlist_eqb_spec in Hv. subst. reflexivity.
  - inversion H; subst. rewrite Z.eqb_refl. apply zlist_eqb_spec; reflexivity.
  - apply andb_true_iff in H as [Hk Hv].
    apply Z.eqb_eq in Hk. apply zlist_eqb_spec in Hv. subst. reflexivity.
  - inversion H; subst. rewrite Z.eqb_refl. apply zlist_eqb_spec; reflexivity.
  - apply andb_true_iff in H as [H1 H2].
    apply andb_true_iff in H1 as [H3 H4].
    apply Z.eqb_eq in H3. apply zlist_eqb_spec in H4. apply zopt_eqb_spec in H2.
    subst. reflexivity.
  - inversion H; subst.
    rewrite Z.eqb_refl.
    assert (H1 : zlist_eqb args0 args0 = true) by (apply zlist_eqb_spec; reflexivity).
    assert (H2 : zopt_eqb ret0 ret0 = true) by (apply zopt_eqb_spec; reflexivity).
    rewrite H1, H2. reflexivity.
  - apply Z.eqb_eq in H. subst. reflexivity.
  - inversion H; subst. apply Z.eqb_refl.
Qed.

Theorem trace_event_eqb_refl : forall e, trace_event_eqb e e = true.
Proof.
  intro e. apply trace_event_eqb_spec. reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. Abstract trace graph transitions and edges                              *)
(* -------------------------------------------------------------------------- *)

Unset Elimination Schemes.
Inductive transition : Type :=
| TrEvent (ev : trace_event)
| TrEps
| TrLoop (sid : Z) (start_node : node) (body : list (node * transition * node)).
Set Elimination Schemes.

Definition graph_edge : Type := (node * transition * node)%type.
Definition graph : Type := list graph_edge.

(* Strong induction principle for nested inductive [transition]. *)
Fixpoint transition_ind_strong
  (P : transition -> Prop)
  (H_event : forall ev, P (TrEvent ev))
  (H_eps : P TrEps)
  (H_loop : forall sid s body,
    Forall (fun e => P (snd (fst e))) body ->
    P (TrLoop sid s body))
  (t : transition) : P t :=
  match t with
  | TrEvent ev => H_event ev
  | TrEps => H_eps
  | TrLoop sid s body =>
      H_loop sid s body
        ((fix list_all (l : list (node * transition * node)) :
            Forall (fun e => P (snd (fst e))) l :=
            match l with
            | [] => Forall_nil _
            | (u, tr, v) :: rest =>
                Forall_cons (u, tr, v)
                  (transition_ind_strong P H_event H_eps H_loop tr)
                  (list_all rest)
            end) body)
  end.

Fixpoint transition_eqb (t1 t2 : transition) : bool :=
  match t1, t2 with
  | TrEvent e1, TrEvent e2 => trace_event_eqb e1 e2
  | TrEps, TrEps => true
  | TrLoop sid1 s1 b1, TrLoop sid2 s2 b2 =>
      Z.eqb sid1 sid2 && Z.eqb s1 s2 &&
      (fix edges_eqb (l1 l2 : list (node * transition * node)) : bool :=
         match l1, l2 with
         | [], [] => true
         | (u1, tr1, v1) :: r1, (u2, tr2, v2) :: r2 =>
             Z.eqb u1 u2 && transition_eqb tr1 tr2 && Z.eqb v1 v2 && edges_eqb r1 r2
         | _, _ => false
         end) b1 b2
  | _, _ => false
  end.

Definition edge_eqb (e1 e2 : graph_edge) : bool :=
  match e1, e2 with
  | (u1, tr1, v1), (u2, tr2, v2) =>
      Z.eqb u1 u2 && transition_eqb tr1 tr2 && Z.eqb v1 v2
  end.

Theorem transition_eqb_spec : forall t1 t2,
  transition_eqb t1 t2 = true <-> t1 = t2.
Proof.
  intro t1. induction t1 using transition_ind_strong; intro t2; destruct t2; simpl;
    split; intro Heq; try congruence.
  - apply trace_event_eqb_spec in Heq. subst. reflexivity.
  - inversion Heq; subst. apply trace_event_eqb_refl.
  - apply andb_true_iff in Heq as [Hhead Hbody].
    apply andb_true_iff in Hhead as [Hsid Hs].
    apply Z.eqb_eq in Hsid, Hs. subst.
    f_equal.
    revert body0 Hbody.
    induction body as [|[[u1 tr1] v1] r1 IH]; intros [|[[u2 tr2] v2] r2] Hbody; simpl in *;
      try congruence.
    inversion H; subst.
    apply andb_true_iff in Hbody as [He Hr].
    apply andb_true_iff in He as [Hut Hv].
    apply andb_true_iff in Hut as [Hu Ht].
    apply Z.eqb_eq in Hu, Hv.
    apply H2 in Ht.
    subst. f_equal. apply IH; assumption.
  - inversion Heq; subst. clear Heq.
    rewrite !Z.eqb_refl. simpl.
    revert H. induction body0 as [|[[u tr] v] r IH]; intros HF; simpl; [reflexivity|].
    inversion HF as [| ? ? Htr Hrest]; subst.
    rewrite !Z.eqb_refl.
    assert (Ht : transition_eqb tr tr = true) by (apply Htr; reflexivity).
    rewrite Ht. simpl. apply IH. exact Hrest.
Qed.

Theorem transition_eqb_refl : forall t, transition_eqb t t = true.
Proof.
  intro t. apply transition_eqb_spec. reflexivity.
Qed.

Theorem edge_eqb_spec : forall e1 e2, edge_eqb e1 e2 = true <-> e1 = e2.
Proof.
  intros [[u1 tr1] v1] [[u2 tr2] v2]; simpl; split; intro H.
  - apply andb_true_iff in H as [Hut Hv].
    apply andb_true_iff in Hut as [Hu Ht].
    apply Z.eqb_eq in Hu, Hv.
    apply transition_eqb_spec in Ht.
    subst. reflexivity.
  - inversion H; subst.
    rewrite !Z.eqb_refl, transition_eqb_refl. reflexivity.
Qed.

Theorem edge_eqb_refl : forall e, edge_eqb e e = true.
Proof.
  intro e. apply edge_eqb_spec. reflexivity.
Qed.

Fixpoint edge_mem (e : graph_edge) (g : graph) : bool :=
  match g with
  | [] => false
  | e' :: rest => edge_eqb e e' || edge_mem e rest
  end.

Theorem edge_mem_In : forall e g, edge_mem e g = true <-> In e g.
Proof.
  intros e g. induction g as [|e' rest IH]; simpl; split; intro H.
  - discriminate.
  - contradiction.
  - apply orb_true_iff in H as [Heq | Hin].
    + left. symmetry. apply edge_eqb_spec. exact Heq.
    + right. apply IH. exact Hin.
  - apply orb_true_iff. destruct H as [Heq | Hin].
    + left. subst. apply edge_eqb_refl.
    + right. apply IH. exact Hin.
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. Loop stack, scope kind, and abstract state                              *)
(* -------------------------------------------------------------------------- *)

Inductive loops : Type :=
| LBase (cur : node) (g : graph)
| LOpenLoop (sid : Z) (start_node : node) (last_iter : graph)
            (cur : node) (cur_graph : graph) (outer : loops)
| LUnrollLoop (sid : Z) (outer : loops).

Inductive scope_kind : Type :=
| SkGlobal
| SkFormal (kf : Z) (is_main : bool)
| SkLocal (kf : Z)
| SkResult (kf : Z).

Record trace_record : Type := mk_trace_record {
  tr_start : node;
  tr_current : loops;
  tr_next_id : node;
  tr_call_declared : bool;
  tr_globals : list Z;
  tr_main_formals : list Z;
}.

Inductive trace_state : Type :=
| TsBottom
| TsGraph (r : trace_record)
| TsTop.

Fixpoint graph_eqb (g1 g2 : graph) : bool :=
  match g1, g2 with
  | [], [] => true
  | e1 :: r1, e2 :: r2 => edge_eqb e1 e2 && graph_eqb r1 r2
  | _, _ => false
  end.

Lemma graph_eqb_spec : forall g1 g2, graph_eqb g1 g2 = true <-> g1 = g2.
Proof.
  induction g1 as [|e1 r1 IH]; intros [|e2 r2]; simpl; split; intro H; try congruence.
  - apply andb_true_iff in H as [He Hr].
    apply edge_eqb_spec in He. apply IH in Hr. subst. reflexivity.
  - inversion H; subst. rewrite edge_eqb_refl. apply IH; reflexivity.
Qed.

Fixpoint loops_eqb (l1 l2 : loops) : bool :=
  match l1, l2 with
  | LBase c1 g1, LBase c2 g2 =>
      Z.eqb c1 c2 && graph_eqb g1 g2
  | LOpenLoop sid1 s1 last1 c1 g1 o1, LOpenLoop sid2 s2 last2 c2 g2 o2 =>
      Z.eqb sid1 sid2 && Z.eqb s1 s2 && graph_eqb last1 last2 &&
      Z.eqb c1 c2 && graph_eqb g1 g2 && loops_eqb o1 o2
  | LUnrollLoop sid1 o1, LUnrollLoop sid2 o2 =>
      Z.eqb sid1 sid2 && loops_eqb o1 o2
  | _, _ => false
  end.

Theorem loops_eqb_spec : forall l1 l2, loops_eqb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [c1 g1 | sid1 s1 last1 c1 g1 o1 IH | sid1 o1 IH];
    intros [c2 g2 | sid2 s2 last2 c2 g2 o2 | sid2 o2]; simpl; split; intro H; try congruence.
  - apply andb_true_iff in H as [Hc Hg].
    apply Z.eqb_eq in Hc. apply graph_eqb_spec in Hg. subst. reflexivity.
  - inversion H; subst. rewrite Z.eqb_refl. apply graph_eqb_spec; reflexivity.
  - apply andb_true_iff in H as [H1 H2].
    apply andb_true_iff in H1 as [H3 H4].
    apply andb_true_iff in H3 as [H5 H6].
    apply andb_true_iff in H5 as [H7 H8].
    apply andb_true_iff in H7 as [H9 H10].
    apply Z.eqb_eq in H9, H10, H6.
    apply graph_eqb_spec in H8, H4.
    apply IH in H2. subst. reflexivity.
  - inversion H; subst.
    rewrite !Z.eqb_refl.
    assert (H1 : graph_eqb last2 last2 = true) by (apply graph_eqb_spec; reflexivity).
    assert (H2 : graph_eqb g2 g2 = true) by (apply graph_eqb_spec; reflexivity).
    assert (H3 : loops_eqb o2 o2 = true) by (apply IH; reflexivity).
    rewrite H1, H2, H3. reflexivity.
  - apply andb_true_iff in H as [Hs Ho].
    apply Z.eqb_eq in Hs. apply IH in Ho. subst. reflexivity.
  - inversion H; subst. rewrite Z.eqb_refl. apply IH; reflexivity.
Qed.

Definition trace_record_eqb (r1 r2 : trace_record) : bool :=
  Z.eqb (tr_start r1) (tr_start r2) &&
  loops_eqb (tr_current r1) (tr_current r2) &&
  Z.eqb (tr_next_id r1) (tr_next_id r2) &&
  Bool.eqb (tr_call_declared r1) (tr_call_declared r2) &&
  zlist_eqb (tr_globals r1) (tr_globals r2) &&
  zlist_eqb (tr_main_formals r1) (tr_main_formals r2).

Definition trace_state_eqb (s1 s2 : trace_state) : bool :=
  match s1, s2 with
  | TsBottom, TsBottom => true
  | TsGraph r1, TsGraph r2 => trace_record_eqb r1 r2
  | TsTop, TsTop => true
  | _, _ => false
  end.

Theorem trace_state_eqb_spec : forall s1 s2,
  trace_state_eqb s1 s2 = true <-> s1 = s2.
Proof.
  intros [|r1|] [|r2|]; simpl; split; intro H; try congruence.
  - destruct r1, r2. unfold trace_record_eqb in H; simpl in H.
    apply andb_true_iff in H as [H1 H2].
    apply andb_true_iff in H1 as [H3 H4].
    apply andb_true_iff in H3 as [H5 H6].
    apply andb_true_iff in H5 as [H7 H8].
    apply andb_true_iff in H7 as [H9 H10].
    apply Z.eqb_eq in H9, H8.
    apply loops_eqb_spec in H10.
    apply Bool.eqb_prop in H6.
    apply zlist_eqb_spec in H4, H2.
    subst. reflexivity.
  - inversion H; subst. destruct r2. unfold trace_record_eqb; simpl.
    rewrite !Z.eqb_refl, Bool.eqb_reflx.
    assert (Hl : loops_eqb tr_current0 tr_current0 = true) by (apply loops_eqb_spec; reflexivity).
    assert (Hg : zlist_eqb tr_globals0 tr_globals0 = true) by (apply zlist_eqb_spec; reflexivity).
    assert (Hf : zlist_eqb tr_main_formals0 tr_main_formals0 = true) by (apply zlist_eqb_spec; reflexivity).
    rewrite Hl, Hg, Hf. reflexivity.
Qed.
