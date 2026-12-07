(* TracesGraph.v: Graph operations, concrete trace semantics (gamma_trace),
   bounded executable trace acceptance, loop-stack lattice operations, and
   soundness proofs for Frama-C 34.0~beta Eva Traces domain. *)

From Stdlib Require Import Bool List ZArith Lia.
From TracesVerified Require Import TracesTypes.
Import ListNotations.

Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* 1. Graph constructors and basic operations                                 *)
(* -------------------------------------------------------------------------- *)

Definition graph_empty : graph := [].

Definition graph_singleton (u : node) (tr : transition) (v : node) : graph :=
  [(u, tr, v)].

Definition graph_is_empty (g : graph) : bool :=
  match g with
  | [] => true
  | _ :: _ => false
  end.

Definition graph_add_edge (u : node) (tr : transition) (v : node) (g : graph) : graph :=
  let e := (u, tr, v) in
  if edge_mem e g then g else e :: g.

Fixpoint graph_join (g1 g2 : graph) : graph :=
  match g1 with
  | [] => g2
  | (u, tr, v) :: rest => graph_add_edge u tr v (graph_join rest g2)
  end.

Definition graph_diff (g1 g2 : graph) : graph :=
  filter (fun e => negb (edge_mem e g2)) g1.

Definition graph_is_included (g1 g2 : graph) : bool :=
  forallb (fun e => edge_mem e g2) g1.

Definition graph_succs (u : node) (g : graph) : list graph_edge :=
  filter (fun e => Z.eqb (fst (fst e)) u) g.

Fixpoint graph_max_node (g : graph) : node :=
  match g with
  | [] => 0
  | (u, _, v) :: rest => Z.max u (Z.max v (graph_max_node rest))
  end.

Fixpoint graph_shift (off : Z) (g : graph) : graph :=
  match g with
  | [] => []
  | (u, tr, v) :: rest => (u + off, tr, v + off) :: graph_shift off rest
  end.

Theorem graph_add_edge_In : forall u tr v g e,
  In e (graph_add_edge u tr v g) <-> e = (u, tr, v) \/ In e g.
Proof.
  intros u tr v g e. unfold graph_add_edge.
  destruct (edge_mem (u, tr, v) g) eqn:Hmem.
  - apply edge_mem_In in Hmem. split; intro H.
    + right. exact H.
    + destruct H as [Heq | Hin]; [subst; exact Hmem | exact Hin].
  - simpl. split; intro H.
    + destruct H as [Heq | Hin]; [left; symmetry; exact Heq | right; exact Hin].
    + destruct H as [Heq | Hin]; [left; symmetry; exact Heq | right; exact Hin].
Qed.

Theorem graph_join_In : forall g1 g2 e,
  In e (graph_join g1 g2) <-> In e g1 \/ In e g2.
Proof.
  induction g1 as [|[[u tr] v] rest IH]; intros g2 e; simpl.
  - split; [intro H; right; exact H | intros [[] | H]; exact H].
  - rewrite graph_add_edge_In, IH. split.
    + intros [Heq | [Hin | Hin]]; [left; left; symmetry; exact Heq | left; right; exact Hin | right; exact Hin].
    + intros [[Heq | Hin] | Hin]; [left; symmetry; exact Heq | right; left; exact Hin | right; right; exact Hin].
Qed.

Theorem graph_diff_In : forall g1 g2 e,
  In e (graph_diff g1 g2) <-> In e g1 /\ ~ In e g2.
Proof.
  intros g1 g2 e. unfold graph_diff.
  rewrite filter_In, negb_true_iff.
  split; intros [H1 H2]; split; try exact H1.
  - intro Hin. apply edge_mem_In in Hin. congruence.
  - destruct (edge_mem e g2) eqn:Hm; [|reflexivity].
    apply edge_mem_In in Hm. contradiction.
Qed.

Theorem graph_is_included_spec : forall g1 g2,
  graph_is_included g1 g2 = true <-> (forall e, In e g1 -> In e g2).
Proof.
  intros g1 g2. unfold graph_is_included.
  rewrite forallb_forall.
  split; intros H e Hin; apply edge_mem_In; apply H; exact Hin.
Qed.

Theorem graph_is_included_refl : forall g, graph_is_included g g = true.
Proof.
  intro g. apply graph_is_included_spec. intros e Hin. exact Hin.
Qed.

Theorem graph_is_included_trans : forall g1 g2 g3,
  graph_is_included g1 g2 = true ->
  graph_is_included g2 g3 = true ->
  graph_is_included g1 g3 = true.
Proof.
  intros g1 g2 g3 H12 H23.
  rewrite graph_is_included_spec in H12, H23.
  apply graph_is_included_spec. intros e Hin. apply H23, H12, Hin.
Qed.

Theorem graph_is_included_join_l : forall g1 g2,
  graph_is_included g1 (graph_join g1 g2) = true.
Proof.
  intros g1 g2. apply graph_is_included_spec. intros e Hin.
  apply graph_join_In. left. exact Hin.
Qed.

Theorem graph_is_included_join_r : forall g1 g2,
  graph_is_included g2 (graph_join g1 g2) = true.
Proof.
  intros g1 g2. apply graph_is_included_spec. intros e Hin.
  apply graph_join_In. right. exact Hin.
Qed.

Theorem graph_shift_In : forall off g u tr v,
  In (u, tr, v) g -> In (u + off, tr, v + off) (graph_shift off g).
Proof.
  intros off g u tr v.
  induction g as [|[[u' tr'] v'] rest IH]; simpl; intro H.
  - contradiction.
  - destruct H as [Heq | Hin].
    + inversion Heq; subst. left. reflexivity.
    + right. apply IH. exact Hin.
Qed.

(* -------------------------------------------------------------------------- *)
(* 2. Epsilon reachability (TrEps edges only, arbitrary node IDs & cycles)    *)
(* -------------------------------------------------------------------------- *)

Fixpoint node_mem (x : node) (xs : list node) : bool :=
  match xs with
  | [] => false
  | y :: rest => Z.eqb x y || node_mem x rest
  end.

Lemma node_mem_In : forall x xs, node_mem x xs = true <-> In x xs.
Proof.
  intros x xs. induction xs as [|y rest IH]; simpl; split; intro H.
  - discriminate.
  - contradiction.
  - apply orb_true_iff in H as [Heq | Hin].
    + left. symmetry. apply Z.eqb_eq. exact Heq.
    + right. apply IH. exact Hin.
  - apply orb_true_iff. destruct H as [Heq | Hin].
    + left. subst. apply Z.eqb_refl.
    + right. apply IH. exact Hin.
Qed.

Definition eps_step_frontier (g : graph) (frontier : list node) : list node :=
  fold_right
    (fun e acc =>
       match e with
       | (u, TrEps, v) =>
           if node_mem u frontier && negb (node_mem v acc)
           then v :: acc
           else acc
       | _ => acc
       end)
    frontier g.

Fixpoint eps_closure_iter (fuel : nat) (g : graph) (reached : list node) : list node :=
  match fuel with
  | O => reached
  | S fuel' =>
      let next := eps_step_frontier g reached in
      eps_closure_iter fuel' g next
  end.

Definition graph_epsilon_path (u v : node) (g : graph) : bool :=
  node_mem v (eps_closure_iter (List.length g) g [u]).

(* Reachability over all edges (used for graph pruning). *)
Definition all_step_frontier (g : graph) (frontier : list node) : list node :=
  fold_right
    (fun e acc =>
       match e with
       | (u, _, v) =>
           if node_mem u frontier && negb (node_mem v acc)
           then v :: acc
           else acc
       end)
    frontier g.

Fixpoint all_closure_iter (fuel : nat) (g : graph) (reached : list node) : list node :=
  match fuel with
  | O => reached
  | S fuel' =>
      let next := all_step_frontier g reached in
      all_closure_iter fuel' g next
  end.

Definition graph_reachable_nodes (start : node) (g : graph) : list node :=
  all_closure_iter (List.length g) g [start].

Definition graph_prune (start : node) (g : graph) : graph :=
  let reach := graph_reachable_nodes start g in
  filter (fun e => node_mem (fst (fst e)) reach) g.

Theorem graph_prune_included : forall start g,
  graph_is_included (graph_prune start g) g = true.
Proof.
  intros start g. apply graph_is_included_spec. intros e Hin.
  unfold graph_prune in Hin. apply filter_In in Hin as [Hg _]. exact Hg.
Qed.

(* -------------------------------------------------------------------------- *)
(* 3. Concrete trace path semantics (graph_path)                              *)
(* -------------------------------------------------------------------------- *)

Inductive graph_path : graph -> node -> node -> concrete_trace -> Prop :=
| GP_Refl : forall g u,
    graph_path g u u []
| GP_StepEvent : forall g u v w ev tr,
    In (u, TrEvent ev, v) g ->
    graph_path g v w tr ->
    graph_path g u w (ev :: tr)
| GP_StepEps : forall g u v w tr,
    In (u, TrEps, v) g ->
    graph_path g v w tr ->
    graph_path g u w tr
| GP_StepLoop : forall g u v w sid s body tr_loop tr_rest,
    In (u, TrLoop sid s body, v) g ->
    graph_path body s s tr_loop ->
    graph_path g v w tr_rest ->
    graph_path g u w (tr_loop ++ tr_rest).

Theorem graph_path_app : forall g u v w tr1 tr2,
  graph_path g u v tr1 ->
  graph_path g v w tr2 ->
  graph_path g u w (tr1 ++ tr2).
Proof.
  intros g u v w tr1 tr2 H1.
  revert w tr2.
  induction H1; intros w' tr2 H2; simpl.
  - exact H2.
  - eapply GP_StepEvent; [exact H | apply IHgraph_path; exact H2].
  - eapply GP_StepEps; [exact H | apply IHgraph_path; exact H2].
  - rewrite <- app_assoc.
    eapply GP_StepLoop; [exact H | exact H1_ | apply IHgraph_path2; exact H2].
Qed.

Theorem graph_path_mono : forall g1 g2 u v tr,
  (forall e, In e g1 -> In e g2) ->
  graph_path g1 u v tr ->
  graph_path g2 u v tr.
Proof.
  intros g1 g2 u v tr Hsub Hp.
  induction Hp.
  - apply GP_Refl.
  - eapply GP_StepEvent; [apply Hsub; exact H | apply IHHp; exact Hsub].
  - eapply GP_StepEps; [apply Hsub; exact H | apply IHHp; exact Hsub].
  - eapply GP_StepLoop; [apply Hsub; exact H | exact Hp1 | apply IHHp2; exact Hsub].
Qed.

Theorem graph_path_empty_inv : forall u v tr,
  graph_path graph_empty u v tr -> u = v /\ tr = [].
Proof.
  intros u v tr Hp. inversion Hp; subst; try contradiction.
  split; reflexivity.
Qed.

Theorem graph_path_add_edge : forall g a tr0 b u v tr,
  graph_path g u v tr ->
  graph_path (graph_add_edge a tr0 b g) u v tr.
Proof.
  intros g a tr0 b u v tr Hp.
  eapply graph_path_mono; [|exact Hp].
  intros e Hin. apply graph_add_edge_In. right. exact Hin.
Qed.

Theorem graph_path_join_l : forall g1 g2 u v tr,
  graph_path g1 u v tr ->
  graph_path (graph_join g1 g2) u v tr.
Proof.
  intros g1 g2 u v tr Hp.
  eapply graph_path_mono; [|exact Hp].
  intros e Hin. apply graph_join_In. left. exact Hin.
Qed.

Theorem graph_path_join_r : forall g1 g2 u v tr,
  graph_path g2 u v tr ->
  graph_path (graph_join g1 g2) u v tr.
Proof.
  intros g1 g2 u v tr Hp.
  eapply graph_path_mono; [|exact Hp].
  intros e Hin. apply graph_join_In. right. exact Hin.
Qed.

Theorem graph_is_included_sound : forall g1 g2 u v tr,
  graph_is_included g1 g2 = true ->
  graph_path g1 u v tr ->
  graph_path g2 u v tr.
Proof.
  intros g1 g2 u v tr Hinc Hp.
  rewrite graph_is_included_spec in Hinc.
  eapply graph_path_mono; [exact Hinc | exact Hp].
Qed.

Theorem graph_path_shift : forall off g u v tr,
  graph_path g u v tr ->
  graph_path (graph_shift off g) (u + off) (v + off) tr.
Proof.
  intros off g u v tr Hp.
  induction Hp.
  - apply GP_Refl.
  - eapply GP_StepEvent; [apply graph_shift_In; exact H | exact IHHp].
  - eapply GP_StepEps; [apply graph_shift_In; exact H | exact IHHp].
  - eapply GP_StepLoop; [apply graph_shift_In; exact H | exact Hp1 | exact IHHp2].
Qed.

Lemma eps_step_frontier_mono : forall l frontier x,
  In x frontier ->
  In x (fold_right
          (fun e acc =>
             match e with
             | (u, TrEps, v) =>
                 if node_mem u frontier && negb (node_mem v acc)
                 then v :: acc
                 else acc
             | _ => acc
             end)
          frontier l).
Proof.
  intros l frontier x Hin.
  induction l as [|[[u tr] v] rest IH]; simpl; [exact Hin|].
  destruct tr; try exact IH.
  destruct (node_mem u frontier && negb (node_mem v _)); simpl; [right; exact IH | exact IH].
Qed.

Lemma eps_step_frontier_sound : forall g l frontier u,
  (forall e, In e l -> In e g) ->
  (forall x, In x frontier -> graph_path g u x []) ->
  forall y,
    In y (fold_right
            (fun e acc =>
               match e with
               | (a, TrEps, b) =>
                   if node_mem a frontier && negb (node_mem b acc)
                   then b :: acc
                   else acc
               | _ => acc
               end)
            frontier l) ->
    graph_path g u y [].
Proof.
  intros g l frontier u Hsub Hbase.
  induction l as [|[[a tr] b] rest IH]; simpl; intros y Hy.
  - apply Hbase. exact Hy.
  - destruct tr; try (apply IH; [intros e He; apply Hsub; right; exact He | exact Hy]).
    destruct (node_mem a frontier && negb (node_mem b _)) eqn:Hcond.
    + apply andb_true_iff in Hcond as [Hmem _].
      apply node_mem_In in Hmem.
      simpl in Hy. destruct Hy as [Heq | Hin].
      * subst y.
        replace ([] : concrete_trace) with ([] ++ ([] : concrete_trace)) by reflexivity.
        eapply graph_path_app.
        -- apply Hbase. exact Hmem.
        -- eapply GP_StepEps; [apply Hsub; left; reflexivity | apply GP_Refl].
      * apply IH; [intros e He; apply Hsub; right; exact He | exact Hin].
    + apply IH; [intros e He; apply Hsub; right; exact He | exact Hy].
Qed.

Lemma eps_closure_iter_mono : forall fuel g reached x,
  In x reached -> In x (eps_closure_iter fuel g reached).
Proof.
  induction fuel as [|fuel' IH]; intros g reached x Hin; simpl; [exact Hin|].
  apply IH. unfold eps_step_frontier. apply eps_step_frontier_mono; exact Hin.
Qed.

Lemma eps_closure_iter_sound : forall fuel g reached u,
  (forall x, In x reached -> graph_path g u x []) ->
  forall y, In y (eps_closure_iter fuel g reached) -> graph_path g u y [].
Proof.
  induction fuel as [|fuel' IH]; intros g reached u Hbase y Hy; simpl in *.
  - apply Hbase. exact Hy.
  - eapply IH; [|exact Hy].
    intros z Hz. eapply eps_step_frontier_sound; [|exact Hbase | exact Hz].
    intros e He. exact He.
Qed.

Theorem graph_epsilon_path_refl : forall u g,
  graph_epsilon_path u u g = true.
Proof.
  intros u g. unfold graph_epsilon_path.
  apply node_mem_In. apply eps_closure_iter_mono. left. reflexivity.
Qed.

Theorem graph_epsilon_path_sound : forall u v g,
  graph_epsilon_path u v g = true ->
  graph_path g u v [].
Proof.
  intros u v g H. unfold graph_epsilon_path in H.
  apply node_mem_In in H.
  eapply eps_closure_iter_sound; [|exact H].
  intros x [Heq | []]. subst. apply GP_Refl.
Qed.

Lemma eps_step_frontier_step : forall l frontier a b,
  In (a, TrEps, b) l ->
  In a frontier ->
  In b (fold_right
          (fun e acc =>
             match e with
             | (u, TrEps, v) =>
                 if node_mem u frontier && negb (node_mem v acc)
                 then v :: acc
                 else acc
             | _ => acc
             end)
          frontier l).
Proof.
  intros l frontier a b Hin Ha.
  induction l as [|[[u tr] v] rest IH]; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hrest].
    + inversion Heq; subst.
      assert (Hma : node_mem a frontier = true) by (apply node_mem_In; exact Ha).
      rewrite Hma. simpl.
      destruct (node_mem b _) eqn:Hmb; simpl.
      * apply node_mem_In in Hmb. exact Hmb.
      * left. reflexivity.
    + specialize (IH Hrest).
      destruct tr; try exact IH.
      destruct (node_mem u frontier && negb (node_mem v _)); simpl; [right; exact IH | exact IH].
Qed.

Theorem graph_epsilon_path_edge : forall u v g,
  In (u, TrEps, v) g ->
  graph_epsilon_path u v g = true.
Proof.
  intros u v g Hin. unfold graph_epsilon_path.
  apply node_mem_In.
  destruct g as [|e0 rest] eqn:Hg; [contradiction|].
  change (In v (eps_closure_iter (List.length rest) (e0 :: rest)
                  (eps_step_frontier (e0 :: rest) [u]))).
  apply eps_closure_iter_mono.
  unfold eps_step_frontier.
  eapply eps_step_frontier_step; [exact Hin | left; reflexivity].
Qed.

(* -------------------------------------------------------------------------- *)
(* 4. Path joining (join_path)                                                *)
(* -------------------------------------------------------------------------- *)

Definition join_path (nxt : node) (g : graph) (c1 c2 : node) : node * graph * node :=
  if graph_epsilon_path c1 c2 g then (c2, g, nxt)
  else if graph_epsilon_path c2 c1 g then (c1, g, nxt)
  else
    let n := Z.max nxt (Z.max (graph_max_node g + 1) (Z.max (c1 + 1) (c2 + 1))) in
    let g1 := graph_add_edge c1 TrEps n g in
    let g2 := graph_add_edge c2 TrEps n g1 in
    (n, g2, n + 1).

Theorem join_path_sound_l : forall nxt g c1 c2 n g' nxt' u tr,
  join_path nxt g c1 c2 = (n, g', nxt') ->
  graph_path g u c1 tr ->
  graph_path g' u n tr.
Proof.
  intros nxt g c1 c2 n g' nxt' u tr Hj Hp.
  unfold join_path in Hj.
  destruct (graph_epsilon_path c1 c2 g) eqn:H12.
  - inversion Hj; subst.
    rewrite <- (app_nil_r tr).
    eapply graph_path_app; [exact Hp | apply graph_epsilon_path_sound; exact H12].
  - destruct (graph_epsilon_path c2 c1 g) eqn:H21.
    + inversion Hj; subst. exact Hp.
    + inversion Hj; subst.
      rewrite <- (app_nil_r tr).
      eapply graph_path_app.
      * apply graph_path_add_edge, graph_path_add_edge. exact Hp.
      * eapply GP_StepEps; [|apply GP_Refl].
        apply graph_add_edge_In. right. apply graph_add_edge_In. left. reflexivity.
Qed.

Theorem join_path_sound_r : forall nxt g c1 c2 n g' nxt' u tr,
  join_path nxt g c1 c2 = (n, g', nxt') ->
  graph_path g u c2 tr ->
  graph_path g' u n tr.
Proof.
  intros nxt g c1 c2 n g' nxt' u tr Hj Hp.
  unfold join_path in Hj.
  destruct (graph_epsilon_path c1 c2 g) eqn:H12.
  - inversion Hj; subst. exact Hp.
  - destruct (graph_epsilon_path c2 c1 g) eqn:H21.
    + inversion Hj; subst.
      rewrite <- (app_nil_r tr).
      eapply graph_path_app; [exact Hp | apply graph_epsilon_path_sound; exact H21].
    + inversion Hj; subst.
      rewrite <- (app_nil_r tr).
      eapply graph_path_app.
      * apply graph_path_add_edge, graph_path_add_edge. exact Hp.
      * eapply GP_StepEps; [|apply GP_Refl].
        apply graph_add_edge_In. left. reflexivity.
Qed.

(* -------------------------------------------------------------------------- *)
(* 5. Loop stack concrete semantics (gamma_loops) and state semantics         *)
(* -------------------------------------------------------------------------- *)

Fixpoint gamma_loops (start : node) (ls : loops) (tr : concrete_trace) : Prop :=
  match ls with
  | LBase c g =>
      graph_path g start c tr
  | LOpenLoop _sid s last c g outer =>
      exists tr_out tr_loop tr_cur,
        tr = tr_out ++ tr_loop ++ tr_cur /\
        gamma_loops start outer tr_out /\
        graph_path last s s tr_loop /\
        graph_path g s c tr_cur
  | LUnrollLoop _sid outer =>
      gamma_loops start outer tr
  end.

Definition gamma_trace (st : trace_state) (tr : concrete_trace) : Prop :=
  match st with
  | TsBottom => False
  | TsGraph r => gamma_loops (tr_start r) (tr_current r) tr
  | TsTop => True
  end.

(* -------------------------------------------------------------------------- *)
(* 6. Loop stack operations: inclusion, join, diff, append                    *)
(* -------------------------------------------------------------------------- *)

Fixpoint loops_is_included (l1 l2 : loops) : bool :=
  match l1, l2 with
  | LBase c1 g1, LBase c2 g2 =>
      graph_is_included g1 g2 && graph_epsilon_path c1 c2 g2
  | LOpenLoop sid1 s1 last1 c1 g1 o1, LOpenLoop sid2 s2 last2 c2 g2 o2 =>
      Z.eqb sid1 sid2 && Z.eqb s1 s2 &&
      loops_is_included o1 o2 &&
      graph_is_included last1 last2 &&
      graph_is_included g1 g2 &&
      graph_epsilon_path c1 c2 g2
  | LUnrollLoop sid1 o1, LUnrollLoop sid2 o2 =>
      Z.eqb sid1 sid2 && loops_is_included o1 o2
  | LUnrollLoop sid1 o1, LOpenLoop sid2 s2 _last2 c2 g2 o2 =>
      Z.eqb sid1 sid2 && loops_is_included o1 o2 && graph_epsilon_path s2 c2 g2
  | _, _ => false
  end.

Theorem loops_is_included_refl : forall l, loops_is_included l l = true.
Proof.
  induction l as [c g | sid s last c g o IH | sid o IH]; simpl.
  - rewrite graph_is_included_refl, graph_epsilon_path_refl. reflexivity.
  - rewrite !Z.eqb_refl, IH, !graph_is_included_refl, graph_epsilon_path_refl. reflexivity.
  - rewrite Z.eqb_refl, IH. reflexivity.
Qed.

Theorem loops_is_included_sound : forall start l1 l2 tr,
  loops_is_included l1 l2 = true ->
  gamma_loops start l1 tr ->
  gamma_loops start l2 tr.
Proof.
  intros start l1.
  induction l1 as [c1 g1 | sid1 s1 last1 c1 g1 o1 IH | sid1 o1 IH];
    intros [c2 g2 | sid2 s2 last2 c2 g2 o2 | sid2 o2] tr Hinc Hg; simpl in *;
    try discriminate.
  - apply andb_true_iff in Hinc as [Hginc Heps].
    rewrite <- (app_nil_r tr).
    eapply graph_path_app.
    + eapply graph_is_included_sound; [exact Hginc | exact Hg].
    + apply graph_epsilon_path_sound. exact Heps.
  - apply andb_true_iff in Hinc as [H1 Heps].
    apply andb_true_iff in H1 as [H2 Hginc].
    apply andb_true_iff in H2 as [H3 Hlinc].
    apply andb_true_iff in H3 as [H4 Hoinc].
    apply andb_true_iff in H4 as [Hsid Hs].
    apply Z.eqb_eq in Hsid, Hs. subst.
    destruct Hg as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
    exists tr_out, tr_loop, tr_cur. repeat split; try assumption.
    + apply IH; assumption.
    + eapply graph_is_included_sound; [exact Hlinc | exact Hlp].
    + rewrite <- (app_nil_r tr_cur).
      eapply graph_path_app.
      * eapply graph_is_included_sound; [exact Hginc | exact Hcur].
      * apply graph_epsilon_path_sound. exact Heps.
  - apply andb_true_iff in Hinc as [H1 Heps].
    apply andb_true_iff in H1 as [Hsid Hoinc].
    exists tr, [], []. repeat split.
    + rewrite app_nil_r. reflexivity.
    + apply IH; assumption.
    + apply GP_Refl.
    + apply graph_epsilon_path_sound. exact Heps.
  - apply andb_true_iff in Hinc as [_ Hoinc].
    apply IH; assumption.
Qed.

Fixpoint loops_join (nxt : node) (l1 l2 : loops) : option (loops * node) :=
  match l1, l2 with
  | LBase c1 g1, LBase c2 g2 =>
      let g := graph_join g1 g2 in
      let '(n, g', nxt') := join_path nxt g c1 c2 in
      Some (LBase n g', nxt')
  | LOpenLoop sid1 s1 last1 c1 g1 o1, LOpenLoop sid2 s2 last2 c2 g2 o2 =>
      if negb (Z.eqb sid1 sid2) then None
      else
        match loops_join nxt o1 o2 with
        | None => None
        | Some (o', nxt1) =>
            if Z.eqb s1 s2 then
              let last' := graph_join last1 last2 in
              let g := graph_join g1 g2 in
              let '(c', g', nxt2) := join_path nxt1 g c1 c2 in
              Some (LOpenLoop sid1 s1 last' c' g' o', nxt2)
            else
              let last_u := graph_join last1 last2 in
              let g_u := graph_join g1 g2 in
              let m := Z.max nxt1 (Z.max (graph_max_node last_u + 1)
                        (Z.max (graph_max_node g_u + 1)
                          (Z.max (Z.max s1 s2 + 1) (Z.max c1 c2 + 1)))) in
              let s_new := m in
              let c_new := m + 1 in
              let last' :=
                graph_add_edge s_new TrEps s1
                  (graph_add_edge s1 TrEps s_new
                    (graph_add_edge s_new TrEps s2
                      (graph_add_edge s2 TrEps s_new last_u))) in
              let g' :=
                graph_add_edge s_new TrEps s1
                  (graph_add_edge c1 TrEps c_new
                    (graph_add_edge s_new TrEps s2
                      (graph_add_edge c2 TrEps c_new g_u))) in
              Some (LOpenLoop sid1 s_new last' c_new g' o', m + 2)
        end
  | LUnrollLoop sid1 o1, LUnrollLoop sid2 o2 =>
      if negb (Z.eqb sid1 sid2) then None
      else
        match loops_join nxt o1 o2 with
        | None => None
        | Some (o', nxt1) => Some (LUnrollLoop sid1 o', nxt1)
        end
  | LOpenLoop sid1 s1 last1 c1 g1 o1, LUnrollLoop sid2 o2 =>
      if negb (Z.eqb sid1 sid2) then None
      else
        match loops_join nxt o1 o2 with
        | None => None
        | Some (o', nxt1) =>
            let '(c', g', nxt2) := join_path nxt1 g1 c1 s1 in
            Some (LOpenLoop sid1 s1 last1 c' g' o', nxt2)
        end
  | LUnrollLoop sid1 o1, LOpenLoop sid2 s2 last2 c2 g2 o2 =>
      if negb (Z.eqb sid1 sid2) then None
      else
        match loops_join nxt o1 o2 with
        | None => None
        | Some (o', nxt1) =>
            let '(c', g', nxt2) := join_path nxt1 g2 s2 c2 in
            Some (LOpenLoop sid2 s2 last2 c' g' o', nxt2)
        end
  | _, _ => None
  end.

Theorem loops_join_sound_l : forall start nxt l1 l2 l' nxt' tr,
  loops_join nxt l1 l2 = Some (l', nxt') ->
  gamma_loops start l1 tr ->
  gamma_loops start l' tr.
Proof.
  intros start nxt l1.
  revert nxt.
  induction l1 as [c1 g1 | sid1 s1 last1 c1 g1 o1 IH | sid1 o1 IH];
    intros nxt [c2 g2 | sid2 s2 last2 c2 g2 o2 | sid2 o2] l' nxt' tr Hj Hg;
    simpl in *; try discriminate.
  - destruct (join_path nxt (graph_join g1 g2) c1 c2) as [[n g'] nxt0] eqn:Hjp.
    inversion Hj; subst. simpl.
    eapply join_path_sound_l; [exact Hjp | apply graph_path_join_l; exact Hg].
  - destruct (negb (Z.eqb sid1 sid2)); [discriminate|].
    destruct (loops_join nxt o1 o2) as [[o' nxt1]|] eqn:Hjo; [|discriminate].
    destruct (Z.eqb s1 s2) eqn:Hs.
    + apply Z.eqb_eq in Hs. subst s2.
      destruct (join_path nxt1 (graph_join g1 g2) c1 c2) as [[c' g'] nxt2] eqn:Hjp.
      inversion Hj; subst. simpl.
      destruct Hg as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
      exists tr_out, tr_loop, tr_cur. repeat split; try assumption.
      * eapply IH; [exact Hjo | exact Hout].
      * apply graph_path_join_l. exact Hlp.
      * eapply join_path_sound_l; [exact Hjp | apply graph_path_join_l; exact Hcur].
    + inversion Hj; subst. simpl.
      destruct Hg as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
      exists tr_out, tr_loop, tr_cur. repeat split; try assumption.
      * eapply IH; [exact Hjo | exact Hout].
      * eapply GP_StepEps.
        -- apply graph_add_edge_In. left. reflexivity.
        -- rewrite <- (app_nil_r tr_loop).
           eapply graph_path_app.
           ++ repeat apply graph_path_add_edge. apply graph_path_join_l. exact Hlp.
           ++ eapply GP_StepEps; [|apply GP_Refl].
              apply graph_add_edge_In. right. apply graph_add_edge_In. left. reflexivity.
      * eapply GP_StepEps.
        -- apply graph_add_edge_In. left. reflexivity.
        -- rewrite <- (app_nil_r tr_cur).
           eapply graph_path_app.
           ++ repeat apply graph_path_add_edge. apply graph_path_join_l. exact Hcur.
           ++ eapply GP_StepEps; [|apply GP_Refl].
              apply graph_add_edge_In. right. apply graph_add_edge_In. left. reflexivity.
  - destruct (negb (Z.eqb sid1 sid2)); [discriminate|].
    destruct (loops_join nxt o1 o2) as [[o' nxt1]|] eqn:Hjo; [|discriminate].
    destruct (join_path nxt1 g1 c1 s1) as [[c' g'] nxt2] eqn:Hjp.
    inversion Hj; subst. simpl.
    destruct Hg as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
    exists tr_out, tr_loop, tr_cur. repeat split; try assumption.
    + eapply IH; [exact Hjo | exact Hout].
    + eapply join_path_sound_l; [exact Hjp | exact Hcur].
  - destruct (negb (Z.eqb sid1 sid2)); [discriminate|].
    destruct (loops_join nxt o1 o2) as [[o' nxt1]|] eqn:Hjo; [|discriminate].
    destruct (join_path nxt1 g2 s2 c2) as [[c' g'] nxt2] eqn:Hjp.
    inversion Hj; subst. simpl.
    exists tr, [], []. repeat split.
    + rewrite app_nil_r. reflexivity.
    + eapply IH; [exact Hjo | exact Hg].
    + apply GP_Refl.
    + eapply join_path_sound_l; [exact Hjp | apply GP_Refl].
  - destruct (negb (Z.eqb sid1 sid2)); [discriminate|].
    destruct (loops_join nxt o1 o2) as [[o' nxt1]|] eqn:Hjo; [|discriminate].
    inversion Hj; subst. simpl.
    eapply IH; [exact Hjo | exact Hg].
Qed.

Theorem loops_join_sound_r : forall start nxt l1 l2 l' nxt' tr,
  loops_join nxt l1 l2 = Some (l', nxt') ->
  gamma_loops start l2 tr ->
  gamma_loops start l' tr.
Proof.
  intros start nxt l1.
  revert nxt.
  induction l1 as [c1 g1 | sid1 s1 last1 c1 g1 o1 IH | sid1 o1 IH];
    intros nxt [c2 g2 | sid2 s2 last2 c2 g2 o2 | sid2 o2] l' nxt' tr Hj Hg;
    simpl in *; try discriminate.
  - destruct (join_path nxt (graph_join g1 g2) c1 c2) as [[n g'] nxt0] eqn:Hjp.
    inversion Hj; subst. simpl.
    eapply join_path_sound_r; [exact Hjp | apply graph_path_join_r; exact Hg].
  - destruct (negb (Z.eqb sid1 sid2)); [discriminate|].
    destruct (loops_join nxt o1 o2) as [[o' nxt1]|] eqn:Hjo; [|discriminate].
    destruct (Z.eqb s1 s2) eqn:Hs.
    + apply Z.eqb_eq in Hs. subst s2.
      destruct (join_path nxt1 (graph_join g1 g2) c1 c2) as [[c' g'] nxt2] eqn:Hjp.
      inversion Hj; subst. simpl.
      destruct Hg as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
      exists tr_out, tr_loop, tr_cur. repeat split; try assumption.
      * eapply IH; [exact Hjo | exact Hout].
      * apply graph_path_join_r. exact Hlp.
      * eapply join_path_sound_r; [exact Hjp | apply graph_path_join_r; exact Hcur].
    + inversion Hj; subst. simpl.
      destruct Hg as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
      exists tr_out, tr_loop, tr_cur. repeat split; try assumption.
      * eapply IH; [exact Hjo | exact Hout].
      * eapply GP_StepEps.
        -- apply graph_add_edge_In. right. apply graph_add_edge_In. right.
           apply graph_add_edge_In. left. reflexivity.
        -- rewrite <- (app_nil_r tr_loop).
           eapply graph_path_app.
           ++ repeat apply graph_path_add_edge. apply graph_path_join_r. exact Hlp.
           ++ eapply GP_StepEps; [|apply GP_Refl].
              apply graph_add_edge_In. right. apply graph_add_edge_In. right.
              apply graph_add_edge_In. right. apply graph_add_edge_In. left. reflexivity.
      * eapply GP_StepEps.
        -- apply graph_add_edge_In. right. apply graph_add_edge_In. right.
           apply graph_add_edge_In. left. reflexivity.
        -- rewrite <- (app_nil_r tr_cur).
           eapply graph_path_app.
           ++ repeat apply graph_path_add_edge. apply graph_path_join_r. exact Hcur.
           ++ eapply GP_StepEps; [|apply GP_Refl].
              apply graph_add_edge_In. right. apply graph_add_edge_In. right.
              apply graph_add_edge_In. right. apply graph_add_edge_In. left. reflexivity.
  - destruct (negb (Z.eqb sid1 sid2)); [discriminate|].
    destruct (loops_join nxt o1 o2) as [[o' nxt1]|] eqn:Hjo; [|discriminate].
    destruct (join_path nxt1 g1 c1 s1) as [[c' g'] nxt2] eqn:Hjp.
    inversion Hj; subst. simpl.
    exists tr, [], []. repeat split.
    + rewrite app_nil_r. reflexivity.
    + eapply IH; [exact Hjo | exact Hg].
    + apply GP_Refl.
    + eapply join_path_sound_r; [exact Hjp | apply GP_Refl].
  - destruct (negb (Z.eqb sid1 sid2)); [discriminate|].
    destruct (loops_join nxt o1 o2) as [[o' nxt1]|] eqn:Hjo; [|discriminate].
    destruct (join_path nxt1 g2 s2 c2) as [[c' g'] nxt2] eqn:Hjp.
    inversion Hj; subst. simpl.
    destruct Hg as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
    exists tr_out, tr_loop, tr_cur. repeat split; try assumption.
    + eapply IH; [exact Hjo | exact Hout].
    + eapply join_path_sound_r; [exact Hjp | exact Hcur].
  - destruct (negb (Z.eqb sid1 sid2)); [discriminate|].
    destruct (loops_join nxt o1 o2) as [[o' nxt1]|] eqn:Hjo; [|discriminate].
    inversion Hj; subst. simpl.
    eapply IH; [exact Hjo | exact Hg].
Qed.

(* Map over the active (innermost non-UnrollLoop) graph pair (cur, g). *)
Fixpoint loops_map_base (f : node * graph -> node * graph * node) (ls : loops)
  : loops * node :=
  match ls with
  | LBase c g =>
      let '(c', g', nxt) := f (c, g) in
      (LBase c' g', nxt)
  | LOpenLoop sid s last c g outer =>
      let '(c', g', nxt) := f (c, g) in
      (LOpenLoop sid s last c' g' outer, nxt)
  | LUnrollLoop sid outer =>
      let '(outer', nxt) := loops_map_base f outer in
      (LUnrollLoop sid outer', nxt)
  end.

Fixpoint loops_get_current (ls : loops) : node * graph :=
  match ls with
  | LBase c g => (c, g)
  | LOpenLoop _ _ _ c g _ => (c, g)
  | LUnrollLoop _ outer => loops_get_current outer
  end.

Definition loops_add_trans (nxt : node) (t : transition) (ls : loops) : loops * node :=
  loops_map_base
    (fun '(c, g) =>
       let n := Z.max nxt (Z.max (graph_max_node g + 1) (c + 1)) in
       (n, graph_add_edge c t n g, n + 1))
    ls.

Theorem loops_add_event_sound : forall start nxt ev ls ls' nxt' tr,
  loops_add_trans nxt (TrEvent ev) ls = (ls', nxt') ->
  gamma_loops start ls tr ->
  gamma_loops start ls' (tr ++ [ev]).
Proof.
  intros start nxt ev ls.
  induction ls as [c g | sid s last c g o IH | sid o IH];
    intros ls' nxt' tr Hadd Hg; simpl in *.
  - inversion Hadd; subst. simpl.
    eapply graph_path_app.
    + apply graph_path_add_edge. exact Hg.
    + eapply GP_StepEvent; [apply graph_add_edge_In; left; reflexivity | apply GP_Refl].
  - inversion Hadd; subst. simpl.
    destruct Hg as [tr_out [tr_loop [tr_cur [Heq [Hout [Hlp Hcur]]]]]].
    exists tr_out, tr_loop, (tr_cur ++ [ev]). repeat split; try assumption.
    + rewrite Heq, !app_assoc. reflexivity.
    + eapply graph_path_app.
      * apply graph_path_add_edge. exact Hcur.
      * eapply GP_StepEvent; [apply graph_add_edge_In; left; reflexivity | apply GP_Refl].
  - unfold loops_add_trans in Hadd. simpl in Hadd.
    destruct (loops_add_trans nxt (TrEvent ev) o) as [o' nxt0] eqn:Hmap.
    unfold loops_add_trans in Hmap. rewrite Hmap in Hadd.
    inversion Hadd; subst. simpl.
    eapply IH; [reflexivity | exact Hg].
Qed.

Theorem loops_add_loop_trans_sound : forall start nxt sid s body ls ls' nxt' tr tr_loop,
  loops_add_trans nxt (TrLoop sid s body) ls = (ls', nxt') ->
  gamma_loops start ls tr ->
  graph_path body s s tr_loop ->
  gamma_loops start ls' (tr ++ tr_loop).
Proof.
  intros start nxt sid s body ls.
  induction ls as [c g | sid0 s0 last0 c0 g0 o IH | sid0 o IH];
    intros ls' nxt' tr tr_loop Hadd Hg Hlp; simpl in *.
  - inversion Hadd; subst. simpl.
    eapply graph_path_app.
    + apply graph_path_add_edge. exact Hg.
    + rewrite <- (app_nil_r tr_loop).
      eapply GP_StepLoop; [apply graph_add_edge_In; left; reflexivity | exact Hlp | apply GP_Refl].
  - inversion Hadd; subst. simpl.
    destruct Hg as [tr_out [tr_l0 [tr_cur [Heq [Hout [Hlp0 Hcur]]]]]].
    exists tr_out, tr_l0, (tr_cur ++ tr_loop). repeat split; try assumption.
    + rewrite Heq, !app_assoc. reflexivity.
    + eapply graph_path_app.
      * apply graph_path_add_edge. exact Hcur.
      * rewrite <- (app_nil_r tr_loop).
        eapply GP_StepLoop; [apply graph_add_edge_In; left; reflexivity | exact Hlp | apply GP_Refl].
  - unfold loops_add_trans in Hadd. simpl in Hadd.
    destruct (loops_add_trans nxt (TrLoop sid s body) o) as [o' nxt0] eqn:Hmap.
    unfold loops_add_trans in Hmap. rewrite Hmap in Hadd.
    inversion Hadd; subst. simpl.
    eapply IH; [reflexivity | exact Hg | exact Hlp].
Qed.

(* Append a shifted copy of subgraph [sub] from [s_sub] to [c_sub] onto [ls]. *)
Definition loops_append_subgraph (nxt : node) (s_sub c_sub : node) (sub : graph) (ls : loops)
  : loops * node :=
  if graph_is_empty sub && Z.eqb s_sub c_sub then (ls, nxt)
  else
    loops_map_base
      (fun '(c, g) =>
         let off := Z.max nxt (Z.max (graph_max_node g + 1) (c + 1)) - Z.min 0 (Z.min s_sub c_sub) + 1 in
         let shifted := graph_shift off sub in
         let g1 := graph_join g shifted in
         let g2 := graph_add_edge c TrEps (s_sub + off) g1 in
         let nxt' := Z.max (graph_max_node g2 + 1) (c_sub + off + 1) in
         (c_sub + off, g2, nxt'))
      ls.

Theorem loops_append_subgraph_sound : forall start nxt s_sub c_sub sub ls ls' nxt' tr tr_sub,
  loops_append_subgraph nxt s_sub c_sub sub ls = (ls', nxt') ->
  gamma_loops start ls tr ->
  graph_path sub s_sub c_sub tr_sub ->
  gamma_loops start ls' (tr ++ tr_sub).
Proof.
  intros start nxt s_sub c_sub sub ls ls' nxt' tr tr_sub Happ Hg Hsub.
  unfold loops_append_subgraph in Happ.
  destruct (graph_is_empty sub && Z.eqb s_sub c_sub) eqn:Hfast.
  - apply andb_true_iff in Hfast as [Hemp Heq].
    destruct sub; [|discriminate].
    apply graph_path_empty_inv in Hsub as [_ Htr]. subst tr_sub.
    inversion Happ; subst. rewrite app_nil_r. exact Hg.
  - clear Hfast. revert ls' nxt' Happ Hg.
    induction ls as [c g | sid0 s0 last0 c0 g0 o IH | sid0 o IH];
      intros ls' nxt' Happ Hg; simpl in *.
    + inversion Happ; subst. simpl.
      eapply graph_path_app.
      * apply graph_path_add_edge, graph_path_join_l. exact Hg.
      * eapply GP_StepEps; [apply graph_add_edge_In; left; reflexivity|].
        apply graph_path_add_edge, graph_path_join_r, graph_path_shift. exact Hsub.
    + inversion Happ; subst. simpl.
      destruct Hg as [tr_out [tr_l0 [tr_cur [Heq [Hout [Hlp0 Hcur]]]]]].
      exists tr_out, tr_l0, (tr_cur ++ tr_sub). repeat split; try assumption.
      * rewrite Heq, !app_assoc. reflexivity.
      * eapply graph_path_app.
        -- apply graph_path_add_edge, graph_path_join_l. exact Hcur.
        -- eapply GP_StepEps; [apply graph_add_edge_In; left; reflexivity|].
           apply graph_path_add_edge, graph_path_join_r, graph_path_shift. exact Hsub.
    + simpl in Happ.
      destruct (loops_map_base
                  (fun '(c, g) =>
                     let off := Z.max nxt (Z.max (graph_max_node g + 1) (c + 1))
                                - Z.min 0 (Z.min s_sub c_sub) + 1 in
                     let shifted := graph_shift off sub in
                     let g1 := graph_join g shifted in
                     let g2 := graph_add_edge c TrEps (s_sub + off) g1 in
                     let nxt' := Z.max (graph_max_node g2 + 1) (c_sub + off + 1) in
                     (c_sub + off, g2, nxt')) o) as [o' nxt0] eqn:Hmap.
      inversion Happ; subst. simpl.
      eapply IH; [reflexivity | exact Hg].
Qed.

(* -------------------------------------------------------------------------- *)
(* 7. Executable bounded trace acceptance checker                             *)
(* -------------------------------------------------------------------------- *)

Fixpoint list_splits {A : Type} (l : list A) : list (list A * list A) :=
  match l with
  | [] => [([], [])]
  | x :: xs =>
      ([], x :: xs) :: map (fun '(l1, l2) => (x :: l1, l2)) (list_splits xs)
  end.

Lemma list_splits_spec : forall (A : Type) (l l1 l2 : list A),
  In (l1, l2) (list_splits l) -> l = l1 ++ l2.
Proof.
  intros A l. induction l as [|x xs IH]; intros l1 l2 Hin; simpl in *.
  - destruct Hin as [Heq | []]. inversion Heq. reflexivity.
  - destruct Hin as [Heq | Hin].
    + inversion Heq. reflexivity.
    + apply in_map_iff in Hin as [[a b] [Heq Hin']].
      inversion Heq; subst. simpl. f_equal. apply IH. exact Hin'.
Qed.

Fixpoint trace_accept_graph (fuel : nat) (g : graph) (u v : node) (tr : concrete_trace) : bool :=
  match fuel with
  | O =>
      match tr with
      | [] => Z.eqb u v
      | _ => false
      end
  | S fuel' =>
      let base :=
        match tr with
        | [] => Z.eqb u v
        | _ => false
        end in
      if base then true
      else
        existsb
          (fun e =>
             match e with
             | (src, TrEps, dst) =>
                 Z.eqb src u && trace_accept_graph fuel' g dst v tr
             | (src, TrEvent ev, dst) =>
                 match tr with
                 | ev' :: rest =>
                     Z.eqb src u && trace_event_eqb ev ev' &&
                     trace_accept_graph fuel' g dst v rest
                 | [] => false
                 end
             | (src, TrLoop _sid s body, dst) =>
                 Z.eqb src u &&
                 existsb
                   (fun '(tr1, tr2) =>
                      trace_accept_graph fuel' body s s tr1 &&
                      trace_accept_graph fuel' g dst v tr2)
                   (list_splits tr)
             end)
          g
  end.

Theorem trace_accept_graph_sound : forall fuel g u v tr,
  trace_accept_graph fuel g u v tr = true ->
  graph_path g u v tr.
Proof.
  induction fuel as [|fuel' IH]; intros g u v tr H; simpl in H.
  - destruct tr; [|discriminate]. apply Z.eqb_eq in H. subst. apply GP_Refl.
  - destruct (match tr with [] => Z.eqb u v | _ :: _ => false end) eqn:Hbase.
    + destruct tr; [|discriminate]. apply Z.eqb_eq in Hbase. subst. apply GP_Refl.
    + apply existsb_exists in H as [[[src t] dst] [Hin Hstep]].
      destruct t as [ev | | sid s body].
      * destruct tr as [|ev' rest]; [discriminate|].
        apply andb_true_iff in Hstep as [H1 Hrec].
        apply andb_true_iff in H1 as [Hsrc Hev].
        apply Z.eqb_eq in Hsrc. apply trace_event_eqb_spec in Hev. subst.
        eapply GP_StepEvent; [exact Hin | apply IH; exact Hrec].
      * apply andb_true_iff in Hstep as [Hsrc Hrec].
        apply Z.eqb_eq in Hsrc. subst.
        eapply GP_StepEps; [exact Hin | apply IH; exact Hrec].
      * apply andb_true_iff in Hstep as [Hsrc Hsplit].
        apply Z.eqb_eq in Hsrc. subst.
        apply existsb_exists in Hsplit as [[tr1 tr2] [Hsp Hboth]].
        apply andb_true_iff in Hboth as [H1 H2].
        apply list_splits_spec in Hsp. subst tr.
        eapply GP_StepLoop; [exact Hin | apply IH; exact H1 | apply IH; exact H2].
Qed.

Fixpoint trace_accept_loops (fuel : nat) (start : node) (ls : loops) (tr : concrete_trace) : bool :=
  match ls with
  | LBase c g => trace_accept_graph fuel g start c tr
  | LOpenLoop _sid s last c g outer =>
      existsb
        (fun '(tr_out, tr_in) =>
           trace_accept_loops fuel start outer tr_out &&
           existsb
             (fun '(tr_loop, tr_cur) =>
                trace_accept_graph fuel last s s tr_loop &&
                trace_accept_graph fuel g s c tr_cur)
             (list_splits tr_in))
        (list_splits tr)
  | LUnrollLoop _sid outer =>
      trace_accept_loops fuel start outer tr
  end.

Theorem trace_accept_loops_sound : forall fuel start ls tr,
  trace_accept_loops fuel start ls tr = true ->
  gamma_loops start ls tr.
Proof.
  intros fuel start ls.
  induction ls as [c g | sid s last c g o IH | sid o IH]; intros tr H; simpl in *.
  - apply trace_accept_graph_sound in H. exact H.
  - apply existsb_exists in H as [[tr_out tr_in] [Hsp1 H1]].
    apply andb_true_iff in H1 as [Hout Hin].
    apply existsb_exists in Hin as [[tr_loop tr_cur] [Hsp2 H2]].
    apply andb_true_iff in H2 as [Hlp Hcur].
    apply list_splits_spec in Hsp1, Hsp2. subst.
    exists tr_out, tr_loop, tr_cur. repeat split.
    + apply IH. exact Hout.
    + apply trace_accept_graph_sound in Hlp. exact Hlp.
    + apply trace_accept_graph_sound in Hcur. exact Hcur.
  - apply IH. exact H.
Qed.

Definition trace_accept_state (fuel : nat) (st : trace_state) (tr : concrete_trace) : bool :=
  match st with
  | TsBottom => false
  | TsGraph r => trace_accept_loops fuel (tr_start r) (tr_current r) tr
  | TsTop => true
  end.

Theorem trace_accept_state_sound : forall fuel st tr,
  trace_accept_state fuel st tr = true ->
  gamma_trace st tr.
Proof.
  intros fuel [|r|] tr H; simpl in *; try discriminate; try exact I.
  apply trace_accept_loops_sound in H. exact H.
Qed.
