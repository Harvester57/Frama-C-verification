(* WbCfg: control-flow facts WP derives from the CFG in Frama-C 35.0~~dev.
   - reachability: interpreted_automata.ml:796-805 builds no edge to the
     labels of `asm goto`, and cfgInfos.ml:47-51,465-477 treats what it
     cannot reach as dead code, so assertions there are proved vacuously;
   - trivial termination: cfgInfos.ml:540-544 (and :297) reports a
     function without loop statements as terminating, ignoring backward
     `goto`;
   - main initialisation: cfgInit.ml:30-42 assumes every global holds its
     initializer at the entry of main, although constructor functions run
     before main and may write globals. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
Import ListNotations.

(* ------------------------------------------------------------------ *)
(* CFG and reachability                                                  *)
(* ------------------------------------------------------------------ *)

Inductive nkind : Type :=
| KPlain                         (* instruction, if, goto, switch *)
| KLoop                          (* a syntactic loop statement head *)
| KAsmGoto (targets : list nat)  (* asm goto with its label targets *)
| KReturn.

(* Node i of a CFG is the i-th list element; nsucc are its ordinary
   successors (fall-through, goto, branches). *)
Record node : Type := mkNode { nk : nkind; nsucc : list nat }.
Definition cfg : Type := list node.

(* C semantics: an asm goto may continue at any of its labels. *)
Definition succ_fixed (g : cfg) (n : nat) : list nat :=
  match nth_error g n with
  | Some nd => nsucc nd ++ (match nk nd with KAsmGoto ts => ts | _ => [] end)
  | None => []
  end.

(* interpreted_automata.ml:796-805: the asm labels get no edge. *)
Definition succ_upstream (g : cfg) (n : nat) : list nat :=
  match nth_error g n with
  | Some nd => nsucc nd
  | None => []
  end.

Definition no_asm_goto (g : cfg) : bool :=
  forallb (fun nd => match nk nd with KAsmGoto _ => false | _ => true end) g.

Theorem succ_upstream_agrees : forall g n,
  no_asm_goto g = true -> succ_upstream g n = succ_fixed g n.
Proof.
  intros g n H. unfold succ_upstream, succ_fixed.
  destruct (nth_error g n) as [nd|] eqn:E; [|reflexivity].
  apply nth_error_In in E. unfold no_asm_goto in H. rewrite forallb_forall in H.
  specialize (H nd E). destruct (nk nd); try discriminate; rewrite app_nil_r; reflexivity.
Qed.

Definition mem (x : nat) (l : list nat) : bool := existsb (Nat.eqb x) l.

Lemma mem_In : forall x l, mem x l = true <-> In x l.
Proof.
  intros x l. unfold mem. rewrite existsb_exists. split.
  - intros [y [Hy E]]. apply Nat.eqb_eq in E. subst. assumption.
  - intros H. exists x. split; [assumption|apply Nat.eqb_refl].
Qed.

Fixpoint add_new (R l : list nat) : list nat :=
  match l with
  | [] => R
  | x :: r => add_new (if mem x R then R else R ++ [x]) r
  end.

Lemma add_new_app : forall l R, exists e, add_new R l = R ++ e.
Proof.
  induction l as [|x l IH]; intros R; simpl.
  - exists []. rewrite app_nil_r. reflexivity.
  - destruct (mem x R).
    + exact (IH R).
    + destruct (IH (R ++ [x])) as [e He]. exists (x :: e). rewrite He, <- app_assoc. reflexivity.
Qed.

Lemma add_new_keep : forall l R x, In x R -> In x (add_new R l).
Proof.
  induction l as [|y l IH]; intros R x H; simpl; [assumption|].
  apply IH. destruct (mem y R); [assumption|]. apply in_or_app. left. assumption.
Qed.

Lemma add_new_mem : forall l R x, In x l -> In x (add_new R l).
Proof.
  induction l as [|y l IH]; intros R x H; simpl; [contradiction|].
  destruct H as [<-|H]; [|apply IH; assumption].
  apply add_new_keep. destruct (mem y R) eqn:E.
  - apply mem_In. assumption.
  - apply in_or_app. right. left. reflexivity.
Qed.

Definition cfg_step (succ : nat -> list nat) (R : list nat) : list nat :=
  add_new R (flat_map succ R).

(* Iterate to the least fixpoint; out of fuel means "everything". *)
Fixpoint closure (succ : nat -> list nat) (fuel : nat) (R : list nat) : option (list nat) :=
  match fuel with
  | O => None
  | S f =>
      let R' := cfg_step succ R in
      if Nat.eqb (List.length R') (List.length R) then Some R else closure succ f R'
  end.

Definition reachable (succ : nat -> list nat) (bound entry n : nat) : bool :=
  match closure succ (S bound) [entry] with
  | None => true
  | Some R => mem n R
  end.

Lemma closure_closed : forall succ fuel R R', closure succ fuel R = Some R' ->
  (forall x y, In x R' -> In y (succ x) -> In y R') /\ (forall x, In x R -> In x R').
Proof.
  intros succ fuel. induction fuel as [|fuel IH]; intros R R' H; simpl in H; [discriminate|].
  destruct (Nat.eqb (List.length (cfg_step succ R)) (List.length R)) eqn:El.
  - injection H; intros; subst R'. split; [|auto].
    intros x y Hx Hy. destruct (add_new_app (flat_map succ R) R) as [e He].
    unfold cfg_step in El. rewrite He in El. apply Nat.eqb_eq in El.
    rewrite length_app in El. destruct e as [|z e]; [|simpl in El; lia].
    rewrite app_nil_r in He. rewrite <- He. apply add_new_mem.
    apply in_flat_map. exists x. auto.
  - destruct (IH _ _ H) as [Hc Hk]. split; [assumption|].
    intros x Hx. apply Hk. unfold cfg_step. apply add_new_keep. assumption.
Qed.

(* Executions of the C program, as paths of successor edges. *)
Inductive path (succ : nat -> list nat) (a : nat) : nat -> Prop :=
| path_refl : path succ a a
| path_step : forall b c, path succ a b -> In c (succ b) -> path succ a c.

Theorem reachable_sound : forall succ bound entry n,
  path succ entry n -> reachable succ bound entry n = true.
Proof.
  intros succ bound entry n P. unfold reachable.
  destruct (closure succ (S bound) [entry]) as [R|] eqn:E; [|reflexivity].
  destruct (closure_closed _ _ _ _ E) as [Hc Hk]. apply mem_In.
  induction P as [|b c P IH Hs].
  - apply Hk. left. reflexivity.
  - exact (Hc b c IH Hs).
Qed.

(* Fixed dead-code: a node is dead only if the fixed closure misses it;
   then no execution reaches it, so its assertions hold vacuously. *)
Definition dead_fixed (g : cfg) (entry n : nat) : bool :=
  negb (reachable (succ_fixed g) (List.length g) entry n).
Definition dead_upstream (g : cfg) (entry n : nat) : bool :=
  negb (reachable (succ_upstream g) (List.length g) entry n).

Lemma add_new_in_inv : forall l R x,
  In x (add_new R l) -> In x R \/ In x l.
Proof.
  induction l as [|y l IH]; intros R x H; simpl in *; [left; assumption|].
  destruct (IH _ _ H) as [Hr|Hl]; [|right; right; assumption].
  destruct (mem y R); [left; assumption|].
  apply in_app_or in Hr. destruct Hr as [Hr|[<-|[]]]; [left; assumption|right; left; reflexivity].
Qed.

Lemma NoDup_snoc : forall (A : Type) (l : list A) (x : A),
  NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  intros A l x Hnd Hni. induction Hnd as [|a l Ha Hnd IH]; simpl.
  - constructor; [intros []|constructor].
  - constructor.
    + intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|[->|[]]]; [contradiction|].
      apply Hni. left. reflexivity.
    + apply IH. intros Hin. apply Hni. right. exact Hin.
Qed.

Lemma add_new_nodup : forall l R, NoDup R -> NoDup (add_new R l).
Proof.
  induction l as [|y l IH]; intros R Hnd; simpl; [assumption|].
  apply IH. destruct (mem y R) eqn:Em; [assumption|].
  apply NoDup_snoc; [exact Hnd|].
  intros Hy. rewrite (proj2 (mem_In y R) Hy) in Em. discriminate.
Qed.

Lemma add_new_incl_lt : forall n l R,
  (forall x, In x R -> x < n) -> (forall x, In x l -> x < n) ->
  forall x, In x (add_new R l) -> x < n.
Proof.
  intros n l R HR Hl x Hx. destruct (add_new_in_inv l R x Hx); auto.
Qed.

Lemma closure_in_path : forall succ fuel R R',
  closure succ fuel R = Some R' ->
  (forall x, In x R -> exists e, In e R /\ path succ e x) ->
  forall x, In x R' -> exists e, In e R /\ path succ e x.
Proof.
  intros succ fuel. induction fuel as [|fuel IH]; intros R R' H HR x Hx; simpl in H; [discriminate|].
  destruct (Nat.eqb (List.length (cfg_step succ R)) (List.length R)) eqn:El.
  - injection H; intros; subst R'. exact (HR x Hx).
  - assert (Hstep : forall y, In y (cfg_step succ R) -> exists e, In e R /\ path succ e y).
    { intros y Hy. unfold cfg_step in Hy.
      destruct (add_new_in_inv _ _ _ Hy) as [Hin|Hin]; [exact (HR y Hin)|].
      apply in_flat_map in Hin. destruct Hin as [z [Hz Hzy]].
      destruct (HR z Hz) as [e [He Hp]]. exists e. split; [exact He|econstructor; eassumption]. }
    assert (Hstep' : forall y, In y (cfg_step succ R) -> exists e, In e (cfg_step succ R) /\ path succ e y).
    { intros y Hy. exists y. split; [exact Hy|constructor]. }
    destruct (IH _ _ H Hstep' x Hx) as [y [Hy Hpy]].
    destruct (Hstep y Hy) as [e [He Hpe]]. exists e. split; [exact He|].
    clear - Hpe Hpy. induction Hpy as [|b c Hpy IHpy Hbc]; [exact Hpe|econstructor; [apply IHpy|exact Hbc]].
Qed.

Lemma closure_terminates_bounded : forall succ bound fuel R,
  (forall x, In x R -> x < bound) ->
  (forall x y, x < bound -> In y (succ x) -> y < bound) ->
  NoDup R ->
  bound - List.length R < fuel ->
  exists R', closure succ fuel R = Some R'.
Proof.
  intros succ bound fuel. induction fuel as [|fuel IH]; intros R HR Hs Hnd Hlen; [lia|].
  simpl. destruct (Nat.eqb (List.length (cfg_step succ R)) (List.length R)) eqn:El; [eauto|].
  apply Nat.eqb_neq in El.
  destruct (add_new_app (flat_map succ R) R) as [e He].
  assert (Hgt : List.length R < List.length (cfg_step succ R)).
  { unfold cfg_step in *. rewrite He in *. rewrite length_app in *.
    destruct e; [simpl in El; lia|simpl; lia]. }
  assert (HR' : forall x, In x (cfg_step succ R) -> x < bound).
  { unfold cfg_step. apply add_new_incl_lt; [exact HR|].
    intros y Hy. apply in_flat_map in Hy. destruct Hy as [x [Hx Hxy]].
    exact (Hs x y (HR x Hx) Hxy). }
  assert (Hnd' : NoDup (cfg_step succ R)).
  { unfold cfg_step. apply add_new_nodup. exact Hnd. }
  assert (Hle : List.length (cfg_step succ R) <= bound).
  { rewrite <- (length_seq bound 0). apply NoDup_incl_length; [exact Hnd'|].
    intros x Hx. apply in_seq. specialize (HR' x Hx). lia. }
  apply IH; [exact HR'|exact Hs|exact Hnd'|lia].
Qed.

Definition cfg_in_bounds (g : cfg) : Prop :=
  forall x y, x < List.length g -> In y (succ_fixed g x) -> y < List.length g.

Theorem dead_fixed_complete : forall g entry n,
  cfg_in_bounds g -> entry < List.length g ->
  ~ path (succ_fixed g) entry n -> dead_fixed g entry n = true.
Proof.
  intros g entry n Hb Hentry Hnp. unfold dead_fixed, reachable.
  assert (Hnd : NoDup [entry]) by (constructor; [intros []|constructor]).
  assert (HR0 : forall x, In x [entry] -> x < List.length g)
    by (intros x [<-|[]]; exact Hentry).
  destruct (closure_terminates_bounded (succ_fixed g) (List.length g) (S (List.length g)) [entry]
              HR0 Hb Hnd ltac:(simpl; lia)) as [R ER].
  rewrite ER. destruct (mem n R) eqn:Em; [|reflexivity].
  exfalso. apply mem_In in Em.
  destruct (closure_in_path _ _ _ _ ER (fun x Hx => ex_intro _ x (conj Hx (path_refl _ x))) n Em)
    as [e [[<-|[]] Hp]].
  exact (Hnp Hp).
Qed.

Theorem dead_fixed_sound : forall g entry n,
  dead_fixed g entry n = true -> ~ path (succ_fixed g) entry n.
Proof.
  intros g entry n H P. unfold dead_fixed in H.
  rewrite (reachable_sound _ (List.length g) _ _ P) in H. discriminate.
Qed.

(* The #308 reproducer: node 0 is `asm goto ("" :::: : L)`, node 1 the
   return, node 2 the labelled `L: //@ assert \false;`. *)
Definition g_asm : cfg :=
  [mkNode (KAsmGoto [2]) [1]; mkNode KReturn []; mkNode KPlain [1]].

Lemma g_asm_reaches_L : path (succ_fixed g_asm) 0 2.
Proof. apply (path_step _ _ 0 2); [constructor|right; left; reflexivity]. Qed.

Lemma g_asm_upstream_dead : dead_upstream g_asm 0 2 = true.
Proof. reflexivity. Qed.

Lemma g_asm_fixed_live : dead_fixed g_asm 0 2 = false.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Trivial termination                                                   *)
(* ------------------------------------------------------------------ *)

(* cfgInfos.ml:540-544: no loop statement means trivially terminating. *)
Definition terminates_upstream (g : cfg) : bool :=
  negb (existsb (fun nd => match nk nd with KLoop => true | _ => false end) g).

(* Paths with their length, built from the front. *)
Inductive pathn (succ : nat -> list nat) : nat -> nat -> nat -> Prop :=
| pn0 : forall a, pathn succ 0 a a
| pnS : forall k a b c, In b (succ a) -> pathn succ k b c -> pathn succ (S k) a c.

Fixpoint frontier (succ : nat -> list nat) (k : nat) (F : list nat) : list nat :=
  match k with
  | O => F
  | S k' => frontier succ k' (add_new [] (flat_map succ F))
  end.

(* Fix: no path of S |g| steps from the entry, i.e. every execution
   reaches a halt in at most |g| steps (empty CFGs and |g|-edge terminal
   paths are accepted; any reachable cycle is rejected). *)
Definition terminates_fixed (g : cfg) (entry : nat) : bool :=
  match frontier (succ_fixed g) (S (List.length g)) [entry] with
  | [] => true
  | _ :: _ => false
  end.

Lemma frontier_in : forall succ k a c, pathn succ k a c ->
  forall F, In a F -> In c (frontier succ k F).
Proof.
  intros succ k a c P. induction P as [a|k a b c Hb P IH]; intros F Ha; simpl; [assumption|].
  apply IH. apply add_new_mem. apply in_flat_map. exists a. auto.
Qed.

Lemma frontier_out : forall succ k F c,
  In c (frontier succ k F) -> exists a, In a F /\ pathn succ k a c.
Proof.
  intros succ k. induction k as [|k IH]; intros F c H; simpl in *.
  - exists c. split; [exact H|constructor].
  - destruct (IH _ _ H) as [b [Hb Hp]].
    destruct (add_new_in_inv _ _ _ Hb) as [[]|Hin].
    apply in_flat_map in Hin. destruct Hin as [a [Ha Hab]].
    exists a. split; [exact Ha|econstructor; eassumption].
Qed.

Lemma pathn_prefix : forall succ k a c, pathn succ k a c ->
  forall j, j <= k -> exists b, pathn succ j a b.
Proof.
  intros succ k a c P. induction P as [a|k a b c Hb P IH]; intros j Hj.
  - exists a. assert (j = 0) by lia. subst. constructor.
  - destruct j as [|j].
    + exists a. constructor.
    + destruct (IH j ltac:(lia)) as [d Hd]. exists d. econstructor; eassumption.
Qed.

(* Every execution of a function accepted by the fix takes at most |g|
   steps: there is no infinite execution. *)
Theorem terminates_fixed_sound : forall g entry,
  terminates_fixed g entry = true ->
  forall k n, pathn (succ_fixed g) k entry n -> k <= List.length g.
Proof.
  intros g entry H k n P.
  destruct (Nat.le_gt_cases k (List.length g)) as [Hl|Hgt]; [assumption|]. exfalso.
  destruct (pathn_prefix _ _ _ _ P (S (List.length g)) Hgt) as [b Hb].
  pose proof (frontier_in _ _ _ _ Hb [entry] (or_introl eq_refl)) as Hin.
  unfold terminates_fixed in H.
  destruct (frontier (succ_fixed g) (S (List.length g)) [entry]); [contradiction|discriminate].
Qed.

(* Conversely, any CFG whose executions from entry all stop within |g|
   steps is accepted by terminates_fixed (including empty CFGs). *)
Theorem terminates_fixed_complete : forall g entry,
  (forall k n, pathn (succ_fixed g) k entry n -> k <= List.length g) ->
  terminates_fixed g entry = true.
Proof.
  intros g entry H. unfold terminates_fixed.
  destruct (frontier (succ_fixed g) (S (List.length g)) [entry]) as [|c rest] eqn:Ef;
    [reflexivity|].
  exfalso.
  assert (Hc : In c (frontier (succ_fixed g) (S (List.length g)) [entry]))
    by (rewrite Ef; left; reflexivity).
  destruct (frontier_out _ _ _ _ Hc) as [a [[<-|[]] Hp]].
  specialize (H _ _ Hp). lia.
Qed.

(* The #309 reproducer: `L: goto L;`. *)
Definition g_spin : cfg := [mkNode KPlain [0]].

Lemma g_spin_upstream_terminates : terminates_upstream g_spin = true.
Proof. reflexivity. Qed.

Lemma g_spin_diverges : forall k, pathn (succ_fixed g_spin) k 0 0.
Proof.
  induction k as [|k IH]; [constructor|].
  apply (pnS _ k 0 0 0); [left; reflexivity|exact IH].
Qed.

Lemma g_spin_fixed_rejects : terminates_fixed g_spin 0 = false.
Proof. reflexivity. Qed.

(* The fix still accepts straight-line code. *)
Definition g_line : cfg := [mkNode KPlain [1]; mkNode KPlain [2]; mkNode KReturn []].

Lemma g_line_fixed_terminates : terminates_fixed g_line 0 = true.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Initial state of main                                                 *)
(* ------------------------------------------------------------------ *)

Definition store : Type := nat -> Z.

Definition write (s : store) (x : nat) (v : Z) : store :=
  fun y => if Nat.eqb y x then v else s y.

(* A constructor function, as the global writes it performs. *)
Definition ctor : Type := list (nat * Z).

Definition run_ctor (s : store) (c : ctor) : store :=
  fold_left (fun s' w => write s' (fst w) (snd w)) c s.

Definition run_ctors (s : store) (cs : list ctor) : store := fold_left run_ctor cs s.

Definition written (cs : list ctor) (x : nat) : bool :=
  existsb (fun c => existsb (fun w => Nat.eqb (fst w) x) c) cs.

(* cfgInit.ml:30-42: every global is assumed to hold its initializer. *)
Definition init_hyp_upstream (globals : list nat) (cs : list ctor) : list nat := globals.

(* Fix: only the globals no constructor writes. *)
Definition init_hyp_fixed (globals : list nat) (cs : list ctor) : list nat :=
  filter (fun x => negb (written cs x)) globals.

Lemma run_ctor_other : forall c s x,
  existsb (fun w => Nat.eqb (fst w) x) c = false -> run_ctor s c x = s x.
Proof.
  induction c as [|[y v] c IH]; intros s x H; [reflexivity|].
  simpl in H. apply orb_false_iff in H. destruct H as [Hy H].
  unfold run_ctor in *. cbn [fold_left]. rewrite IH by assumption. unfold write.
  cbn [fst snd]. rewrite Nat.eqb_sym, Hy. reflexivity.
Qed.

Lemma run_ctors_other : forall cs s x, written cs x = false -> run_ctors s cs x = s x.
Proof.
  induction cs as [|c cs IH]; intros s x H; [reflexivity|].
  simpl in H. apply orb_false_iff in H. destruct H as [Hc H].
  unfold run_ctors in *. cbn [fold_left]. rewrite IH by assumption.
  apply run_ctor_other. assumption.
Qed.

Theorem init_hyp_fixed_sound : forall init globals cs x,
  In x (init_hyp_fixed globals cs) -> run_ctors init cs x = init x.
Proof.
  intros init globals cs x H. unfold init_hyp_fixed in H. apply filter_In in H.
  destruct H as [_ H]. apply negb_true_iff in H. apply run_ctors_other. assumption.
Qed.

(* Retention: every global not written by any constructor is kept in the
   initializer hypothesis. *)
Theorem init_hyp_fixed_iff : forall globals cs x,
  In x (init_hyp_fixed globals cs) <-> In x globals /\ written cs x = false.
Proof.
  intros globals cs x. unfold init_hyp_fixed. rewrite filter_In, negb_true_iff. tauto.
Qed.

(* The #310 reproducer: `int x = 0;` and a constructor setting x to 1. *)
Definition ctor_init : store := fun _ => 0%Z.
Definition ctor_globals : list nat := [0].
Definition ctor_ctors : list ctor := [[(0, 1%Z)]].

Lemma ctor_upstream_assumes_x : In 0 (init_hyp_upstream ctor_globals ctor_ctors).
Proof. left. reflexivity. Qed.

Lemma ctor_x_at_main : run_ctors ctor_init ctor_ctors 0 = 1%Z.
Proof. reflexivity. Qed.

Lemma ctor_fixed_drops_x : init_hyp_fixed ctor_globals ctor_ctors = [].
Proof. reflexivity. Qed.
