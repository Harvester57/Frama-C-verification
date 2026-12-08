(** * WpVcApi: flat extractable operations of [WpVc_core]

    Every [api_*] value is a plain function over the first-order data of
    [WpVcTypes] / [WpConditions] / [WpTacticals]; [_upstream] operations run
    the live upstream model, the others the verified version.  The sequent
    checker [seq_holds] is proved to decide validity at a point for
    quantifier-free sequents ([seq_holds_spec]), so a concrete [false]
    answer on an upstream-generated sub-goal is a machine-checked
    counterexample ([seq_holds_refutes]). *)

From Stdlib Require Import ZArith Bool List Lia.
From WpVcVerified Require Import WpVcTypes WpSem WpLabelsLogic WpCfgCalculus
  WpConditions WpTacticals NegativeWitnesses.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Decidable sequent semantics (quantifier-free fragment)                    *)
(* ========================================================================= *)

Fixpoint step_qf (s : step) : bool :=
  match s with
  | Have p | When p | Core p | Init p | Typ p => qf p
  | Branch c a b => qf c && seqn_qf a && seqn_qf b
  | Either al => alts_qf al
  end
with seqn_qf (q : seqn) : bool :=
  match q with
  | SNil => true
  | SCons s rest => step_qf s && seqn_qf rest
  end
with alts_qf (al : alts) : bool :=
  match al with
  | ANil => true
  | ACons q rest => seqn_qf q && alts_qf rest
  end.

Fixpoint step_dec (g : genv) (s : step) : bool :=
  match s with
  | Have p | When p | Core p | Init p | Typ p => fdec g [] p
  | Branch c a b => if fdec g [] c then seqn_dec g a else seqn_dec g b
  | Either al => alts_dec g al
  end
with seqn_dec (g : genv) (q : seqn) : bool :=
  match q with
  | SNil => true
  | SCons s rest => step_dec g s && seqn_dec g rest
  end
with alts_dec (g : genv) (al : alts) : bool :=
  match al with
  | ANil => false
  | ACons q rest => seqn_dec g q || alts_dec g rest
  end.

Lemma dec_spec_mut : forall g,
  (forall s, step_qf s = true -> (step_dec g s = true <-> step_sem g s)) /\
  (forall q, seqn_qf q = true -> (seqn_dec g q = true <-> seqn_sem g q)) /\
  (forall al, alts_qf al = true -> (alts_dec g al = true <-> alts_sem g al)).
Proof.
  intros g. apply step_seqn_alts_ind; simpl; intros;
    try (apply fdec_spec; assumption).
  - repeat (apply andb_prop in H1 as [H1 ?]).
    pose proof (fdec_spec c g [] H1) as Hc.
    specialize (H H3). specialize (H0 H2).
    destruct (fdec g [] c) eqn:E.
    + assert (fsat g [] c) by (apply Hc; reflexivity).
      rewrite H; split; [intros A; split; [intros _; exact A | intros N; contradiction]|].
      intros [A _]; exact (A H4).
    + assert (~ fsat g [] c) by (rewrite <- Hc; discriminate).
      rewrite H0; split; [intros B; split; [intros C; contradiction | intros _; exact B]|].
      intros [_ B]; exact (B H4).
  - apply H; assumption.
  - split; [intros _; exact I | reflexivity].
  - apply andb_prop in H1 as [H1 H2]. rewrite andb_true_iff, H, H0 by assumption. tauto.
  - split; [discriminate | contradiction].
  - apply andb_prop in H1 as [H1 H2]. rewrite orb_true_iff, H, H0 by assumption. tauto.
Qed.

Definition seq_qf (s : sequent) : bool := seqn_qf (hyps s) && qf (goal s).

(** [seq_holds g s]: the sequent [s] holds at the point [g]. *)
Definition seq_holds (g : genv) (s : sequent) : bool :=
  negb (seqn_dec g (hyps s)) || fdec g [] (goal s).

Theorem seq_holds_spec : forall g s, seq_qf s = true ->
  (seq_holds g s = true <-> (seqn_sem g (hyps s) -> fsat g [] (goal s))).
Proof.
  intros g [h G] H; unfold seq_qf, seq_holds in *; simpl in *.
  apply andb_prop in H as [Hh HG].
  pose proof (proj1 (proj2 (dec_spec_mut g)) h Hh) as Dh.
  pose proof (fdec_spec G g [] HG) as DG.
  destruct (seqn_dec g h), (fdec g [] G); simpl;
    repeat bconv; split; intro X; try reflexivity; try discriminate; tauto.
Qed.

Theorem seq_holds_refutes : forall g s, seq_qf s = true -> seq_holds g s = false -> ~ valid s.
Proof.
  intros g s Hq Hf Hv.
  assert (seq_holds g s = true) by (apply seq_holds_spec; [exact Hq | exact (Hv g)]).
  congruence.
Qed.

(** A tactic application is refuted at [g] when every produced sub-goal holds
    at [g] while the input goal fails there. *)
Definition tactic_refuted_at (t : tactic) (g : genv) (s : sequent) : bool :=
  match t s with
  | Some l => forallb (seq_holds g) l && negb (seq_holds g s)
  | None => false
  end.

Theorem tactic_refuted_at_sound : forall t g s,
  seq_qf s = true ->
  (forall s', In s' (match t s with Some l => l | None => [] end) -> seq_qf s' = true) ->
  tactic_refuted_at t g s = true ->
  exists l, t s = Some l /\ (forall s', In s' l -> seqn_sem g (hyps s') -> fsat g [] (goal s')) /\
            ~ (seqn_sem g (hyps s) -> fsat g [] (goal s)).
Proof.
  intros t g s Hq Hl H. unfold tactic_refuted_at in H.
  destruct (t s) as [l|] eqn:E; [|discriminate].
  apply andb_prop in H as [Ha Hn]. exists l; split; [reflexivity|]. split.
  - intros s' Hin. apply (seq_holds_spec g s' (Hl s' Hin)).
    rewrite forallb_forall in Ha. exact (Ha s' Hin).
  - intros C. apply (seq_holds_spec g s Hq) in C. rewrite C in Hn. discriminate.
Qed.

(* ========================================================================= *)
(* Decidable VC semantics (quantifier- and havoc-free fragment)              *)
(* ========================================================================= *)

Fixpoint pqf (p : pred) : bool :=
  match p with
  | PTrue | PFalse | PRel _ _ _ => true
  | PNot p | PAt p _ | PLet _ _ _ p | PBind _ _ p | PSnap _ p | PSetRes _ p => pqf p
  | PAnd p q | POr p q | PImp p q => pqf p && pqf q
  | PForall _ _ | PExists _ _ | PHavoc _ _ | PForallRes _ => false
  end.

Fixpoint pdec (c : ctx) (p : pred) : bool :=
  match p with
  | PTrue => true
  | PFalse => false
  | PRel r a b => rel_dec r (teval c a) (teval c b)
  | PNot p => negb (pdec c p)
  | PAnd p q => pdec c p && pdec c q
  | POr p q => pdec c p || pdec c q
  | PImp p q => negb (pdec c p) || pdec c q
  | PAt p l => match lab_mem c l with Some m => pdec (set_mem c m) p | None => false end
  | PLet x i v p => pdec (set_mem c (upd (c_mem c) x (teval c i) (teval c v))) p
  | PBind xs ts p => pdec (set_mem c (bind (c_mem c) xs (map (teval c) ts))) p
  | PSnap l p => pdec (set_lab c l (c_mem c)) p
  | PSetRes v p => pdec (set_res c (teval c v)) p
  | PForall _ _ | PExists _ _ | PHavoc _ _ | PForallRes _ => false
  end.

Theorem pdec_spec : forall p c, pqf p = true -> (pdec c p = true <-> psat c p).
Proof.
  induction p; intros c H; simpl in *; try discriminate;
    try (split; intros; first [reflexivity | exact I | discriminate | contradiction]);
    try (apply IHp; exact H).
  - apply rel_dec_spec.
  - specialize (IHp c H). destruct (pdec c p); simpl;
      repeat bconv; split; intro Hx; try reflexivity; try discriminate; tauto.
  - apply andb_prop in H as [H1 H2]; specialize (IHp1 c H1); specialize (IHp2 c H2).
    destruct (pdec c p1), (pdec c p2); simpl;
      repeat bconv; split; intro Hx; try reflexivity; try discriminate; tauto.
  - apply andb_prop in H as [H1 H2]; specialize (IHp1 c H1); specialize (IHp2 c H2).
    destruct (pdec c p1), (pdec c p2); simpl;
      repeat bconv; split; intro Hx; try reflexivity; try discriminate; tauto.
  - apply andb_prop in H as [H1 H2]; specialize (IHp1 c H1); specialize (IHp2 c H2).
    destruct (pdec c p1), (pdec c p2); simpl;
      repeat bconv; split; intro Hx; try reflexivity; try discriminate; tauto.
  - destruct (lab_mem c l); [apply IHp; exact H | split; intros; first [discriminate | contradiction]].
Qed.

(** Entry context of a function called in memory [m]. *)
Definition entry_ctx (m : mem) : ctx := ctx_of (lset nolab LPre m) m.

(** [vc_at fe fd m]: the verification condition of [fd] at the entry
    memory [m], when it lies in the decidable fragment. *)
Definition vc_at (fe : fenv) (fd : fdecl) (m : mem) : option bool :=
  let p := fvc fe fd in if pqf p then Some (pdec (entry_ctx m) p) else None.

Theorem vc_at_spec : forall fe fd m b, vc_at fe fd m = Some b ->
  (b = true <-> psat (entry_ctx m) (fvc fe fd)).
Proof.
  intros fe fd m b H. unfold vc_at in H.
  destruct (pqf (fvc fe fd)) eqn:Q; [|discriminate]. injection H as <-.
  exact (pdec_spec (fvc fe fd) (entry_ctx m) Q).
Qed.

(* ========================================================================= *)
(* Environments built from lists                                             *)
(* ========================================================================= *)

Definition api_genv_of_list (l : list Z) : genv := fun n => nth n l 0.

Fixpoint mem_of_list (l : list (var * Z * Z)) : mem :=
  match l with
  | [] => mem0
  | (x, i, v) :: r => upd (mem_of_list r) x i v
  end.

Definition api_mem_of_list (l : list (var * Z * Z)) : mem := mem_of_list l.
Definition api_mem_read (m : mem) (x : var) (i : Z) : Z := m x i.

Fixpoint fenv_of_list (l : list (nat * fdecl)) : fenv :=
  match l with
  | [] => fun _ => None
  | (f, d) :: r => fun n => if Nat.eqb n f then Some d else fenv_of_list r n
  end.

Definition api_fenv_of_list (l : list (nat * fdecl)) : fenv := fenv_of_list l.

(* ========================================================================= *)
(* Expressions, labels and assigns                                           *)
(* ========================================================================= *)

Definition api_eval (m : mem) (e : expr) : Z := eval m e.
Definition api_binop (o : binop) (a b : Z) : Z := binop_sem o a b.
Definition api_norm_label (k : option nat) (l : label) : label := norm_label k l.
Definition api_norm_label_here (l : label) : label := norm_label_here l.
Definition api_prelabel_norm (k : option nat) (p : pred) : pred := prelabel (norm_label k) p.
Definition api_compile_asg (a : asg) : option (list aloc) := compile_asg a.
Definition api_tflat (t : term) : term := tflat t.
Definition api_tformals (xs : list var) (t : term) : term := tformals xs t.

(* ========================================================================= *)
(* CFG calculus                                                               *)
(* ========================================================================= *)

Definition api_wp (fe : fenv) (F : list (list aloc)) (s : stmt) (Q : post) : pred := wp fe F s Q.
Definition api_fvc (fe : fenv) (fd : fdecl) : pred := fvc fe fd.
Definition api_wf (K : list nat) (s : stmt) : bool := wf K s.
Definition api_pqf (p : pred) : bool := pqf p.
Definition api_pdec (m : mem) (p : pred) : bool := pdec (entry_ctx m) p.
Definition api_vc_at (fe : fenv) (fd : fdecl) (m : mem) : option bool := vc_at fe fd m.
Definition api_wf_fd (fd : fdecl) : bool := wf_fd fd.
Definition api_swrites (fe : fenv) (s : stmt) : list aloc := swrites fe s.
Definition api_call_alocs (fd : fdecl) : list aloc := call_alocs fd.
Definition api_select (v : Z) (cs : cases) : cases := select v cs.

(** Guarded assigns frames (#219). *)
Definition api_frame (m : mem) (cls : list bclause) : frame := frame_fixed m cls.
Definition api_frame_upstream (cls : list bclause) : frame := frame_upstream cls.

(** Dead-exit detection on call sequences (#220). *)
Definition api_dead_exit (ks : list call_kind) : bool := dead_exit_fixed ks.
Definition api_dead_exit_upstream (ks : list call_kind) : bool := dead_exit_upstream ks.

(** Switch case values (#221). *)
Definition api_case_values (vs : list Z) : option (list Z) := case_values_fixed vs.
Definition api_case_values_upstream (vs : list Z) : option (list Z) := case_values_upstream vs.

(** Recursive logic signatures (#228). *)
Definition api_sig (nl : nat) : list nat := sig_fixed nl.
Definition api_sig_upstream (reads : list nat) : list nat :=
  sig_upstream_final swap01 (sig_upstream_pass1 reads).

(* ========================================================================= *)
(* Sequent simplifiers                                                        *)
(* ========================================================================= *)

Definition api_fdec (g : genv) (p : lform) : bool := fdec g [] p.
Definition api_seq_holds (g : genv) (s : sequent) : bool := seq_holds g s.
Definition api_seq_qf (s : sequent) : bool := seq_qf s.
Definition api_letify (s : sequent) : option sequent := letify s.
Definition api_simp (s : sequent) : option sequent := simp s.
Definition api_clean_var (x : nat) (s : sequent) : sequent :=
  mkseq (clean (focc x) (hyps s)) (goal s).
Definition api_filter_var (x : nat) (s : sequent) : sequent :=
  filter_seq (fun p => negb (focc x p)) s.
Definition api_filter_var_upstream (x : nat) (s : sequent) : sequent :=
  filter_seq_upstream (fun p => negb (focc x p)) s.
Definition api_split_goal (s : sequent) : option (list sequent) := split_goal s.
Definition api_split_branch (s : sequent) : option (list sequent) := split_branch s.

(* ========================================================================= *)
(* Tacticals                                                                  *)
(* ========================================================================= *)

Definition api_tac_cut (p : lform) (s : sequent) : option (list sequent) := tac_cut p s.
Definition api_tac_clear (n : nat) (s : sequent) : option (list sequent) := tac_clear n s.
Definition api_tac_split (s : sequent) : option (list sequent) := tac_split s.
Definition api_tac_split_upstream (s : sequent) : option (list sequent) := tac_split_upstream s.
Definition api_tac_nf_xor (s : sequent) : option (list sequent) := tac_nf_xor s.
Definition api_tac_nf_xor_upstream (s : sequent) : option (list sequent) := tac_nf_xor_upstream s.
Definition api_tac_range (e : lterm) (lo hi : Z) (s : sequent) : option (list sequent) :=
  tac_range e lo hi s.
Definition api_tac_induction (x y : nat) (n0 : Z) (s : sequent) : option (list sequent) :=
  tac_induction x y n0 s.
Definition api_tac_rewrite (s : sequent) : option (list sequent) := tac_rewrite s.
Definition api_tac_shift_left (a : lterm) (k : Z) (s : sequent) : option (list sequent) :=
  tac_shift_left a k s.
Definition api_tac_shift_right (a : lterm) (k : Z) (s : sequent) : option (list sequent) :=
  tac_shift_right a k s.
Definition api_tac_modmask (a : lterm) (k : Z) (s : sequent) : option (list sequent) :=
  tac_modmask a k s.
Definition api_tac_overflow (lo hi : Z) (a : lterm) (s : sequent) : option (list sequent) :=
  tac_overflow lo hi a s.
Definition api_tac_overflow_upstream (lo hi : Z) (a : lterm) (s : sequent) : option (list sequent) :=
  tac_overflow_upstream lo hi a s.
Definition api_tac_congruence (s : sequent) : option (list sequent) := tac_congruence s.
Definition api_tac_congruence_upstream (s : sequent) : option (list sequent) :=
  tac_congruence_upstream s.
Definition api_tac_compute_ite (c x y : lterm) (s : sequent) : option (list sequent) :=
  tac_compute_ite c x y s.
Definition api_tac_compute_ite_upstream (c x y : lterm) (s : sequent) : option (list sequent) :=
  tac_compute_ite_upstream c x y s.
Definition api_tac_separated (s : sequent) : option (list sequent) := tac_separated s.
Definition api_tac_separated_upstream (s : sequent) : option (list sequent) :=
  tac_separated_upstream s.
Definition api_tac_filter_var (x : nat) (s : sequent) : option (list sequent) :=
  tac_filter (fun p => negb (focc x p)) s.
Definition api_tac_filter_var_upstream (x : nat) (s : sequent) : option (list sequent) :=
  tac_filter_upstream (fun p => negb (focc x p)) s.
Definition api_tac_lemma (db : list lform) (cur j : nat) (s : sequent) : option (list sequent) :=
  tac_lemma db cur j s.
Definition api_tac_lemma_upstream (db : list lform) (cur j : nat) (s : sequent) : option (list sequent) :=
  tac_lemma_upstream db cur j s.

(** Counterexample check for a tactic application at a concrete point. *)
Definition api_refuted_at (r : option (list sequent)) (g : genv) (s : sequent) : bool :=
  match r with
  | Some l => forallb (seq_holds g) l && negb (seq_holds g s)
  | None => false
  end.
