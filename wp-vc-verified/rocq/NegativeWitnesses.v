(** * NegativeWitnesses: refutations of the live Frama-C WP defects

    For every defect confirmed live on Frama-C 35.0~~dev (Bromine, commit
    438c6df4c2) by [../diff/run_diff.sh], this file proves a pair:
    - [refute_buggy_<stem>]: the faithful model of the upstream rule
      violates its specification (stated as a negation);
    - [fixed_<stem>_satisfies_spec]: the verified rule satisfies it.
    The general theorems behind the fixed side are
    [WpCfgCalculus.wp_sound], [WpConditions.filter_sound] and the
    [WpTacticals.*_sound] theorems.

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=guarded_assigns_havoc class=bug lines=plugins/wp/src/cfgCalculus.ml:153-160,plugins/wp/src/cfgCalculus.ml:292,plugins/wp/src/cfgCalculus.ml:359 diff=bug_guarded_assigns_havoc
    WITNESS stem=indirect_call_dead_exit class=bug lines=plugins/wp/src/cfgInfos.ml:494-502,plugins/wp/src/cfgInfos.ml:142-165 diff=bug_indirect_call_dead_exit
    WITNESS stem=switch_case_int64_crash class=bug lines=plugins/wp/src/cfgWP.ml:925-931 diff=bug_switch_case_int64_crash
    WITNESS stem=filter_branch_condition class=bug lines=plugins/wp/src/Filtering.ml:315-325,plugins/wp/src/Conditions.ml:702 diff=bug_filter_branch_condition
    WITNESS stem=rec_logic_label_permutation class=bug lines=plugins/wp/src/LogicCompiler.ml:610-626 diff=bug_rec_logic_label_permutation
    WITNESS stem=tac_overflow_lower class=bug lines=plugins/wp/src/TacOverflow.ml:30-41 diff=bug_tac_overflow_lower
    WITNESS stem=tac_congruence_div class=bug lines=plugins/wp/src/TacCongruence.ml:72-124 diff=bug_tac_congruence_div
    WITNESS stem=tac_compute_if_split class=bug lines=plugins/wp/src/TacCompute.ml:22,plugins/wp/src/TacCompute.ml:42-47 diff=bug_tac_compute_if_split
    WITNESS stem=tac_split_xor class=bug lines=plugins/wp/src/TacSplit.ml:277-278 diff=bug_tac_split_xor
    WITNESS stem=tac_cnf_xor class=bug lines=plugins/wp/src/WpTac.ml:109 diff=bug_tac_cnf_xor
    WITNESS stem=tac_separated_empty class=bug lines=plugins/wp/src/TacHavoc.ml:60-76 diff=bug_tac_separated_empty
    WITNESS stem=tac_lemma_circular class=bug lines=plugins/wp/src/TacLemma.ml:71 diff=bug_tac_lemma_circular
    WITNESS stem=norm_here_nested class=cand lines=plugins/wp/src/normAtLabels.ml:119-174 diff=none

    The last entry is a rejected candidate: mapping [Post] / [LoopCurrent]
    to [Here] before compiling nested [\at] would be unsound (proved on the
    model), but the live probe shows that WP keeps them absolute.

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From WpVcVerified Require Import WpVcTypes WpSem WpLabelsLogic WpCfgCalculus WpConditions WpTacticals.
Import ListNotations.
Open Scope Z_scope.

(** Bounded unfolding of the sequent semantics, keeping [Z] arithmetic folded
    so that [lia] sees linear constraints instead of reduced [positive] terms. *)
Ltac nwc := cbn [hyps goal seqn_sem step_sem fsat leval binop_sem rel_sem nth sep_sem] in *.

(* ========================================================================= *)
(* #219: behavior-guarded assigns used as an unconditional havoc frame       *)
(* ========================================================================= *)

(** A clause of [loop assigns] (or of an [asm] statement contract): its
    behavior guard (a test [x == z] on the entry state, [None] = default
    behavior) and its locations. *)
Record bclause : Type := mkbclause { b_guard : option (var * Z); b_locs : list aloc }.

Definition guard_holds (m : mem) (c : bclause) : bool :=
  match b_guard c with None => true | Some (x, z) => Z.eqb (m x 0) z end.

(** A frame: [None] is "everything may be written". *)
Definition frame := option (list aloc).

Definition frame_covers (F : frame) (W : list aloc) : Prop :=
  match F with None => True | Some A => forall x i, in_alocs W x i = true -> in_alocs A x i = true end.

(** CfgCalculus.use_assigns: the union of every clause, guards ignored. *)
Definition frame_upstream (cls : list bclause) : frame := Some (flat_map b_locs cls).

(** Verified: the union of the clauses active in the entry state, and
    everything when no clause is active (as assigns_upper_bound does). *)
Definition frame_fixed (m : mem) (cls : list bclause) : frame :=
  match filter (guard_holds m) cls with
  | [] => None
  | act => Some (flat_map b_locs act)
  end.

(** Specification: if every active clause covers the writes of the body
    from state [m], the havoc frame covers them. *)
Definition frame_spec (fr : mem -> list bclause -> frame) : Prop :=
  forall m cls W,
    (forall c, In c cls -> guard_holds m c = true ->
       forall x i, in_alocs W x i = true -> in_alocs (b_locs c) x i = true) ->
    frame_covers (fr m cls) W.

Lemma in_alocs_flat_map : forall cls c x i,
  In c cls -> in_alocs (b_locs c) x i = true -> in_alocs (flat_map b_locs cls) x i = true.
Proof.
  induction cls as [|c0 cls IH]; intros c x i Hin H; [destruct Hin|]. simpl.
  rewrite in_alocs_app. destruct Hin as [<-|Hin]; [rewrite H; reflexivity|].
  rewrite (IH c x i Hin H); apply orb_true_r.
Qed.

Theorem fixed_guarded_assigns_havoc_satisfies_spec : frame_spec frame_fixed.
Proof.
  intros m cls W H. unfold frame_fixed.
  destruct (filter (guard_holds m) cls) as [|c act] eqn:E; simpl; [exact I|].
  intros x i Hw. assert (Hc : In c (filter (guard_holds m) cls)) by (rewrite E; left; reflexivity).
  apply filter_In in Hc as [Hc Hg].
  rewrite in_alocs_app, (H c Hc Hg x i Hw); reflexivity.
Qed.

(** Witness: [for B: loop assigns i;] with [B: assumes c == 1], entered
    with [c = 0]; the body writes [i] and [y] (bug_guarded_assigns_havoc_loop.c). *)
Definition ga_i : var := 0%nat.
Definition ga_y : var := 1%nat.
Definition ga_c : var := 2%nat.
Definition ga_cls : list bclause := [mkbclause (Some (ga_c, 1)) [ALoc ga_i 0]].
Definition ga_writes : list aloc := [ALoc ga_i 0; ALoc ga_y 0].

Theorem refute_buggy_guarded_assigns_havoc : ~ frame_spec (fun _ cls => frame_upstream cls).
Proof.
  intros H. specialize (H mem0 ga_cls ga_writes).
  assert (Hpre : forall c, In c ga_cls -> guard_holds mem0 c = true ->
            forall x i, in_alocs ga_writes x i = true -> in_alocs (b_locs c) x i = true).
  { intros c [<-|[]] Hg; discriminate. }
  specialize (H Hpre ga_y 0 eq_refl). discriminate.
Qed.

(* ========================================================================= *)
(* #220: an indirect call without 'calls' makes exits dead                    *)
(* ========================================================================= *)

Inductive call_kind : Type :=
  | Direct (f : nat)
  | Indirect (targets : option (list nat)).

(** A call may terminate the process (through [exit], [abort], ...):
    any direct call, and an indirect call whose targets are unknown or
    non-empty. *)
Definition may_exit (k : call_kind) : Prop :=
  match k with
  | Direct _ => True
  | Indirect None => True
  | Indirect (Some l) => l <> []
  end.

(** CfgInfos: [calls] collects direct callees and annotated targets. *)
Definition calls_upstream (ks : list call_kind) : list nat :=
  flat_map (fun k => match k with Direct f => [f] | Indirect (Some l) => l | Indirect None => [] end) ks.

Definition dead_exit_upstream (ks : list call_kind) : bool :=
  match calls_upstream ks with [] => true | _ => false end.

(** Verified: exits are dead only when the function makes no call. *)
Definition dead_exit_fixed (ks : list call_kind) : bool :=
  forallb (fun k => match k with Indirect (Some []) => true | _ => false end) ks.

Definition dead_exit_spec (dead : list call_kind -> bool) : Prop :=
  forall ks, dead ks = true -> forall k, In k ks -> ~ may_exit k.

Theorem fixed_indirect_call_dead_exit_satisfies_spec : dead_exit_spec dead_exit_fixed.
Proof.
  intros ks H k Hk. unfold dead_exit_fixed in H; rewrite forallb_forall in H.
  specialize (H k Hk). destruct k as [f|[[|t l]|]]; simpl in *; try discriminate.
  intros Hm; apply Hm; reflexivity.
Qed.

Theorem refute_buggy_indirect_call_dead_exit : ~ dead_exit_spec dead_exit_upstream.
Proof. intros H. apply (H [Indirect None] eq_refl (Indirect None) (or_introl eq_refl)). exact I. Qed.

(* ========================================================================= *)
(* #221: switch case values beyond int64 crash (Z.Overflow)                   *)
(* ========================================================================= *)

(** [Ctypes.get_int64] = [Z.to_int64]: [None] models the exception. *)
Definition to_int64 (z : Z) : option Z :=
  if (- 2 ^ 63 <=? z) && (z <? 2 ^ 63) then Some z else None.

Definition case_values_upstream (vs : list Z) : option (list Z) :=
  fold_right (fun z acc => match to_int64 z, acc with Some z', Some l => Some (z' :: l) | _, _ => None end)
             (Some []) vs.

Definition case_values_fixed (vs : list Z) : option (list Z) := Some vs.

(** Specification: every valid C99 [unsigned long long] case label is
    accepted unchanged. *)
Definition case_values_spec (cv : list Z -> option (list Z)) : Prop :=
  forall vs, Forall (fun z => 0 <= z < 2 ^ 64) vs -> cv vs = Some vs.

Theorem fixed_switch_case_int64_crash_satisfies_spec : case_values_spec case_values_fixed.
Proof. intros vs _; reflexivity. Qed.

Theorem refute_buggy_switch_case_int64_crash : ~ case_values_spec case_values_upstream.
Proof.
  intros H. specialize (H [2 ^ 64 - 1]). assert (Hv : Forall (fun z => 0 <= z < 2 ^ 64) [2 ^ 64 - 1]).
  { constructor; [lia | constructor]. }
  specialize (H Hv). vm_compute in H. discriminate.
Qed.

(** The verified switch rule is total on such labels: [select_case] with
    [2^64 - 1] picks the case (companion of the fixed side). *)
Theorem companion_switch_case_int64_crash_select :
  select_case (2 ^ 64 - 1) (CCase (Some (2 ^ 64 - 1)) SSkip CNil) = Some (CCase (Some (2 ^ 64 - 1)) SSkip CNil).
Proof. vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* #227: Wp.filter replaces a Branch condition by true                        *)
(* ========================================================================= *)

Definition fb_x : nat := 0%nat.
Definition fb_y : nat := 1%nat.
Definition fb_a : nat := 2%nat.

(** [if (x > 0) y = a*a; else y = -1;] with goal [y >= 0]
    (bug_filter_branch_condition.c); the filter rejects atoms on [x]. *)
Definition fb_seq : sequent :=
  mkseq (SCons (Branch (FCmp RLt (LCst 0) (LVar fb_x))
                       (SCons (Have (FCmp REq (LVar fb_y) (LOp OMul (LVar fb_a) (LVar fb_a)))) SNil)
                       (SCons (Have (FCmp REq (LVar fb_y) (LCst (-1)))) SNil)) SNil)
        (FCmp RLe (LCst 0) (LVar fb_y)).

Definition fb_acc (p : lform) : bool := negb (focc fb_x p).

Theorem fixed_filter_branch_condition_satisfies_spec : tactical_sound (tac_filter fb_acc).
Proof. apply tac_filter_sound. Qed.

Theorem refute_buggy_filter_branch_condition : ~ tactical_sound (tac_filter_upstream fb_acc).
Proof.
  intros H. specialize (H fb_seq _ eq_refl).
  assert (Hv : all_valid [filter_seq_upstream fb_acc fb_seq]).
  { intros s [<-|[]] g Hh. simpl in Hh. destruct Hh as [[Hb _] _].
    specialize (Hb I). destruct Hb as [Hy _]. simpl. rewrite Hy. nia. }
  set (g := fun n => match n with 1%nat => -1 | _ => 0 end).
  assert (Hs : seqn_sem g (hyps fb_seq)).
  { vm_compute. split; [|exact I]. split; [intro C; discriminate C | intros _; split; [reflexivity | exact I]]. }
  specialize (H Hv g Hs). vm_compute in H. apply H; reflexivity.
Qed.

(* ========================================================================= *)
(* #228: recursive logic function permuting its labels                        *)
(* ========================================================================= *)

(** Signature of a recursive logic function with [nl] label parameters
    reading one memory chunk: the label indices at which the chunk is
    read.  The body reads at [reads]; recursive calls apply [perm] to
    the label parameters. *)
Definition sig_upstream_pass1 (reads : list nat) : list nat := reads.
Definition sig_upstream_final (perm : nat -> nat) (reads : list nat) : list nat :=
  reads ++ filter (fun l => negb (existsb (Nat.eqb l) reads)) (map perm reads).

(** Verified: one entry per label parameter (closed under every permutation). *)
Definition sig_fixed (nl : nat) : list nat := seq 0 nl.

(** Well-typedness: the arity used when compiling the recursive call in
    the body equals the arity of the final signature. *)
Definition arity_spec (call_sig final_sig : list nat) : Prop := length call_sig = length final_sig.

Theorem fixed_rec_logic_label_permutation_satisfies_spec : forall nl,
  arity_spec (sig_fixed nl) (sig_fixed nl) /\
  forall perm, (forall l, (l < nl)%nat -> (perm l < nl)%nat) ->
    forall l, In l (sig_fixed nl) -> In (perm l) (sig_fixed nl).
Proof.
  intros nl; split; [reflexivity|]. intros perm Hp l Hl; unfold sig_fixed in *.
  apply in_seq in Hl; apply in_seq; specialize (Hp l); lia.
Qed.

(** [swp{L1,L2}(n) = n <= 0 ? \at(x,L1) : swp{L2,L1}(n-1)]. *)
Definition swap01 (l : nat) : nat := match l with 0%nat => 1%nat | 1%nat => 0%nat | _ => l end.

Theorem refute_buggy_rec_logic_label_permutation :
  ~ arity_spec (sig_upstream_pass1 [0%nat]) (sig_upstream_final swap01 [0%nat]).
Proof. unfold arity_spec; simpl; discriminate. Qed.

(* ========================================================================= *)
(* #229: TacOverflow Lower case                                               *)
(* ========================================================================= *)

Definition ov_x : lterm := LVar 0.
Definition ov_seq : sequent :=
  mkseq (SCons (Have (FCmp RLe (LCst (-200)) ov_x)) (SCons (Have (FCmp RLt ov_x (LCst (-128)))) SNil))
        (FCmp RLt (LWrap (-128) 127 ov_x) (LCst (-128))).

Theorem fixed_tac_overflow_lower_satisfies_spec : tactical_sound (tac_overflow (-128) 127 ov_x).
Proof. apply tac_overflow_sound. Qed.

Lemma rem_small_neg : forall a b, - b < a <= 0 -> 0 < b -> Z.rem a b = a.
Proof.
  intros a b H Hb. replace a with (- (- a)) by lia. rewrite Z.rem_opp_l by lia.
  rewrite Z.rem_small by lia. lia.
Qed.

Theorem refute_buggy_tac_overflow_lower : ~ tactical_sound (tac_overflow_upstream (-128) 127 ov_x).
Proof.
  intros H. specialize (H ov_seq _ eq_refl).
  assert (Hv : all_valid (match tac_overflow_upstream (-128) 127 ov_x ov_seq with Some l => l | None => [] end)).
  { intros s Hs g Hh. vm_compute in Hs.
    destruct Hs as [<-|[<-|[<-|[]]]];
      cbn [hyps goal seqn_sem step_sem fsat leval binop_sem rel_sem nth] in Hh |- *;
      destruct Hh as [H1 [H2 [H3 _]]]; try lia.
    rewrite rem_small_neg by lia. lia. }
  set (g := fun _ : nat => -129).
  assert (Hs : seqn_sem g (hyps ov_seq)) by (vm_compute; split; [discriminate | split; [reflexivity | exact I]]).
  specialize (H Hv g Hs). vm_compute in H. discriminate H.
Qed.

(* ========================================================================= *)
(* #230: TacCongruence integer division                                       *)
(* ========================================================================= *)

Definition cg_seq : sequent :=
  mkseq (SCons (Have (FCmp RLe (LVar 0) (LOp OAdd (LOp OMul (LCst 2) (LVar 1)) (LCst 2)))) SNil)
        (FCmp RLe (LOp ODiv (LVar 0) (LCst 2)) (LVar 1)).

Theorem fixed_tac_congruence_div_satisfies_spec : tactical_sound tac_congruence.
Proof. exact tac_congruence_sound. Qed.

Theorem refute_buggy_tac_congruence_div : ~ tactical_sound tac_congruence_upstream.
Proof.
  intros H. specialize (H cg_seq _ eq_refl).
  assert (Hv : all_valid (match tac_congruence_upstream cg_seq with Some l => l | None => [] end)).
  { intros s Hs g Hh. vm_compute in Hs. destruct Hs as [<-|[]].
    cbn [hyps goal seqn_sem step_sem fsat leval binop_sem rel_sem nth] in Hh |- *.
    destruct Hh as [H1 _]. lia. }
  set (g := fun n => match n with 0%nat => 2 | _ => 0 end).
  assert (Hs : seqn_sem g (hyps cg_seq)) by (vm_compute; split; [discriminate | exact I]).
  specialize (H Hv g Hs). vm_compute in H. apply H; reflexivity.
Qed.

(* ========================================================================= *)
(* #231: TacCompute if-then-else split                                        *)
(* ========================================================================= *)

Definition ci_c : lterm := LVar 0.
Definition ci_b : lterm := LVar 1.
Definition ci_seq : sequent := mkseq SNil (FCmp REq (LIte ci_c ci_c ci_b) ci_c).

Theorem fixed_tac_compute_if_split_satisfies_spec : tactical_sound (tac_compute_ite ci_c ci_c ci_b).
Proof. apply tac_compute_ite_sound. Qed.

Theorem refute_buggy_tac_compute_if_split : ~ tactical_sound (tac_compute_ite_upstream ci_c ci_c ci_b).
Proof.
  intros H. specialize (H ci_seq _ eq_refl).
  assert (Hv : all_valid (match tac_compute_ite_upstream ci_c ci_c ci_b ci_seq with Some l => l | None => [] end)).
  { intros s Hs g Hh. vm_compute in Hs. destruct Hs as [<-|[<-|[]]]; vm_compute; reflexivity. }
  specialize (H Hv (fun n => match n with 1%nat => 1 | _ => 0 end) I). vm_compute in H. discriminate.
Qed.

(* ========================================================================= *)
(* #232: TacSplit goal xor                                                    *)
(* ========================================================================= *)

Definition sx_seq : sequent :=
  mkseq SNil (FXor (FCmp RLt (LCst 1) (LVar 0)) (FCmp RLt (LVar 0) (LCst 0))).

Theorem fixed_tac_split_xor_satisfies_spec : tactical_sound tac_split.
Proof. exact tac_split_sound. Qed.

Theorem refute_buggy_tac_split_xor : ~ tactical_sound tac_split_upstream.
Proof.
  intros H. specialize (H sx_seq _ eq_refl).
  assert (Hv : all_valid (match tac_split_upstream sx_seq with Some l => l | None => [] end)).
  { intros s Hs g Hh. vm_compute in Hs. destruct Hs as [<-|[<-|[]]]; nwc; lia. }
  specialize (H Hv (fun _ => 0) I). unfold sx_seq in H. nwc. lia.
Qed.

(* ========================================================================= *)
(* #233: WpTac CNF of xor                                                     *)
(* ========================================================================= *)

Definition nx_seq : sequent :=
  mkseq SNil (FXor (FCmp RLe (LCst 0) (LVar 0)) (FCmp RLe (LVar 0) (LCst 0))).

Theorem fixed_tac_cnf_xor_satisfies_spec : tactical_sound tac_nf_xor.
Proof. exact tac_nf_xor_sound. Qed.

Theorem refute_buggy_tac_cnf_xor : ~ tactical_sound tac_nf_xor_upstream.
Proof.
  intros H. specialize (H nx_seq _ eq_refl).
  assert (Hv : all_valid (match tac_nf_xor_upstream nx_seq with Some l => l | None => [] end)).
  { intros s Hs g Hh. vm_compute in Hs. destruct Hs as [<-|[<-|[]]]; nwc; lia. }
  specialize (H Hv (fun _ => 0) I). unfold nx_seq in H. nwc. lia.
Qed.

(* ========================================================================= *)
(* #234: Wp.separated case split                                              *)
(* ========================================================================= *)

Definition sp_p : lterm := LVar 0.
Definition sp_q : lterm := LVar 1.
Definition sp_k : lterm := LVar 2.
Definition sp_seq : sequent :=
  mkseq (SCons (Have (FCmp RLe (LCst (-7)) sp_k))
          (SCons (Have (FCmp RLt sp_k (LCst 0)))
            (SCons (Have (FCmp REq sp_p (LOp OAdd sp_q (LCst 7)))) SNil)))
        (FNot (FSep sp_p (LOp OAdd sp_k (LCst 1)) sp_q (LCst 10))).

Theorem fixed_tac_separated_empty_satisfies_spec : tactical_sound tac_separated.
Proof. exact tac_separated_sound. Qed.

Theorem refute_buggy_tac_separated_empty : ~ tactical_sound tac_separated_upstream.
Proof.
  intros H. specialize (H sp_seq _ eq_refl).
  assert (Hv : all_valid (match tac_separated_upstream sp_seq with Some l => l | None => [] end)).
  { intros s Hs g Hh. vm_compute in Hs.
    destruct Hs as [<-|[<-|[<-|[]]]]; nwc; try exact I;
      destruct Hh as [H1 [H2 [H3 [H4 _]]]]; lia. }
  set (g := fun n => match n with 0%nat => 7 | 1%nat => 0 | _ => -1 end).
  assert (Hs : seqn_sem g (hyps sp_seq)) by (vm_compute; repeat split; discriminate).
  specialize (H Hv g Hs). simpl in H. apply H. unfold sep_sem. left. vm_compute. discriminate.
Qed.

(* ========================================================================= *)
(* #235: Wp.lemma cites the lemma being proved                                *)
(* ========================================================================= *)

Definition lm_db : list lform := [FCmp RLt (LCst 0) (LVar 0)].
Definition lm_seq : sequent := mkseq SNil (nth 0 lm_db FTrue).

Theorem fixed_tac_lemma_circular_satisfies_spec : forall db cur j,
  (forall i, (i < cur)%nat -> lemma_valid db i) -> tactical_sound (tac_lemma db cur j).
Proof. exact tac_lemma_sound. Qed.

Theorem refute_buggy_tac_lemma_circular :
  ~ ((forall i, (i < 0)%nat -> lemma_valid lm_db i) -> tactical_sound (tac_lemma_upstream lm_db 0 0)).
Proof.
  intros H. specialize (H (fun i Hi => ltac:(lia)) lm_seq _ eq_refl).
  assert (Hv : all_valid (match tac_lemma_upstream lm_db 0 0 lm_seq with Some l => l | None => [] end)).
  { intros s Hs g Hh. vm_compute in Hs. destruct Hs as [<-|[]]. vm_compute in Hh; vm_compute.
    destruct Hh as [H1 _]; exact H1. }
  specialize (H Hv (fun _ => 0) I). vm_compute in H. discriminate.
Qed.

(* ========================================================================= *)
(* Rejected candidate: nested absolute labels                                 *)
(* ========================================================================= *)

(** On the model, normalizing [Post] to [Here] is unsound under a nested
    [\at]; the live probe (t12.c) shows WP keeps [Post] absolute. *)
Theorem refute_buggy_norm_here_nested :
  ~ (psat probe_ctx (prelabel norm_label_here nested_post_probe) <->
     psat (with_labs probe_ctx (post_env probe_ctx None)) nested_post_probe).
Proof.
  intros H. destruct norm_here_nested_unsound as [H1 H2]. apply H2, H, H1.
Qed.

Theorem fixed_norm_here_nested_satisfies_spec : forall k ok res p c,
  pok ok res p = true ->
  (psat c (PSnap LPost (prelabel (norm_label k) p)) <-> psat (with_labs c (post_env c k)) p).
Proof. exact norm_post_snap_sound. Qed.
