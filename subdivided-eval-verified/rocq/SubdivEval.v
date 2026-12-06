(** * SubdivEval: Verified Subdivided Evaluation and Reduction by Enumeration

    Formalizes Frama-C 34.0~beta's [Subdivided_evaluation] algorithm on top of
    [SubdivSplit], [CvalueVerified], and [EngineVerified]:
    - [select_nonlinear_vars] / [select_influential_vars]: safe candidate
      selection rejecting volatile lvalues (fixing [SUBDIV-01]) and
      non-singleton locations;
    - [subdiv_loop] / [subdiv_two_pass] / [subdiv_evaluate]: budgeted two-pass
      min/max-bound subdivision with functional worklist (zero mutable state),
      [Alarmset] union across ALL disjuncts (including bottom disjuncts), and
      hypothesis reduction across non-bottom disjuncts;
    - [reduce_by_enumeration]: finite/bounded enumeration of an influential
      variable under a boolean guard, preserving every concrete state that
      satisfies the guard.

    Every theorem in this file is purely discrete ([Closed under the global
    context]) and parameterized over a generic evaluation callback [compute]
    so [SubdivCompCertBridge] can instantiate it directly to CompCert 3.18
    [Clight.eval_expr]. *)

From Stdlib Require Import ZArith List Bool Lia.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From CvalueVerified Require Import CvalTypes CvalSpec CvalLattice.
From EngineVerified Require Import EngineTypes AlarmsetSpec.
From SubdividedEvalVerified Require Import SubdivSplit.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Safe Lvalue Selection (Non-Volatile, Singleton Location)       *)
(** ========================================================================= *)

Record lval_occ : Type := mk_lval_occ {
  lo_id : Z;
  lo_volatile : bool;
  lo_singleton_loc : bool
}.

Fixpoint count_occ (id : Z) (occs : list lval_occ) : nat :=
  match occs with
  | [] => 0%nat
  | o :: rest =>
      if Z.eqb o.(lo_id) id then S (count_occ id rest)
      else count_occ id rest
  end.

Fixpoint all_safe_occ (id : Z) (occs : list lval_occ) : bool :=
  match occs with
  | [] => true
  | o :: rest =>
      if Z.eqb o.(lo_id) id then
        negb o.(lo_volatile) && o.(lo_singleton_loc) && all_safe_occ id rest
      else all_safe_occ id rest
  end.

Fixpoint mem_Z (x : Z) (l : list Z) : bool :=
  match l with
  | [] => false
  | y :: ys => if Z.eqb x y then true else mem_Z x ys
  end.

Fixpoint dedup_Z (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: xs =>
      if mem_Z x xs then dedup_Z xs else x :: dedup_Z xs
  end.

Lemma mem_Z_true_iff : forall x l, mem_Z x l = true <-> In x l.
Proof.
  intros x l. induction l as [| y ys IH]; simpl; [split; [discriminate | contradiction] |].
  destruct (Z.eqb_spec x y) as [-> | Hne]; [split; auto | rewrite IH; split; [right; auto | intros [-> | H]; [congruence | exact H]]].
Qed.

Lemma dedup_Z_in : forall x l, In x (dedup_Z l) <-> In x l.
Proof.
  intros x l. induction l as [| y ys IH]; simpl; [tauto |].
  destruct (mem_Z y ys) eqn:Em.
  - rewrite mem_Z_true_iff in Em. rewrite IH. split; [right; auto | intros [-> | H]; auto].
  - simpl. rewrite IH. tauto.
Qed.

Lemma dedup_Z_NoDup : forall l, NoDup (dedup_Z l).
Proof.
  induction l as [| y ys IH]; simpl; [constructor |].
  destruct (mem_Z y ys) eqn:Em; [exact IH |].
  constructor; [| exact IH].
  intro Hin. rewrite dedup_Z_in in Hin.
  apply mem_Z_true_iff in Hin. congruence.
Qed.

(** Select non-linear candidate lvalues: occur at least twice, never volatile,
    always singleton location, and abstract value is splittable. *)
Definition select_nonlinear_vars
  (occs : list lval_occ)
  (lookup : Z -> option CvalTypes.cval) : list Z :=
  let ids := dedup_Z (map lo_id occs) in
  filter (fun id =>
    (2 <=? count_occ id occs)%nat &&
    all_safe_occ id occs &&
    match lookup id with
    | Some v => can_subdivide_cval v
    | None => false
    end) ids.

(** Frama-C's [is_enumerable]: non-singleton, non-[CVTop], fewer than 5 bases. *)
Definition is_enumerable_cval (v : CvalTypes.cval) : bool :=
  match v with
  | CVTop _ _ => false
  | CVMap m =>
      (0 <? length m)%nat && (length m <? 5)%nat && can_subdivide_cval v
  end.

Definition select_influential_vars
  (occs : list lval_occ)
  (lookup : Z -> option CvalTypes.cval) : list Z :=
  let ids := dedup_Z (map lo_id occs) in
  filter (fun id =>
    all_safe_occ id occs &&
    match lookup id with
    | Some v => is_enumerable_cval v
    | None => false
    end) ids.

Lemma all_safe_occ_forall : forall id occs,
  all_safe_occ id occs = true ->
  forall o, In o occs -> o.(lo_id) = id ->
    o.(lo_volatile) = false /\ o.(lo_singleton_loc) = true.
Proof.
  intros id occs. induction occs as [| x xs IH]; intros H o Hin Hid; [contradiction |].
  simpl in H. destruct (Z.eqb_spec x.(lo_id) id) as [Ex | NEx].
  - rewrite !andb_true_iff in H. destruct H as [[Hv Hs] Hrest].
    apply negb_true_iff in Hv.
    destruct Hin as [<- | Hin']; [split; assumption | apply IH; assumption].
  - destruct Hin as [<- | Hin']; [congruence | apply IH; assumption].
Qed.

Theorem select_nonlinear_vars_safe : forall occs lookup id,
  In id (select_nonlinear_vars occs lookup) ->
  (2 <= count_occ id occs)%nat /\
  (forall o, In o occs -> o.(lo_id) = id ->
     o.(lo_volatile) = false /\ o.(lo_singleton_loc) = true) /\
  (exists v, lookup id = Some v /\ can_subdivide_cval v = true).
Proof.
  intros occs lookup id Hin.
  unfold select_nonlinear_vars in Hin.
  apply filter_In in Hin. destruct Hin as [_ Hcond].
  rewrite !andb_true_iff in Hcond. destruct Hcond as [[Hcnt Hsafe] Hlu].
  apply Nat.leb_le in Hcnt.
  split; [exact Hcnt | split].
  - intros o' Ho Hid. eapply all_safe_occ_forall; eassumption.
  - destruct (lookup id) as [v|] eqn:E; [exists v; split; auto | discriminate Hlu].
Qed.

Theorem select_influential_vars_safe : forall occs lookup id,
  In id (select_influential_vars occs lookup) ->
  (forall o, In o occs -> o.(lo_id) = id ->
     o.(lo_volatile) = false /\ o.(lo_singleton_loc) = true) /\
  (exists v, lookup id = Some v /\ is_enumerable_cval v = true).
Proof.
  intros occs lookup id Hin.
  unfold select_influential_vars in Hin.
  apply filter_In in Hin. destruct Hin as [_ Hcond].
  rewrite andb_true_iff in Hcond. destruct Hcond as [Hsafe Hlu].
  split.
  - intros o' Ho Hid. eapply all_safe_occ_forall; eassumption.
  - destruct (lookup id) as [v|] eqn:E; [exists v; split; auto | discriminate Hlu].
Qed.

(** ========================================================================= *)
(** Section 2: Disjuncts, Bounds Heuristics, and Budgeted Subdivision Loop    *)
(** ========================================================================= *)

Record subdiv_disjunct : Type := mk_disjunct {
  sd_hyps : list CvalTypes.cval;
  sd_val : CvalTypes.cval;
  sd_alarms : alarmset
}.

(** Budget scaling matching Frama-C [subdivided_evaluation.ml:748-752]. *)
Definition scale_budget (subdivnb nb : nat) : nat :=
  if (3 <? nb)%nat && (nb <? 63)%nat then
    Nat.div (subdivnb * nb) (Nat.pow 2 (nb - 1))
  else subdivnb.

(** Extract integer min/max bounds for the priority heuristic. *)
Definition cv_int_min (v : CvalTypes.cval) : option Z :=
  match v with
  | CVMap m =>
      match map_lookup base_null m with
      | Some (ISet (x :: _)) => Some x
      | Some (ITop t) => t.(IvalSpec.min)
      | _ => None
      end
  | CVTop _ _ => None
  end.

Definition cv_int_max (v : CvalTypes.cval) : option Z :=
  match v with
  | CVMap m =>
      match map_lookup base_null m with
      | Some (ISet (x :: xs)) => Some (fold_right Z.max x xs)
      | Some (ITop t) => t.(IvalSpec.max)
      | _ => None
      end
  | CVTop _ _ => None
  end.

(** [true] if [d1] has a worse (smaller or unbounded) min bound than [d2]
    (bottom disjuncts are never worse than non-bottom disjuncts). *)
Definition worse_min_disjunct (d1 d2 : subdiv_disjunct) : bool :=
  if cv_is_bottom d1.(sd_val) then false
  else if cv_is_bottom d2.(sd_val) then true
  else
    match cv_int_min d1.(sd_val), cv_int_min d2.(sd_val) with
    | None, Some _ => true
    | Some a, Some b => a <? b
    | _, _ => false
    end.

(** [true] if [d1] has a worse (larger or unbounded) max bound than [d2]. *)
Definition worse_max_disjunct (d1 d2 : subdiv_disjunct) : bool :=
  if cv_is_bottom d1.(sd_val) then false
  else if cv_is_bottom d2.(sd_val) then true
  else
    match cv_int_max d1.(sd_val), cv_int_max d2.(sd_val) with
    | None, Some _ => true
    | Some a, Some b => b <? a
    | _, _ => false
    end.

(** Pick the worst disjunct according to [worse] and return it with the rest. *)
Fixpoint pick_worst_aux
  (worse : subdiv_disjunct -> subdiv_disjunct -> bool)
  (cur : subdiv_disjunct) (acc rest : list subdiv_disjunct)
  : subdiv_disjunct * list subdiv_disjunct :=
  match rest with
  | [] => (cur, acc)
  | x :: xs =>
      if worse x cur then pick_worst_aux worse x (cur :: acc) xs
      else pick_worst_aux worse cur (x :: acc) xs
  end.

Definition pick_worst_disjunct
  (worse : subdiv_disjunct -> subdiv_disjunct -> bool)
  (ds : list subdiv_disjunct)
  : option (subdiv_disjunct * list subdiv_disjunct) :=
  match ds with
  | [] => None
  | d :: rest => Some (pick_worst_aux worse d [] rest)
  end.

Lemma pick_worst_aux_in : forall worse cur acc rest d rem,
  pick_worst_aux worse cur acc rest = (d, rem) ->
  forall x, (x = cur \/ In x acc \/ In x rest) <-> (x = d \/ In x rem).
Proof.
  intros worse cur acc rest. revert cur acc.
  induction rest as [| y ys IH]; intros cur acc d rem H x; simpl in H.
  - injection H as <- <-. simpl. tauto.
  - destruct (worse y cur).
    + specialize (IH y (cur :: acc) d rem H x). rewrite <- IH. simpl. intuition congruence.
    + specialize (IH cur (y :: acc) d rem H x). rewrite <- IH. simpl. intuition congruence.
Qed.

Theorem pick_worst_disjunct_in : forall worse ds d rest,
  pick_worst_disjunct worse ds = Some (d, rest) ->
  forall x, In x ds <-> x = d \/ In x rest.
Proof.
  intros worse [| d0 ds'] d rest H x; simpl in H; [discriminate H |].
  injection H as H.
  pose proof (pick_worst_aux_in worse d0 [] ds' d rest H x) as Heq.
  rewrite <- Heq. simpl. intuition congruence.
Qed.

(** Budgeted subdivision loop: structurally terminates on [budget : nat]. *)
Fixpoint subdiv_loop
  (budget : nat)
  (worse : subdiv_disjunct -> subdiv_disjunct -> bool)
  (compute : list CvalTypes.cval -> subdiv_disjunct)
  (worklist : list subdiv_disjunct)
  : list subdiv_disjunct :=
  match budget with
  | O => worklist
  | S budget' =>
      match pick_worst_disjunct worse worklist with
      | None => worklist
      | Some (d, rest) =>
          match split_env_list d.(sd_hyps) with
          | None => worklist
          | Some sub_hyps_list =>
              let new_ds := map compute sub_hyps_list in
              subdiv_loop budget' worse compute (new_ds ++ rest)
          end
      end
  end.

(** Frama-C's two-pass subdivision: refine min bound, then refine max bound. *)
Definition subdiv_two_pass
  (budget : nat)
  (compute : list CvalTypes.cval -> subdiv_disjunct)
  (init_hyps : list CvalTypes.cval) : list subdiv_disjunct :=
  let d0 := compute init_hyps in
  let w1 := subdiv_loop budget worse_min_disjunct compute [d0] in
  subdiv_loop budget worse_max_disjunct compute w1.

Definition wf_disjunct (sc : Z) (n : nat) (d : subdiv_disjunct) : Prop :=
  length d.(sd_hyps) = n /\
  Forall (wf_cval sc) d.(sd_hyps) /\
  wf_cval sc d.(sd_val) /\
  wf_alarmset d.(sd_alarms).

Definition compute_wf (sc : Z) (n : nat)
  (compute : list CvalTypes.cval -> subdiv_disjunct) : Prop :=
  forall hyps,
    length hyps = n ->
    Forall (wf_cval sc) hyps ->
    (compute hyps).(sd_hyps) = hyps /\
    wf_cval sc (compute hyps).(sd_val) /\
    wf_alarmset (compute hyps).(sd_alarms).

Theorem subdiv_loop_wf : forall sc n budget worse compute worklist,
  compute_wf sc n compute ->
  Forall (wf_disjunct sc n) worklist ->
  Forall (wf_disjunct sc n) (subdiv_loop budget worse compute worklist).
Proof.
  intros sc n budget worse compute.
  induction budget as [| budget' IH]; intros worklist Hcw Hwf; simpl; [exact Hwf |].
  destruct (pick_worst_disjunct worse worklist) as [[d rest]|] eqn:Ep; [| exact Hwf].
  destruct (split_env_list d.(sd_hyps)) as [sub_hyps|] eqn:Es; [| exact Hwf].
  apply IH; [exact Hcw |].
  assert (Hd_in : In d worklist).
  { apply (proj2 (pick_worst_disjunct_in worse worklist d rest Ep d)). left. reflexivity. }
  rewrite Forall_forall in Hwf.
  destruct (Hwf d Hd_in) as [Hd_len [Hd_hyps _]].
  apply Forall_app. split.
  - rewrite Forall_map, Forall_forall. intros ts Hts.
    pose proof (split_env_list_wf sc d.(sd_hyps) sub_hyps Hd_hyps Es) as Hsw.
    rewrite Forall_forall in Hsw. destruct (Hsw ts Hts) as [Hts_len Hts_wf].
    destruct (Hcw ts (eq_trans Hts_len Hd_len) Hts_wf) as [Heq [Wv Wa]].
    unfold wf_disjunct. rewrite Heq. split; [lia | split; [exact Hts_wf | split; [exact Wv | exact Wa]]].
  - rewrite Forall_forall. intros x Hx.
    apply Hwf. apply (proj2 (pick_worst_disjunct_in worse worklist d rest Ep x)).
    right. exact Hx.
Qed.

Theorem subdiv_loop_cover : forall sc n budget worse compute worklist cs,
  compute_wf sc n compute ->
  Forall (wf_disjunct sc n) worklist ->
  (exists d, In d worklist /\ Forall2 gamma_cval d.(sd_hyps) cs) ->
  exists d', In d' (subdiv_loop budget worse compute worklist) /\
             Forall2 gamma_cval d'.(sd_hyps) cs.
Proof.
  intros sc n budget worse compute.
  induction budget as [| budget' IH]; intros worklist cs Hcw Hwf Hcov; simpl; [exact Hcov |].
  destruct (pick_worst_disjunct worse worklist) as [[d rest]|] eqn:Ep; [| exact Hcov].
  destruct (split_env_list d.(sd_hyps)) as [sub_hyps|] eqn:Es; [| exact Hcov].
  assert (Hwf_next : Forall (wf_disjunct sc n) (map compute sub_hyps ++ rest)).
  { assert (Hd_in : In d worklist).
    { apply (proj2 (pick_worst_disjunct_in worse worklist d rest Ep d)). left. reflexivity. }
    rewrite Forall_forall in Hwf. destruct (Hwf d Hd_in) as [Hd_len [Hd_hyps _]].
    apply Forall_app. split.
    - rewrite Forall_map, Forall_forall. intros ts Hts.
      pose proof (split_env_list_wf sc d.(sd_hyps) sub_hyps Hd_hyps Es) as Hsw.
      rewrite Forall_forall in Hsw. destruct (Hsw ts Hts) as [Hts_len Hts_wf].
      destruct (Hcw ts (eq_trans Hts_len Hd_len) Hts_wf) as [Heq [Wv Wa]].
      unfold wf_disjunct. rewrite Heq. split; [lia | split; [exact Hts_wf | split; [exact Wv | exact Wa]]].
    - rewrite Forall_forall. intros x Hx. apply Hwf.
      apply (proj2 (pick_worst_disjunct_in worse worklist d rest Ep x)). right. exact Hx. }
  apply IH; [exact Hcw | exact Hwf_next |].
  destruct Hcov as [dc [Hdc_in Hdc_gam]].
  pose proof (proj1 (pick_worst_disjunct_in worse worklist d rest Ep dc) Hdc_in) as [-> | Hin_rest].
  - rewrite Forall_forall in Hwf. destruct (Hwf d Hdc_in) as [Hd_len [Hd_hyps _]].
    destruct (split_env_list_cover sc d.(sd_hyps) cs sub_hyps Hd_hyps Hdc_gam Es) as [ts [Hts_in Hts_gam]].
    pose proof (split_env_list_wf sc d.(sd_hyps) sub_hyps Hd_hyps Es) as Hsw.
    rewrite Forall_forall in Hsw. destruct (Hsw ts Hts_in) as [Hts_len Hts_wf].
    destruct (Hcw ts (eq_trans Hts_len Hd_len) Hts_wf) as [Heq _].
    exists (compute ts). split.
    + apply in_or_app. left. apply in_map. exact Hts_in.
    + rewrite Heq. exact Hts_gam.
  - exists dc. split; [apply in_or_app; right; exact Hin_rest | exact Hdc_gam].
Qed.

(** Every disjunct produced by [subdiv_loop] from [compute] is itself a result
    of calling [compute] on its own [sd_hyps]. *)
Definition disjunct_from_compute (compute : list CvalTypes.cval -> subdiv_disjunct)
  (d : subdiv_disjunct) : Prop :=
  d = compute d.(sd_hyps).

Theorem subdiv_loop_from_compute : forall sc n budget worse compute worklist,
  compute_wf sc n compute ->
  Forall (wf_disjunct sc n) worklist ->
  Forall (disjunct_from_compute compute) worklist ->
  Forall (disjunct_from_compute compute) (subdiv_loop budget worse compute worklist).
Proof.
  intros sc n budget worse compute.
  induction budget as [| budget' IH]; intros worklist Hcw Hwf Hfc; simpl; [exact Hfc |].
  destruct (pick_worst_disjunct worse worklist) as [[d rest]|] eqn:Ep; [| exact Hfc].
  destruct (split_env_list d.(sd_hyps)) as [sub_hyps|] eqn:Es; [| exact Hfc].
  assert (Hd_in : In d worklist).
  { apply (proj2 (pick_worst_disjunct_in worse worklist d rest Ep d)). left. reflexivity. }
  assert (Hwf_d : wf_disjunct sc n d) by (rewrite Forall_forall in Hwf; exact (Hwf d Hd_in)).
  destruct Hwf_d as [Hd_len [Hd_hyps _]].
  apply IH; [exact Hcw | |].
  - apply Forall_app. split.
    + rewrite Forall_map, Forall_forall. intros ts Hts.
      pose proof (split_env_list_wf sc d.(sd_hyps) sub_hyps Hd_hyps Es) as Hsw.
      rewrite Forall_forall in Hsw. destruct (Hsw ts Hts) as [Hts_len Hts_wf].
      destruct (Hcw ts (eq_trans Hts_len Hd_len) Hts_wf) as [Heq [Wv Wa]].
      unfold wf_disjunct. rewrite Heq. split; [lia | split; [exact Hts_wf | split; [exact Wv | exact Wa]]].
    + rewrite Forall_forall in *. intros x Hx. apply Hwf.
      apply (proj2 (pick_worst_disjunct_in worse worklist d rest Ep x)). right. exact Hx.
  - apply Forall_app. split.
    + rewrite Forall_map, Forall_forall. intros ts Hts.
      pose proof (split_env_list_wf sc d.(sd_hyps) sub_hyps Hd_hyps Es) as Hsw.
      rewrite Forall_forall in Hsw. destruct (Hsw ts Hts) as [Hts_len Hts_wf].
      destruct (Hcw ts (eq_trans Hts_len Hd_len) Hts_wf) as [Heq _].
      unfold disjunct_from_compute. rewrite Heq. reflexivity.
    + rewrite Forall_forall in *. intros x Hx. apply Hfc.
      apply (proj2 (pick_worst_disjunct_in worse worklist d rest Ep x)). right. exact Hx.
Qed.

(** ========================================================================= *)
(** Section 3: Flattening Disjuncts and Main Soundness Theorems               *)
(** ========================================================================= *)

Fixpoint join_hyps (sc : Z) (h1 h2 : list CvalTypes.cval) : list CvalTypes.cval :=
  match h1, h2 with
  | v1 :: r1, v2 :: r2 => cv_join sc v1 v2 :: join_hyps sc r1 r2
  | _, _ => []
  end.

Definition bottom_hyps (n : nat) : list CvalTypes.cval :=
  repeat cv_bottom n.

Lemma bottom_hyps_wf : forall sc n,
  length (bottom_hyps n) = n /\ Forall (wf_cval sc) (bottom_hyps n).
Proof.
  intros sc n. unfold bottom_hyps. induction n as [| n' [Hl Hf]]; simpl; [split; [reflexivity | constructor] |].
  split; [lia | constructor; [apply cv_bottom_wf | exact Hf]].
Qed.

Lemma join_hyps_wf : forall sc h1 h2,
  1 <= sc ->
  length h1 = length h2 ->
  Forall (wf_cval sc) h1 ->
  Forall (wf_cval sc) h2 ->
  length (join_hyps sc h1 h2) = length h1 /\ Forall (wf_cval sc) (join_hyps sc h1 h2).
Proof.
  intros sc h1. induction h1 as [| v1 r1 IH]; intros [| v2 r2] Hsc Hlen W1 W2;
    simpl in *; try lia; [split; [reflexivity | constructor] |].
  inversion W1 as [| ? ? Wv1 Wr1]; subst.
  inversion W2 as [| ? ? Wv2 Wr2]; subst.
  destruct (IH r2 Hsc ltac:(lia) Wr1 Wr2) as [Hl Hf].
  split; [lia | constructor; [apply cv_join_wf; assumption | exact Hf]].
Qed.

Lemma join_hyps_sound_l : forall sc h1 h2 cs,
  1 <= sc ->
  length h1 = length h2 ->
  Forall (wf_cval sc) h1 ->
  Forall (wf_cval sc) h2 ->
  Forall2 gamma_cval h1 cs ->
  Forall2 gamma_cval (join_hyps sc h1 h2) cs.
Proof.
  intros sc h1 h2 cs Hsc Hlen W1 W2 Hgam. revert h2 Hlen W2.
  induction Hgam as [| v1 c r1 cs' Hv1 Hr1 IH]; intros [| v2 r2] Hlen W2;
    simpl in *; try lia; [constructor |].
  inversion W1 as [| ? ? Wv1 Wr1]; subst.
  inversion W2 as [| ? ? Wv2 Wr2]; subst.
  constructor.
  - apply cv_join_sound; [exact Wv1 | exact Wv2 | left; exact Hv1].
  - apply IH; try assumption; lia.
Qed.

Lemma join_hyps_sound_r : forall sc h1 h2 cs,
  1 <= sc ->
  length h1 = length h2 ->
  Forall (wf_cval sc) h1 ->
  Forall (wf_cval sc) h2 ->
  Forall2 gamma_cval h2 cs ->
  Forall2 gamma_cval (join_hyps sc h1 h2) cs.
Proof.
  intros sc h1 h2 cs Hsc Hlen W1 W2 Hgam. revert h1 Hlen W1.
  induction Hgam as [| v2 c r2 cs' Hv2 Hr2 IH]; intros [| v1 r1] Hlen W1;
    simpl in *; try lia; [constructor |].
  inversion W1 as [| ? ? Wv1 Wr1]; subst.
  inversion W2 as [| ? ? Wv2 Wr2]; subst.
  constructor.
  - apply cv_join_sound; [exact Wv1 | exact Wv2 | right; exact Hv2].
  - apply IH; try assumption; lia.
Qed.

(** Join one disjunct [d] into accumulator [acc]:
    - [sd_alarms]: ALWAYS unioned via [as_union], even if [d.(sd_val)] is bottom!
    - [sd_val]: joined via [cv_join sc].
    - [sd_hyps]: joined ONLY if [d.(sd_val)] is non-bottom (reducing variables). *)
Definition flatten_step (sc : Z) (acc d : subdiv_disjunct) : subdiv_disjunct :=
  let hyps :=
    if cv_is_bottom d.(sd_val) then acc.(sd_hyps)
    else join_hyps sc acc.(sd_hyps) d.(sd_hyps) in
  mk_disjunct hyps
    (cv_join sc acc.(sd_val) d.(sd_val))
    (as_union acc.(sd_alarms) d.(sd_alarms)).

Definition flatten_disjuncts (sc : Z) (n : nat) (ds : list subdiv_disjunct)
  : subdiv_disjunct :=
  fold_left (flatten_step sc) ds (mk_disjunct (bottom_hyps n) cv_bottom as_none).

Lemma flatten_step_wf : forall sc n acc d,
  1 <= sc ->
  wf_disjunct sc n acc ->
  wf_disjunct sc n d ->
  wf_disjunct sc n (flatten_step sc acc d).
Proof.
  intros sc n acc d Hsc [Ha_len [Ha_h [Ha_v Ha_a]]] [Hd_len [Hd_h [Hd_v Hd_a]]].
  unfold flatten_step, wf_disjunct; simpl.
  split; [| split; [| split]].
  - destruct (cv_is_bottom d.(sd_val)); [exact Ha_len |].
    destruct (join_hyps_wf sc acc.(sd_hyps) d.(sd_hyps) Hsc ltac:(lia) Ha_h Hd_h) as [Hl _]. lia.
  - destruct (cv_is_bottom d.(sd_val)); [exact Ha_h |].
    destruct (join_hyps_wf sc acc.(sd_hyps) d.(sd_hyps) Hsc ltac:(lia) Ha_h Hd_h) as [_ Hf]. exact Hf.
  - apply cv_join_wf; assumption.
  - apply as_union_wf; assumption.
Qed.

Lemma fold_flatten_wf : forall sc n ds acc,
  1 <= sc ->
  wf_disjunct sc n acc ->
  Forall (wf_disjunct sc n) ds ->
  wf_disjunct sc n (fold_left (flatten_step sc) ds acc).
Proof.
  intros sc n ds. induction ds as [| d rest IH]; intros acc Hsc Hacc Hds; simpl; [exact Hacc |].
  inversion Hds as [| ? ? Hd Hrest]; subst.
  apply IH; [exact Hsc | apply flatten_step_wf; assumption | exact Hrest].
Qed.

Lemma fold_flatten_val_mono : forall sc n ds acc c,
  1 <= sc ->
  wf_disjunct sc n acc ->
  Forall (wf_disjunct sc n) ds ->
  gamma_cval acc.(sd_val) c ->
  gamma_cval (fold_left (flatten_step sc) ds acc).(sd_val) c.
Proof.
  intros sc n ds. induction ds as [| d rest IH]; intros acc c Hsc Hacc Hds Hgam; simpl; [exact Hgam |].
  inversion Hds as [| ? ? Hd Hrest]; subst.
  apply IH; [exact Hsc | apply flatten_step_wf; assumption | exact Hrest |].
  simpl. apply cv_join_sound; [exact (proj1 (proj2 (proj2 Hacc))) | exact (proj1 (proj2 (proj2 Hd))) | left; exact Hgam].
Qed.

Lemma fold_flatten_val_in : forall sc n ds acc d c,
  1 <= sc ->
  wf_disjunct sc n acc ->
  Forall (wf_disjunct sc n) ds ->
  In d ds ->
  gamma_cval d.(sd_val) c ->
  gamma_cval (fold_left (flatten_step sc) ds acc).(sd_val) c.
Proof.
  intros sc n ds. induction ds as [| x rest IH]; intros acc d c Hsc Hacc Hds Hin Hgam; [contradiction |].
  inversion Hds as [| ? ? Hx Hrest]; subst. simpl.
  destruct Hin as [<- | Hin'].
  - eapply fold_flatten_val_mono; [exact Hsc | apply flatten_step_wf; eassumption | exact Hrest |].
    simpl. apply cv_join_sound; [exact (proj1 (proj2 (proj2 Hacc))) | exact (proj1 (proj2 (proj2 Hx))) | right; exact Hgam].
  - eapply IH; [exact Hsc | apply flatten_step_wf; eassumption | exact Hrest | exact Hin' | exact Hgam].
Qed.

Lemma fold_flatten_alarms_mono : forall sc n ds acc I,
  1 <= sc ->
  wf_disjunct sc n acc ->
  Forall (wf_disjunct sc n) ds ->
  as_holds I acc.(sd_alarms) ->
  as_holds I (fold_left (flatten_step sc) ds acc).(sd_alarms).
Proof.
  intros sc n ds. induction ds as [| d rest IH]; intros acc I Hsc Hacc Hds Hh; simpl; [exact Hh |].
  inversion Hds as [| ? ? Hd Hrest]; subst.
  apply IH; [exact Hsc | apply flatten_step_wf; assumption | exact Hrest |].
  simpl. apply as_union_sound; [exact (proj2 (proj2 (proj2 Hacc))) | exact (proj2 (proj2 (proj2 Hd))) | left; exact Hh].
Qed.

Lemma fold_flatten_alarms_in : forall sc n ds acc d I,
  1 <= sc ->
  wf_disjunct sc n acc ->
  Forall (wf_disjunct sc n) ds ->
  In d ds ->
  as_holds I d.(sd_alarms) ->
  as_holds I (fold_left (flatten_step sc) ds acc).(sd_alarms).
Proof.
  intros sc n ds. induction ds as [| x rest IH]; intros acc d I Hsc Hacc Hds Hin Hh; [contradiction |].
  inversion Hds as [| ? ? Hx Hrest]; subst. simpl.
  destruct Hin as [<- | Hin'].
  - eapply fold_flatten_alarms_mono; [exact Hsc | apply flatten_step_wf; eassumption | exact Hrest |].
    simpl. apply as_union_sound; [exact (proj2 (proj2 (proj2 Hacc))) | exact (proj2 (proj2 (proj2 Hx))) | right; exact Hh].
  - eapply IH; [exact Hsc | apply flatten_step_wf; eassumption | exact Hrest | exact Hin' | exact Hh].
Qed.

Lemma fold_flatten_alarms_true : forall sc n ds acc k,
  1 <= sc ->
  wf_disjunct sc n acc ->
  Forall (wf_disjunct sc n) ds ->
  as_find k (fold_left (flatten_step sc) ds acc).(sd_alarms) = STTrue ->
  as_find k acc.(sd_alarms) = STTrue /\
  forall d, In d ds -> as_find k d.(sd_alarms) = STTrue.
Proof.
  intros sc n ds. induction ds as [| x rest IH]; intros acc k Hsc Hacc Hds Ht; simpl in *.
  - split; [exact Ht | intros d []].
  - inversion Hds as [| ? ? Hx Hrest]; subst.
    destruct (IH (flatten_step sc acc x) k Hsc (flatten_step_wf sc n acc x Hsc Hacc Hx) Hrest Ht) as [Hstep Hrest_t].
    simpl in Hstep.
    apply as_union_true_iff in Hstep; [| exact (proj2 (proj2 (proj2 Hacc))) | exact (proj2 (proj2 (proj2 Hx)))].
    destruct Hstep as [Hacc_t Hx_t].
    split; [exact Hacc_t | intros d [<- | Hin']; [exact Hx_t | apply Hrest_t; exact Hin']].
Qed.

Lemma fold_flatten_hyps_mono : forall sc n ds acc cs,
  1 <= sc ->
  wf_disjunct sc n acc ->
  Forall (wf_disjunct sc n) ds ->
  Forall2 gamma_cval acc.(sd_hyps) cs ->
  Forall2 gamma_cval (fold_left (flatten_step sc) ds acc).(sd_hyps) cs.
Proof.
  intros sc n ds. induction ds as [| d rest IH]; intros acc cs Hsc Hacc Hds Hgam; simpl; [exact Hgam |].
  inversion Hds as [| ? ? Hd Hrest]; subst.
  apply IH; [exact Hsc | apply flatten_step_wf; assumption | exact Hrest |].
  simpl. destruct (cv_is_bottom d.(sd_val)); [exact Hgam |].
  destruct Hacc as [Ha_len [Ha_h _]], Hd as [Hd_len [Hd_h _]].
  apply join_hyps_sound_l; try assumption; lia.
Qed.

Lemma fold_flatten_hyps_in : forall sc n ds acc d cs,
  1 <= sc ->
  wf_disjunct sc n acc ->
  Forall (wf_disjunct sc n) ds ->
  In d ds ->
  cv_is_bottom d.(sd_val) = false ->
  Forall2 gamma_cval d.(sd_hyps) cs ->
  Forall2 gamma_cval (fold_left (flatten_step sc) ds acc).(sd_hyps) cs.
Proof.
  intros sc n ds. induction ds as [| x rest IH]; intros acc d cs Hsc Hacc Hds Hin Hnb Hgam; [contradiction |].
  inversion Hds as [| ? ? Hx Hrest]; subst. simpl.
  destruct Hin as [<- | Hin'].
  - eapply fold_flatten_hyps_mono; [exact Hsc | apply flatten_step_wf; eassumption | exact Hrest |].
    simpl. rewrite Hnb.
    destruct Hacc as [Ha_len [Ha_h _]], Hx as [Hx_len [Hx_h _]].
    apply join_hyps_sound_r; try assumption; lia.
  - eapply IH; [exact Hsc | apply flatten_step_wf; eassumption | exact Hrest | exact Hin' | exact Hnb | exact Hgam].
Qed.

(** Top-level subdivided evaluation on a list of initial variable values. *)
Definition subdiv_evaluate
  (sc : Z)
  (subdivnb : nat)
  (compute : list CvalTypes.cval -> subdiv_disjunct)
  (init_hyps : list CvalTypes.cval) : subdiv_disjunct :=
  match subdivnb, init_hyps with
  | O, _ => compute init_hyps
  | _, [] => compute init_hyps
  | S _, _ :: _ =>
      let budget := scale_budget subdivnb (length init_hyps) in
      let ds := subdiv_two_pass budget compute init_hyps in
      flatten_disjuncts sc (length init_hyps) ds
  end.

Lemma subdiv_two_pass_props : forall sc budget compute init_hyps,
  compute_wf sc (length init_hyps) compute ->
  Forall (wf_cval sc) init_hyps ->
  let ds := subdiv_two_pass budget compute init_hyps in
  Forall (wf_disjunct sc (length init_hyps)) ds /\
  Forall (disjunct_from_compute compute) ds /\
  (forall cs, Forall2 gamma_cval init_hyps cs ->
    exists d, In d ds /\ Forall2 gamma_cval d.(sd_hyps) cs).
Proof.
  intros sc budget compute init_hyps Hcw Hinit.
  set (n := length init_hyps).
  destruct (Hcw init_hyps eq_refl Hinit) as [H0_hyps [H0_v H0_a]].
  assert (Hw0 : Forall (wf_disjunct sc n) [compute init_hyps]).
  { constructor; [| constructor]. unfold wf_disjunct. rewrite H0_hyps.
    split; [reflexivity | split; [exact Hinit | split; [exact H0_v | exact H0_a]]]. }
  assert (Hf0 : Forall (disjunct_from_compute compute) [compute init_hyps]).
  { constructor; [| constructor]. unfold disjunct_from_compute. rewrite H0_hyps. reflexivity. }
  set (w1 := subdiv_loop budget worse_min_disjunct compute [compute init_hyps]).
  assert (Hw1 : Forall (wf_disjunct sc n) w1) by (apply subdiv_loop_wf; assumption).
  assert (Hf1 : Forall (disjunct_from_compute compute) w1) by (eapply subdiv_loop_from_compute; eassumption).
  unfold subdiv_two_pass. fold w1.
  repeat split.
  - apply subdiv_loop_wf; assumption.
  - eapply subdiv_loop_from_compute; eassumption.
  - intros cs Hcs.
    apply (subdiv_loop_cover sc n budget worse_max_disjunct compute w1 cs Hcw Hw1).
    apply (subdiv_loop_cover sc n budget worse_min_disjunct compute [compute init_hyps] cs Hcw Hw0).
    exists (compute init_hyps). split; [left; reflexivity | rewrite H0_hyps; exact Hcs].
Qed.

Theorem subdiv_evaluate_wf : forall sc subdivnb compute init_hyps,
  1 <= sc ->
  compute_wf sc (length init_hyps) compute ->
  Forall (wf_cval sc) init_hyps ->
  wf_disjunct sc (length init_hyps) (subdiv_evaluate sc subdivnb compute init_hyps).
Proof.
  intros sc subdivnb compute init_hyps Hsc Hcw Hinit.
  unfold subdiv_evaluate.
  destruct subdivnb as [| s']; [| destruct init_hyps as [| h0 hs]].
  - destruct (Hcw init_hyps eq_refl Hinit) as [Heq [Wv Wa]].
    unfold wf_disjunct. rewrite Heq.
    split; [reflexivity | split; [exact Hinit | split; [exact Wv | exact Wa]]].
  - destruct (Hcw [] eq_refl Hinit) as [Heq [Wv Wa]].
    unfold wf_disjunct. rewrite Heq.
    split; [reflexivity | split; [exact Hinit | split; [exact Wv | exact Wa]]].
  - set (hyps := h0 :: hs) in *.
    destruct (subdiv_two_pass_props sc (scale_budget (S s') (length hyps)) compute hyps Hcw Hinit) as [Hds _].
    unfold flatten_disjuncts.
    apply fold_flatten_wf; [exact Hsc | | exact Hds].
    destruct (bottom_hyps_wf sc (length hyps)) as [Hbl Hbf].
    unfold wf_disjunct; simpl.
    split; [exact Hbl | split; [exact Hbf | split; [apply cv_bottom_wf | apply as_none_wf]]].
Qed.

(** Value soundness: every concrete evaluation covered by [init_hyps] is
    covered by the joined subdivided result. *)
Theorem subdiv_evaluate_value_sound : forall sc subdivnb compute init_hyps cs c_res,
  1 <= sc ->
  compute_wf sc (length init_hyps) compute ->
  Forall (wf_cval sc) init_hyps ->
  Forall2 gamma_cval init_hyps cs ->
  (forall hyps, length hyps = length init_hyps -> Forall (wf_cval sc) hyps ->
     Forall2 gamma_cval hyps cs -> gamma_cval (compute hyps).(sd_val) c_res) ->
  gamma_cval (subdiv_evaluate sc subdivnb compute init_hyps).(sd_val) c_res.
Proof.
  intros sc subdivnb compute init_hyps cs c_res Hsc Hcw Hinit Hcs Hsound.
  unfold subdiv_evaluate.
  destruct subdivnb as [| s']; [apply Hsound; auto |].
  destruct init_hyps as [| h0 hs]; [apply Hsound; auto |].
  set (hyps := h0 :: hs) in *.
  set (budget := scale_budget (S s') (length hyps)).
  destruct (subdiv_two_pass_props sc budget compute hyps Hcw Hinit) as [Hds [Hfc Hcov]].
  destruct (Hcov cs Hcs) as [d [Hd_in Hd_gam]].
  assert (Hd_wf : wf_disjunct sc (length hyps) d) by (rewrite Forall_forall in Hds; exact (Hds d Hd_in)).
  assert (Hd_fc : d = compute d.(sd_hyps)) by (rewrite Forall_forall in Hfc; exact (Hfc d Hd_in)).
  assert (Hd_val : gamma_cval d.(sd_val) c_res).
  { rewrite Hd_fc. apply Hsound; [exact (proj1 Hd_wf) | exact (proj1 (proj2 Hd_wf)) | exact Hd_gam]. }
  unfold flatten_disjuncts.
  eapply fold_flatten_val_in; [exact Hsc | | exact Hds | exact Hd_in | exact Hd_val].
  destruct (bottom_hyps_wf sc (length hyps)) as [Hbl Hbf].
  unfold wf_disjunct; simpl. split; [exact Hbl | split; [exact Hbf | split; [apply cv_bottom_wf | apply as_none_wf]]].
Qed.

(** Alarm soundness: every alarm interpretation holding on the covering
    disjunct holds on the joined subdivided alarmset (including when other
    disjuncts are bottom). *)
Theorem subdiv_evaluate_alarms_sound : forall sc subdivnb compute init_hyps cs I,
  1 <= sc ->
  compute_wf sc (length init_hyps) compute ->
  Forall (wf_cval sc) init_hyps ->
  Forall2 gamma_cval init_hyps cs ->
  (forall hyps, length hyps = length init_hyps -> Forall (wf_cval sc) hyps ->
     Forall2 gamma_cval hyps cs -> as_holds I (compute hyps).(sd_alarms)) ->
  as_holds I (subdiv_evaluate sc subdivnb compute init_hyps).(sd_alarms).
Proof.
  intros sc subdivnb compute init_hyps cs I Hsc Hcw Hinit Hcs Hsound.
  unfold subdiv_evaluate.
  destruct subdivnb as [| s']; [apply Hsound; auto |].
  destruct init_hyps as [| h0 hs]; [apply Hsound; auto |].
  set (hyps := h0 :: hs) in *.
  set (budget := scale_budget (S s') (length hyps)).
  destruct (subdiv_two_pass_props sc budget compute hyps Hcw Hinit) as [Hds [Hfc Hcov]].
  destruct (Hcov cs Hcs) as [d [Hd_in Hd_gam]].
  assert (Hd_wf : wf_disjunct sc (length hyps) d) by (rewrite Forall_forall in Hds; exact (Hds d Hd_in)).
  assert (Hd_fc : d = compute d.(sd_hyps)) by (rewrite Forall_forall in Hfc; exact (Hfc d Hd_in)).
  assert (Hd_al : as_holds I d.(sd_alarms)).
  { rewrite Hd_fc. apply Hsound; [exact (proj1 Hd_wf) | exact (proj1 (proj2 Hd_wf)) | exact Hd_gam]. }
  unfold flatten_disjuncts.
  eapply fold_flatten_alarms_in; [exact Hsc | | exact Hds | exact Hd_in | exact Hd_al].
  destruct (bottom_hyps_wf sc (length hyps)) as [Hbl Hbf].
  unfold wf_disjunct; simpl. split; [exact Hbl | split; [exact Hbf | split; [apply cv_bottom_wf | apply as_none_wf]]].
Qed.

(** Hypothesis reduction soundness: if a concrete evaluation succeeds (witnessing
    a concrete value [c_res]), the joined non-bottom hypotheses cover [cs]. *)
Theorem subdiv_evaluate_hyps_sound : forall sc subdivnb compute init_hyps cs c_res,
  1 <= sc ->
  compute_wf sc (length init_hyps) compute ->
  Forall (wf_cval sc) init_hyps ->
  Forall2 gamma_cval init_hyps cs ->
  (forall hyps, length hyps = length init_hyps -> Forall (wf_cval sc) hyps ->
     Forall2 gamma_cval hyps cs -> gamma_cval (compute hyps).(sd_val) c_res) ->
  Forall2 gamma_cval (subdiv_evaluate sc subdivnb compute init_hyps).(sd_hyps) cs.
Proof.
  intros sc subdivnb compute init_hyps cs c_res Hsc Hcw Hinit Hcs Hsound.
  unfold subdiv_evaluate.
  destruct subdivnb as [| s'].
  - destruct (Hcw init_hyps eq_refl Hinit) as [Heq _]. rewrite Heq. exact Hcs.
  - destruct init_hyps as [| h0 hs].
    + destruct (Hcw [] eq_refl Hinit) as [Heq _]. rewrite Heq. exact Hcs.
    + set (hyps := h0 :: hs) in *.
      set (budget := scale_budget (S s') (length hyps)).
      destruct (subdiv_two_pass_props sc budget compute hyps Hcw Hinit) as [Hds [Hfc Hcov]].
      destruct (Hcov cs Hcs) as [d [Hd_in Hd_gam]].
      assert (Hd_wf : wf_disjunct sc (length hyps) d) by (rewrite Forall_forall in Hds; exact (Hds d Hd_in)).
      assert (Hd_fc : d = compute d.(sd_hyps)) by (rewrite Forall_forall in Hfc; exact (Hfc d Hd_in)).
      assert (Hd_val : gamma_cval d.(sd_val) c_res).
      { rewrite Hd_fc. apply Hsound; [exact (proj1 Hd_wf) | exact (proj1 (proj2 Hd_wf)) | exact Hd_gam]. }
      assert (Hd_nb : cv_is_bottom d.(sd_val) = false).
      { destruct (cv_is_bottom d.(sd_val)) eqn:Eb; [| reflexivity].
        exfalso. exact (cv_is_bottom_sound d.(sd_val) Eb c_res Hd_val). }
      unfold flatten_disjuncts.
      eapply fold_flatten_hyps_in; [exact Hsc | | exact Hds | exact Hd_in | exact Hd_nb | exact Hd_gam].
      destruct (bottom_hyps_wf sc (length hyps)) as [Hbl Hbf].
      unfold wf_disjunct; simpl.
    split; [exact Hbl | split; [exact Hbf | split; [apply cv_bottom_wf | apply as_none_wf]]].
Qed.

(** Definedness / alarm-free lifting: if an alarm key is [STTrue] in the
    joined subdivided result, then there exists a covering well-formed
    disjunct where that alarm key is [STTrue]. *)
Theorem subdiv_evaluate_alarm_true_covering : forall sc subdivnb compute init_hyps cs k,
  1 <= sc ->
  compute_wf sc (length init_hyps) compute ->
  Forall (wf_cval sc) init_hyps ->
  Forall2 gamma_cval init_hyps cs ->
  as_find k (subdiv_evaluate sc subdivnb compute init_hyps).(sd_alarms) = STTrue ->
  exists hyps,
    length hyps = length init_hyps /\
    Forall (wf_cval sc) hyps /\
    Forall2 gamma_cval hyps cs /\
    as_find k (compute hyps).(sd_alarms) = STTrue.
Proof.
  intros sc subdivnb compute init_hyps cs k Hsc Hcw Hinit Hcs Ht.
  unfold subdiv_evaluate in Ht.
  destruct subdivnb as [| s'].
  - exists init_hyps. repeat split; auto.
  - destruct init_hyps as [| h0 hs].
    + exists []. repeat split; auto.
    + set (hyps := h0 :: hs) in *.
      set (budget := scale_budget (S s') (length hyps)).
      destruct (subdiv_two_pass_props sc budget compute hyps Hcw Hinit) as [Hds [Hfc Hcov]].
      destruct (Hcov cs Hcs) as [d [Hd_in Hd_gam]].
      assert (Hd_wf : wf_disjunct sc (length hyps) d) by (rewrite Forall_forall in Hds; exact (Hds d Hd_in)).
      assert (Hd_fc : d = compute d.(sd_hyps)) by (rewrite Forall_forall in Hfc; exact (Hfc d Hd_in)).
      unfold flatten_disjuncts in Ht.
      assert (Hacc_wf : wf_disjunct sc (length hyps) (mk_disjunct (bottom_hyps (length hyps)) cv_bottom as_none)).
      { destruct (bottom_hyps_wf sc (length hyps)) as [Hbl Hbf].
        unfold wf_disjunct; simpl.
    split; [exact Hbl | split; [exact Hbf | split; [apply cv_bottom_wf | apply as_none_wf]]]. }
      destruct (fold_flatten_alarms_true sc (length hyps) _ _ k Hsc Hacc_wf Hds Ht) as [_ Hall].
      exists d.(sd_hyps). repeat split; [exact (proj1 Hd_wf) | exact (proj1 (proj2 Hd_wf)) | exact Hd_gam |].
      rewrite <- Hd_fc. apply Hall. exact Hd_in.
Qed.

(** ========================================================================= *)
(** Section 4: Condition Truth Predicates and [reduce_by_enumeration]         *)
(** ========================================================================= *)

Definition iv_contains_zero (iv : CvalTypes.ival) : bool :=
  match iv with
  | ISet s => sorted_mem_b 0 s
  | ITop t => IvalSpec.mem 0 t
  | IFloat32 fv => FvalSpec.contains_a_zero 24 128 fv
  | IFloat64 fv => FvalSpec.contains_a_zero 53 1024 fv
  end.

Definition iv_contains_non_zero (iv : CvalTypes.ival) : bool :=
  match iv with
  | ISet s => existsb (fun z => negb (Z.eqb z 0)) s
  | ITop t =>
      match t.(IvalSpec.min), t.(IvalSpec.max) with
      | Some 0, Some 0 => false
      | _, _ => true
      end
  | IFloat32 fv => FvalSpec.contains_non_zero 24 128 fv
  | IFloat64 fv => FvalSpec.contains_non_zero 53 1024 fv
  end.

Definition cv_contains_zero (v : CvalTypes.cval) : bool :=
  match v with
  | CVTop _ _ => true
  | CVMap m =>
      match map_lookup base_null m with
      | Some iv => iv_contains_zero iv
      | None => false
      end
  end.

Definition cv_contains_non_zero (v : CvalTypes.cval) : bool :=
  match v with
  | CVTop _ _ => true
  | CVMap m =>
      existsb (fun kv =>
        if Z.eqb (fst kv) base_null then iv_contains_non_zero (snd kv)
        else true) m
  end.

Definition cond_may_hold_cval (positive : bool) (v : CvalTypes.cval) : bool :=
  if positive then cv_contains_non_zero v else cv_contains_zero v.

Lemma fval_contains_a_zero_sound : forall prec emax (fv : FvalSpec.fval prec emax) f,
  1 < prec -> prec < emax ->
  FvalSpec.gamma fv f ->
  (f = flt_pos_zero prec emax \/ f = flt_neg_zero prec emax) ->
  FvalSpec.contains_a_zero prec emax fv = true.
Proof.
  intros prec emax fv f Hprec Hmax Hgam [-> | ->];
    destruct fv as [| lo hi hn]; simpl in Hgam; try discriminate Hgam;
    unfold FvalSpec.contains_a_zero, FvalSpec.contains_pos_zero, FvalSpec.contains_neg_zero;
    destruct Hgam as [Hlo Hhi]; apply orb_true_iff.
  - right. rewrite andb_true_iff, !flt_leb_le by (try assumption; try exact (proj1 Hlo); try exact (proj1 (proj2 Hhi)); reflexivity).
    split; assumption.
  - left. rewrite andb_true_iff, !flt_leb_le by (try assumption; try exact (proj1 Hlo); try exact (proj1 (proj2 Hhi)); reflexivity).
    split; assumption.
Qed.

Lemma fval_contains_non_zero_sound : forall prec emax (fv : FvalSpec.fval prec emax) f,
  1 < prec -> prec < emax ->
  FvalSpec.wf fv ->
  FvalSpec.gamma fv f ->
  f <> flt_pos_zero prec emax ->
  f <> flt_neg_zero prec emax ->
  FvalSpec.contains_non_zero prec emax fv = true.
Proof.
  intros prec emax fv f Hprec Hmax Hwf Hgam Hnp Hnn.
  destruct fv as [| lo hi hn]; simpl in *; [reflexivity |].
  destruct (flt_is_nan prec emax f) eqn:Hfn.
  - subst hn. reflexivity.
  - destruct Hgam as [Hlo Hhi].
    apply flt_le_rank_iff in Hlo; try assumption.
    apply flt_le_rank_iff in Hhi; try assumption.
    destruct Hlo as [Hlo_nn [_ Hrk_lo]].
    destruct Hhi as [_ [Hhi_nn Hrk_hi]].
    assert (Hr_neq_p : flt_rank prec emax f <> 1) by (intro E; apply Hnp; apply flt_rank_inj; try assumption; reflexivity).
    assert (Hr_neq_n : flt_rank prec emax f <> 0) by (intro E; apply Hnn; apply flt_rank_inj; try assumption; reflexivity).
    rewrite !orb_true_iff.
    destruct (Z_lt_ge_dec (flt_rank prec emax f) 0) as [Hneg | Hpos].
    + left. right. rewrite flt_ltb_lt by (try assumption; reflexivity).
      apply flt_lt_rank_iff; try assumption. repeat split; try assumption; try reflexivity.
      cbn [flt_neg_zero flt_zero flt_rank]. lia.
    + right. rewrite flt_ltb_lt by (try assumption; reflexivity).
      apply flt_lt_rank_iff; try assumption. repeat split; try assumption; try reflexivity.
      cbn [flt_pos_zero flt_zero flt_rank]. lia.
Qed.

Theorem cv_contains_zero_sound_int : forall sc v,
  wf_cval sc v -> gamma_cval v (CCInt 0) -> cv_contains_zero v = true.
Proof.
  intros sc [bs org | m] Hwf Hgam; simpl in *; [reflexivity |].
  destruct Hwf as [Hsort Hf].
  destruct (map_lookup base_null m) as [iv|] eqn:E; [| contradiction].
  pose proof (proj1 (map_lookup_In m base_null iv Hsort) E) as Hin.
  rewrite Forall_forall in Hf. destruct (Hf (base_null, iv) Hin) as [_ [Wiv _]]. simpl in Wiv.
  destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
  - apply sorted_mem_b_iff; [exact (proj1 Wiv) | exact Hgam].
  - apply IvalSpec.mem_iff; exact Hgam.
Qed.

Theorem cv_contains_zero_sound_f32 : forall sc v f,
  wf_cval sc v -> gamma_cval v (CCFloat32 f) ->
  (f = flt_pos_zero 24 128 \/ f = flt_neg_zero 24 128) ->
  cv_contains_zero v = true.
Proof.
  intros sc [bs org | m] f Hwf Hgam Hz; simpl in *; [reflexivity |].
  destruct Hwf as [Hsort Hf].
  destruct (map_lookup base_null m) as [iv|] eqn:E; [| contradiction].
  pose proof (proj1 (map_lookup_In m base_null iv Hsort) E) as Hin.
  rewrite Forall_forall in Hf. destruct (Hf (base_null, iv) Hin) as [_ [Wiv _]]. simpl in Wiv.
  destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
  - destruct Hgam as [H0 _]. apply sorted_mem_b_iff; [exact (proj1 Wiv) | exact H0].
  - eapply fval_contains_a_zero_sound; [exact f32_prec_gt_1 | exact f32_prec_lt_emax | exact Hgam | exact Hz].
  - destruct Hgam as [H0 _]. apply IvalSpec.mem_iff; exact H0.
Qed.

Theorem cv_contains_zero_sound_f64 : forall sc v f,
  wf_cval sc v -> gamma_cval v (CCFloat64 f) ->
  (f = flt_pos_zero 53 1024 \/ f = flt_neg_zero 53 1024) ->
  cv_contains_zero v = true.
Proof.
  intros sc [bs org | m] f Hwf Hgam Hz; simpl in *; [reflexivity |].
  destruct Hwf as [Hsort Hf].
  destruct (map_lookup base_null m) as [iv|] eqn:E; [| contradiction].
  pose proof (proj1 (map_lookup_In m base_null iv Hsort) E) as Hin.
  rewrite Forall_forall in Hf. destruct (Hf (base_null, iv) Hin) as [_ [Wiv _]]. simpl in Wiv.
  destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
  - destruct Hgam as [H0 _]. apply sorted_mem_b_iff; [exact (proj1 Wiv) | exact H0].
  - eapply fval_contains_a_zero_sound; [exact f64_prec_gt_1 | exact f64_prec_lt_emax | exact Hgam | exact Hz].
  - destruct Hgam as [H0 _]. apply IvalSpec.mem_iff; exact H0.
Qed.

Theorem cv_contains_non_zero_sound_int : forall sc v z,
  wf_cval sc v -> gamma_cval v (CCInt z) -> z <> 0 -> cv_contains_non_zero v = true.
Proof.
  intros sc [bs org | m] z Hwf Hgam Hnz; simpl in *; [reflexivity |].
  destruct Hwf as [Hsort Hf].
  destruct (map_lookup base_null m) as [iv|] eqn:E; [| contradiction].
  pose proof (proj1 (map_lookup_In m base_null iv Hsort) E) as Hin.
  apply existsb_exists. exists (base_null, iv). split; [exact Hin |].
  simpl.
  destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
  - apply existsb_exists. exists z. split; [exact Hgam |].
    apply negb_true_iff, Z.eqb_neq. exact Hnz.
  - destruct t as [[a|] [b|] r md]; simpl in *; try reflexivity; [| destruct a; reflexivity].
    unfold IvalSpec.gamma, bound_le, bound_ge in Hgam; simpl in Hgam.
    destruct Hgam as [Haz [Hzb _]].
    destruct a; [destruct b; [lia | reflexivity | reflexivity] | reflexivity | reflexivity].
Qed.

Theorem cv_contains_non_zero_sound_f32 : forall sc v f,
  wf_cval sc v -> gamma_cval v (CCFloat32 f) ->
  f <> flt_pos_zero 24 128 -> f <> flt_neg_zero 24 128 ->
  cv_contains_non_zero v = true.
Proof.
  intros sc [bs org | m] f Hwf Hgam Hnp Hnn; simpl in *; [reflexivity |].
  destruct Hwf as [Hsort Hf].
  destruct (map_lookup base_null m) as [iv|] eqn:E; [| contradiction].
  pose proof (proj1 (map_lookup_In m base_null iv Hsort) E) as Hin.
  rewrite Forall_forall in Hf. destruct (Hf (base_null, iv) Hin) as [_ [Wiv _]]. simpl in Wiv.
  apply existsb_exists. exists (base_null, iv). split; [exact Hin |].
  simpl.
  destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
  - destruct Hgam as [_ Ef]. congruence.
  - eapply fval_contains_non_zero_sound; [exact f32_prec_gt_1 | exact f32_prec_lt_emax | exact Wiv | exact Hgam | exact Hnp | exact Hnn].
  - destruct Hgam as [_ Ef]. congruence.
Qed.

Theorem cv_contains_non_zero_sound_f64 : forall sc v f,
  wf_cval sc v -> gamma_cval v (CCFloat64 f) ->
  f <> flt_pos_zero 53 1024 -> f <> flt_neg_zero 53 1024 ->
  cv_contains_non_zero v = true.
Proof.
  intros sc [bs org | m] f Hwf Hgam Hnp Hnn; simpl in *; [reflexivity |].
  destruct Hwf as [Hsort Hf].
  destruct (map_lookup base_null m) as [iv|] eqn:E; [| contradiction].
  pose proof (proj1 (map_lookup_In m base_null iv Hsort) E) as Hin.
  rewrite Forall_forall in Hf. destruct (Hf (base_null, iv) Hin) as [_ [Wiv _]]. simpl in Wiv.
  apply existsb_exists. exists (base_null, iv). split; [exact Hin |].
  simpl.
  destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
  - destruct Hgam as [_ Ef]. congruence.
  - eapply fval_contains_non_zero_sound; [exact f64_prec_gt_1 | exact f64_prec_lt_emax | exact Wiv | exact Hgam | exact Hnp | exact Hnn].
  - destruct Hgam as [_ Ef]. congruence.
Qed.

Theorem cv_contains_non_zero_sound_ptr : forall sc v b ofs,
  wf_cval sc v -> gamma_cval v (CCPtr b ofs) -> cv_contains_non_zero v = true.
Proof.
  intros sc [bs org | m] b ofs Hwf Hgam; simpl in *; [reflexivity |].
  destruct Hwf as [Hsort _]. destruct Hgam as [Hb Hlu].
  destruct (map_lookup b m) as [iv|] eqn:E; [| contradiction].
  pose proof (proj1 (map_lookup_In m b iv Hsort) E) as Hin.
  apply existsb_exists. exists (b, iv). split; [exact Hin |].
  simpl. destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | reflexivity].
Qed.

(** Reduction by enumeration on a single abstract value [v]:
    enumerates [v] up to [upto], keeps every subvalue satisfying
    [cond_may_hold], joins the kept subvalues, and narrows with [v]. *)
Definition reduce_by_enumeration
  (sc : Z)
  (upto : nat)
  (cond_may_hold : CvalTypes.cval -> bool)
  (v : CvalTypes.cval) : CvalTypes.cval :=
  let parts := enumerate_cval upto v in
  let kept := filter cond_may_hold parts in
  let joined := fold_left (cv_join sc) kept cv_bottom in
  cv_narrow v joined.

Lemma fold_cv_join_wf : forall sc vs acc,
  1 <= sc ->
  wf_cval sc acc ->
  Forall (wf_cval sc) vs ->
  wf_cval sc (fold_left (cv_join sc) vs acc).
Proof.
  intros sc vs. induction vs as [| x xs IH]; intros acc Hsc Hacc Hvs; simpl; [exact Hacc |].
  inversion Hvs as [| ? ? Hx Hxs]; subst.
  apply IH; [exact Hsc | apply cv_join_wf; assumption | exact Hxs].
Qed.

Lemma fold_cv_join_mono : forall sc vs acc c,
  1 <= sc ->
  wf_cval sc acc ->
  Forall (wf_cval sc) vs ->
  gamma_cval acc c ->
  gamma_cval (fold_left (cv_join sc) vs acc) c.
Proof.
  intros sc vs. induction vs as [| x xs IH]; intros acc c Hsc Hacc Hvs Hgam; simpl; [exact Hgam |].
  inversion Hvs as [| ? ? Hx Hxs]; subst.
  apply IH; [exact Hsc | apply cv_join_wf; assumption | exact Hxs |].
  apply cv_join_sound; [exact Hacc | exact Hx | left; exact Hgam].
Qed.

Lemma fold_cv_join_in : forall sc vs acc x c,
  1 <= sc ->
  wf_cval sc acc ->
  Forall (wf_cval sc) vs ->
  In x vs ->
  gamma_cval x c ->
  gamma_cval (fold_left (cv_join sc) vs acc) c.
Proof.
  intros sc vs. induction vs as [| y ys IH]; intros acc x c Hsc Hacc Hvs Hin Hgam; [contradiction |].
  inversion Hvs as [| ? ? Hy Hys]; subst. simpl.
  destruct Hin as [<- | Hin'].
  - eapply fold_cv_join_mono; [exact Hsc | apply cv_join_wf; eassumption | exact Hys |].
    apply cv_join_sound; [exact Hacc | exact Hy | right; exact Hgam].
  - eapply IH; [exact Hsc | apply cv_join_wf; eassumption | exact Hys | exact Hin' | exact Hgam].
Qed.

Theorem reduce_by_enumeration_wf : forall sc upto cond_may_hold v,
  1 <= sc ->
  wf_cval sc v ->
  wf_cval sc (reduce_by_enumeration sc upto cond_may_hold v).
Proof.
  intros sc upto cond_may_hold v Hsc Hwf.
  unfold reduce_by_enumeration.
  apply cv_narrow_wf; [lia | exact Hwf |].
  apply fold_cv_join_wf; [exact Hsc | apply cv_bottom_wf |].
  pose proof (enumerate_cval_wf sc upto v Hsc Hwf) as He.
  rewrite Forall_forall in *. intros x Hx. apply filter_In in Hx. apply He, (proj1 Hx).
Qed.

(** Main soundness theorem for [reduce_by_enumeration]: never drops a concrete
    value [c] whose covering subvalues satisfy [cond_may_hold]. *)
Theorem reduce_by_enumeration_sound : forall sc upto cond_may_hold v c,
  1 <= sc ->
  wf_cval sc v ->
  gamma_cval v c ->
  (forall sv, wf_cval sc sv -> gamma_cval sv c -> cond_may_hold sv = true) ->
  gamma_cval (reduce_by_enumeration sc upto cond_may_hold v) c.
Proof.
  intros sc upto cond_may_hold v c Hsc Hwf Hgam Hcond.
  unfold reduce_by_enumeration.
  pose proof (enumerate_cval_wf sc upto v Hsc Hwf) as He_wf.
  assert (Hk_wf : Forall (wf_cval sc) (filter cond_may_hold (enumerate_cval upto v))).
  { rewrite Forall_forall in *. intros x Hx. apply filter_In in Hx. apply He_wf, (proj1 Hx). }
  assert (Hj_wf : wf_cval sc (fold_left (cv_join sc) (filter cond_may_hold (enumerate_cval upto v)) cv_bottom)).
  { apply fold_cv_join_wf; [exact Hsc | apply cv_bottom_wf | exact Hk_wf]. }
  apply (cv_narrow_sound sc); [exact Hwf | exact Hj_wf | exact Hgam |].
  destruct (enumerate_cval_cover sc upto v c Hwf Hgam) as [sv [Hsv_in Hsv_gam]].
  assert (Hsv_wf : wf_cval sc sv) by (rewrite Forall_forall in He_wf; exact (He_wf sv Hsv_in)).
  eapply fold_cv_join_in; [exact Hsc | apply cv_bottom_wf | exact Hk_wf | | exact Hsv_gam].
  apply filter_In. split; [exact Hsv_in | apply Hcond; assumption].
Qed.
