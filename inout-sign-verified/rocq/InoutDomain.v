(** * InoutDomain: verified model of Frama-C 34.0~beta [Inout_domain]
    (plugins/eva/src/domains/inout_domain.ml, [-eva-domains inout]).

    The state records four memory zones ([ModelVerified.MemoryZone]):
    over-approximated outputs and inputs, under-approximated ("sure")
    outputs and operational inputs.  The concrete semantics is a trace of
    bit accesses; [gamma_io c t] states that [c] describes the trace [t]:
    every write of [t] is in [over_outputs], every read in [over_inputs],
    every bit of [under_outputs] is written by [t], and every bit read
    before being written ([op_in]) is in [operational_inputs].

    The upstream transfer functions are transcribed, together with fixed
    versions of [finalize_call] (argument and function-pointer reads, and
    the recursion substitution) and of the entry state of the analysis
    (global initializers are not effects of the entry point). *)

From Stdlib Require Import ZArith Bool Lia List.
From OffsetmapVerified Require Import IntIntervals.
From ModelVerified Require Import ModelTypes MemoryZone.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Traces of accesses                                             *)
(** ========================================================================= *)

Inductive event : Type :=
| Read (b p : Z)
| Write (b p : Z).

Definition trace : Type := list event.

Definition ev_base (e : event) : Z := match e with Read b _ | Write b _ => b end.

Definition trace_wf (t : trace) : Prop := forall e, In e t -> 0 <= ev_base e.

(** [op_in t b p]: bit [p] of [b] is read in [t] before any write to it. *)
Inductive op_in : trace -> Z -> Z -> Prop :=
| op_here : forall b p t, op_in (Read b p :: t) b p
| op_skip : forall e b p t, e <> Write b p -> op_in t b p -> op_in (e :: t) b p.

Lemma op_in_read : forall t b p, op_in t b p -> In (Read b p) t.
Proof. intros t b p H. induction H; [left; reflexivity | right; exact IHop_in]. Qed.

Lemma op_in_app : forall t1 t2 b p, op_in (t1 ++ t2) b p ->
  op_in t1 b p \/ (op_in t2 b p /\ ~ In (Write b p) t1).
Proof.
  intros t1. induction t1 as [| e tl IH]; simpl; intros t2 b p H.
  - right. split; [exact H | tauto].
  - inversion H; subst.
    + left. apply op_here.
    + destruct (IH t2 b p H5) as [A|[A B]].
      * left. apply op_skip; assumption.
      * right. split; [exact A |]. intros [E|E]; [congruence | contradiction].
Qed.

(** ========================================================================= *)
(** Section 2: The lattice                                                    *)
(** ========================================================================= *)

Record inout : Type := mk_inout {
  over_outputs : zone;
  over_inputs : zone;
  under_outputs : zone;
  operational_inputs : zone
}.

Definition wf_io (c : inout) : Prop :=
  wf_zone (over_outputs c) /\ wf_zone (over_inputs c) /\
  wf_zone (under_outputs c) /\ wf_zone (operational_inputs c).

Definition gamma_io (c : inout) (t : trace) : Prop :=
  (forall b p, In (Write b p) t -> gamma_zone (over_outputs c) b p) /\
  (forall b p, In (Read b p) t -> gamma_zone (over_inputs c) b p) /\
  (forall b p, gamma_zone (under_outputs c) b p -> In (Write b p) t) /\
  (forall b p, op_in t b p -> gamma_zone (operational_inputs c) b p).

Definition io_empty : inout := mk_inout z_bottom z_bottom z_bottom z_bottom.
Definition io_top : inout := mk_inout z_top z_top z_bottom z_top.

(** [Memory_zone.meet] is modelled by [z_narrow], the intersection. *)
Definition io_join (c1 c2 : inout) : inout :=
  mk_inout (z_join (over_outputs c1) (over_outputs c2))
           (z_join (over_inputs c1) (over_inputs c2))
           (z_narrow (under_outputs c1) (under_outputs c2))
           (z_join (operational_inputs c1) (operational_inputs c2)).

Definition io_widen (c1 c2 : inout) : inout := io_join c1 c2.

Definition io_narrow (c1 c2 : inout) : inout :=
  mk_inout (z_narrow (over_outputs c1) (over_outputs c2))
           (z_narrow (over_inputs c1) (over_inputs c2))
           (z_link (under_outputs c1) (under_outputs c2))
           (z_narrow (operational_inputs c1) (operational_inputs c2)).

Definition io_is_included (c1 c2 : inout) : bool :=
  z_is_included (over_outputs c1) (over_outputs c2) &&
  z_is_included (over_inputs c1) (over_inputs c2) &&
  z_is_included (under_outputs c2) (under_outputs c1) &&
  z_is_included (operational_inputs c1) (operational_inputs c2).

(** [Transfer.catenate]. *)
Definition catenate (c1 c2 : inout) : inout :=
  mk_inout (z_join (over_outputs c1) (over_outputs c2))
           (z_join (over_inputs c1) (over_inputs c2))
           (z_link (under_outputs c1) (under_outputs c2))
           (z_join (operational_inputs c1) (z_diff (operational_inputs c2) (under_outputs c1))).

(** [Transfer.effects_assume]: [inputs] is [zone_of_exp] of the condition. *)
Definition effects_assume (inputs : zone) : inout :=
  mk_inout z_bottom inputs z_bottom inputs.

(** [Transfer.effects_assign]: [inputs] joins the zones of the expression
    and of the indirect dependencies of the lvalue, [outputs] is
    [enumerate_valid_bits Write lloc], [exact] is [cardinal_zero_or_one]. *)
Definition effects_assign (inputs outputs : zone) (exact : bool) : inout :=
  mk_inout outputs inputs (if exact then outputs else z_bottom) inputs.

(** [Transfer.remove_variables] ([leave_scope]). *)
Definition io_remove_variables (vars : list Z) (c : inout) : inout :=
  let keep := fun b => negb (existsb (Z.eqb b) vars) in
  mk_inout (z_filter_base keep (over_outputs c)) (z_filter_base keep (over_inputs c))
           (z_filter_base keep (under_outputs c)) (z_filter_base keep (operational_inputs c)).

(** Transfer functions of [Inout_domain.Domain]. *)
Definition io_assign (inputs outputs : zone) (exact : bool) (st : inout) : inout :=
  catenate st (effects_assign inputs outputs exact).

Definition io_assume (inputs : zone) (st : inout) : inout :=
  catenate st (effects_assume inputs).

Definition io_start_call (_ : inout) : inout := io_empty.

Definition io_finalize_call_upstream (pre post : inout) : inout := catenate pre post.

Definition io_logic_assign (_ : inout) : inout := io_top.

(** Mem_exec: [filter] is the identity and [reuse] returns the previous
    output ([Domain_builder.Complete]). *)
Definition io_reuse (_current_input previous_output : inout) : inout := previous_output.

(** [overwrite] (interferences of concurrent threads). *)
Definition io_overwrite (bases_zone : zone) (on : inout) : inout :=
  mk_inout (z_join (over_outputs on) bases_zone) (over_inputs on) (under_outputs on)
           (operational_inputs on).

(** ========================================================================= *)
(** Section 3: Zone lemmas                                                    *)
(** ========================================================================= *)

Lemma z_narrow_reduce : forall z1 z2 b p, wf_zone z1 -> wf_zone z2 ->
  gamma_zone (z_narrow z1 z2) b p -> gamma_zone z1 b p /\ gamma_zone z2 b p.
Proof.
  intros [[| l1] o1 | m1] [[| l2] o2 | m2] b p H1 H2 G; cbn [z_narrow] in G.
  - split; exact G.
  - simpl in G |- *. split; [| exact G]. apply wf_bs_fin_iff in H2. exact (proj2 H2 b G).
  - split; [exact (gamma_zmap_wf m2 b p H2 G) | exact G].
  - simpl in G |- *. apply wf_bs_fin_iff in H1. split; [exact G | exact (proj2 H1 b G)].
  - simpl in G |- *. apply wf_bs_fin_iff in H1. apply wf_bs_fin_iff in H2.
    apply (ls_inter_in l1 l2 b (proj1 H1) (proj1 H2)) in G. exact G.
  - apply zmap_filter_key_iff in G; [| exact (wf_zmap_sorted m2 H2)].
    destruct G as [K G]. split; [simpl; apply existsb_eqb_iff; exact K | exact G].
  - split; [exact G | exact (gamma_zmap_wf m1 b p H1 G)].
  - apply zmap_filter_key_iff in G; [| exact (wf_zmap_sorted m1 H1)].
    destruct G as [K G]. split; [exact G | simpl; apply existsb_eqb_iff; exact K].
  - pose proof (wf_zmap_sorted m1 H1) as S1. pose proof (wf_zmap_sorted m2 H2) as S2.
    apply gamma_zmap_iff in G. unfold z_narrow_map in G. rewrite am_find_merge in G by assumption.
    destruct (am_find b m1) as [a|] eqn:E1; destruct (am_find b m2) as [c|] eqn:E2;
      simpl in G; try contradiction.
    apply itv_nonbot_gamma in G.
    destruct (wf_zmap_find m1 b a H1 E1) as (_ & Wa & _).
    destruct (wf_zmap_find m2 b c H2 E2) as (_ & Wc & _).
    apply itv_narrow_iff in G; [| exact Wa | exact Wc].
    split; apply gamma_zmap_iff; [rewrite E1 | rewrite E2]; simpl; tauto.
Qed.

Lemma io_join_wf : forall c1 c2, wf_io c1 -> wf_io c2 -> wf_io (io_join c1 c2).
Proof.
  intros c1 c2 (A1 & B1 & C1 & D1) (A2 & B2 & C2 & D2). unfold io_join, wf_io; simpl.
  repeat split; first [apply z_join_wf | apply z_narrow_wf]; assumption.
Qed.

Lemma io_narrow_wf : forall c1 c2, wf_io c1 -> wf_io c2 -> wf_io (io_narrow c1 c2).
Proof.
  intros c1 c2 (A1 & B1 & C1 & D1) (A2 & B2 & C2 & D2). unfold io_narrow, wf_io; simpl.
  repeat split; first [apply z_link_wf | apply z_narrow_wf]; assumption.
Qed.

Lemma catenate_wf : forall c1 c2, wf_io c1 -> wf_io c2 -> wf_io (catenate c1 c2).
Proof.
  intros c1 c2 (A1 & B1 & C1 & D1) (A2 & B2 & C2 & D2). unfold catenate, wf_io; simpl.
  repeat split; first [apply z_link_wf | apply z_join_wf | apply z_diff_wf]; try assumption.
  apply z_diff_wf; assumption.
Qed.

Theorem io_empty_wf : wf_io io_empty.
Proof. unfold wf_io, io_empty; simpl. repeat split; apply z_bottom_wf. Qed.

Theorem io_top_wf : wf_io io_top.
Proof. unfold wf_io, io_top; simpl. repeat split; first [apply z_top_wf | apply z_bottom_wf]. Qed.

(** ========================================================================= *)
(** Section 4: Soundness of the lattice and of the transfer functions        *)
(** ========================================================================= *)

Theorem io_empty_sound : gamma_io io_empty [].
Proof.
  unfold gamma_io, io_empty; simpl. repeat split; intros b p H.
  - destruct H.
  - destruct H.
  - exfalso. exact (z_bottom_empty b p H).
  - inversion H.
Qed.

Theorem io_top_sound : forall t, trace_wf t -> gamma_io io_top t.
Proof.
  intros t W. unfold gamma_io, io_top; simpl. repeat split; intros b p H.
  - exact (z_top_full b p (W _ H)).
  - exact (z_top_full b p (W _ H)).
  - exfalso. exact (z_bottom_empty b p H).
  - exact (z_top_full b p (W _ (op_in_read t b p H))).
Qed.

Theorem io_join_sound_l : forall c1 c2 t, wf_io c1 -> wf_io c2 -> gamma_io c1 t -> gamma_io (io_join c1 c2) t.
Proof.
  intros c1 c2 t (A1 & B1 & C1 & D1) (A2 & B2 & C2 & D2) (Go & Gi & Gu & Gop).
  unfold gamma_io, io_join; simpl. repeat split; intros b p H.
  - apply z_join_sound; auto.
  - apply z_join_sound; auto.
  - apply Gu. exact (proj1 (z_narrow_reduce _ _ b p C1 C2 H)).
  - apply z_join_sound; auto.
Qed.

Theorem io_join_sound_r : forall c1 c2 t, wf_io c1 -> wf_io c2 -> gamma_io c2 t -> gamma_io (io_join c1 c2) t.
Proof.
  intros c1 c2 t (A1 & B1 & C1 & D1) (A2 & B2 & C2 & D2) (Go & Gi & Gu & Gop).
  unfold gamma_io, io_join; simpl. repeat split; intros b p H.
  - apply z_join_sound; auto.
  - apply z_join_sound; auto.
  - apply Gu. exact (proj2 (z_narrow_reduce _ _ b p C1 C2 H)).
  - apply z_join_sound; auto.
Qed.

Theorem io_widen_sound_l : forall c1 c2 t, wf_io c1 -> wf_io c2 -> gamma_io c1 t -> gamma_io (io_widen c1 c2) t.
Proof. exact io_join_sound_l. Qed.

Theorem io_widen_sound_r : forall c1 c2 t, wf_io c1 -> wf_io c2 -> gamma_io c2 t -> gamma_io (io_widen c1 c2) t.
Proof. exact io_join_sound_r. Qed.

Theorem io_narrow_sound : forall c1 c2 t, wf_io c1 -> wf_io c2 ->
  gamma_io c1 t -> gamma_io c2 t -> gamma_io (io_narrow c1 c2) t.
Proof.
  intros c1 c2 t (A1 & B1 & C1 & D1) (A2 & B2 & C2 & D2) (Go & Gi & Gu & Gop) (Ho & Hi & Hu & Hop).
  unfold gamma_io, io_narrow; simpl. repeat split; intros b p H.
  - apply z_narrow_sound; auto.
  - apply z_narrow_sound; auto.
  - destruct (z_link_under _ _ b p C1 C2 H); auto.
  - apply z_narrow_sound; auto.
Qed.

Theorem io_is_included_sound : forall c1 c2 t, wf_io c1 -> wf_io c2 ->
  io_is_included c1 c2 = true -> gamma_io c1 t -> gamma_io c2 t.
Proof.
  intros c1 c2 t (A1 & B1 & C1 & D1) (A2 & B2 & C2 & D2) I (Go & Gi & Gu & Gop).
  unfold io_is_included in I. apply andb_prop in I as [I I4]. apply andb_prop in I as [I I3].
  apply andb_prop in I as [I1 I2].
  unfold gamma_io. repeat split; intros b p H.
  - exact (z_is_included_sound _ _ A1 A2 I1 b p (Go b p H)).
  - exact (z_is_included_sound _ _ B1 B2 I2 b p (Gi b p H)).
  - exact (Gu b p (z_is_included_sound _ _ C2 C1 I3 b p H)).
  - exact (z_is_included_sound _ _ D1 D2 I4 b p (Gop b p H)).
Qed.

(** Sequential composition. *)
Theorem catenate_sound : forall c1 c2 t1 t2, wf_io c1 -> wf_io c2 ->
  gamma_io c1 t1 -> gamma_io c2 t2 -> gamma_io (catenate c1 c2) (t1 ++ t2).
Proof.
  intros c1 c2 t1 t2 (A1 & B1 & C1 & D1) (A2 & B2 & C2 & D2) (Go1 & Gi1 & Gu1 & Gop1) (Go2 & Gi2 & Gu2 & Gop2).
  unfold gamma_io, catenate; simpl. repeat split; intros b p H.
  - apply in_app_or in H as [H|H]; apply z_join_sound; auto.
  - apply in_app_or in H as [H|H]; apply z_join_sound; auto.
  - apply in_or_app. destruct (z_link_under _ _ b p C1 C2 H); [left | right]; auto.
  - apply z_join_sound; [exact D1 | apply z_diff_wf; assumption |].
    destruct (op_in_app t1 t2 b p H) as [O|[O N]]; [left; auto | right].
    apply z_diff_sound; auto.
Qed.

Theorem effects_assign_sound : forall inputs outputs exact reads writes,
  (forall b p, In (b, p) reads -> gamma_zone inputs b p) ->
  (forall b p, In (b, p) writes -> gamma_zone outputs b p) ->
  (exact = true -> forall b p, gamma_zone outputs b p -> In (b, p) writes) ->
  gamma_io (effects_assign inputs outputs exact)
           (map (fun bp => Read (fst bp) (snd bp)) reads ++ map (fun bp => Write (fst bp) (snd bp)) writes).
Proof.
  intros inputs outputs exact reads writes HR HW HE. unfold gamma_io, effects_assign; simpl.
  repeat split; intros b p H.
  - apply in_app_or in H as [H|H]; apply in_map_iff in H as [[b' p'] [E I]]; simpl in E;
      inversion E; subst; exact (HW b p I).
  - apply in_app_or in H as [H|H]; apply in_map_iff in H as [[b' p'] [E I]]; simpl in E;
      inversion E; subst. exact (HR b p I).
  - destruct exact.
    + apply in_or_app. right. apply in_map_iff. exists (b, p). split; [reflexivity | exact (HE eq_refl b p H)].
    + exfalso. exact (z_bottom_empty b p H).
  - apply op_in_read in H. apply in_app_or in H as [H|H]; apply in_map_iff in H as [[b' p'] [E I]];
      simpl in E; inversion E; subst. exact (HR b p I).
Qed.

Theorem effects_assume_sound : forall inputs reads,
  (forall b p, In (b, p) reads -> gamma_zone inputs b p) ->
  gamma_io (effects_assume inputs) (map (fun bp => Read (fst bp) (snd bp)) reads).
Proof.
  intros inputs reads HR. unfold gamma_io, effects_assume; simpl. repeat split; intros b p H.
  - apply in_map_iff in H as [[b' p'] [E I]]. discriminate.
  - apply in_map_iff in H as [[b' p'] [E I]]. inversion E; subst. exact (HR b p I).
  - exfalso. exact (z_bottom_empty b p H).
  - apply op_in_read in H. apply in_map_iff in H as [[b' p'] [E I]]. inversion E; subst. exact (HR b p I).
Qed.

Theorem effects_assign_wf : forall i o ex, wf_zone i -> wf_zone o -> wf_io (effects_assign i o ex).
Proof.
  intros i o ex Hi Ho. unfold wf_io, effects_assign; simpl.
  repeat split; try assumption. destruct ex; [exact Ho | apply z_bottom_wf].
Qed.

Theorem effects_assume_wf : forall i, wf_zone i -> wf_io (effects_assume i).
Proof. intros i Hi. unfold wf_io, effects_assume; simpl. repeat split; try assumption; apply z_bottom_wf. Qed.

Theorem io_assign_sound : forall st inputs outputs exact t reads writes,
  wf_io st -> wf_zone inputs -> wf_zone outputs -> gamma_io st t ->
  (forall b p, In (b, p) reads -> gamma_zone inputs b p) ->
  (forall b p, In (b, p) writes -> gamma_zone outputs b p) ->
  (exact = true -> forall b p, gamma_zone outputs b p -> In (b, p) writes) ->
  gamma_io (io_assign inputs outputs exact st)
    (t ++ map (fun bp => Read (fst bp) (snd bp)) reads ++ map (fun bp => Write (fst bp) (snd bp)) writes).
Proof.
  intros. unfold io_assign. apply catenate_sound; try assumption.
  - apply effects_assign_wf; assumption.
  - apply effects_assign_sound; assumption.
Qed.

Theorem io_assume_sound : forall st inputs t reads,
  wf_io st -> wf_zone inputs -> gamma_io st t ->
  (forall b p, In (b, p) reads -> gamma_zone inputs b p) ->
  gamma_io (io_assume inputs st) (t ++ map (fun bp => Read (fst bp) (snd bp)) reads).
Proof.
  intros. unfold io_assume. apply catenate_sound; try assumption.
  - apply effects_assume_wf; assumption.
  - apply effects_assume_sound; assumption.
Qed.

(** Leaving a scope: the accesses to the variables leaving scope are no
    longer part of the observable trace. *)
Definition keep_event (vars : list Z) (e : event) : bool := negb (existsb (Z.eqb (ev_base e)) vars).

Lemma op_in_filter : forall vars t b p, op_in (filter (keep_event vars) t) b p -> op_in t b p.
Proof.
  intros vars t. induction t as [| e tl IH]; simpl; intros b p H; [inversion H |].
  destruct (keep_event vars e) eqn:K.
  - inversion H; subst; [apply op_here | apply op_skip; [assumption | apply IH; assumption]].
  - apply op_skip; [| apply IH; exact H].
    intros E. subst e. apply op_in_read in H. apply filter_In in H as [_ K2]. unfold keep_event in K, K2. simpl in K, K2. congruence.
Qed.


Lemma z_filter_base_keeps : forall f z b p, wf_zone z ->
  (match z with ZTop CvalTypes.BSTop _ => False | _ => True end) ->
  gamma_zone (z_filter_base f z) b p -> f b = true.
Proof.
  intros f [[| l] o | m] b p W N G; [contradiction | |].
  - apply (z_filter_base_fin_iff f l o b p W) in G. exact (proj1 G).
  - apply (z_filter_base_map_iff f m b p W) in G. exact (proj1 G).
Qed.

(** [leave_scope] is sound when the sure outputs are not the whole memory
    (they never are: they come from exact locations). *)
Theorem io_remove_variables_sound : forall vars c t, wf_io c ->
  (match under_outputs c with ZTop CvalTypes.BSTop _ => False | _ => True end) ->
  gamma_io c t -> gamma_io (io_remove_variables vars c) (filter (keep_event vars) t).
Proof.
  intros vars c t (A & B & C & D) N (Go & Gi & Gu & Gop).
  unfold gamma_io, io_remove_variables; simpl. repeat split; intros b p H.
  - apply filter_In in H as [H K]. apply z_filter_base_sound; auto.
  - apply filter_In in H as [H K]. apply z_filter_base_sound; auto.
  - apply filter_In. split.
    + apply Gu. exact (z_filter_base_reduce _ _ b p C H).
    + simpl. exact (z_filter_base_keeps _ _ b p C N H).
  - apply z_filter_base_sound; [exact D | | apply Gop; exact (op_in_filter vars t b p H)].
    apply op_in_read in H. apply filter_In in H as [_ K]. exact K.
Qed.

Theorem io_remove_variables_wf : forall vars c, wf_io c -> wf_io (io_remove_variables vars c).
Proof.
  intros vars c (A & B & C & D). unfold wf_io, io_remove_variables; simpl.
  repeat split; apply z_filter_base_wf; assumption.
Qed.

Theorem io_logic_assign_sound : forall st t, trace_wf t -> gamma_io (io_logic_assign st) t.
Proof. intros st t W. apply io_top_sound. exact W. Qed.

Theorem io_start_call_sound : forall st, gamma_io (io_start_call st) [].
Proof. intros st. exact io_empty_sound. Qed.

Theorem io_reuse_sound : forall cur prev t, gamma_io prev t -> gamma_io (io_reuse cur prev) t.
Proof. intros cur prev t H. exact H. Qed.

(** Interferences: extra writes inside [bases_zone] after the trace. *)
Theorem io_overwrite_sound : forall bz on t writes, wf_io on -> wf_zone bz ->
  gamma_io on t -> (forall b p, In (b, p) writes -> gamma_zone bz b p) ->
  gamma_io (io_overwrite bz on) (t ++ map (fun bp => Write (fst bp) (snd bp)) writes).
Proof.
  intros bz on t writes (A & B & C & D) Wz (Go & Gi & Gu & Gop) HW.
  unfold gamma_io, io_overwrite; simpl. repeat split; intros b p H.
  - apply in_app_or in H as [H|H]; apply z_join_sound; auto.
    right. apply in_map_iff in H as [[b' p'] [E I]]. inversion E; subst. exact (HW b p I).
  - apply in_app_or in H as [H|H]; [exact (Gi b p H) |].
    apply in_map_iff in H as [[b' p'] [E I]]. discriminate.
  - apply in_or_app. left. exact (Gu b p H).
  - apply Gop. destruct (op_in_app _ _ b p H) as [O|[O _]]; [exact O |].
    apply op_in_read in O. apply in_map_iff in O as [[b' p'] [E I]]. discriminate.
Qed.

(** ========================================================================= *)
(** Section 5: Calls                                                          *)
(** ========================================================================= *)

(** Renaming of zones ([Base.substitution] reverted at the end of a
    recursive call): over-approximations by [z_join], under-approximations
    by [z_link]. *)
Definition z_rename_over (ren : Z -> Z) (z : zone) : zone :=
  match z with
  | ZTop _ _ => z_top
  | ZMap m => fold_left (fun acc kv => z_join acc (z_inject (ren (fst kv)) (snd kv))) m z_bottom
  end.

Definition z_rename_under (ren : Z -> Z) (z : zone) : zone :=
  match z with
  | ZTop _ _ => z_bottom
  | ZMap m => fold_left (fun acc kv => z_link acc (z_inject (ren (fst kv)) (snd kv))) m z_bottom
  end.

Definition io_rename (ren : Z -> Z) (c : inout) : inout :=
  mk_inout (z_rename_over ren (over_outputs c)) (z_rename_over ren (over_inputs c))
           (z_rename_under ren (under_outputs c)) (z_rename_over ren (operational_inputs c)).

Definition rename_event (ren : Z -> Z) (e : event) : event :=
  match e with Read b p => Read (ren b) p | Write b p => Write (ren b) p end.

Definition ren_ok (ren : Z -> Z) : Prop := forall k, 0 <= k -> 0 <= ren k.

Lemma zmap_entries_wf : forall m, wf_zone (ZMap m) ->
  forall k s, In (k, s) m -> 0 <= k /\ wf_itvs s.
Proof.
  intros m W k s I. destruct W as [_ F]. rewrite Forall_forall in F.
  destruct (F (k, s) I) as [A [B _]]. split; assumption.
Qed.

Lemma rename_fold_join_wf : forall ren m acc, ren_ok ren -> wf_zone acc ->
  (forall k s, In (k, s) m -> 0 <= k /\ wf_itvs s) ->
  wf_zone (fold_left (fun acc kv => z_join acc (z_inject (ren (fst kv)) (snd kv))) m acc).
Proof.
  intros ren m. induction m as [| [k s] tl IH]; simpl; intros acc R W H; [exact W |].
  apply IH; [exact R | | intros; apply H; right; assumption].
  destruct (H k s (or_introl eq_refl)) as [Hk Hs].
  apply z_join_wf; [exact W | apply z_inject_wf; [apply R; exact Hk | exact Hs]].
Qed.

Lemma rename_fold_join_sound : forall ren m acc b' p, ren_ok ren -> wf_zone acc ->
  (forall k s, In (k, s) m -> 0 <= k /\ wf_itvs s) ->
  (gamma_zone acc b' p \/ exists k s, In (k, s) m /\ ren k = b' /\ gamma_itvs s p) ->
  gamma_zone (fold_left (fun acc kv => z_join acc (z_inject (ren (fst kv)) (snd kv))) m acc) b' p.
Proof.
  intros ren m. induction m as [| [k s] tl IH]; simpl; intros acc b' p R W H G.
  - destruct G as [G|[k [s [[] _]]]]. exact G.
  - destruct (H k s (or_introl eq_refl)) as [Hk Hs].
    assert (Wi : wf_zone (z_inject (ren k) s)) by (apply z_inject_wf; [apply R; exact Hk | exact Hs]).
    apply IH; [exact R | apply z_join_wf; assumption | intros; apply H; right; assumption |].
    destruct G as [G|[k' [s' [[E|I] [Ek Gs]]]]].
    + left. apply z_join_sound; auto.
    + inversion E; subst. left. apply z_join_sound; [exact W | exact Wi |]. right.
      apply z_inject_iff. split; [reflexivity | exact Gs].
    + right. exists k', s'. auto.
Qed.

Lemma rename_fold_link_wf : forall ren m acc, ren_ok ren -> wf_zone acc ->
  (forall k s, In (k, s) m -> 0 <= k /\ wf_itvs s) ->
  wf_zone (fold_left (fun acc kv => z_link acc (z_inject (ren (fst kv)) (snd kv))) m acc).
Proof.
  intros ren m. induction m as [| [k s] tl IH]; simpl; intros acc R W H; [exact W |].
  apply IH; [exact R | | intros; apply H; right; assumption].
  destruct (H k s (or_introl eq_refl)) as [Hk Hs].
  apply z_link_wf; [exact W | apply z_inject_wf; [apply R; exact Hk | exact Hs]].
Qed.

Lemma rename_fold_link_under : forall ren m acc b' p, ren_ok ren -> wf_zone acc ->
  (forall k s, In (k, s) m -> 0 <= k /\ wf_itvs s) ->
  gamma_zone (fold_left (fun acc kv => z_link acc (z_inject (ren (fst kv)) (snd kv))) m acc) b' p ->
  gamma_zone acc b' p \/ exists k s, In (k, s) m /\ ren k = b' /\ gamma_itvs s p.
Proof.
  intros ren m. induction m as [| [k s] tl IH]; simpl; intros acc b' p R W H G; [left; exact G |].
  destruct (H k s (or_introl eq_refl)) as [Hk Hs].
  assert (Wi : wf_zone (z_inject (ren k) s)) by (apply z_inject_wf; [apply R; exact Hk | exact Hs]).
  destruct (IH _ b' p R (z_link_wf _ _ W Wi) (fun k s I => H k s (or_intror I)) G) as [G'|[k' [s' [I [E Gs]]]]].
  - destruct (z_link_under _ _ b' p W Wi G') as [A|A]; [left; exact A |].
    apply z_inject_iff in A as [E A]. right. exists k, s. split; [left; reflexivity | split; [symmetry; exact E | exact A]].
  - right. exists k', s'. split; [right; exact I | split; assumption].
Qed.

Lemma z_rename_over_wf : forall ren z, ren_ok ren -> wf_zone z -> wf_zone (z_rename_over ren z).
Proof.
  intros ren [bs o | m] R W; simpl; [apply z_top_wf |].
  apply rename_fold_join_wf; [exact R | apply z_bottom_wf | exact (zmap_entries_wf m W)].
Qed.

Lemma z_rename_under_wf : forall ren z, ren_ok ren -> wf_zone z -> wf_zone (z_rename_under ren z).
Proof.
  intros ren [bs o | m] R W; simpl; [apply z_bottom_wf |].
  apply rename_fold_link_wf; [exact R | apply z_bottom_wf | exact (zmap_entries_wf m W)].
Qed.

Lemma z_rename_over_sound : forall ren z b p, ren_ok ren -> wf_zone z ->
  gamma_zone z b p -> gamma_zone (z_rename_over ren z) (ren b) p.
Proof.
  intros ren [bs o | m] b p R W G; simpl.
  - apply (z_top_full (ren b) p). apply R. destruct bs as [| l]; simpl in G; [exact G |].
    apply wf_bs_fin_iff in W. exact (proj2 W b G).
  - apply rename_fold_join_sound; [exact R | apply z_bottom_wf | exact (zmap_entries_wf m W) |].
    right. destruct G as [s [E Gs]]. exists b, s. split; [| split; [reflexivity | exact Gs]].
    apply (am_find_In _ b s m (wf_zmap_sorted m W)). exact E.
Qed.

Lemma z_rename_under_reduce : forall ren z b' p, ren_ok ren -> wf_zone z ->
  gamma_zone (z_rename_under ren z) b' p -> exists b, ren b = b' /\ gamma_zone z b p.
Proof.
  intros ren [bs o | m] b' p R W G; simpl in G.
  - exfalso. exact (z_bottom_empty b' p G).
  - destruct (rename_fold_link_under ren m z_bottom b' p R z_bottom_wf (zmap_entries_wf m W) G)
      as [G'|[k [s [I [E Gs]]]]].
    + exfalso. exact (z_bottom_empty b' p G').
    + exists k. split; [exact E |]. exists s. split; [| exact Gs].
      apply (am_find_In _ k s m (wf_zmap_sorted m W)). exact I.
Qed.

Lemma op_in_rename : forall ren t b' p, op_in (map (rename_event ren) t) b' p ->
  exists b, ren b = b' /\ op_in t b p.
Proof.
  intros ren t. induction t as [| e tl IH]; simpl; intros b' p H; [inversion H |].
  remember (rename_event ren e :: map (rename_event ren) tl) as l eqn:El.
  destruct H as [b1 p1 t1 | e1 b1 p1 t1 Ne O].
  - injection El as Ee Et. destruct e as [b0 p0 | b0 p0]; simpl in Ee; [| discriminate].
    injection Ee as E1 E2. subst. exists b0. split; [reflexivity | apply op_here].
  - injection El as Ee Et. subst t1. destruct (IH b1 p1 O) as [b [E O']]. exists b. split; [exact E |].
    apply op_skip; [| exact O']. intros Ew. subst e. simpl in Ee. subst e1 b1. apply Ne. reflexivity.
Qed.

Theorem io_rename_wf : forall ren c, ren_ok ren -> wf_io c -> wf_io (io_rename ren c).
Proof.
  intros ren c R (A & B & C & D). unfold wf_io, io_rename; simpl.
  repeat split; first [apply z_rename_over_wf | apply z_rename_under_wf]; assumption.
Qed.

Theorem io_rename_sound : forall ren c t, ren_ok ren -> wf_io c -> gamma_io c t ->
  gamma_io (io_rename ren c) (map (rename_event ren) t).
Proof.
  intros ren c t R (A & B & C & D) (Go & Gi & Gu & Gop).
  unfold gamma_io, io_rename; simpl. repeat split; intros b' p H.
  - apply in_map_iff in H as [[b0 p0 | b0 p0] [E I]]; simpl in E; inversion E; subst.
    apply z_rename_over_sound; auto.
  - apply in_map_iff in H as [[b0 p0 | b0 p0] [E I]]; simpl in E; inversion E; subst.
    apply z_rename_over_sound; auto.
  - destruct (z_rename_under_reduce ren _ b' p R C H) as [b [E G]]. subst b'.
    apply in_map_iff. exists (Write b p). split; [reflexivity | exact (Gu b p G)].
  - destruct (op_in_rename ren t b' p H) as [b [E O]]. subst b'. apply z_rename_over_sound; auto.
Qed.

(** Fixed [finalize_call]: the caller reads the arguments and the function
    pointer ([args_reads], [Transfer_inout.call_args_access]) before the
    callee runs, and the zones of a recursive callee are renamed back to
    the caller's variables. *)
Definition io_finalize_call_fixed (args_reads : zone) (ren : option (Z -> Z)) (pre post : inout) : inout :=
  catenate (catenate pre (effects_assume args_reads))
           (match ren with None => post | Some r => io_rename r post end).

Theorem io_finalize_call_upstream_sound_without_args : forall pre post t_pre t_callee,
  wf_io pre -> wf_io post -> gamma_io pre t_pre -> gamma_io post t_callee ->
  gamma_io (io_finalize_call_upstream pre post) (t_pre ++ t_callee).
Proof. intros. apply catenate_sound; assumption. Qed.

Theorem io_finalize_call_fixed_sound : forall args pre post t_pre arg_reads t_callee,
  wf_io pre -> wf_io post -> wf_zone args ->
  gamma_io pre t_pre -> gamma_io post t_callee ->
  (forall b p, In (b, p) arg_reads -> gamma_zone args b p) ->
  gamma_io (io_finalize_call_fixed args None pre post)
           ((t_pre ++ map (fun bp => Read (fst bp) (snd bp)) arg_reads) ++ t_callee).
Proof.
  intros args pre post t_pre arg_reads t_callee Wp Wq Wa Gp Gq Ha.
  unfold io_finalize_call_fixed. apply catenate_sound; try assumption.
  - apply catenate_wf; [exact Wp | apply effects_assume_wf; exact Wa].
  - apply catenate_sound; try assumption; [apply effects_assume_wf; exact Wa | apply effects_assume_sound; exact Ha].
Qed.

Theorem io_finalize_call_fixed_rec_sound : forall args ren pre post t_pre arg_reads t_callee,
  ren_ok ren -> wf_io pre -> wf_io post -> wf_zone args ->
  gamma_io pre t_pre -> gamma_io post t_callee ->
  (forall b p, In (b, p) arg_reads -> gamma_zone args b p) ->
  gamma_io (io_finalize_call_fixed args (Some ren) pre post)
           ((t_pre ++ map (fun bp => Read (fst bp) (snd bp)) arg_reads) ++ map (rename_event ren) t_callee).
Proof.
  intros args ren pre post t_pre arg_reads t_callee R Wp Wq Wa Gp Gq Ha.
  unfold io_finalize_call_fixed. apply catenate_sound.
  - apply catenate_wf; [exact Wp | apply effects_assume_wf; exact Wa].
  - apply io_rename_wf; assumption.
  - apply catenate_sound; try assumption; [apply effects_assume_wf; exact Wa | apply effects_assume_sound; exact Ha].
  - apply io_rename_sound; assumption.
Qed.

(** No sure output of the fixed [finalize_call] names a recursion copy. *)
Definition no_copy_under (copies : list Z) (c : inout) : Prop :=
  forall b p, In b copies -> ~ gamma_zone (under_outputs c) b p.

Theorem io_finalize_call_fixed_no_copies : forall copies args ren pre post,
  ren_ok ren -> wf_io pre -> wf_io post -> wf_zone args ->
  (forall k, ~ In (ren k) copies) -> no_copy_under copies pre ->
  no_copy_under copies (io_finalize_call_fixed args (Some ren) pre post).
Proof.
  intros copies args ren pre post R (A1 & B1 & C1 & D1) (A2 & B2 & C2 & D2) Wa Hren Hpre b p Ib G.
  unfold io_finalize_call_fixed, catenate in G; simpl in G.
  assert (W1 : wf_zone (z_link (under_outputs pre) z_bottom)) by (apply z_link_wf; [exact C1 | apply z_bottom_wf]).
  destruct (z_link_under _ _ b p W1 (z_rename_under_wf ren _ R C2) G) as [G1|G2].
  - destruct (z_link_under _ _ b p C1 z_bottom_wf G1) as [G3|G3].
    + exact (Hpre b p Ib G3).
    + exact (z_bottom_empty b p G3).
  - destruct (z_rename_under_reduce ren _ b p R C2 G2) as [k [E _]]. subst b. exact (Hren k Ib).
Qed.

(** ========================================================================= *)
(** Section 6: Entry state of the analysis                                   *)
(** ========================================================================= *)

(** Upstream: the initial state of the entry point is the state after the
    global initializers ([Initialization.compute_global_state]), whose
    non-constant initializers go through [assign]. *)
Definition io_entry_state_upstream (inits : list inout) : inout :=
  fold_left catenate inits io_empty.

(** Fixed: the entry point starts with the empty state. *)
Definition io_entry_state_fixed (_ : list inout) : inout := io_empty.

Theorem io_entry_state_fixed_sound : forall inits, gamma_io (io_entry_state_fixed inits) [].
Proof. intros inits. exact io_empty_sound. Qed.
