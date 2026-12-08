From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From SpecializedPluginsVerified Require Import SpBase.
Import ListNotations.
Open Scope Z_scope.

(** * SpInoutCallgraph: Verified Inout, Derefs, and Callgraph analyses.

    Formalizes concrete trace semantics, verified extractable transfer
    functions, upstream buggy mirrors, and closed soundness theorems for:
    - SP-18: [inout_nonterm_subcall] (under_outputs vs over_outputs subtraction)
    - SP-19: [inout_compound_init] (threading folded data and excluding padding)
    - SP-20: [inout_add_out] (excluding volatile writes from under_outputs)
    - SP-21: [inout_derefs] (offsets, callees, AddrOf/SizeOfE) and [inout_asm]
    - SP-22: [cg_subgraph] (leaf roots, absent roots) and [cg_service_roots]
    - SP-23: [cg_prune_uncalled] (reachability fixpoint, leaf out-degree) and
             [cg_nb_calls] (exact deduplicated directed edge count). *)

(** ** Helper zone lemmas *)

Lemma z_intersects_false_iff : forall z1 z2,
  z_intersects z1 z2 = false <->
  (forall x, z_mem x z1 = true -> z_mem x z2 = false).
Proof.
  intros z1 z2. split.
  - intros Hfalse x H1. destruct (z_mem x z2) eqn:H2; [| reflexivity].
    assert (Hint : z_intersects z1 z2 = true)
      by (rewrite z_intersects_spec; exists x; split; assumption).
    congruence.
  - intros Hdisj. destruct (z_intersects z1 z2) eqn:Hint; [| reflexivity].
    rewrite z_intersects_spec in Hint. destruct Hint as [x [H1 H2]].
    specialize (Hdisj x H1). congruence.
Qed.

Lemma z_subset_union_compat : forall a1 a2 b1 b2,
  z_subset a1 a2 = true ->
  z_subset b1 b2 = true ->
  z_subset (z_union a1 b1) (z_union a2 b2) = true.
Proof.
  intros a1 a2 b1 b2 Ha Hb. rewrite z_subset_spec in *. intros x Hx.
  rewrite z_mem_union, orb_true_iff in Hx |- *.
  destruct Hx as [Hx | Hx]; [left; apply Ha | right; apply Hb]; exact Hx.
Qed.

Lemma z_intersects_union_l : forall z1 z2 z3,
  z_intersects (z_union z1 z2) z3 = false <->
  (z_intersects z1 z3 = false /\ z_intersects z2 z3 = false).
Proof.
  intros z1 z2 z3. repeat rewrite z_intersects_false_iff. split.
  - intros H. split; intros x Hx; apply H; rewrite z_mem_union, Hx;
      [reflexivity | rewrite orb_true_r; reflexivity].
  - intros [H1 H2] x Hx. rewrite z_mem_union, orb_true_iff in Hx.
    destruct Hx; [apply H1 | apply H2]; assumption.
Qed.

Lemma z_intersects_diff_self : forall z1 z2,
  z_intersects (z_diff z1 z2) z2 = false.
Proof.
  intros z1 z2. rewrite z_intersects_false_iff. intros x Hx.
  rewrite z_mem_diff, andb_true_iff, negb_true_iff in Hx. exact (proj2 Hx).
Qed.

Lemma z_intersects_diff_sub : forall z1 z2 z3,
  z_intersects z1 z3 = false ->
  z_intersects (z_diff z1 z2) z3 = false.
Proof.
  intros z1 z2 z3 H. rewrite z_intersects_false_iff in *.
  intros x Hx. rewrite z_mem_diff, andb_true_iff in Hx. apply H. exact (proj1 Hx).
Qed.

(** * Part 1: Operational Inputs and Outputs (SP-18 .. SP-21) *)

Record op_state : Type := mkOpState {
  os_over_in : zone;
  os_under_out : zone;
  os_over_out : zone;
  os_nonterm_in : zone;
}.

Definition op_state_init : op_state := mkOpState [] [] [] [].

Definition op_state_all_over_in (st : op_state) : zone :=
  z_union st.(os_over_in) st.(os_nonterm_in).

Definition op_state_join (s1 s2 : op_state) : op_state :=
  mkOpState
    (z_union s1.(os_over_in) s2.(os_over_in))
    (z_inter s1.(os_under_out) s2.(os_under_out))
    (z_union s1.(os_over_out) s2.(os_over_out))
    (z_union s1.(os_nonterm_in) s2.(os_nonterm_in)).

(** ** Concrete trace semantics *)

Inductive op_event : Type :=
  | EvRead (b : loc)
  | EvWrite (b : loc) (is_vol : bool) (is_pad : bool)
  | EvVolRead (b : loc)
  | EvAsmRead (b : loc)
  | EvAsmWrite (b : loc) (is_vol : bool)
  | EvCallEnter (f : fun_id)
  | EvDiverge.

Definition op_trace := list op_event.

Definition event_is_sure_write (vol_z pad_z : zone) (e : op_event) : option loc :=
  match e with
  | EvWrite b is_vol is_pad =>
      if negb is_vol && negb is_pad && negb (z_mem b vol_z) && negb (z_mem b pad_z)
      then Some b else None
  | EvAsmWrite b is_vol =>
      if negb is_vol && negb (z_mem b vol_z) && negb (z_mem b pad_z)
      then Some b else None
  | _ => None
  end.

Definition event_any_write (e : op_event) : option loc :=
  match e with
  | EvWrite b _ _ => Some b
  | EvAsmWrite b _ => Some b
  | _ => None
  end.

Definition event_read (e : op_event) : option (loc * bool) :=
  match e with
  | EvRead b => Some (b, false)
  | EvAsmRead b => Some (b, false)
  | EvVolRead b => Some (b, true)
  | _ => None
  end.

Fixpoint trace_terminates (tr : op_trace) : bool :=
  match tr with
  | [] => true
  | EvDiverge :: _ => false
  | _ :: tl => trace_terminates tl
  end.

Fixpoint trace_sure_writes (vol_z pad_z : zone) (tr : op_trace) : zone :=
  match tr with
  | [] => []
  | e :: tl =>
      match event_is_sure_write vol_z pad_z e with
      | Some b => z_add b (trace_sure_writes vol_z pad_z tl)
      | None => trace_sure_writes vol_z pad_z tl
      end
  end.

Fixpoint trace_all_writes (tr : op_trace) : zone :=
  match tr with
  | [] => []
  | e :: tl =>
      match event_any_write e with
      | Some b => z_add b (trace_all_writes tl)
      | None => trace_all_writes tl
      end
  end.

Fixpoint trace_op_inputs_aux (vol_z pad_z : zone) (written : zone) (tr : op_trace) : zone :=
  match tr with
  | [] => []
  | e :: tl =>
      let written' :=
        match event_is_sure_write vol_z pad_z e with
        | Some b => z_add b written
        | None => written
        end in
      let rest := trace_op_inputs_aux vol_z pad_z written' tl in
      match event_read e with
      | Some (b, is_vr) =>
          if is_vr || z_mem b vol_z || negb (z_mem b written)
          then z_add b rest else rest
      | None => rest
      end
  end.

Definition concrete_op_inputs (vol_z pad_z : zone) (tr : op_trace) : zone :=
  trace_op_inputs_aux vol_z pad_z [] tr.

Definition trace_vol_wf (vol_z : zone) (tr : op_trace) : Prop :=
  forall x, In (EvVolRead x) tr -> z_mem x vol_z = true.

Lemma event_sure_write_not_vol : forall vol_z pad_z e b,
  event_is_sure_write vol_z pad_z e = Some b ->
  z_mem b vol_z = false.
Proof.
  intros vol_z pad_z e b H. destruct e; simpl in H; try discriminate.
  - destruct (negb is_vol && negb is_pad && negb (z_mem b0 vol_z) && negb (z_mem b0 pad_z)) eqn:Hok;
      [| discriminate].
    inversion H; subst. repeat rewrite andb_true_iff in Hok.
    destruct Hok as [[_ Hnv] _]. rewrite negb_true_iff in Hnv. exact Hnv.
  - destruct (negb is_vol && negb (z_mem b0 vol_z) && negb (z_mem b0 pad_z)) eqn:Hok;
      [| discriminate].
    inversion H; subst. repeat rewrite andb_true_iff in Hok.
    destruct Hok as [[_ Hnv] _]. rewrite negb_true_iff in Hnv. exact Hnv.
Qed.

Lemma trace_terminates_app : forall tr1 tr2,
  trace_terminates (tr1 ++ tr2) = trace_terminates tr1 && trace_terminates tr2.
Proof.
  intros tr1 tr2. induction tr1 as [| e tl IH]; simpl; [reflexivity |].
  destruct e; simpl; try exact IH; reflexivity.
Qed.

Lemma trace_sure_writes_app : forall vol_z pad_z tr1 tr2 b,
  z_mem b (trace_sure_writes vol_z pad_z (tr1 ++ tr2)) =
  z_mem b (z_union (trace_sure_writes vol_z pad_z tr1) (trace_sure_writes vol_z pad_z tr2)).
Proof.
  intros vol_z pad_z tr1 tr2 b. rewrite z_mem_union.
  induction tr1 as [| e tl IH]; simpl; [reflexivity |].
  destruct (event_is_sure_write vol_z pad_z e); [| exact IH].
  repeat rewrite z_mem_add. rewrite IH, orb_assoc. reflexivity.
Qed.

Lemma trace_all_writes_app : forall tr1 tr2 b,
  z_mem b (trace_all_writes (tr1 ++ tr2)) =
  z_mem b (z_union (trace_all_writes tr1) (trace_all_writes tr2)).
Proof.
  intros tr1 tr2 b. rewrite z_mem_union.
  induction tr1 as [| e tl IH]; simpl; [reflexivity |].
  destruct (event_any_write e); [| exact IH].
  repeat rewrite z_mem_add. rewrite IH, orb_assoc. reflexivity.
Qed.

Lemma trace_op_inputs_aux_written_ext : forall vol_z pad_z w1 w2 tr b,
  (forall x, z_mem x w1 = z_mem x w2) ->
  z_mem b (trace_op_inputs_aux vol_z pad_z w1 tr) =
  z_mem b (trace_op_inputs_aux vol_z pad_z w2 tr).
Proof.
  intros vol_z pad_z w1 w2 tr. revert w1 w2.
  induction tr as [| e tl IH]; intros w1 w2 b Hext; simpl; [reflexivity |].
  assert (Hrest : forall c,
    z_mem c (trace_op_inputs_aux vol_z pad_z
               (match event_is_sure_write vol_z pad_z e with Some y => z_add y w1 | None => w1 end) tl) =
    z_mem c (trace_op_inputs_aux vol_z pad_z
               (match event_is_sure_write vol_z pad_z e with Some y => z_add y w2 | None => w2 end) tl)).
  { intro c. apply IH. intro x.
    destruct (event_is_sure_write vol_z pad_z e); [repeat rewrite z_mem_add |];
      rewrite Hext; reflexivity. }
  destruct (event_read e) as [[r is_vr] |]; [| apply Hrest].
  rewrite (Hext r).
  destruct (is_vr || z_mem r vol_z || negb (z_mem r w2));
    [repeat rewrite z_mem_add; rewrite Hrest; reflexivity | apply Hrest].
Qed.

Lemma trace_op_inputs_aux_anti : forall vol_z pad_z w1 w2 tr b,
  z_subset w1 w2 = true ->
  z_mem b (trace_op_inputs_aux vol_z pad_z w2 tr) = true ->
  z_mem b (trace_op_inputs_aux vol_z pad_z w1 tr) = true.
Proof.
  intros vol_z pad_z w1 w2 tr. revert w1 w2.
  induction tr as [| e tl IH]; intros w1 w2 b Hsub Hmem; simpl in *; [discriminate |].
  assert (Hsub' : z_subset
    (match event_is_sure_write vol_z pad_z e with Some y => z_add y w1 | None => w1 end)
    (match event_is_sure_write vol_z pad_z e with Some y => z_add y w2 | None => w2 end) = true).
  { destruct (event_is_sure_write vol_z pad_z e); [| exact Hsub].
    rewrite z_subset_spec in *. intros x Hx.
    repeat rewrite z_mem_add in *. rewrite orb_true_iff in *.
    destruct Hx as [Heq | Hx]; [left; exact Heq | right; apply Hsub; exact Hx]. }
  destruct (event_read e) as [[r is_vr] |]; [| eapply IH; eassumption].
  destruct (is_vr || z_mem r vol_z || negb (z_mem r w2)) eqn:Hc2.
  - assert (Hc1 : (is_vr || z_mem r vol_z || negb (z_mem r w1)) = true).
    { rewrite !orb_true_iff in *. destruct Hc2 as [[H1 | H2] | H3]; auto.
      right. rewrite negb_true_iff in *. destruct (z_mem r w1) eqn:Hw1; [| reflexivity].
      rewrite z_subset_spec in Hsub. specialize (Hsub r Hw1). congruence. }
    rewrite Hc1. rewrite z_mem_add, orb_true_iff in *.
    destruct Hmem as [Heq | Htl]; [left; exact Heq | right; eapply IH; eassumption].
  - destruct (is_vr || z_mem r vol_z || negb (z_mem r w1));
      [rewrite z_mem_add, orb_true_iff; right |]; eapply IH; eassumption.
Qed.

Lemma trace_op_inputs_aux_app : forall vol_z pad_z w tr1 tr2 b,
  z_mem b (trace_op_inputs_aux vol_z pad_z w (tr1 ++ tr2)) =
  z_mem b (z_union
             (trace_op_inputs_aux vol_z pad_z w tr1)
             (trace_op_inputs_aux vol_z pad_z
                (z_union w (trace_sure_writes vol_z pad_z tr1)) tr2)).
Proof.
  intros vol_z pad_z w tr1 tr2 b. revert w.
  induction tr1 as [| e tl IH]; intro w; simpl.
  - apply trace_op_inputs_aux_written_ext.
    intro x. rewrite z_mem_union. simpl. rewrite orb_false_r. reflexivity.
  - set (w' := match event_is_sure_write vol_z pad_z e with Some y => z_add y w | None => w end).
    assert (Hext_w : forall x,
      z_mem x (z_union w' (trace_sure_writes vol_z pad_z tl)) =
      z_mem x (z_union w (match event_is_sure_write vol_z pad_z e with
                          | Some y => z_add y (trace_sure_writes vol_z pad_z tl)
                          | None => trace_sure_writes vol_z pad_z tl end))).
    { intro x. unfold w'. destruct (event_is_sure_write vol_z pad_z e); [| reflexivity].
      repeat rewrite z_mem_union. repeat rewrite z_mem_add.
      destruct (Z.eqb x l), (z_mem x w), (z_mem x (trace_sure_writes vol_z pad_z tl));
        reflexivity. }
    destruct (event_read e) as [[r is_vr] |].
    + destruct (is_vr || z_mem r vol_z || negb (z_mem r w)).
      * rewrite z_mem_add, IH. repeat rewrite z_mem_union. rewrite z_mem_add, orb_assoc.
        f_equal. apply trace_op_inputs_aux_written_ext. exact Hext_w.
      * rewrite IH. repeat rewrite z_mem_union. f_equal.
        apply trace_op_inputs_aux_written_ext. exact Hext_w.
    + rewrite IH. repeat rewrite z_mem_union. f_equal.
      apply trace_op_inputs_aux_written_ext. exact Hext_w.
Qed.

Lemma trace_op_inputs_aux_diff_bound : forall vol_z pad_z w tr b,
  z_intersects w vol_z = false ->
  trace_vol_wf vol_z tr ->
  z_mem b (trace_op_inputs_aux vol_z pad_z w tr) = true ->
  z_mem b (z_diff (concrete_op_inputs vol_z pad_z tr) w) = true.
Proof.
  intros vol_z pad_z w tr b Hdisj Hvol Hmem.
  rewrite z_mem_diff, andb_true_iff, negb_true_iff.
  split; [eapply trace_op_inputs_aux_anti; [reflexivity | exact Hmem] |].
  revert w Hdisj Hmem. induction tr as [| e tl IH]; intros w Hdisj Hmem; simpl in *;
    [discriminate |].
  assert (Hvol_tl : trace_vol_wf vol_z tl) by (intros x Hx; apply Hvol; right; exact Hx).
  set (w' := match event_is_sure_write vol_z pad_z e with Some y => z_add y w | None => w end).
  assert (Hdisj' : z_intersects w' vol_z = false).
  { unfold w'. destruct (event_is_sure_write vol_z pad_z e) as [y |] eqn:Hsw; [| exact Hdisj].
    rewrite z_intersects_false_iff in *. intros x Hx.
    rewrite z_mem_add, orb_true_iff in Hx. destruct Hx as [Hxy | Hxw].
    - apply Z.eqb_eq in Hxy. subst. eapply event_sure_write_not_vol; eassumption.
    - apply Hdisj; exact Hxw. }
  assert (Hstep_tl :
    z_mem b (trace_op_inputs_aux vol_z pad_z w' tl) = true -> z_mem b w = false).
  { intro Htl. pose proof (IH Hvol_tl w' Hdisj' Htl) as Hnw'.
    unfold w' in Hnw'. destruct (event_is_sure_write vol_z pad_z e); [| exact Hnw'].
    rewrite z_mem_add, orb_false_iff in Hnw'. exact (proj2 Hnw'). }
  destruct (event_read e) as [[r is_vr] |] eqn:Hrd; [| apply Hstep_tl; exact Hmem].
  destruct (is_vr || z_mem r vol_z || negb (z_mem r w)) eqn:Hc; [| apply Hstep_tl; exact Hmem].
  rewrite z_mem_add, orb_true_iff in Hmem.
  destruct Hmem as [Hbr | Htl]; [| apply Hstep_tl; exact Htl].
  apply Z.eqb_eq in Hbr. subst r.
  rewrite !orb_true_iff in Hc.
  destruct Hc as [[Hvr | Hv] | Hnw].
  - subst is_vr. destruct e; simpl in Hrd; try discriminate; inversion Hrd; subst.
    assert (Hv : z_mem b vol_z = true) by (apply Hvol; left; reflexivity).
    rewrite z_intersects_false_iff in Hdisj.
    destruct (z_mem b w) eqn:Hw; [specialize (Hdisj b Hw); congruence | reflexivity].
  - rewrite z_intersects_false_iff in Hdisj.
    destruct (z_mem b w) eqn:Hw; [specialize (Hdisj b Hw); congruence | reflexivity].
  - rewrite negb_true_iff in Hnw. exact Hnw.
Qed.

(** Soundness invariant relating an abstract [op_state] to a concrete trace. *)
Record op_state_sound (vol_z pad_z : zone) (tr : op_trace) (st : op_state) : Prop := {
  oss_over_in :
    z_subset (concrete_op_inputs vol_z pad_z tr) (op_state_all_over_in st) = true;
  oss_over_in_term :
    trace_terminates tr = true ->
    z_subset (concrete_op_inputs vol_z pad_z tr) st.(os_over_in) = true;
  oss_under_out :
    trace_terminates tr = true ->
    z_subset st.(os_under_out) (trace_sure_writes vol_z pad_z tr) = true;
  oss_under_no_vol : z_intersects st.(os_under_out) vol_z = false;
  oss_under_no_pad : z_intersects st.(os_under_out) pad_z = false;
  oss_over_out : z_subset (trace_all_writes tr) st.(os_over_out) = true;
}.

Lemma op_state_init_sound : forall vol_z pad_z,
  op_state_sound vol_z pad_z [] op_state_init.
Proof.
  intros vol_z pad_z. constructor; simpl; try reflexivity; intros _; reflexivity.
Qed.

(** ** SP-18: Non-terminating subcall subtraction *)

Definition inout_nonterm_subcall (st : op_state) (sub_in : zone) : op_state :=
  mkOpState
    st.(os_over_in)
    st.(os_under_out)
    st.(os_over_out)
    (z_union st.(os_nonterm_in) (z_diff sub_in st.(os_under_out))).

Definition inout_nonterm_subcall_upstream (st : op_state) (sub_in : zone) : op_state :=
  mkOpState
    st.(os_over_in)
    st.(os_under_out)
    st.(os_over_out)
    (z_union st.(os_nonterm_in) (z_diff sub_in st.(os_over_out))).

Theorem inout_nonterm_subcall_sound :
  forall vol_z pad_z tr1 tr2 st sub_in,
    trace_vol_wf vol_z tr2 ->
    trace_terminates tr1 = true ->
    op_state_sound vol_z pad_z tr1 st ->
    z_subset (concrete_op_inputs vol_z pad_z tr2) sub_in = true ->
    z_subset (concrete_op_inputs vol_z pad_z (tr1 ++ tr2))
             (op_state_all_over_in (inout_nonterm_subcall st sub_in)) = true.
Proof.
  intros vol_z pad_z tr1 tr2 st sub_in Hvwf Hterm1 Hst Hsub.
  rewrite z_subset_spec. intros b Hb.
  unfold concrete_op_inputs in Hb.
  rewrite trace_op_inputs_aux_app, z_mem_union, orb_true_iff in Hb.
  unfold op_state_all_over_in, inout_nonterm_subcall. simpl.
  rewrite z_mem_union, orb_true_iff.
  destruct Hb as [Hb1 | Hb2].
  - left. pose proof (oss_over_in_term _ _ _ _ Hst Hterm1) as H1.
    rewrite z_subset_spec in H1. apply H1. exact Hb1.
  - right. rewrite z_mem_union, orb_true_iff. right.
    assert (Hsub_w : z_subset st.(os_under_out)
                       (z_union [] (trace_sure_writes vol_z pad_z tr1)) = true)
      by (simpl; apply (oss_under_out _ _ _ _ Hst Hterm1)).
    pose proof (trace_op_inputs_aux_anti vol_z pad_z _ _ tr2 b Hsub_w Hb2) as Hb2'.
    pose proof (trace_op_inputs_aux_diff_bound vol_z pad_z _ tr2 b
                  (oss_under_no_vol _ _ _ _ Hst) Hvwf Hb2') as Hdiff.
    rewrite z_mem_diff, andb_true_iff in Hdiff |- *.
    destruct Hdiff as [Hbin Hnout]. split; [| exact Hnout].
    rewrite z_subset_spec in Hsub. apply Hsub. exact Hbin.
Qed.

Corollary inout_nonterm_subcall_upstream_unsound :
  let st := mkOpState [] [] [1] [] in
  z_mem 1 (op_state_all_over_in (inout_nonterm_subcall_upstream st [1])) = false /\
  z_mem 1 (op_state_all_over_in (inout_nonterm_subcall st [1])) = true.
Proof. simpl. split; reflexivity. Qed.

(** ** SP-20: Volatile-safe and padding-safe [inout_add_out] *)

Definition inout_add_read (deps : zone) (st : op_state) : op_state :=
  mkOpState
    (z_union st.(os_over_in) (z_diff deps st.(os_under_out)))
    st.(os_under_out)
    st.(os_over_out)
    st.(os_nonterm_in).

Definition inout_add_out
  (vol_z pad_z : zone) (is_exact : bool)
  (lv_zone lv_deps : zone) (st : op_state) : op_state :=
  let new_in := z_diff lv_deps st.(os_under_out) in
  let sure_lv := if is_exact then z_diff (z_diff lv_zone vol_z) pad_z else [] in
  mkOpState
    (z_union st.(os_over_in) new_in)
    (z_union st.(os_under_out) sure_lv)
    (z_union st.(os_over_out) lv_zone)
    st.(os_nonterm_in).

Definition inout_add_out_upstream
  (is_exact : bool) (lv_zone lv_deps : zone) (st : op_state) : op_state :=
  let new_in := z_diff lv_deps st.(os_under_out) in
  let sure_lv := if is_exact then lv_zone else [] in
  mkOpState
    (z_union st.(os_over_in) new_in)
    (z_union st.(os_under_out) sure_lv)
    (z_union st.(os_over_out) lv_zone)
    st.(os_nonterm_in).

Theorem inout_volatile_sound :
  forall vol_z pad_z is_exact lv_zone lv_deps st,
    z_intersects st.(os_under_out) vol_z = false ->
    let st1 := inout_add_out vol_z pad_z is_exact lv_zone lv_deps st in
    z_intersects st1.(os_under_out) vol_z = false /\
    (forall v, z_mem v vol_z = true ->
      z_mem v (inout_add_read [v] st1).(os_over_in) = true).
Proof.
  intros vol_z pad_z is_exact lv_zone lv_deps st Hdisj st1.
  assert (Hdisj1 : z_intersects st1.(os_under_out) vol_z = false).
  { unfold st1, inout_add_out. simpl. rewrite z_intersects_union_l.
    split; [exact Hdisj | destruct is_exact; [| reflexivity]].
    apply z_intersects_diff_sub, z_intersects_diff_self. }
  split; [exact Hdisj1 |].
  intros v Hv. unfold inout_add_read. cbn [os_over_in].
  rewrite z_mem_union, orb_true_iff. right.
  rewrite z_mem_diff, andb_true_iff, negb_true_iff.
  split; [simpl; rewrite Z.eqb_refl; reflexivity |].
  rewrite z_intersects_false_iff in Hdisj1.
  destruct (z_mem v st1.(os_under_out)) eqn:Hmem; [specialize (Hdisj1 v Hmem); congruence | reflexivity].
Qed.

Corollary inout_add_out_upstream_unsound :
  let st_bug := inout_add_read [7] (inout_add_out_upstream true [7] [] op_state_init) in
  let st_ok  := inout_add_read [7] (inout_add_out [7] [] true [7] [] op_state_init) in
  z_mem 7 st_bug.(os_over_in) = false /\ z_mem 7 st_ok.(os_over_in) = true.
Proof. simpl. split; reflexivity. Qed.

(** ** SP-19: Compound initializer transfer (data threading and padding exclusion) *)

Record init_field : Type := mkInitField {
  if_target : zone;
  if_deps : zone;
  if_exact : bool;
}.

Fixpoint fold_init_fields
  (vol_z pad_z : zone) (inits : list init_field) (acc : op_state) : op_state :=
  match inits with
  | [] => acc
  | fi :: tl =>
      fold_init_fields vol_z pad_z tl
        (inout_add_out vol_z pad_z fi.(if_exact) fi.(if_target) fi.(if_deps) acc)
  end.

Definition inout_compound_init
  (vol_z pad_z : zone) (fold_implicit : bool) (full_zone : zone)
  (inits : list init_field) (acc : op_state) : op_state :=
  let data := fold_init_fields vol_z pad_z inits acc in
  if fold_implicit then data else inout_add_out vol_z pad_z true full_zone [] data.

Definition inout_compound_init_upstream
  (vol_z pad_z : zone) (fold_implicit : bool) (full_zone : zone)
  (inits : list init_field) (acc : op_state) : op_state :=
  let data := fold_init_fields vol_z pad_z inits acc in
  if fold_implicit then data else inout_add_out_upstream true full_zone [] acc.

Lemma fold_init_fields_disjoint : forall vol_z pad_z inits acc,
  z_intersects acc.(os_under_out) vol_z = false ->
  z_intersects acc.(os_under_out) pad_z = false ->
  z_intersects (fold_init_fields vol_z pad_z inits acc).(os_under_out) vol_z = false /\
  z_intersects (fold_init_fields vol_z pad_z inits acc).(os_under_out) pad_z = false.
Proof.
  intros vol_z pad_z inits. induction inits as [| fi tl IH]; intros acc Hv Hp; simpl;
    [split; assumption |].
  apply IH; unfold inout_add_out; simpl; rewrite z_intersects_union_l; split; try assumption;
    destruct fi.(if_exact); try reflexivity;
    [apply z_intersects_diff_sub, z_intersects_diff_self | apply z_intersects_diff_self].
Qed.

Theorem inout_compound_init_sound :
  forall vol_z pad_z fold_implicit full_zone inits acc,
    z_intersects acc.(os_under_out) vol_z = false ->
    z_intersects acc.(os_under_out) pad_z = false ->
    let res := inout_compound_init vol_z pad_z fold_implicit full_zone inits acc in
    z_subset (fold_init_fields vol_z pad_z inits acc).(os_over_in) res.(os_over_in) = true /\
    z_intersects res.(os_under_out) vol_z = false /\
    z_intersects res.(os_under_out) pad_z = false.
Proof.
  intros vol_z pad_z fold_implicit full_zone inits acc Hv Hp res.
  pose proof (fold_init_fields_disjoint vol_z pad_z inits acc Hv Hp) as [Hdv Hdp].
  unfold res, inout_compound_init. destruct fold_implicit.
  - repeat split; [apply z_subset_refl | exact Hdv | exact Hdp].
  - unfold inout_add_out. simpl. repeat split; [apply z_subset_union_l | |];
      rewrite z_intersects_union_l; split; try assumption;
      [apply z_intersects_diff_sub, z_intersects_diff_self | apply z_intersects_diff_self].
Qed.

Corollary inout_compound_init_upstream_unsound :
  let fi := mkInitField [10] [99] true in
  let res_bug := inout_compound_init_upstream [] [11] false [10; 11] [fi] op_state_init in
  let res_ok := inout_compound_init [] [11] false [10; 11] [fi] op_state_init in
  z_mem 99 res_bug.(os_over_in) = false /\
  z_mem 11 res_bug.(os_under_out) = true /\
  z_mem 99 res_ok.(os_over_in) = true /\
  z_mem 11 res_ok.(os_under_out) = false.
Proof. simpl. repeat split; reflexivity. Qed.

(** ** SP-21: Derefs (offsets, callees, AddrOf/SizeOfE) and inline Asm *)

Inductive deref_stmt : Type :=
  | DSReadMem (base_addr : loc) (off : Z) (sz : nat)
  | DSAddrOfMem (base_addr : loc) (off : Z) (sz : nat)
  | DSSizeOfMem (base_addr : loc) (off : Z) (sz : nat)
  | DSCall (callee : fun_id)
  | DSSeq (s1 s2 : deref_stmt).

Fixpoint lookup_fun_zone (env : list (fun_id * zone)) (f : fun_id) : zone :=
  match env with
  | [] => []
  | (g, z) :: tl => if Z.eqb f g then z else lookup_fun_zone tl f
  end.

Fixpoint concrete_derefs (env : list (fun_id * zone)) (s : deref_stmt) : zone :=
  match s with
  | DSReadMem base off sz => z_range (base + off) sz
  | DSAddrOfMem _ _ _ => []
  | DSSizeOfMem _ _ _ => []
  | DSCall f => lookup_fun_zone env f
  | DSSeq s1 s2 => z_union (concrete_derefs env s1) (concrete_derefs env s2)
  end.

Fixpoint inout_derefs (env : list (fun_id * zone)) (s : deref_stmt) : zone :=
  match s with
  | DSReadMem base off sz => z_range (base + off) sz
  | DSAddrOfMem _ _ _ => []
  | DSSizeOfMem _ _ _ => []
  | DSCall f => lookup_fun_zone env f
  | DSSeq s1 s2 => z_union (inout_derefs env s1) (inout_derefs env s2)
  end.

Fixpoint inout_derefs_upstream (s : deref_stmt) : zone :=
  match s with
  | DSReadMem base _ sz => z_range base sz
  | DSAddrOfMem base _ sz => z_range base sz
  | DSSizeOfMem base _ sz => z_range base sz
  | DSCall _ => []
  | DSSeq s1 s2 => z_union (inout_derefs_upstream s1) (inout_derefs_upstream s2)
  end.

Theorem inout_derefs_sound :
  forall env s b,
    z_mem b (concrete_derefs env s) = true <->
    z_mem b (inout_derefs env s) = true.
Proof.
  intros env s b. induction s; simpl;
    try reflexivity;
    rewrite !z_mem_union, !orb_true_iff, IHs1, IHs2; reflexivity.
Qed.

Corollary inout_derefs_upstream_unsound :
  let env := [(1, [42])] in
  z_mem 4 (inout_derefs_upstream (DSReadMem 0 4 4%nat)) = false /\
  z_mem 4 (inout_derefs env (DSReadMem 0 4 4%nat)) = true /\
  z_mem 42 (inout_derefs_upstream (DSCall 1)) = false /\
  z_mem 42 (inout_derefs env (DSCall 1)) = true /\
  z_mem 0 (inout_derefs_upstream (DSAddrOfMem 0 4 4%nat)) = true /\
  z_mem 0 (inout_derefs env (DSAddrOfMem 0 4 4%nat)) = false.
Proof. simpl. repeat split; reflexivity. Qed.

Record asm_instr : Type := mkAsmInstr {
  asm_outs : zone;
  asm_ins : zone;
  asm_exact_outs : bool;
}.

Definition inout_asm (vol_z pad_z : zone) (a : asm_instr) (st : op_state) : op_state :=
  inout_add_out vol_z pad_z a.(asm_exact_outs) a.(asm_outs) [] (inout_add_read a.(asm_ins) st).

Definition inout_asm_upstream (st : op_state) (a : asm_instr) : op_state := st.

Definition inout_asm_raw_inputs (a : asm_instr) : zone := a.(asm_ins).

Definition inout_asm_raw_inputs_upstream (a : asm_instr) : zone :=
  z_union a.(asm_outs) a.(asm_ins).

Fixpoint asm_read_events (ins : zone) : op_trace :=
  match ins with
  | [] => []
  | b :: tl => EvAsmRead b :: asm_read_events tl
  end.

Fixpoint asm_write_events (vol_z : zone) (outs : zone) : op_trace :=
  match outs with
  | [] => []
  | b :: tl => EvAsmWrite b (z_mem b vol_z) :: asm_write_events vol_z tl
  end.

Definition asm_trace (vol_z : zone) (a : asm_instr) : op_trace :=
  asm_read_events a.(asm_ins) ++ asm_write_events vol_z a.(asm_outs).

Lemma asm_read_events_props : forall vol_z pad_z ins,
  trace_terminates (asm_read_events ins) = true /\
  trace_sure_writes vol_z pad_z (asm_read_events ins) = [] /\
  trace_all_writes (asm_read_events ins) = [] /\
  trace_vol_wf vol_z (asm_read_events ins) /\
  (forall w b, z_mem b (trace_op_inputs_aux vol_z pad_z w (asm_read_events ins)) = true ->
               z_mem b ins = true).
Proof.
  intros vol_z pad_z ins. induction ins as [| a tl [Ht [Hs [Ha [Hv Hin]]]]]; simpl.
  - repeat split; try reflexivity; [intros x [] | intros w b H; discriminate].
  - repeat split; try assumption.
    + intros x [Heq | Htl]; [discriminate | apply Hv; exact Htl].
    + intros w b H. destruct (z_mem a vol_z || negb (z_mem a w)).
      * rewrite z_mem_add, orb_true_iff in H. rewrite orb_true_iff.
        destruct H as [Heq | Htl]; [left; exact Heq | right; eapply Hin; exact Htl].
      * rewrite orb_true_iff. right. eapply Hin; exact H.
Qed.

Lemma asm_write_events_props : forall vol_z pad_z outs,
  trace_vol_wf vol_z (asm_write_events vol_z outs) /\
  (forall w, trace_op_inputs_aux vol_z pad_z w (asm_write_events vol_z outs) = []) /\
  (forall b, z_mem b (trace_sure_writes vol_z pad_z (asm_write_events vol_z outs)) =
             z_mem b (z_diff (z_diff outs vol_z) pad_z)) /\
  (forall b, z_mem b (trace_all_writes (asm_write_events vol_z outs)) = z_mem b outs).
Proof.
  intros vol_z pad_z outs. induction outs as [| a tl [Hv [Hop [Hsw Haw]]]]; simpl.
  - repeat split; try (intro; reflexivity). intros x [].
  - repeat split.
    + intros x [Heq | Htl]; [discriminate | apply Hv; exact Htl].
    + intro w. destruct (negb (z_mem a vol_z) && negb (z_mem a vol_z) && negb (z_mem a pad_z));
        apply Hop.
    + intro b.
      pose proof (Hsw b) as Hswb. repeat rewrite z_mem_diff in Hswb.
      destruct (z_mem a vol_z) eqn:Hva; destruct (z_mem a pad_z) eqn:Hpa; simpl;
        repeat rewrite z_mem_diff; repeat rewrite z_mem_add; repeat rewrite z_mem_diff;
        rewrite Hswb; destruct (Z.eqb b a) eqn:Hba; simpl; try reflexivity;
        apply Z.eqb_eq in Hba; subst; try rewrite Hva; try rewrite Hpa; simpl;
        try rewrite andb_false_r; try rewrite andb_true_r; reflexivity.
    + intro b. rewrite z_mem_add, Haw. reflexivity.
Qed.

Lemma op_state_read_write_sound :
  forall vol_z pad_z tr0 tr_r tr_w deps lv_zone is_exact chosen st,
    trace_terminates tr0 = true ->
    op_state_sound vol_z pad_z tr0 st ->
    trace_terminates tr_r = true ->
    trace_sure_writes vol_z pad_z tr_r = [] ->
    trace_all_writes tr_r = [] ->
    trace_vol_wf vol_z tr_r ->
    (forall w b, z_mem b (trace_op_inputs_aux vol_z pad_z w tr_r) = true -> z_mem b deps = true) ->
    (forall w, trace_op_inputs_aux vol_z pad_z w tr_w = []) ->
    (forall b, z_mem b (trace_sure_writes vol_z pad_z tr_w) =
               z_mem b (z_diff (z_diff chosen vol_z) pad_z)) ->
    (forall b, z_mem b (trace_all_writes tr_w) = z_mem b chosen) ->
    z_subset chosen lv_zone = true ->
    (is_exact = true -> chosen = lv_zone) ->
    op_state_sound vol_z pad_z (tr0 ++ tr_r ++ tr_w)
      (inout_add_out vol_z pad_z is_exact lv_zone deps st).
Proof.
  intros vol_z pad_z tr0 tr_r tr_w deps lv_zone is_exact chosen st
    Ht0 Hst Htr Hsr Har Hvr Hinr Hopw Hsww Haww Hsub Hex.
  assert (Hover_in :
    z_subset (concrete_op_inputs vol_z pad_z (tr0 ++ tr_r ++ tr_w))
             (inout_add_out vol_z pad_z is_exact lv_zone deps st).(os_over_in) = true).
  { rewrite app_assoc, z_subset_spec. intros b Hb. unfold concrete_op_inputs in Hb.
    rewrite trace_op_inputs_aux_app, Hopw, z_mem_union in Hb. simpl in Hb. rewrite orb_false_r in Hb.
    rewrite trace_op_inputs_aux_app, z_mem_union, orb_true_iff in Hb.
    unfold inout_add_out. simpl. rewrite z_mem_union, orb_true_iff.
    destruct Hb as [Hb1 | Hb2].
    - left. pose proof (oss_over_in_term _ _ _ _ Hst Ht0) as H1.
      rewrite z_subset_spec in H1. apply H1. exact Hb1.
    - right.
      assert (Hsub_w : z_subset st.(os_under_out)
                         (z_union [] (trace_sure_writes vol_z pad_z tr0)) = true)
        by (simpl; apply (oss_under_out _ _ _ _ Hst Ht0)).
      pose proof (trace_op_inputs_aux_anti vol_z pad_z _ _ _ b Hsub_w Hb2) as Hb2'.
      pose proof (trace_op_inputs_aux_diff_bound vol_z pad_z _ _ b
                    (oss_under_no_vol _ _ _ _ Hst) Hvr Hb2') as Hdiff.
      rewrite z_mem_diff, andb_true_iff in Hdiff |- *.
      destruct Hdiff as [Hbin Hnout]. split; [eapply Hinr; exact Hbin | exact Hnout]. }
  constructor.
  - unfold op_state_all_over_in. eapply z_subset_trans; [exact Hover_in | apply z_subset_union_l].
  - intros _. exact Hover_in.
  - intros _. unfold inout_add_out. simpl. rewrite z_subset_spec. intros b Hb.
    rewrite trace_sure_writes_app, z_mem_union, orb_true_iff.
    rewrite z_mem_union, orb_true_iff in Hb. destruct Hb as [Hb1 | Hb2].
    + left. pose proof (oss_under_out _ _ _ _ Hst Ht0) as Hu.
      rewrite z_subset_spec in Hu. apply Hu. exact Hb1.
    + right. destruct is_exact; [| discriminate].
      rewrite trace_sure_writes_app, Hsr, z_mem_union. simpl.
      rewrite Hsww, (Hex eq_refl). exact Hb2.
  - unfold inout_add_out. simpl. rewrite z_intersects_union_l.
    split; [exact (oss_under_no_vol _ _ _ _ Hst) |].
    destruct is_exact; [apply z_intersects_diff_sub, z_intersects_diff_self | reflexivity].
  - unfold inout_add_out. simpl. rewrite z_intersects_union_l.
    split; [exact (oss_under_no_pad _ _ _ _ Hst) |].
    destruct is_exact; [apply z_intersects_diff_self | reflexivity].
  - rewrite z_subset_spec. intros b Hb.
    rewrite trace_all_writes_app, z_mem_union, orb_true_iff in Hb.
    unfold inout_add_out. simpl. rewrite z_mem_union, orb_true_iff.
    destruct Hb as [Hb1 | Hb2].
    + left. pose proof (oss_over_out _ _ _ _ Hst) as Ho.
      rewrite z_subset_spec in Ho. apply Ho. exact Hb1.
    + right. rewrite trace_all_writes_app, Har, z_mem_union in Hb2. simpl in Hb2.
      rewrite Haww in Hb2. rewrite z_subset_spec in Hsub. apply Hsub. exact Hb2.
Qed.

Lemma op_state_sound_ext : forall vol_z pad_z tr s1 s2,
  (forall x, z_mem x s1.(os_over_in) = z_mem x s2.(os_over_in)) ->
  (forall x, z_mem x s1.(os_under_out) = z_mem x s2.(os_under_out)) ->
  (forall x, z_mem x s1.(os_over_out) = z_mem x s2.(os_over_out)) ->
  (forall x, z_mem x s1.(os_nonterm_in) = z_mem x s2.(os_nonterm_in)) ->
  op_state_sound vol_z pad_z tr s1 -> op_state_sound vol_z pad_z tr s2.
Proof.
  intros vol_z pad_z tr s1 s2 Hi Hu Ho Hn H1.
  constructor; try (intro Ht); try rewrite z_subset_spec; try rewrite z_intersects_false_iff; intros x Hx.
  - unfold op_state_all_over_in. rewrite z_mem_union, <- Hi, <- Hn, <- z_mem_union.
    pose proof (oss_over_in _ _ _ _ H1) as H. rewrite z_subset_spec in H. exact (H x Hx).
  - rewrite <- Hi. pose proof (oss_over_in_term _ _ _ _ H1 Ht) as H.
    rewrite z_subset_spec in H. exact (H x Hx).
  - rewrite <- Hu in Hx. pose proof (oss_under_out _ _ _ _ H1 Ht) as H.
    rewrite z_subset_spec in H. exact (H x Hx).
  - rewrite <- Hu in Hx. pose proof (oss_under_no_vol _ _ _ _ H1) as H.
    rewrite z_intersects_false_iff in H. exact (H x Hx).
  - rewrite <- Hu in Hx. pose proof (oss_under_no_pad _ _ _ _ H1) as H.
    rewrite z_intersects_false_iff in H. exact (H x Hx).
  - rewrite <- Ho. pose proof (oss_over_out _ _ _ _ H1) as H.
    rewrite z_subset_spec in H. exact (H x Hx).
Qed.

Theorem inout_asm_sound :
  forall vol_z pad_z tr1 a st,
    trace_terminates tr1 = true ->
    op_state_sound vol_z pad_z tr1 st ->
    op_state_sound vol_z pad_z (tr1 ++ asm_trace vol_z a) (inout_asm vol_z pad_z a st) /\
    (forall x, z_mem x a.(asm_outs) = true -> z_mem x a.(asm_ins) = false ->
      z_mem x (inout_asm_raw_inputs a) = false).
Proof.
  intros vol_z pad_z tr1 a st Hterm1 Hst.
  destruct (asm_read_events_props vol_z pad_z a.(asm_ins)) as [Htr [Hsr [Har [Hvr Hinr]]]].
  destruct (asm_write_events_props vol_z pad_z a.(asm_outs)) as [_ [Hopw [Hsww Haww]]].
  split; [| intros x _ Hni; exact Hni].
  eapply op_state_sound_ext with
    (s1 := inout_add_out vol_z pad_z a.(asm_exact_outs) a.(asm_outs) a.(asm_ins) st);
    try (intro x; reflexivity).
  - intro x. unfold inout_asm, inout_add_out, inout_add_read. cbn [os_over_in].
    repeat rewrite z_mem_union. simpl. symmetry. apply orb_false_r.
  - eapply op_state_read_write_sound; eauto; try apply z_subset_refl; try reflexivity.
Qed.

(** ** Full structured Inout statement IR and main soundness theorems *)

Fixpoint read_events (vol_z : zone) (deps : zone) : op_trace :=
  match deps with
  | [] => []
  | b :: tl => (if z_mem b vol_z then EvVolRead b else EvRead b) :: read_events vol_z tl
  end.

Fixpoint write_events (vol_z pad_z : zone) (lv : zone) : op_trace :=
  match lv with
  | [] => []
  | b :: tl => EvWrite b (z_mem b vol_z) (z_mem b pad_z) :: write_events vol_z pad_z tl
  end.

Inductive inout_stmt : Type :=
  | ISkip
  | IRead (deps : zone)
  | IAssign (lv_zone lv_deps : zone) (is_exact : bool)
  | IAsm (a : asm_instr)
  | ICallNonterm (sub_in : zone)
  | ISeq (s1 s2 : inout_stmt)
  | IIf (cond_deps : zone) (s_then s_else : inout_stmt).

Fixpoint inout_eval (vol_z pad_z : zone) (s : inout_stmt) (st : op_state) : op_state :=
  match s with
  | ISkip => st
  | IRead deps => inout_add_read deps st
  | IAssign lv_zone lv_deps is_exact =>
      inout_add_out vol_z pad_z is_exact lv_zone lv_deps st
  | IAsm a => inout_asm vol_z pad_z a st
  | ICallNonterm sub_in => inout_nonterm_subcall st sub_in
  | ISeq s1 s2 => inout_eval vol_z pad_z s2 (inout_eval vol_z pad_z s1 st)
  | IIf cond_deps s1 s2 =>
      let st_c := inout_add_read cond_deps st in
      op_state_join (inout_eval vol_z pad_z s1 st_c) (inout_eval vol_z pad_z s2 st_c)
  end.

Inductive inout_exec (vol_z pad_z : zone) : inout_stmt -> op_trace -> Prop :=
  | IESkip : inout_exec vol_z pad_z ISkip []
  | IERead : forall deps,
      inout_exec vol_z pad_z (IRead deps) (read_events vol_z deps)
  | IEAssignExact : forall lv_zone lv_deps,
      inout_exec vol_z pad_z (IAssign lv_zone lv_deps true)
        (read_events vol_z lv_deps ++ write_events vol_z pad_z lv_zone)
  | IEAssignApprox : forall lv_zone lv_deps chosen,
      z_subset chosen lv_zone = true ->
      inout_exec vol_z pad_z (IAssign lv_zone lv_deps false)
        (read_events vol_z lv_deps ++ write_events vol_z pad_z chosen)
  | IEAsm : forall a,
      inout_exec vol_z pad_z (IAsm a) (asm_trace vol_z a)
  | IECallNonterm : forall sub_in tr_sub,
      trace_vol_wf vol_z tr_sub ->
      trace_terminates tr_sub = false ->
      trace_all_writes tr_sub = [] ->
      z_subset (concrete_op_inputs vol_z pad_z tr_sub) sub_in = true ->
      inout_exec vol_z pad_z (ICallNonterm sub_in) tr_sub
  | IESeqTerm : forall s1 s2 tr1 tr2,
      inout_exec vol_z pad_z s1 tr1 ->
      trace_terminates tr1 = true ->
      inout_exec vol_z pad_z s2 tr2 ->
      inout_exec vol_z pad_z (ISeq s1 s2) (tr1 ++ tr2)
  | IESeqNonterm : forall s1 s2 tr1,
      inout_exec vol_z pad_z s1 tr1 ->
      trace_terminates tr1 = false ->
      inout_exec vol_z pad_z (ISeq s1 s2) tr1
  | IEIfThen : forall cond_deps s1 s2 tr1,
      inout_exec vol_z pad_z s1 tr1 ->
      inout_exec vol_z pad_z (IIf cond_deps s1 s2) (read_events vol_z cond_deps ++ tr1)
  | IEIfElse : forall cond_deps s1 s2 tr2,
      inout_exec vol_z pad_z s2 tr2 ->
      inout_exec vol_z pad_z (IIf cond_deps s1 s2) (read_events vol_z cond_deps ++ tr2).

Lemma read_events_props : forall vol_z pad_z deps,
  trace_terminates (read_events vol_z deps) = true /\
  trace_sure_writes vol_z pad_z (read_events vol_z deps) = [] /\
  trace_all_writes (read_events vol_z deps) = [] /\
  trace_vol_wf vol_z (read_events vol_z deps) /\
  (forall w b, z_mem b (trace_op_inputs_aux vol_z pad_z w (read_events vol_z deps)) = true ->
               z_mem b deps = true).
Proof.
  intros vol_z pad_z deps. induction deps as [| a tl [Ht [Hs [Ha [Hv Hin]]]]]; simpl.
  - repeat split; try reflexivity; [intros x [] | intros w b H; discriminate].
  - destruct (z_mem a vol_z) eqn:Hva; simpl; repeat split; try assumption.
    + intros x [Heq | Htl]; [inversion Heq; subst; exact Hva | apply Hv; exact Htl].
    + intros w b H. rewrite z_mem_add, orb_true_iff in H. rewrite orb_true_iff.
      destruct H as [Heq | Htl]; [left; exact Heq | right; eapply Hin; exact Htl].
    + intros x [Heq | Htl]; [discriminate | apply Hv; exact Htl].
    + intros w b H. destruct (z_mem a vol_z || negb (z_mem a w)).
      * rewrite z_mem_add, orb_true_iff in H. rewrite orb_true_iff.
        destruct H as [Heq | Htl]; [left; exact Heq | right; eapply Hin; exact Htl].
      * rewrite orb_true_iff. right. eapply Hin; exact H.
Qed.

Lemma write_events_props : forall vol_z pad_z lv,
  (forall w, trace_op_inputs_aux vol_z pad_z w (write_events vol_z pad_z lv) = []) /\
  (forall b, z_mem b (trace_sure_writes vol_z pad_z (write_events vol_z pad_z lv)) =
             z_mem b (z_diff (z_diff lv vol_z) pad_z)) /\
  (forall b, z_mem b (trace_all_writes (write_events vol_z pad_z lv)) = z_mem b lv).
Proof.
  intros vol_z pad_z lv. induction lv as [| a tl [Hop [Hsw Haw]]]; simpl.
  - repeat split; intro; reflexivity.
  - repeat split.
    + intro w.
      destruct (negb (z_mem a vol_z) && negb (z_mem a pad_z) &&
                negb (z_mem a vol_z) && negb (z_mem a pad_z)); apply Hop.
    + intro b.
      pose proof (Hsw b) as Hswb. repeat rewrite z_mem_diff in Hswb.
      destruct (z_mem a vol_z) eqn:Hva; destruct (z_mem a pad_z) eqn:Hpa; simpl;
        repeat rewrite z_mem_diff; repeat rewrite z_mem_add; repeat rewrite z_mem_diff;
        rewrite Hswb; destruct (Z.eqb b a) eqn:Hba; simpl; try reflexivity;
        apply Z.eqb_eq in Hba; subst; try rewrite Hva; try rewrite Hpa; simpl;
        try rewrite andb_false_r; try rewrite andb_true_r; reflexivity.
    + intro b. rewrite z_mem_add, Haw. reflexivity.
Qed.

Lemma inout_add_read_sound : forall vol_z pad_z tr0 deps st,
  trace_terminates tr0 = true ->
  op_state_sound vol_z pad_z tr0 st ->
  op_state_sound vol_z pad_z (tr0 ++ read_events vol_z deps) (inout_add_read deps st).
Proof.
  intros vol_z pad_z tr0 deps st Hterm0 Hst.
  destruct (read_events_props vol_z pad_z deps) as [Htr [Hsr [Har [Hvr Hinr]]]].
  replace (tr0 ++ read_events vol_z deps) with (tr0 ++ read_events vol_z deps ++ [])
    by (rewrite app_nil_r; reflexivity).
  eapply op_state_sound_ext with (s1 := inout_add_out vol_z pad_z false [] deps st).
  - intro x; reflexivity.
  - intro x; unfold inout_add_out, inout_add_read; simpl; rewrite z_mem_union; simpl; apply orb_false_r.
  - intro x; unfold inout_add_out, inout_add_read; simpl; rewrite z_mem_union; simpl; apply orb_false_r.
  - intro x; reflexivity.
  - eapply op_state_read_write_sound with (chosen := []); eauto;
      try reflexivity; try (intro; reflexivity); intro; discriminate.
Qed.

Lemma op_state_join_sound_l : forall vol_z pad_z tr s1 s2,
  op_state_sound vol_z pad_z tr s1 -> op_state_sound vol_z pad_z tr (op_state_join s1 s2).
Proof.
  intros vol_z pad_z tr s1 s2 H1. constructor; unfold op_state_all_over_in, op_state_join; simpl.
  - eapply z_subset_trans; [exact (oss_over_in _ _ _ _ H1) | apply z_subset_union_compat; apply z_subset_union_l].
  - intro Ht. eapply z_subset_trans; [exact (oss_over_in_term _ _ _ _ H1 Ht) | apply z_subset_union_l].
  - intro Ht. eapply z_subset_trans; [apply z_subset_inter_l | exact (oss_under_out _ _ _ _ H1 Ht)].
  - rewrite z_intersects_false_iff. intros x Hx. rewrite z_mem_inter, andb_true_iff in Hx.
    pose proof (oss_under_no_vol _ _ _ _ H1) as Hv. rewrite z_intersects_false_iff in Hv. exact (Hv x (proj1 Hx)).
  - rewrite z_intersects_false_iff. intros x Hx. rewrite z_mem_inter, andb_true_iff in Hx.
    pose proof (oss_under_no_pad _ _ _ _ H1) as Hp. rewrite z_intersects_false_iff in Hp. exact (Hp x (proj1 Hx)).
  - eapply z_subset_trans; [exact (oss_over_out _ _ _ _ H1) | apply z_subset_union_l].
Qed.

Lemma op_state_join_sound_r : forall vol_z pad_z tr s1 s2,
  op_state_sound vol_z pad_z tr s2 -> op_state_sound vol_z pad_z tr (op_state_join s1 s2).
Proof.
  intros vol_z pad_z tr s1 s2 H2.
  eapply op_state_sound_ext with (s1 := op_state_join s2 s1).
  - intro x; unfold op_state_join; simpl; repeat rewrite z_mem_union; apply orb_comm.
  - intro x; unfold op_state_join; simpl; repeat rewrite z_mem_inter; apply andb_comm.
  - intro x; unfold op_state_join; simpl; repeat rewrite z_mem_union; apply orb_comm.
  - intro x; unfold op_state_join; simpl; repeat rewrite z_mem_union; apply orb_comm.
  - apply op_state_join_sound_l; exact H2.
Qed.

Lemma inout_eval_nonterm_props : forall vol_z pad_z s st,
  z_intersects st.(os_under_out) vol_z = false ->
  z_intersects st.(os_under_out) pad_z = false ->
  z_subset (op_state_all_over_in st) (op_state_all_over_in (inout_eval vol_z pad_z s st)) = true /\
  z_subset st.(os_over_out) (inout_eval vol_z pad_z s st).(os_over_out) = true /\
  z_intersects (inout_eval vol_z pad_z s st).(os_under_out) vol_z = false /\
  z_intersects (inout_eval vol_z pad_z s st).(os_under_out) pad_z = false.
Proof.
  intros vol_z pad_z s. induction s; intros st Hv Hp; simpl; unfold op_state_all_over_in; simpl.
  - repeat split; try apply z_subset_refl; assumption.
  - unfold inout_add_read. simpl. repeat split; try assumption; try apply z_subset_refl.
    apply z_subset_union_compat; [apply z_subset_union_l | apply z_subset_refl].
  - unfold inout_add_out. simpl. repeat split;
      try (apply z_subset_union_compat; [apply z_subset_union_l | apply z_subset_refl]);
      try apply z_subset_union_l;
      rewrite z_intersects_union_l; split; try assumption; destruct is_exact; try reflexivity;
      [apply z_intersects_diff_sub, z_intersects_diff_self | apply z_intersects_diff_self].
  - unfold inout_asm, inout_add_out, inout_add_read. simpl. repeat split;
      try (apply z_subset_union_compat;
           [eapply z_subset_trans; [apply z_subset_union_l | apply z_subset_union_l] | apply z_subset_refl]);
      try apply z_subset_union_l;
      rewrite z_intersects_union_l; split; try assumption; destruct a.(asm_exact_outs); try reflexivity;
      [apply z_intersects_diff_sub, z_intersects_diff_self | apply z_intersects_diff_self].
  - unfold inout_nonterm_subcall. simpl. repeat split; try assumption; try apply z_subset_refl.
    apply z_subset_union_compat; [apply z_subset_refl | apply z_subset_union_l].
  - destruct (IHs1 st Hv Hp) as [H1a [H1b [Hv1 Hp1]]].
    destruct (IHs2 (inout_eval vol_z pad_z s1 st) Hv1 Hp1) as [H2a [H2b [Hv2 Hp2]]].
    repeat split; try assumption; eapply z_subset_trans; eassumption.
  - unfold op_state_join. simpl.
    destruct (IHs1 (inout_add_read cond_deps st) Hv Hp) as [H1a [H1b [Hv1 Hp1]]].
    unfold op_state_all_over_in, inout_add_read in H1a, H1b. simpl in H1a, H1b.
    repeat split.
    + eapply z_subset_trans;
        [apply z_subset_union_compat; [apply z_subset_union_l | apply z_subset_refl] |].
      eapply z_subset_trans; [exact H1a | apply z_subset_union_compat; apply z_subset_union_l].
    + eapply z_subset_trans; [exact H1b | apply z_subset_union_l].
    + rewrite z_intersects_false_iff. intros x Hx. rewrite z_mem_inter, andb_true_iff in Hx.
      rewrite z_intersects_false_iff in Hv1. exact (Hv1 x (proj1 Hx)).
    + rewrite z_intersects_false_iff. intros x Hx. rewrite z_mem_inter, andb_true_iff in Hx.
      rewrite z_intersects_false_iff in Hp1. exact (Hp1 x (proj1 Hx)).
Qed.

Lemma inout_eval_sound :
  forall vol_z pad_z s tr tr0 st,
    inout_exec vol_z pad_z s tr ->
    trace_terminates tr0 = true ->
    op_state_sound vol_z pad_z tr0 st ->
    op_state_sound vol_z pad_z (tr0 ++ tr) (inout_eval vol_z pad_z s st).
Proof.
  intros vol_z pad_z s tr tr0 st Hexec. revert tr0 st.
  induction Hexec; intros tr0 st Hterm0 Hst; simpl.
  - rewrite app_nil_r. exact Hst.
  - apply inout_add_read_sound; assumption.
  - destruct (read_events_props vol_z pad_z lv_deps) as [Htr [Hsr [Har [Hvr Hinr]]]].
    destruct (write_events_props vol_z pad_z lv_zone) as [Hopw [Hsww Haww]].
    eapply op_state_read_write_sound; eauto; try apply z_subset_refl; try reflexivity.
  - destruct (read_events_props vol_z pad_z lv_deps) as [Htr [Hsr [Har [Hvr Hinr]]]].
    destruct (write_events_props vol_z pad_z chosen) as [Hopw [Hsww Haww]].
    eapply op_state_read_write_sound; eauto; intro; discriminate.
  - exact (proj1 (inout_asm_sound vol_z pad_z tr0 a st Hterm0 Hst)).
  - constructor; try (intro Ht; rewrite trace_terminates_app, H0, andb_false_r in Ht; discriminate).
    + apply inout_nonterm_subcall_sound; assumption.
    + exact (oss_under_no_vol _ _ _ _ Hst).
    + exact (oss_under_no_pad _ _ _ _ Hst).
    + rewrite z_subset_spec. intros b Hb.
      rewrite trace_all_writes_app, H1, z_mem_union in Hb. simpl in Hb. rewrite orb_false_r in Hb.
      pose proof (oss_over_out _ _ _ _ Hst) as Ho. rewrite z_subset_spec in Ho. exact (Ho b Hb).
  - rewrite app_assoc. apply IHHexec2;
      [rewrite trace_terminates_app, Hterm0, H; reflexivity | apply IHHexec1; assumption].
  - pose proof (IHHexec tr0 st Hterm0 Hst) as Hs1.
    destruct (inout_eval_nonterm_props vol_z pad_z s2 (inout_eval vol_z pad_z s1 st)
                (oss_under_no_vol _ _ _ _ Hs1) (oss_under_no_pad _ _ _ _ Hs1))
      as [Hmon_in [Hmon_out [Hdv Hdp]]].
    constructor; try (intro Ht; rewrite trace_terminates_app, H, andb_false_r in Ht; discriminate);
      try assumption; eapply z_subset_trans; [exact (oss_over_in _ _ _ _ Hs1) | exact Hmon_in |
                                             exact (oss_over_out _ _ _ _ Hs1) | exact Hmon_out].
  - rewrite app_assoc. destruct (read_events_props vol_z pad_z cond_deps) as [Htr _].
    apply op_state_join_sound_l, IHHexec;
      [rewrite trace_terminates_app, Hterm0, Htr; reflexivity | apply inout_add_read_sound; assumption].
  - rewrite app_assoc. destruct (read_events_props vol_z pad_z cond_deps) as [Htr _].
    apply op_state_join_sound_r, IHHexec;
      [rewrite trace_terminates_app, Hterm0, Htr; reflexivity | apply inout_add_read_sound; assumption].
Qed.

Theorem inout_over_inputs_sound :
  forall vol_z pad_z s tr,
    inout_exec vol_z pad_z s tr ->
    z_subset (concrete_op_inputs vol_z pad_z tr)
             (op_state_all_over_in (inout_eval vol_z pad_z s op_state_init)) = true /\
    (trace_terminates tr = true ->
     z_subset (concrete_op_inputs vol_z pad_z tr)
              (inout_eval vol_z pad_z s op_state_init).(os_over_in) = true).
Proof.
  intros vol_z pad_z s tr Hexec.
  pose proof (inout_eval_sound vol_z pad_z s tr [] op_state_init Hexec eq_refl
                (op_state_init_sound vol_z pad_z)) as Hs.
  simpl in Hs. split; [exact (oss_over_in _ _ _ _ Hs) | exact (oss_over_in_term _ _ _ _ Hs)].
Qed.

Theorem inout_under_outputs_sound :
  forall vol_z pad_z s tr,
    inout_exec vol_z pad_z s tr ->
    trace_terminates tr = true ->
    let res := inout_eval vol_z pad_z s op_state_init in
    z_subset res.(os_under_out) (trace_sure_writes vol_z pad_z tr) = true /\
    z_intersects res.(os_under_out) vol_z = false /\
    z_intersects res.(os_under_out) pad_z = false.
Proof.
  intros vol_z pad_z s tr Hexec Hterm res.
  pose proof (inout_eval_sound vol_z pad_z s tr [] op_state_init Hexec eq_refl
                (op_state_init_sound vol_z pad_z)) as Hs.
  simpl in Hs. repeat split;
    [exact (oss_under_out _ _ _ _ Hs Hterm) |
     exact (oss_under_no_vol _ _ _ _ Hs) |
     exact (oss_under_no_pad _ _ _ _ Hs)].
Qed.

(** * Part 2: Callgraph Analyses (SP-22, SP-23) *)

Definition dgraph_wf (g : dgraph) : Prop :=
  forall u v, In (u, v) (dg_edges g) ->
    z_mem u (dg_nodes g) = true /\ z_mem v (dg_nodes g) = true.

Inductive dg_path (g : dgraph) : Z -> Z -> Prop :=
  | DGPathRefl : forall u, z_mem u (dg_nodes g) = true -> dg_path g u u
  | DGPathStep : forall u v w, In (u, v) (dg_edges g) -> dg_path g v w -> dg_path g u w.

Lemma dg_reach_fuel_monotone : forall fuel g v1 v2,
  z_subset v1 v2 = true ->
  z_subset (dg_reach_fuel fuel g v1) (dg_reach_fuel fuel g v2) = true.
Proof.
  induction fuel as [| n IH]; intros g v1 v2 Hsub; simpl; [exact Hsub |].
  apply IH, z_subset_union_compat; [exact Hsub |].
  rewrite z_subset_spec. intros v Hv. rewrite dg_step_mem in Hv |- *.
  destruct Hv as [u [Hu He]].
  exists u. split; [rewrite z_subset_spec in Hsub; apply Hsub; exact Hu | exact He].
Qed.

Lemma dg_reach_fuel_mono_fuel : forall fuel1 fuel2 g vis,
  (fuel1 <= fuel2)%nat ->
  z_subset (dg_reach_fuel fuel1 g vis) (dg_reach_fuel fuel2 g vis) = true.
Proof.
  intros fuel1 fuel2 g vis Hle. induction Hle; [apply z_subset_refl |].
  eapply z_subset_trans; [exact IHHle |].
  clear Hle IHHle. revert vis. induction m as [| k IH]; intro vis; simpl;
    [apply z_subset_union_l |].
  apply dg_reach_fuel_monotone, z_subset_union_compat; [apply z_subset_union_l |].
  rewrite z_subset_spec. intros v Hv. rewrite dg_step_mem in Hv |- *.
  destruct Hv as [u [Hu He]]. exists u. split; [rewrite z_mem_union, Hu; reflexivity | exact He].
Qed.

Lemma dg_reach_fuel_sound : forall fuel g vis v,
  dgraph_wf g ->
  z_subset vis (dg_nodes g) = true ->
  z_mem v (dg_reach_fuel fuel g vis) = true ->
  exists r, z_mem r vis = true /\ dg_path g r v.
Proof.
  induction fuel as [| n IH]; intros g vis v Hwf Hsub Hv; simpl in Hv.
  - exists v. split; [exact Hv | apply DGPathRefl; rewrite z_subset_spec in Hsub; auto].
  - assert (Hsub' : z_subset (z_union vis (dg_step g vis)) (dg_nodes g) = true).
    { apply z_subset_union_lub; [exact Hsub |].
      rewrite z_subset_spec. intros w Hw. rewrite dg_step_mem in Hw.
      destruct Hw as [u [_ He]]. exact (proj2 (Hwf u w He)). }
    destruct (IH g (z_union vis (dg_step g vis)) v Hwf Hsub' Hv) as [x [Hx Hpxv]].
    rewrite z_mem_union, orb_true_iff in Hx. destruct Hx as [Hxvis | Hxstep].
    + exists x. split; assumption.
    + rewrite dg_step_mem in Hxstep. destruct Hxstep as [u [Hu He]].
      exists u. split; [exact Hu | eapply DGPathStep; eassumption].
Qed.

Lemma nodup_incl_length : forall (l1 l2 : list Z),
  NoDup l1 ->
  (forall x, In x l1 -> In x l2) ->
  (length l1 <= length l2)%nat.
Proof.
  induction l1 as [| a tl IH]; intros l2 Hnd Hinc; simpl; [lia |].
  inversion Hnd; subst.
  assert (Hin_a : In a l2) by (apply Hinc; left; reflexivity).
  apply in_split in Hin_a. destruct Hin_a as [p [q Hpq]]. subst l2.
  rewrite length_app. simpl.
  assert (Htl : (length tl <= length (p ++ q))%nat).
  { apply IH; [exact H2 |].
    intros x Hx. assert (Hin : In x (p ++ a :: q)) by (apply Hinc; right; exact Hx).
    apply in_app_iff in Hin. apply in_app_iff.
    destruct Hin as [Hp | [Hax | Hq]]; [left; exact Hp | subst; contradiction | right; exact Hq]. }
  rewrite length_app in Htl. lia.
Qed.

Inductive dg_walk (g : dgraph) : list Z -> Z -> Z -> Prop :=
  | DGWRefl : forall u, z_mem u (dg_nodes g) = true -> dg_walk g [u] u u
  | DGWStep : forall u v w xs,
      In (u, v) (dg_edges g) -> dg_walk g xs v w -> dg_walk g (u :: xs) u w.

Lemma dg_path_to_walk : forall g u w, dg_path g u w -> exists xs, dg_walk g xs u w.
Proof.
  intros g u w Hp. induction Hp; [exists [u]; apply DGWRefl; exact H |].
  destruct IHHp as [xs Hw]. exists (u :: xs). eapply DGWStep; eassumption.
Qed.

Lemma dg_walk_nodes : forall g xs u w,
  dgraph_wf g -> dg_walk g xs u w -> forall x, In x xs -> In x (dg_nodes g).
Proof.
  intros g xs u w Hwf Hw. induction Hw; intros x Hx; simpl in Hx.
  - destruct Hx as [Heq | []]. subst x. apply z_mem_iff. exact H.
  - destruct Hx as [Heq | Htl]; [subst x; apply z_mem_iff; exact (proj1 (Hwf u v H)) | auto].
Qed.

Lemma dg_walk_split : forall g xs u w x,
  dg_walk g xs u w -> In x xs ->
  exists ys, dg_walk g ys x w /\ (length ys <= length xs)%nat.
Proof.
  intros g xs u w x Hw. induction Hw; intros Hin; simpl in Hin.
  - destruct Hin as [Heq | []]. subst x. exists [u]. split; [apply DGWRefl; exact H | simpl; lia].
  - destruct Hin as [Heq | Htl].
    + subst x. exists (u :: xs). split; [eapply DGWStep; eassumption | lia].
    + destruct (IHHw Htl) as [ys [Hys Hlen]]. exists ys. split; [exact Hys | simpl; lia].
Qed.

Lemma dg_walk_short_simple : forall g n xs u w,
  (length xs <= n)%nat -> dg_walk g xs u w ->
  exists ys, dg_walk g ys u w /\ NoDup ys /\ (length ys <= length xs)%nat.
Proof.
  intros g n. induction n as [| n IH]; intros xs u w Hlen Hw;
    [destruct Hw; simpl in Hlen; lia |].
  destruct Hw as [u Hu | u v w xs0 He Hw1]; simpl in Hlen.
  - exists [u]. repeat split; [apply DGWRefl; exact Hu | constructor; [simpl; tauto | constructor] | lia].
  - destruct (IH xs0 v w ltac:(lia) Hw1) as [ys [Hys [Hnd Hys_len]]].
    destruct (z_mem u ys) eqn:Hmem.
    + rewrite z_mem_iff in Hmem.
      destruct (dg_walk_split g ys v w u Hys Hmem) as [zs [Hzs Hzs_len]].
      destruct (IH zs u w ltac:(lia) Hzs) as [zs' [Hzs' [Hnd' Hzs'_len]]].
      exists zs'. repeat split; [exact Hzs' | exact Hnd' | simpl; lia].
    + rewrite z_mem_false_iff in Hmem.
      exists (u :: ys). repeat split; [eapply DGWStep; eassumption | constructor; assumption | simpl; lia].
Qed.

Lemma dg_walk_reached : forall g xs u w vis,
  dg_walk g xs u w -> z_mem u vis = true ->
  z_mem w (dg_reach_fuel (length xs) g vis) = true.
Proof.
  intros g xs u w vis Hw. revert vis. induction Hw; intros vis Hu; simpl.
  - pose proof (dg_reach_fuel_subset_init 1 g vis) as Hsub.
    rewrite z_subset_spec in Hsub. apply Hsub. exact Hu.
  - apply IHHw. rewrite z_mem_union, orb_true_iff. right.
    rewrite dg_step_mem. exists u. split; assumption.
Qed.

Theorem dg_reach_iff : forall g roots v,
  dgraph_wf g ->
  z_mem v (dg_reach g roots) = true <->
  (exists r, z_mem r roots = true /\ dg_path g r v).
Proof.
  intros g roots v Hwf. split.
  - intro Hv. unfold dg_reach in Hv.
    destruct (dg_reach_fuel_sound (length (dg_nodes g)) g _ v Hwf (z_subset_inter_r _ _) Hv)
      as [r [Hr Hpath]].
    rewrite z_mem_inter, andb_true_iff in Hr. exists r. split; [exact (proj1 Hr) | exact Hpath].
  - intros [r [Hr Hpath]].
    destruct (dg_path_to_walk g r v Hpath) as [xs Hwalk].
    destruct (dg_walk_short_simple g (length xs) xs r v (Nat.le_refl _) Hwalk)
      as [ys [Hys [Hnd _]]].
    assert (Hlen : (length ys <= length (dg_nodes g))%nat)
      by (apply nodup_incl_length; [exact Hnd | apply (dg_walk_nodes g ys r v Hwf Hys)]).
    assert (Hr_node : z_mem r (dg_nodes g) = true)
      by (inversion Hys; subst; [exact H | exact (proj1 (Hwf r v0 H))]).
    unfold dg_reach.
    pose proof (dg_reach_fuel_mono_fuel (length ys) (length (dg_nodes g)) g
                  (z_inter roots (dg_nodes g)) Hlen) as Hmono.
    rewrite z_subset_spec in Hmono. apply Hmono.
    eapply dg_walk_reached; [exact Hys | rewrite z_mem_inter, Hr, Hr_node; reflexivity].
Qed.

(** ** SP-22: Callgraph subgraph and service roots *)

Definition cg_subgraph (g : dgraph) (roots : zone) : dgraph :=
  let v_reach := dg_reach g roots in
  let e_reach :=
    filter (fun e => z_mem (fst e) v_reach && z_mem (snd e) v_reach) (dg_edges g) in
  mkDGraph v_reach e_reach.

Fixpoint edge_endpoints (es : list (Z * Z)) : zone :=
  match es with
  | [] => []
  | (u, v) :: tl => z_add u (z_add v (edge_endpoints tl))
  end.

Definition cg_subgraph_upstream (g : dgraph) (roots : zone) : option dgraph :=
  if z_subset roots (dg_nodes g) then
    let v_reach := dg_reach g roots in
    let e_reach :=
      filter (fun e => z_mem (fst e) v_reach && z_mem (snd e) v_reach) (dg_edges g) in
    Some (mkDGraph (edge_endpoints e_reach) e_reach)
  else None.

Theorem cg_subgraph_sound :
  forall g roots,
    dgraph_wf g ->
    let sg := cg_subgraph g roots in
    dgraph_wf sg /\
    (forall r, z_mem r roots = true -> z_mem r (dg_nodes g) = true ->
       z_mem r (dg_nodes sg) = true) /\
    (forall v, z_mem v (dg_nodes sg) = true <->
       exists r, z_mem r roots = true /\ dg_path g r v) /\
    (forall u v, In (u, v) (dg_edges sg) <->
       In (u, v) (dg_edges g) /\
       z_mem u (dg_nodes sg) = true /\ z_mem v (dg_nodes sg) = true).
Proof.
  intros g roots Hwf sg. split; [| split; [| split]].
  - intros u v Hin. unfold sg, cg_subgraph in Hin |- *. simpl in *.
    apply filter_In in Hin. rewrite andb_true_iff in Hin. exact (proj2 Hin).
  - intros r Hr Hn. unfold sg, cg_subgraph. simpl. apply dg_reach_contains_roots; assumption.
  - intros v. unfold sg, cg_subgraph. simpl. apply dg_reach_iff. exact Hwf.
  - intros u v. unfold sg, cg_subgraph. simpl. rewrite filter_In, andb_true_iff. reflexivity.
Qed.

Corollary cg_subgraph_upstream_unsound :
  let g_leaf := mkDGraph [1; 2] [(1, 2)] in
  let g_dead := mkDGraph [1] [] in
  cg_subgraph_upstream g_leaf [2] = Some (mkDGraph [] []) /\
  z_mem 2 (dg_nodes (cg_subgraph g_leaf [2])) = true /\
  cg_subgraph_upstream g_dead [99] = None /\
  z_mem 99 (dg_nodes (cg_subgraph g_dead [99])) = false.
Proof. simpl. repeat split; reflexivity. Qed.

Definition cg_service_roots (g : dgraph) (roots : zone) : zone :=
  let valid := z_inter roots (dg_nodes g) in
  z_union valid (dg_step g valid).

Definition cg_service_roots_upstream (g : dgraph) (roots : zone) : option zone :=
  if z_subset roots (dg_nodes g) then Some (z_union roots (dg_step g roots)) else None.

Theorem cg_service_roots_total :
  forall g roots,
    dgraph_wf g ->
    let sr := cg_service_roots g roots in
    z_subset sr (dg_nodes g) = true /\
    (forall r, z_mem r roots = true -> z_mem r (dg_nodes g) = true ->
       z_mem r sr = true) /\
    (forall r v, z_mem r roots = true -> z_mem r (dg_nodes g) = true ->
       In (r, v) (dg_edges g) -> z_mem v sr = true).
Proof.
  intros g roots Hwf sr. unfold sr, cg_service_roots. repeat split.
  - apply z_subset_union_lub; [apply z_subset_inter_r |].
    rewrite z_subset_spec. intros v Hv. rewrite dg_step_mem in Hv.
    destruct Hv as [u [_ He]]. exact (proj2 (Hwf u v He)).
  - intros r Hr Hn. rewrite z_mem_union, orb_true_iff. left.
    rewrite z_mem_inter, Hr, Hn. reflexivity.
  - intros r v Hr Hn He. rewrite z_mem_union, orb_true_iff. right.
    rewrite dg_step_mem. exists r. split; [rewrite z_mem_inter, Hr, Hn; reflexivity | exact He].
Qed.

Corollary cg_service_roots_upstream_unsound :
  let g := mkDGraph [1] [] in
  cg_service_roots_upstream g [2] = None /\ cg_service_roots g [2] = [].
Proof. simpl. split; reflexivity. Qed.

(** ** SP-23: Uncalled pruning, uncalled-leaf predicate, and exact [cg_nb_calls] *)

Definition cg_in_degree (g : dgraph) (v : Z) : nat := length (dg_preds g v).
Definition cg_out_degree (g : dgraph) (u : Z) : nat := length (dg_succs g u).

Definition cg_is_uncalled_leaf (g : dgraph) (entry u : Z) : bool :=
  negb (Z.eqb u entry) && Nat.eqb (cg_in_degree g u) 0 && Nat.eqb (cg_out_degree g u) 0.

Definition cg_is_uncalled_leaf_upstream (is_def : Z -> bool) (g : dgraph) (entry u : Z) : bool :=
  negb (Z.eqb u entry) && Nat.eqb (cg_in_degree g u) 0 && negb (is_def u).

Definition cg_prune_uncalled (g : dgraph) (entry : fun_id) : dgraph :=
  cg_subgraph g [entry].

Definition cg_prune_uncalled_upstream (g : dgraph) (entry : fun_id) : dgraph :=
  let kept :=
    filter (fun u => Z.eqb u entry || negb (Nat.eqb (cg_in_degree g u) 0)) (dg_nodes g) in
  let es :=
    filter (fun e => z_mem (fst e) kept && z_mem (snd e) kept) (dg_edges g) in
  mkDGraph kept es.

Lemma dg_preds_mem : forall g u v,
  z_mem u (dg_preds g v) = true <-> In (u, v) (dg_edges g).
Proof.
  intros [ns es] u v. unfold dg_preds. simpl.
  induction es as [| [a b] tl IH]; simpl;
    [split; [intro H; discriminate | contradiction] |].
  destruct (Z.eqb b v) eqn:Hbv.
  - apply Z.eqb_eq in Hbv. subst. rewrite z_mem_add, orb_true_iff, Z.eqb_eq, IH.
    split; intros [Heq | Hin]; [left; subst; reflexivity | right; exact Hin |
                                left; inversion Heq; reflexivity | right; exact Hin].
  - rewrite IH. split; [intro Hin; right; exact Hin |].
    intros [Heq | Hin]; [inversion Heq; subst; rewrite Z.eqb_refl in Hbv; discriminate | exact Hin].
Qed.

Theorem cg_uncalled_leaf_exact :
  forall g entry u,
    cg_is_uncalled_leaf g entry u = true <->
    (u <> entry /\
     (forall p, ~ In (p, u) (dg_edges g)) /\
     (forall s, ~ In (u, s) (dg_edges g))).
Proof.
  intros g entry u. unfold cg_is_uncalled_leaf, cg_in_degree, cg_out_degree.
  repeat rewrite andb_true_iff. rewrite negb_true_iff, Z.eqb_neq.
  repeat rewrite Nat.eqb_eq. repeat rewrite length_zero_iff_nil.
  split.
  - intros [[Hne Hpin] Hpout]. repeat split; [exact Hne | |].
    + intros p Hin. apply dg_preds_mem in Hin. rewrite Hpin in Hin. discriminate.
    + intros s Hin. apply dg_succs_mem in Hin. rewrite Hpout in Hin. discriminate.
  - intros [Hne [Hpin Hpout]]. repeat split; [exact Hne | |].
    + destruct (dg_preds g u) as [| p tl] eqn:Hp; [reflexivity |].
      exfalso. apply (Hpin p). apply dg_preds_mem. rewrite Hp. simpl. rewrite Z.eqb_refl. reflexivity.
    + destruct (dg_succs g u) as [| s tl] eqn:Hs; [reflexivity |].
      exfalso. apply (Hpout s). apply dg_succs_mem. rewrite Hs. simpl. rewrite Z.eqb_refl. reflexivity.
Qed.

Theorem cg_prune_uncalled_sound :
  forall g entry,
    dgraph_wf g ->
    let pg := cg_prune_uncalled g entry in
    dgraph_wf pg /\
    (forall v, z_mem v (dg_nodes pg) = true <-> dg_path g entry v) /\
    (forall u v, In (u, v) (dg_edges pg) <->
       In (u, v) (dg_edges g) /\ dg_path g entry u /\ dg_path g entry v).
Proof.
  intros g entry Hwf pg.
  pose proof (cg_subgraph_sound g [entry] Hwf) as [Hwf_p [_ [Hnodes Hedges]]].
  assert (Hnode_iff : forall v, z_mem v (dg_nodes pg) = true <-> dg_path g entry v).
  { intro v. unfold pg, cg_prune_uncalled. rewrite Hnodes. split.
    - intros [r [Hr Hp]]. simpl in Hr. rewrite orb_false_r, Z.eqb_eq in Hr. subst. exact Hp.
    - intro Hp. exists entry. split; [simpl; rewrite Z.eqb_refl; reflexivity | exact Hp]. }
  split; [exact Hwf_p | split; [exact Hnode_iff |]].
  intros u v. unfold pg, cg_prune_uncalled. rewrite Hedges.
  change (cg_subgraph g [entry]) with pg. rewrite !Hnode_iff. reflexivity.
Qed.

Corollary cg_prune_uncalled_upstream_unsound :
  let g_dead := mkDGraph [0; 1; 2; 3; 4] [(1, 2); (3, 4); (4, 3)] in
  z_mem 2 (dg_nodes (cg_prune_uncalled_upstream g_dead 0)) = true /\
  z_mem 3 (dg_nodes (cg_prune_uncalled_upstream g_dead 0)) = true /\
  z_mem 2 (dg_nodes (cg_prune_uncalled g_dead 0)) = false /\
  z_mem 3 (dg_nodes (cg_prune_uncalled g_dead 0)) = false.
Proof. simpl. repeat split; reflexivity. Qed.

Fixpoint edge_mem (e : Z * Z) (es : list (Z * Z)) : bool :=
  match es with
  | [] => false
  | (a, b) :: tl => (Z.eqb (fst e) a && Z.eqb (snd e) b) || edge_mem e tl
  end.

Fixpoint dedup_edges (es : list (Z * Z)) : list (Z * Z) :=
  match es with
  | [] => []
  | e :: tl => let rest := dedup_edges tl in if edge_mem e rest then rest else e :: rest
  end.

Definition cg_nb_calls (g : dgraph) : nat := length (dedup_edges (dg_edges g)).
Definition cg_nb_calls_upstream (g : dgraph) : nat := Nat.div (length (dedup_edges (dg_edges g))) 2.

Lemma edge_mem_iff : forall e es, edge_mem e es = true <-> In e es.
Proof.
  intros [u v] es. induction es as [| [a b] tl IH]; simpl;
    [split; [intro H; discriminate | contradiction] |].
  rewrite orb_true_iff, andb_true_iff, !Z.eqb_eq, IH.
  split; [intros [[Hu Hv] | Hin]; [left; subst; reflexivity | right; exact Hin] |
          intros [Heq | Hin]; [left; inversion Heq; split; reflexivity | right; exact Hin]].
Qed.

Lemma dedup_edges_iff : forall e es, In e (dedup_edges es) <-> In e es.
Proof.
  intros e es. induction es as [| a tl IH]; simpl; [reflexivity |].
  destruct (edge_mem a (dedup_edges tl)) eqn:Hmem; [| simpl; rewrite IH; reflexivity].
  rewrite IH. split; [intro H; right; exact H |].
  intros [Heq | Htl]; [subst; rewrite <- IH; apply edge_mem_iff; exact Hmem | exact Htl].
Qed.

Lemma dedup_edges_nodup : forall es, NoDup (dedup_edges es).
Proof.
  induction es as [| a tl IH]; simpl; [constructor |].
  destruct (edge_mem a (dedup_edges tl)) eqn:Hmem; [exact IH |].
  constructor; [intro Hin; apply edge_mem_iff in Hin; congruence | exact IH].
Qed.

Lemma dedup_edges_id_nodup : forall es, NoDup es -> dedup_edges es = es.
Proof.
  induction es as [| a tl IH]; intro Hnd; simpl; [reflexivity |].
  inversion Hnd; subst. rewrite IH; [| exact H2].
  destruct (edge_mem a tl) eqn:Hmem; [apply edge_mem_iff in Hmem; contradiction | reflexivity].
Qed.

Theorem cg_nb_calls_exact :
  forall g,
    NoDup (dedup_edges (dg_edges g)) /\
    (forall e, In e (dedup_edges (dg_edges g)) <-> In e (dg_edges g)) /\
    cg_nb_calls g = length (dedup_edges (dg_edges g)) /\
    (NoDup (dg_edges g) -> cg_nb_calls g = length (dg_edges g)).
Proof.
  intros g. split; [apply dedup_edges_nodup | split; [intro e; apply dedup_edges_iff | split; [reflexivity |]]].
  intro Hnd. unfold cg_nb_calls. rewrite dedup_edges_id_nodup; [reflexivity | exact Hnd].
Qed.

Corollary cg_nb_calls_upstream_unsound :
  let g1 := mkDGraph [1; 2] [(1, 2)] in
  cg_nb_calls_upstream g1 = 0%nat /\ cg_nb_calls g1 = 1%nat.
Proof. simpl. split; reflexivity. Qed.
