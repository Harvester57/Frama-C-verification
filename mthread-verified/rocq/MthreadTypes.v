(** * MthreadTypes: foundation of [Mthread_core].

    Shared types, lattice operations, sorted sets/registers, abstract memory
    over-approximations, access footprints over [ModelVerified.MemoryZone],
    trilean/thread-multiplicity/mutex lattices, and concretizations for
    Frama-C 34.0~beta Eva's concurrent thread-interference and Mthread
    abstract domain ([interferences.ml], [thread.ml], [mt_domain.ml],
    [mt_register.ml], [mt_utils.ml]).

    Every type is non-dependent so OCaml extraction produces zero [Obj.magic]
    and zero [assert false]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Identifiers and sorted Z sets                                  *)
(** ========================================================================= *)

Definition thread_id : Type := Z.
Definition mutex_id : Type := Z.
Definition pos_id : Type := Z.
Definition inst_id : Type := Z.
Definition var_id : Type := Z.

Definition main_thread_id : thread_id := 1.

Definition zset : Type := list Z.

Definition wf_zset (s : zset) : Prop :=
  CvalTypes.sorted_strict s.

Definition zset_empty : zset := [].

Definition zset_singleton (x : Z) : zset := [x].

Definition zset_memb (x : Z) (s : zset) : bool :=
  existsb (Z.eqb x) s.

Definition zset_add (x : Z) (s : zset) : zset := ls_add x s.
Definition zset_remove (x : Z) (s : zset) : zset := ls_remove x s.
Definition zset_union (s1 s2 : zset) : zset := ls_union s1 s2.
Definition zset_inter (s1 s2 : zset) : zset := ls_inter s1 s2.

Definition zset_is_empty (s : zset) : bool :=
  match s with
  | [] => true
  | _ :: _ => false
  end.

Definition zset_disjoint (s1 s2 : zset) : bool :=
  zset_is_empty (zset_inter s1 s2).

Definition zset_subset (s1 s2 : zset) : bool :=
  forallb (fun x => zset_memb x s2) s1.

Definition zset_eqb (s1 s2 : zset) : bool :=
  zset_subset s1 s2 && zset_subset s2 s1.

Lemma zset_memb_spec : forall x s,
  zset_memb x s = true <-> In x s.
Proof.
  intros x s. unfold zset_memb. apply existsb_eqb_iff.
Qed.

Lemma zset_memb_false : forall x s,
  zset_memb x s = false <-> ~ In x s.
Proof.
  intros x s. unfold zset_memb. apply existsb_eqb_false.
Qed.

Lemma zset_empty_wf : wf_zset zset_empty.
Proof. simpl. exact I. Qed.

Lemma zset_singleton_wf : forall x, wf_zset (zset_singleton x).
Proof. intros x. simpl. exact I. Qed.

Lemma zset_add_wf : forall x s, wf_zset s -> wf_zset (zset_add x s).
Proof.
  intros x s Hs. unfold wf_zset, zset_add, ls_add.
  apply am_add_sorted. apply tag_sorted. exact Hs.
Qed.

Lemma zset_add_in : forall x s k,
  wf_zset s -> (In k (zset_add x s) <-> k = x \/ In k s).
Proof.
  intros x s k Hs. unfold zset_add, ls_add.
  rewrite unit_keys_iff by (apply am_add_sorted; apply tag_sorted; exact Hs).
  rewrite am_find_add by (apply tag_sorted; exact Hs).
  destruct (Z.eqb_spec k x) as [-> | Hneq].
  - rewrite Z.eqb_refl. split; [intros _; left; reflexivity | intros _; reflexivity].
  - rewrite (proj2 (Z.eqb_neq k x) Hneq) || rewrite (proj2 (Z.eqb_neq x k) (fun H => Hneq (eq_sym H))).
    rewrite <- (tag_find s k Hs). split.
    + intros Hin. right. exact Hin.
    + intros [Heq | Hin]; [contradiction | exact Hin].
Qed.

Lemma zset_union_wf : forall s1 s2,
  wf_zset s1 -> wf_zset s2 -> wf_zset (zset_union s1 s2).
Proof. intros s1 s2 H1 H2. apply ls_union_sorted; assumption. Qed.

Lemma zset_union_in : forall s1 s2 k,
  wf_zset s1 -> wf_zset s2 ->
  (In k (zset_union s1 s2) <-> In k s1 \/ In k s2).
Proof. intros s1 s2 k H1 H2. apply ls_union_in; assumption. Qed.

Lemma zset_inter_wf : forall s1 s2,
  wf_zset s1 -> wf_zset s2 -> wf_zset (zset_inter s1 s2).
Proof.
  intros s1 s2 H1 H2. unfold wf_zset, zset_inter, ls_inter.
  apply am_merge_sorted; apply tag_sorted; assumption.
Qed.

Lemma zset_inter_in : forall s1 s2 k,
  wf_zset s1 -> wf_zset s2 ->
  (In k (zset_inter s1 s2) <-> In k s1 /\ In k s2).
Proof.
  intros s1 s2 k H1 H2. unfold zset_inter, ls_inter.
  rewrite unit_keys_iff by (apply am_merge_sorted; apply tag_sorted; assumption).
  rewrite am_find_merge by (apply tag_sorted; assumption).
  rewrite (tag_find s1 k H1), (tag_find s2 k H2).
  destruct (unit_opt_cases (am_find k (tag s1))) as [E1 | E1]; rewrite E1;
  destruct (unit_opt_cases (am_find k (tag s2))) as [E2 | E2]; rewrite E2;
    simpl; split; try tauto; try discriminate.
Qed.

Theorem zset_disjoint_spec : forall s1 s2,
  wf_zset s1 -> wf_zset s2 ->
  (zset_disjoint s1 s2 = true <-> forall x, In x s1 -> ~ In x s2).
Proof.
  intros s1 s2 H1 H2. unfold zset_disjoint, zset_is_empty.
  destruct (zset_inter s1 s2) as [| h t] eqn:Ei.
  - split; [intros _ x Hx1 Hx2 | intros _; reflexivity].
    assert (Hin : In x (zset_inter s1 s2)) by (apply zset_inter_in; auto).
    rewrite Ei in Hin. exact Hin.
  - split; [intros H; discriminate | intros H].
    assert (Hin : In h (zset_inter s1 s2)) by (rewrite Ei; left; reflexivity).
    apply zset_inter_in in Hin; auto. destruct Hin as [Hh1 Hh2].
    exfalso. exact (H h Hh1 Hh2).
Qed.

Theorem zset_disjoint_false_witness : forall s1 s2,
  wf_zset s1 -> wf_zset s2 ->
  zset_disjoint s1 s2 = false ->
  exists x, In x s1 /\ In x s2.
Proof.
  intros s1 s2 H1 H2 Hd. unfold zset_disjoint, zset_is_empty in Hd.
  destruct (zset_inter s1 s2) as [| h t] eqn:Ei; [discriminate |].
  exists h. apply zset_inter_in; auto. rewrite Ei. left. reflexivity.
Qed.

Theorem zset_subset_spec : forall s1 s2,
  zset_subset s1 s2 = true <-> (forall x, In x s1 -> In x s2).
Proof.
  intros s1 s2. unfold zset_subset. rewrite forallb_forall.
  split; intros H x Hin; [apply zset_memb_spec; apply H; exact Hin
                        | apply zset_memb_spec; apply H; exact Hin].
Qed.

Theorem zset_disjoint_sym : forall s1 s2,
  wf_zset s1 -> wf_zset s2 ->
  zset_disjoint s1 s2 = zset_disjoint s2 s1.
Proof.
  intros s1 s2 H1 H2.
  destruct (zset_disjoint s1 s2) eqn:E1;
  destruct (zset_disjoint s2 s1) eqn:E2; try reflexivity.
  - pose proof (proj1 (zset_disjoint_spec s1 s2 H1 H2) E1) as Hd1.
    apply zset_disjoint_false_witness in E2; auto.
    destruct E2 as [x [Hx2 Hx1]]. exfalso. exact (Hd1 x Hx1 Hx2).
  - pose proof (proj1 (zset_disjoint_spec s2 s1 H2 H1) E2) as Hd2.
    apply zset_disjoint_false_witness in E1; auto.
    destruct E1 as [x [Hx1 Hx2]]. exfalso. exact (Hd2 x Hx2 Hx1).
Qed.

(** ========================================================================= *)
(** Section 2: Trilean lattice ([mt_utils.ml:54-106])                         *)
(** ========================================================================= *)

Inductive trilean : Type :=
| TTrue
| TFalse
| TUnknown.

Definition tri_eqb (a b : trilean) : bool :=
  match a, b with
  | TTrue, TTrue => true
  | TFalse, TFalse => true
  | TUnknown, TUnknown => true
  | _, _ => false
  end.

Definition tri_le (a b : trilean) : Prop :=
  b = TUnknown \/ a = b.

Definition tri_leb (a b : trilean) : bool :=
  match b with
  | TUnknown => true
  | _ => tri_eqb a b
  end.

Definition tri_join (a b : trilean) : trilean :=
  if tri_eqb a b then a else TUnknown.

Definition tri_maybe_true (a : trilean) : bool :=
  match a with
  | TFalse => false
  | TTrue | TUnknown => true
  end.

Definition tri_maybe_false (a : trilean) : bool :=
  match a with
  | TTrue => false
  | TFalse | TUnknown => true
  end.

Definition tri_intersects (a b : trilean) : bool :=
  match a, b with
  | TUnknown, _ | _, TUnknown => true
  | _, _ => tri_eqb a b
  end.

Definition gamma_tri (b : bool) (t : trilean) : Prop :=
  match t with
  | TTrue => b = true
  | TFalse => b = false
  | TUnknown => True
  end.

Theorem tri_leb_spec : forall a b, tri_leb a b = true <-> tri_le a b.
Proof.
  intros [] []; unfold tri_leb, tri_le; simpl;
    split; intros H; try tauto; try discriminate; try (left; reflexivity);
    try (right; reflexivity); destruct H; discriminate.
Qed.

Theorem tri_join_comm : forall a b, tri_join a b = tri_join b a.
Proof. intros [] []; reflexivity. Qed.

Theorem tri_join_assoc : forall a b c,
  tri_join (tri_join a b) c = tri_join a (tri_join b c).
Proof. intros [] [] []; reflexivity. Qed.

Theorem tri_join_idem : forall a, tri_join a a = a.
Proof. intros []; reflexivity. Qed.

Theorem tri_join_sound_l : forall b t1 t2,
  gamma_tri b t1 -> gamma_tri b (tri_join t1 t2).
Proof. intros [] [] [] H; simpl in *; auto. Qed.

Theorem tri_join_sound_r : forall b t1 t2,
  gamma_tri b t2 -> gamma_tri b (tri_join t1 t2).
Proof. intros [] [] [] H; simpl in *; auto. Qed.

Theorem tri_le_sound : forall b t1 t2,
  tri_le t1 t2 -> gamma_tri b t1 -> gamma_tri b t2.
Proof. intros [] [] [] H Hg; destruct H as [H | H]; try discriminate; simpl in *; auto. Qed.

Theorem tri_maybe_true_sound : forall t,
  gamma_tri true t -> tri_maybe_true t = true.
Proof. intros [] H; simpl in *; try reflexivity; discriminate. Qed.

(** ========================================================================= *)
(** Section 3: Thread multiplicity and thread/mutex status lattices           *)
(** ========================================================================= *)

(** Multiplicity lattice: [MUnique <= MReplicated].
    Tracks whether an abstract [thread_id] represents at most one concrete
    running instance ([MUnique]) or possibly multiple concurrent instances
    ([MReplicated]), fixing self-replicated thread unsoundness (#97). *)
Inductive thread_mult : Type :=
| MUnique
| MReplicated.

Definition mult_eqb (m1 m2 : thread_mult) : bool :=
  match m1, m2 with
  | MUnique, MUnique => true
  | MReplicated, MReplicated => true
  | _, _ => false
  end.

Definition mult_leb (m1 m2 : thread_mult) : bool :=
  match m1, m2 with
  | MUnique, _ => true
  | MReplicated, MReplicated => true
  | MReplicated, MUnique => false
  end.

Definition mult_join (m1 m2 : thread_mult) : thread_mult :=
  match m1, m2 with
  | MUnique, MUnique => MUnique
  | _, _ => MReplicated
  end.

Definition mult_is_replicated (m : thread_mult) : bool :=
  match m with
  | MUnique => false
  | MReplicated => true
  end.

Definition gamma_mult (n : nat) (m : thread_mult) : Prop :=
  match m with
  | MUnique => (n <= 1)%nat
  | MReplicated => True
  end.

Theorem mult_join_comm : forall m1 m2, mult_join m1 m2 = mult_join m2 m1.
Proof. intros [] []; reflexivity. Qed.

Theorem mult_join_assoc : forall m1 m2 m3,
  mult_join (mult_join m1 m2) m3 = mult_join m1 (mult_join m2 m3).
Proof. intros [] [] []; reflexivity. Qed.

Theorem mult_join_idem : forall m, mult_join m m = m.
Proof. intros []; reflexivity. Qed.

Theorem mult_leb_sound : forall n m1 m2,
  mult_leb m1 m2 = true -> gamma_mult n m1 -> gamma_mult n m2.
Proof. intros n [] [] Hle Hg; simpl in *; try discriminate; auto. Qed.

Record thread_status : Type := mk_tstatus {
  ts_running : trilean;
  ts_canceled : trilean;
  ts_mult : thread_mult;
}.

Definition ts_default : thread_status :=
  mk_tstatus TFalse TFalse MUnique.

Definition ts_top : thread_status :=
  mk_tstatus TUnknown TUnknown MReplicated.

Definition ts_eqb (s1 s2 : thread_status) : bool :=
  tri_eqb (ts_running s1) (ts_running s2) &&
  tri_eqb (ts_canceled s1) (ts_canceled s2) &&
  mult_eqb (ts_mult s1) (ts_mult s2).

Definition ts_leb (s1 s2 : thread_status) : bool :=
  tri_leb (ts_running s1) (ts_running s2) &&
  tri_leb (ts_canceled s1) (ts_canceled s2) &&
  mult_leb (ts_mult s1) (ts_mult s2).

Definition ts_join (s1 s2 : thread_status) : thread_status :=
  mk_tstatus
    (tri_join (ts_running s1) (ts_running s2))
    (tri_join (ts_canceled s1) (ts_canceled s2))
    (mult_join (ts_mult s1) (ts_mult s2)).

Definition gamma_tstatus (running_cnt : nat) (canceled : bool) (s : thread_status) : Prop :=
  gamma_tri (negb (Nat.eqb running_cnt 0)) (ts_running s) /\
  gamma_tri canceled (ts_canceled s) /\
  gamma_mult running_cnt (ts_mult s).

Theorem ts_leb_refl : forall s, ts_leb s s = true.
Proof.
  intros [[| |] [| |] [|]]; reflexivity.
Qed.

Theorem ts_leb_top : forall s, ts_leb s ts_top = true.
Proof.
  intros [[| |] [| |] [|]]; reflexivity.
Qed.

Theorem ts_join_comm : forall s1 s2, ts_join s1 s2 = ts_join s2 s1.
Proof.
  intros [r1 c1 m1] [r2 c2 m2]. unfold ts_join. simpl.
  rewrite tri_join_comm, (tri_join_comm c1 c2), mult_join_comm. reflexivity.
Qed.

Theorem ts_join_sound_l : forall n c s1 s2,
  gamma_tstatus n c s1 -> gamma_tstatus n c (ts_join s1 s2).
Proof.
  intros n c [r1 c1 m1] [r2 c2 m2] [Hr [Hc Hm]].
  unfold gamma_tstatus, ts_join in *; simpl in *.
  repeat split.
  - apply tri_join_sound_l. exact Hr.
  - apply tri_join_sound_l. exact Hc.
  - destruct m1, m2; simpl in *; auto.
Qed.

Theorem ts_join_sound_r : forall n c s1 s2,
  gamma_tstatus n c s2 -> gamma_tstatus n c (ts_join s1 s2).
Proof.
  intros n c s1 s2 H. rewrite ts_join_comm. apply ts_join_sound_l. exact H.
Qed.

Theorem ts_leb_sound : forall n c s1 s2,
  ts_leb s1 s2 = true -> gamma_tstatus n c s1 -> gamma_tstatus n c s2.
Proof.
  intros n c [r1 c1 m1] [r2 c2 m2] Hle [Hr [Hc Hm]].
  unfold ts_leb in Hle. simpl in Hle.
  apply andb_true_iff in Hle. destruct Hle as [Hrc Hm_le].
  apply andb_true_iff in Hrc. destruct Hrc as [Hr_le Hc_le].
  apply tri_leb_spec in Hr_le. apply tri_leb_spec in Hc_le.
  unfold gamma_tstatus in *; simpl in *. repeat split.
  - eapply tri_le_sound; eauto.
  - eapply tri_le_sound; eauto.
  - eapply mult_leb_sound; eauto.
Qed.

(** Must-lock mutex status lattice ([mt_register.ml:225-246]):
    [MLocked <= MUnlocked], where [MLocked] means surely held by the current
    thread and [MUnlocked] means possibly unlocked. *)
Inductive mutex_status : Type :=
| MLocked
| MUnlocked.

Definition ms_eqb (a b : mutex_status) : bool :=
  match a, b with
  | MLocked, MLocked => true
  | MUnlocked, MUnlocked => true
  | _, _ => false
  end.

Definition ms_leb (a b : mutex_status) : bool :=
  match a, b with
  | MLocked, _ => true
  | MUnlocked, MUnlocked => true
  | MUnlocked, MLocked => false
  end.

Definition ms_join (a b : mutex_status) : mutex_status :=
  match a, b with
  | MLocked, MLocked => MLocked
  | _, _ => MUnlocked
  end.

Definition gamma_mstatus (held : bool) (s : mutex_status) : Prop :=
  match s with
  | MLocked => held = true
  | MUnlocked => True
  end.

Theorem ms_leb_refl : forall s, ms_leb s s = true.
Proof. intros []; reflexivity. Qed.

Theorem ms_join_comm : forall a b, ms_join a b = ms_join b a.
Proof. intros [] []; reflexivity. Qed.

Theorem ms_join_assoc : forall a b c,
  ms_join (ms_join a b) c = ms_join a (ms_join b c).
Proof. intros [] [] []; reflexivity. Qed.

Theorem ms_join_idem : forall a, ms_join a a = a.
Proof. intros []; reflexivity. Qed.

Theorem ms_join_sound_l : forall h s1 s2,
  gamma_mstatus h s1 -> gamma_mstatus h (ms_join s1 s2).
Proof. intros h [] [] H; simpl in *; auto. Qed.

Theorem ms_join_sound_r : forall h s1 s2,
  gamma_mstatus h s2 -> gamma_mstatus h (ms_join s1 s2).
Proof. intros h [] [] H; simpl in *; auto. Qed.

Theorem ms_leb_sound : forall h s1 s2,
  ms_leb s1 s2 = true -> gamma_mstatus h s1 -> gamma_mstatus h s2.
Proof. intros h [] [] Hle Hg; simpl in *; try discriminate; auto. Qed.

(** ========================================================================= *)
(** Section 4: Abstract scalar values and base-indexed abstract memory        *)
(** ========================================================================= *)

(** Finite-set / Top abstract value lattice (parameterized by widening cap
    [widen_card] so chains terminate strictly). *)
Inductive aval : Type :=
| ATop
| ASet (vs : zset).

Definition aval_bot : aval := ASet [].

Definition aval_singleton (v : Z) : aval := ASet [v].

Definition wf_aval (a : aval) : Prop :=
  match a with
  | ATop => True
  | ASet vs => wf_zset vs
  end.

Definition gamma_aval (v : Z) (a : aval) : Prop :=
  match a with
  | ATop => True
  | ASet vs => In v vs
  end.

Definition aval_is_included (a1 a2 : aval) : bool :=
  match a1, a2 with
  | _, ATop => true
  | ATop, ASet _ => false
  | ASet l1, ASet l2 => zset_subset l1 l2
  end.

Definition aval_eqb (a1 a2 : aval) : bool :=
  aval_is_included a1 a2 && aval_is_included a2 a1.

Definition aval_join (a1 a2 : aval) : aval :=
  match a1, a2 with
  | ATop, _ | _, ATop => ATop
  | ASet l1, ASet l2 => ASet (zset_union l1 l2)
  end.

Definition aval_narrow (a1 a2 : aval) : aval :=
  match a1, a2 with
  | ATop, a => a
  | a, ATop => a
  | ASet l1, ASet l2 => ASet (zset_inter l1 l2)
  end.

Definition aval_widen (cap : nat) (a1 a2 : aval) : aval :=
  match aval_join a1 a2 with
  | ATop => ATop
  | ASet l => if Nat.leb (length l) cap then ASet l else ATop
  end.

Theorem aval_join_wf : forall a1 a2,
  wf_aval a1 -> wf_aval a2 -> wf_aval (aval_join a1 a2).
Proof.
  intros [| l1] [| l2] H1 H2; simpl in *; auto.
  apply zset_union_wf; assumption.
Qed.

Theorem aval_widen_wf : forall cap a1 a2,
  wf_aval a1 -> wf_aval a2 -> wf_aval (aval_widen cap a1 a2).
Proof.
  intros cap a1 a2 H1 H2. unfold aval_widen.
  pose proof (aval_join_wf a1 a2 H1 H2) as Hj.
  destruct (aval_join a1 a2) as [| l]; [exact I |].
  destruct (Nat.leb (length l) cap); [exact Hj | exact I].
Qed.

Theorem aval_join_sound_l : forall v a1 a2,
  wf_aval a1 -> wf_aval a2 ->
  gamma_aval v a1 -> gamma_aval v (aval_join a1 a2).
Proof.
  intros v [| l1] [| l2] H1 H2 Hg; simpl in *; auto.
  apply zset_union_in; auto.
Qed.

Theorem aval_join_sound_r : forall v a1 a2,
  wf_aval a1 -> wf_aval a2 ->
  gamma_aval v a2 -> gamma_aval v (aval_join a1 a2).
Proof.
  intros v [| l1] [| l2] H1 H2 Hg; simpl in *; auto.
  apply zset_union_in; auto.
Qed.

Theorem aval_widen_sound_l : forall cap v a1 a2,
  wf_aval a1 -> wf_aval a2 ->
  gamma_aval v a1 -> gamma_aval v (aval_widen cap a1 a2).
Proof.
  intros cap v a1 a2 H1 H2 Hg. unfold aval_widen.
  pose proof (aval_join_sound_l v a1 a2 H1 H2 Hg) as Hj.
  destruct (aval_join a1 a2) as [| l]; [exact I |].
  destruct (Nat.leb (length l) cap); simpl in *; auto.
Qed.

Theorem aval_widen_sound_r : forall cap v a1 a2,
  wf_aval a1 -> wf_aval a2 ->
  gamma_aval v a2 -> gamma_aval v (aval_widen cap a1 a2).
Proof.
  intros cap v a1 a2 H1 H2 Hg. unfold aval_widen.
  pose proof (aval_join_sound_r v a1 a2 H1 H2 Hg) as Hj.
  destruct (aval_join a1 a2) as [| l]; [exact I |].
  destruct (Nat.leb (length l) cap); simpl in *; auto.
Qed.

Theorem aval_is_included_sound : forall v a1 a2,
  aval_is_included a1 a2 = true ->
  gamma_aval v a1 -> gamma_aval v a2.
Proof.
  intros v [| l1] [| l2] Hle Hg; simpl in *; auto; try discriminate.
  exact (proj1 (zset_subset_spec l1 l2) Hle v Hg).
Qed.

Theorem aval_is_included_refl : forall a,
  aval_is_included a a = true.
Proof.
  intros [| l]; simpl; [reflexivity |].
  apply zset_subset_spec. intros x Hin. exact Hin.
Qed.

(** Concrete base-indexed memory: maps each [base_id] to its integer value. *)
Definition conc_mem : Type := base_id -> Z.

Definition conc_mem_write (m : conc_mem) (b : base_id) (v : Z) : conc_mem :=
  fun b' => if Z.eqb b' b then v else m b'.

(** Abstract base-indexed memory: [MTop] or sorted map [(base_id, aval)]
    where absent bases represent [ATop] (unconstrained). *)
Inductive abs_mem : Type :=
| MTop
| MMap (m : list (base_id * aval)).

Definition wf_abs_mem (am : abs_mem) : Prop :=
  match am with
  | MTop => True
  | MMap m =>
      sorted_keys m /\
      Forall (fun kv => 0 <= fst kv /\ wf_aval (snd kv)) m
  end.

Definition am_get (b : base_id) (am : abs_mem) : aval :=
  match am with
  | MTop => ATop
  | MMap m =>
      match am_find b m with
      | Some v => v
      | None => ATop
      end
  end.

Definition gamma_abs_mem (cm : conc_mem) (am : abs_mem) : Prop :=
  forall b, 0 <= b -> gamma_aval (cm b) (am_get b am).

Definition am_set (b : base_id) (v : aval) (am : abs_mem) : abs_mem :=
  match am with
  | MTop => if Z.leb 0 b then MMap [(b, v)] else MTop
  | MMap m => if Z.leb 0 b then MMap (am_add b v m) else MMap m
  end.

Definition am_join (am1 am2 : abs_mem) : abs_mem :=
  match am1, am2 with
  | MTop, _ | _, MTop => MTop
  | MMap m1, MMap m2 =>
      MMap (am_merge
              (fun _ v1 v2 =>
                 match aval_join v1 v2 with
                 | ATop => None
                 | ASet l => Some (ASet l)
                 end)
              (fun _ _ => None)
              (fun _ _ => None)
              m1 m2)
  end.

Definition am_widen (cap : nat) (am1 am2 : abs_mem) : abs_mem :=
  match am1, am2 with
  | MTop, _ | _, MTop => MTop
  | MMap m1, MMap m2 =>
      MMap (am_merge
              (fun _ v1 v2 =>
                 match aval_widen cap v1 v2 with
                 | ATop => None
                 | ASet l => Some (ASet l)
                 end)
              (fun _ _ => None)
              (fun _ _ => None)
              m1 m2)
  end.

Definition am_is_included (am1 am2 : abs_mem) : bool :=
  match am1, am2 with
  | _, MTop => true
  | MTop, MMap m2 =>
      forallb (fun kv => aval_is_included ATop (snd kv)) m2
  | MMap m1, MMap m2 =>
      forallb (fun kv => aval_is_included (am_get (fst kv) (MMap m1)) (snd kv)) m2
  end.

(** Overwrite bases in [bs] on [on_mem] with values from [by_mem]
    (mirrors [Dom.overwrite written_shared_bases ~on:state ~by:interferences_state]
    in [interferences.ml:337]). *)
Definition am_overwrite_bases (bs : zset) (on_mem by_mem : abs_mem) : abs_mem :=
  match on_mem with
  | MTop =>
      match by_mem with
      | MTop => MTop
      | MMap mb => MMap (am_filter (fun k _ => zset_memb k bs) mb)
      end
  | MMap mo =>
      match by_mem with
      | MTop => MMap (am_filter (fun k _ => negb (zset_memb k bs)) mo)
      | MMap mb =>
          MMap (am_merge
                  (fun k vo vb => if zset_memb k bs then Some vb else Some vo)
                  (fun k vo => if zset_memb k bs then None else Some vo)
                  (fun k vb => if zset_memb k bs then Some vb else None)
                  mo mb)
      end
  end.

(** Project [am] onto bases in [bs] (mirrors [Dom.project bases]). *)
Definition am_project_bases (bs : zset) (am : abs_mem) : abs_mem :=
  match am with
  | MTop => MTop
  | MMap m => MMap (am_filter (fun k _ => zset_memb k bs) m)
  end.

Lemma am_get_wf : forall b am,
  wf_abs_mem am -> wf_aval (am_get b am).
Proof.
  intros b [| m] Hwf; simpl in *; [exact I |].
  destruct Hwf as [Hs Hall].
  destruct (am_find b m) as [v |] eqn:Ef; [| exact I].
  apply (am_find_In aval b v m Hs) in Ef.
  rewrite Forall_forall in Hall. destruct (Hall (b, v) Ef) as [_ Hw]. exact Hw.
Qed.

Lemma am_merge_Forall : forall (A B C : Type) (P : Z -> C -> Prop)
  (fb : Z -> A -> B -> option C) (fl : Z -> A -> option C) (fr : Z -> B -> option C)
  m1 m2,
  sorted_keys m1 -> sorted_keys m2 ->
  (forall k a b c, am_find k m1 = Some a -> am_find k m2 = Some b -> fb k a b = Some c -> P k c) ->
  (forall k a c, am_find k m1 = Some a -> fl k a = Some c -> P k c) ->
  (forall k b c, am_find k m2 = Some b -> fr k b = Some c -> P k c) ->
  Forall (fun kv => P (fst kv) (snd kv)) (am_merge fb fl fr m1 m2).
Proof.
  intros A B C P fb fl fr m1 m2 Hs1 Hs2 Hfb Hfl Hfr.
  apply (am_forall_find C P _ (am_merge_sorted A B C fb fl fr m1 m2 Hs1 Hs2)).
  intros k c Hf. rewrite am_find_merge in Hf by assumption.
  destruct (am_find k m1) as [a |] eqn:E1;
  destruct (am_find k m2) as [b |] eqn:E2; try discriminate.
  - eapply Hfb; eauto.
  - eapply Hfl; eauto.
  - eapply Hfr; eauto.
Qed.

Lemma am_filter_Forall : forall (A : Type) (P : Z -> A -> Prop) (f : Z -> A -> bool) m,
  Forall (fun kv => P (fst kv) (snd kv)) m ->
  Forall (fun kv => P (fst kv) (snd kv)) (am_filter f m).
Proof.
  intros A P f m. unfold am_filter. induction m as [| [k v] r IH]; simpl; intros H; [constructor |].
  inversion H as [| ? ? Hp Hr]; subst.
  destruct (f k v); [constructor; [exact Hp | apply IH; exact Hr] | apply IH; exact Hr].
Qed.

Theorem am_join_wf : forall am1 am2,
  wf_abs_mem am1 -> wf_abs_mem am2 -> wf_abs_mem (am_join am1 am2).
Proof.
  intros [| m1] [| m2] H1 H2; simpl in *; auto.
  destruct H1 as [Hs1 Ha1]. destruct H2 as [Hs2 Ha2].
  split; [apply am_merge_sorted; assumption |].
  apply (am_merge_Forall aval aval aval (fun k v => 0 <= k /\ wf_aval v)); auto.
  - intros k a b c E1 E2 Hfb.
    apply (am_find_In aval k a m1 Hs1) in E1.
    apply (am_find_In aval k b m2 Hs2) in E2.
    rewrite Forall_forall in Ha1, Ha2.
    destruct (Ha1 (k, a) E1) as [Hk Hwa].
    destruct (Ha2 (k, b) E2) as [_ Hwb].
    pose proof (aval_join_wf a b Hwa Hwb) as Hwj.
    destruct (aval_join a b) as [| l]; [discriminate |].
    inversion Hfb; subst. split; assumption.
  - intros k a c _ Hfl. discriminate.
  - intros k b c _ Hfr. discriminate.
Qed.

Theorem am_widen_wf : forall cap am1 am2,
  wf_abs_mem am1 -> wf_abs_mem am2 -> wf_abs_mem (am_widen cap am1 am2).
Proof.
  intros cap [| m1] [| m2] H1 H2; simpl in *; auto.
  destruct H1 as [Hs1 Ha1]. destruct H2 as [Hs2 Ha2].
  split; [apply am_merge_sorted; assumption |].
  apply (am_merge_Forall aval aval aval (fun k v => 0 <= k /\ wf_aval v)); auto.
  - intros k a b c E1 E2 Hfb.
    apply (am_find_In aval k a m1 Hs1) in E1.
    apply (am_find_In aval k b m2 Hs2) in E2.
    rewrite Forall_forall in Ha1, Ha2.
    destruct (Ha1 (k, a) E1) as [Hk Hwa].
    destruct (Ha2 (k, b) E2) as [_ Hwb].
    pose proof (aval_widen_wf cap a b Hwa Hwb) as Hww.
    destruct (aval_widen cap a b) as [| l]; [discriminate |].
    inversion Hfb; subst. split; assumption.
  - intros k a c _ Hfl. discriminate.
  - intros k b c _ Hfr. discriminate.
Qed.

Theorem am_overwrite_bases_wf : forall bs on_mem by_mem,
  wf_abs_mem on_mem -> wf_abs_mem by_mem ->
  wf_abs_mem (am_overwrite_bases bs on_mem by_mem).
Proof.
  intros bs [| mo] [| mb] Ho Hb; simpl in *; auto.
  - destruct Hb as [Hsb Hab]. split.
    + apply am_filter_sorted. exact Hsb.
    + apply (am_filter_Forall aval (fun k v => 0 <= k /\ wf_aval v)). exact Hab.
  - destruct Ho as [Hso Hao]. split.
    + apply am_filter_sorted. exact Hso.
    + apply (am_filter_Forall aval (fun k v => 0 <= k /\ wf_aval v)). exact Hao.
  - destruct Ho as [Hso Hao]. destruct Hb as [Hsb Hab].
    split; [apply am_merge_sorted; assumption |].
    apply (am_merge_Forall aval aval aval (fun k v => 0 <= k /\ wf_aval v)); auto.
    + intros k vo vb c Eo Eb Hfb.
      rewrite Forall_forall in Hao, Hab.
      destruct (zset_memb k bs); inversion Hfb; subst.
      * exact (Hab (k, c) (proj1 (am_find_In aval k c mb Hsb) Eb)).
      * exact (Hao (k, c) (proj1 (am_find_In aval k c mo Hso) Eo)).
    + intros k vo c Eo Hfl.
      destruct (zset_memb k bs); [discriminate |].
      inversion Hfl; subst. rewrite Forall_forall in Hao.
      exact (Hao (k, c) (proj1 (am_find_In aval k c mo Hso) Eo)).
    + intros k vb c Eb Hfr.
      destruct (zset_memb k bs); [| discriminate].
      inversion Hfr; subst. rewrite Forall_forall in Hab.
      exact (Hab (k, c) (proj1 (am_find_In aval k c mb Hsb) Eb)).
Qed.

Theorem am_join_get_sound_l : forall b v am1 am2,
  wf_abs_mem am1 -> wf_abs_mem am2 ->
  gamma_aval v (am_get b am1) -> gamma_aval v (am_get b (am_join am1 am2)).
Proof.
  intros b v [| m1] [| m2] H1 H2 Hg; simpl in *; auto.
  destruct H1 as [Hs1 Ha1]. destruct H2 as [Hs2 Ha2].
  rewrite am_find_merge by assumption.
  destruct (am_find b m1) as [v1 |] eqn:E1;
  destruct (am_find b m2) as [v2 |] eqn:E2; simpl; auto.
  assert (Hw1 : wf_aval v1).
  { rewrite Forall_forall in Ha1. exact (proj2 (Ha1 (b, v1) (proj1 (am_find_In aval b v1 m1 Hs1) E1))). }
  assert (Hw2 : wf_aval v2).
  { rewrite Forall_forall in Ha2. exact (proj2 (Ha2 (b, v2) (proj1 (am_find_In aval b v2 m2 Hs2) E2))). }
  pose proof (aval_join_sound_l v v1 v2 Hw1 Hw2 Hg) as Hj.
  destruct (aval_join v1 v2) as [| l]; simpl in *; auto.
Qed.

Theorem am_join_get_sound_r : forall b v am1 am2,
  wf_abs_mem am1 -> wf_abs_mem am2 ->
  gamma_aval v (am_get b am2) -> gamma_aval v (am_get b (am_join am1 am2)).
Proof.
  intros b v [| m1] [| m2] H1 H2 Hg; simpl in *; auto.
  destruct H1 as [Hs1 Ha1]. destruct H2 as [Hs2 Ha2].
  rewrite am_find_merge by assumption.
  destruct (am_find b m1) as [v1 |] eqn:E1;
  destruct (am_find b m2) as [v2 |] eqn:E2; simpl; auto.
  assert (Hw1 : wf_aval v1).
  { rewrite Forall_forall in Ha1. exact (proj2 (Ha1 (b, v1) (proj1 (am_find_In aval b v1 m1 Hs1) E1))). }
  assert (Hw2 : wf_aval v2).
  { rewrite Forall_forall in Ha2. exact (proj2 (Ha2 (b, v2) (proj1 (am_find_In aval b v2 m2 Hs2) E2))). }
  pose proof (aval_join_sound_r v v1 v2 Hw1 Hw2 Hg) as Hj.
  destruct (aval_join v1 v2) as [| l]; simpl in *; auto.
Qed.

Theorem am_join_sound_l : forall cm am1 am2,
  wf_abs_mem am1 -> wf_abs_mem am2 ->
  gamma_abs_mem cm am1 -> gamma_abs_mem cm (am_join am1 am2).
Proof.
  intros cm [| m1] [| m2] H1 H2 Hg b Hb; simpl in *; auto.
  destruct H1 as [Hs1 Ha1]. destruct H2 as [Hs2 Ha2].
  rewrite am_find_merge by assumption.
  destruct (am_find b m1) as [v1 |] eqn:E1;
  destruct (am_find b m2) as [v2 |] eqn:E2; simpl; auto.
  pose proof (Hg b Hb) as Hgb. simpl in Hgb. rewrite E1 in Hgb.
  assert (Hw1 : wf_aval v1).
  { rewrite Forall_forall in Ha1. apply (am_find_In aval b v1 m1 Hs1) in E1.
    exact (proj2 (Ha1 (b, v1) E1)). }
  assert (Hw2 : wf_aval v2).
  { rewrite Forall_forall in Ha2. apply (am_find_In aval b v2 m2 Hs2) in E2.
    exact (proj2 (Ha2 (b, v2) E2)). }
  pose proof (aval_join_sound_l (cm b) v1 v2 Hw1 Hw2 Hgb) as Hj.
  destruct (aval_join v1 v2) as [| l]; simpl in *; auto.
Qed.

Theorem am_join_sound_r : forall cm am1 am2,
  wf_abs_mem am1 -> wf_abs_mem am2 ->
  gamma_abs_mem cm am2 -> gamma_abs_mem cm (am_join am1 am2).
Proof.
  intros cm [| m1] [| m2] H1 H2 Hg b Hb; simpl in *; auto.
  destruct H1 as [Hs1 Ha1]. destruct H2 as [Hs2 Ha2].
  rewrite am_find_merge by assumption.
  destruct (am_find b m1) as [v1 |] eqn:E1;
  destruct (am_find b m2) as [v2 |] eqn:E2; simpl; auto.
  pose proof (Hg b Hb) as Hgb. simpl in Hgb. rewrite E2 in Hgb.
  assert (Hw1 : wf_aval v1).
  { rewrite Forall_forall in Ha1. apply (am_find_In aval b v1 m1 Hs1) in E1.
    exact (proj2 (Ha1 (b, v1) E1)). }
  assert (Hw2 : wf_aval v2).
  { rewrite Forall_forall in Ha2. apply (am_find_In aval b v2 m2 Hs2) in E2.
    exact (proj2 (Ha2 (b, v2) E2)). }
  pose proof (aval_join_sound_r (cm b) v1 v2 Hw1 Hw2 Hgb) as Hj.
  destruct (aval_join v1 v2) as [| l]; simpl in *; auto.
Qed.

Theorem am_widen_sound_l : forall cap cm am1 am2,
  wf_abs_mem am1 -> wf_abs_mem am2 ->
  gamma_abs_mem cm am1 -> gamma_abs_mem cm (am_widen cap am1 am2).
Proof.
  intros cap cm [| m1] [| m2] H1 H2 Hg b Hb; simpl in *; auto.
  destruct H1 as [Hs1 Ha1]. destruct H2 as [Hs2 Ha2].
  rewrite am_find_merge by assumption.
  destruct (am_find b m1) as [v1 |] eqn:E1;
  destruct (am_find b m2) as [v2 |] eqn:E2; simpl; auto.
  pose proof (Hg b Hb) as Hgb. simpl in Hgb. rewrite E1 in Hgb.
  assert (Hw1 : wf_aval v1).
  { rewrite Forall_forall in Ha1. apply (am_find_In aval b v1 m1 Hs1) in E1.
    exact (proj2 (Ha1 (b, v1) E1)). }
  assert (Hw2 : wf_aval v2).
  { rewrite Forall_forall in Ha2. apply (am_find_In aval b v2 m2 Hs2) in E2.
    exact (proj2 (Ha2 (b, v2) E2)). }
  pose proof (aval_widen_sound_l cap (cm b) v1 v2 Hw1 Hw2 Hgb) as Hw.
  destruct (aval_widen cap v1 v2) as [| l]; simpl in *; auto.
Qed.

Theorem am_widen_sound_r : forall cap cm am1 am2,
  wf_abs_mem am1 -> wf_abs_mem am2 ->
  gamma_abs_mem cm am2 -> gamma_abs_mem cm (am_widen cap am1 am2).
Proof.
  intros cap cm [| m1] [| m2] H1 H2 Hg b Hb; simpl in *; auto.
  destruct H1 as [Hs1 Ha1]. destruct H2 as [Hs2 Ha2].
  rewrite am_find_merge by assumption.
  destruct (am_find b m1) as [v1 |] eqn:E1;
  destruct (am_find b m2) as [v2 |] eqn:E2; simpl; auto.
  pose proof (Hg b Hb) as Hgb. simpl in Hgb. rewrite E2 in Hgb.
  assert (Hw1 : wf_aval v1).
  { rewrite Forall_forall in Ha1. apply (am_find_In aval b v1 m1 Hs1) in E1.
    exact (proj2 (Ha1 (b, v1) E1)). }
  assert (Hw2 : wf_aval v2).
  { rewrite Forall_forall in Ha2. apply (am_find_In aval b v2 m2 Hs2) in E2.
    exact (proj2 (Ha2 (b, v2) E2)). }
  pose proof (aval_widen_sound_r cap (cm b) v1 v2 Hw1 Hw2 Hgb) as Hw.
  destruct (aval_widen cap v1 v2) as [| l]; simpl in *; auto.
Qed.

Theorem am_is_included_sound : forall cm am1 am2,
  wf_abs_mem am2 ->
  am_is_included am1 am2 = true ->
  gamma_abs_mem cm am1 -> gamma_abs_mem cm am2.
Proof.
  intros cm [| m1] [| m2] Hw2 Hle Hg b Hb; simpl in *; auto.
  - destruct Hw2 as [Hs2 _].
    destruct (am_find b m2) as [v2 |] eqn:E2; [| exact I].
    rewrite forallb_forall in Hle.
    apply (am_find_In aval b v2 m2 Hs2) in E2.
    pose proof (Hle (b, v2) E2) as Hbi. simpl in Hbi.
    apply (aval_is_included_sound (cm b) ATop v2 Hbi). exact I.
  - destruct Hw2 as [Hs2 _].
    destruct (am_find b m2) as [v2 |] eqn:E2; [| exact I].
    rewrite forallb_forall in Hle.
    apply (am_find_In aval b v2 m2 Hs2) in E2.
    pose proof (Hle (b, v2) E2) as Hbi. simpl in Hbi.
    apply (aval_is_included_sound (cm b) _ v2 Hbi).
    exact (Hg b Hb).
Qed.

Theorem am_overwrite_bases_get : forall bs on_mem by_mem b,
  wf_abs_mem on_mem -> wf_abs_mem by_mem ->
  am_get b (am_overwrite_bases bs on_mem by_mem) =
  if zset_memb b bs then am_get b by_mem else am_get b on_mem.
Proof.
  intros bs [| mo] [| mb] b Ho Hb; simpl in *.
  - destruct (zset_memb b bs); reflexivity.
  - destruct Hb as [Hsb _].
    rewrite am_find_filter by exact Hsb.
    destruct (am_find b mb) as [vb |] eqn:Eb;
    destruct (zset_memb b bs); reflexivity.
  - destruct Ho as [Hso _].
    rewrite am_find_filter by exact Hso.
    destruct (am_find b mo) as [vo |] eqn:Eo;
    destruct (zset_memb b bs); reflexivity.
  - destruct Ho as [Hso _]. destruct Hb as [Hsb _].
    rewrite am_find_merge by assumption.
    destruct (am_find b mo) as [vo |] eqn:Eo;
    destruct (am_find b mb) as [vb |] eqn:Eb; simpl;
    destruct (zset_memb b bs); reflexivity.
Qed.

Theorem am_set_wf : forall b v am,
  wf_aval v -> wf_abs_mem am -> wf_abs_mem (am_set b v am).
Proof.
  intros b v [| m] Hv Hm; simpl.
  - destruct (Z.leb_spec 0 b); simpl; [| exact I].
    split; [exact I | constructor; [split; assumption | constructor]].
  - destruct (Z.leb_spec 0 b); [| exact Hm].
    destruct Hm as [Hs Hall].
    split; [apply am_add_sorted; exact Hs |].
    apply (am_forall_find aval (fun k w => 0 <= k /\ wf_aval w) _ (am_add_sorted aval b v m Hs)).
    intros k w Hf. rewrite am_find_add in Hf by exact Hs.
    destruct (Z.eqb_spec k b) as [-> | Hneq].
    + rewrite Z.eqb_refl in Hf. inversion Hf; subst. split; assumption.
    + rewrite (proj2 (Z.eqb_neq k b) Hneq) in Hf || rewrite (proj2 (Z.eqb_neq b k) (fun H => Hneq (eq_sym H))) in Hf.
      rewrite Forall_forall in Hall. apply (am_find_In aval k w m Hs) in Hf.
      exact (Hall (k, w) Hf).
Qed.

Theorem am_set_sound : forall cm b v av am,
  0 <= b -> wf_abs_mem am ->
  gamma_aval v av -> gamma_abs_mem cm am ->
  gamma_abs_mem (conc_mem_write cm b v) (am_set b av am).
Proof.
  intros cm b v av [| m] Hb Hm Hgv Hg b' Hb'.
  - unfold am_set. destruct (Z.leb_spec 0 b); [| lia].
    unfold am_get, conc_mem_write. simpl.
    destruct (Z.eqb_spec b b') as [-> | Hneq].
    + rewrite Z.eqb_refl. exact Hgv.
    + destruct (Z.eqb_spec b' b); [lia |].
      destruct (Z.ltb b' b); exact I.
  - unfold am_set. destruct (Z.leb_spec 0 b); [| lia].
    destruct Hm as [Hs _].
    unfold am_get, conc_mem_write.
    rewrite am_find_add by exact Hs.
    destruct (Z.eqb_spec b' b) as [-> | Hneq].
    + rewrite Z.eqb_refl. exact Hgv.
    + rewrite (proj2 (Z.eqb_neq b' b) Hneq) || rewrite (proj2 (Z.eqb_neq b b') (fun H => Hneq (eq_sym H))).
      exact (Hg b' Hb').
Qed.

(** ========================================================================= *)
(** Section 5: Access footprints over [ModelVerified.MemoryZone]              *)
(** ========================================================================= *)

Record access_fp : Type := mk_access {
  acc_read : zone;
  acc_write : zone;
}.

Definition access_bottom : access_fp :=
  mk_access z_bottom z_bottom.

Definition access_join (a1 a2 : access_fp) : access_fp :=
  mk_access (z_join (acc_read a1) (acc_read a2))
            (z_join (acc_write a1) (acc_write a2)).

Definition access_is_included (a1 a2 : access_fp) : bool :=
  z_is_included (acc_read a1) (acc_read a2) &&
  z_is_included (acc_write a1) (acc_write a2).

Definition access_filter_bases (bs : zset) (a : access_fp) : access_fp :=
  mk_access (z_filter_base (fun b => zset_memb b bs) (acc_read a))
            (z_filter_base (fun b => zset_memb b bs) (acc_write a)).

Definition access_write_bases (shared : zset) (a : access_fp) : zset :=
  match z_get_bases (acc_write a) with
  | CvalTypes.BSTop => shared
  | CvalTypes.BSFin wb => zset_inter shared wb
  end.

Definition access_touches_shared (shared : zset) (a : access_fp) : bool :=
  match z_get_bases (z_join (acc_read a) (acc_write a)) with
  | CvalTypes.BSTop => negb (zset_is_empty shared)
  | CvalTypes.BSFin ab => negb (zset_disjoint shared ab)
  end.

Definition wf_access (a : access_fp) : Prop :=
  wf_zone (acc_read a) /\ wf_zone (acc_write a).

Theorem access_bottom_wf : wf_access access_bottom.
Proof. split; apply z_bottom_wf. Qed.

Theorem access_join_wf : forall a1 a2,
  wf_access a1 -> wf_access a2 -> wf_access (access_join a1 a2).
Proof.
  intros [r1 w1] [r2 w2] [Hr1 Hw1] [Hr2 Hw2].
  split; apply z_join_wf; assumption.
Qed.

Theorem access_write_bases_wf : forall shared a,
  wf_zset shared -> wf_access a -> wf_zset (access_write_bases shared a).
Proof.
  intros shared [r w] Hsh [_ Hw]. unfold access_write_bases; simpl.
  pose proof (z_get_bases_wf w Hw) as Hbs.
  destruct (z_get_bases w) as [| wb]; [exact Hsh |].
  destruct Hbs as [Hswb _]. apply zset_inter_wf; assumption.
Qed.

Theorem access_write_bases_in : forall shared a b p,
  wf_zset shared -> wf_access a ->
  In b shared -> gamma_zone (acc_write a) b p ->
  In b (access_write_bases shared a).
Proof.
  intros shared [r w] b p Hsh [_ Hw] Hin Hz.
  unfold access_write_bases; simpl.
  pose proof (z_get_bases_wf w Hw) as Hbs.
  pose proof (z_get_bases_sound w b p Hw Hz) as Hbm.
  destruct (z_get_bases w) as [| wb]; [exact Hin |].
  destruct Hbs as [Hswb _].
  apply zset_inter_in; [exact Hsh | exact Hswb | split; assumption].
Qed.
