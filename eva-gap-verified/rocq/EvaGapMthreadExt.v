(** * EvaGapMthreadExt: Extended Concurrency, Message Queues, Interrupts,
      Pthread Join Happens-Before, Multi-Chunk Interferences, and Mthread
      Fixpoint Convergence (Area 2a).

    Extends [Mthread_core] with formal models and soundness proofs for:
    - [plugins/eva/src/engine/concurrency/{mqueue,mutex,thread,concurrency}.ml]
    - [plugins/eva/share/eva/mthread_{interrupts,pthread,queue}.c]
    - FIFO bounded/unbounded message queues
    - Nested interrupt masking & priority preemption
    - Pthread create/join/mutex & happens-before write visibility
    - Multi-offset / multi-chunk shared memory interference propagation
    - [plugins/eva/src/mthread/mt_analysis_fixpoint.ml] monotonicity,
      post-fixpoint shared-zone stability, and finite-chain convergence.

    All types are non-dependent and pure ASCII for clean OCaml extraction. *)

From Stdlib Require Import ZArith Lia Bool List.
From CvalueVerified Require Import CvalTypes IntSet CvalLattice.
From ModelVerified Require Import ModelTypes.
From EvaGapVerified Require Import EvaGapPointerMem.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: FIFO Bounded and Unbounded Message Queues (mqueue.ml)          *)
(** ========================================================================= *)

Definition mq_id : Type := Z.
Definition thread_id : Type := Z.
Definition mutex_id : Type := Z.

(** Concrete FIFO queue: [mq_cap = None] is unbounded, [Some cap] is bounded. *)
Record conc_mqueue : Type := mk_conc_mqueue {
  cmq_cap : option Z;
  cmq_items : list pmem_conc_val
}.

Definition cmq_wf (q : conc_mqueue) : Prop :=
  match cmq_cap q with
  | None => Logic.True
  | Some cap => 0 <= cap /\ Z.of_nat (length (cmq_items q)) <= cap
  end.

Definition cmq_send (v : pmem_conc_val) (q : conc_mqueue) : option conc_mqueue :=
  match cmq_cap q with
  | None => Some (mk_conc_mqueue None (cmq_items q ++ [v]))
  | Some cap =>
      if Z.of_nat (length (cmq_items q)) <? cap
      then Some (mk_conc_mqueue (Some cap) (cmq_items q ++ [v]))
      else None
  end.

Definition cmq_recv (q : conc_mqueue) : option (pmem_conc_val * conc_mqueue) :=
  match cmq_items q with
  | [] => None
  | hd :: tl => Some (hd, mk_conc_mqueue (cmq_cap q) tl)
  end.

(** Abstract message queue summary: over-approximates every queued message
    by a single [pmem_cell] plus an integer interval [amq_min_len, amq_max_len]
    (with [amq_max_len = None] for unbounded) on queue length. *)
Record abs_mqueue : Type := mk_abs_mqueue {
  amq_cap : option Z;
  amq_payload : pmem_cell;
  amq_min_len : Z;
  amq_max_len : option Z
}.

Definition wf_abs_mqueue (sc : Z) (aq : abs_mqueue) : Prop :=
  wf_pmem_cell sc (amq_payload aq) /\
  0 <= amq_min_len aq /\
  match amq_max_len aq with
  | None => Logic.True
  | Some mx => amq_min_len aq <= mx
  end.

Definition gamma_mqueue (aq : abs_mqueue) (cq : conc_mqueue) : Prop :=
  amq_cap aq = cmq_cap cq /\
  Forall (gamma_pmem_cell (amq_payload aq)) (cmq_items cq) /\
  amq_min_len aq <= Z.of_nat (length (cmq_items cq)) /\
  match amq_max_len aq with
  | None => Logic.True
  | Some mx => Z.of_nat (length (cmq_items cq)) <= mx
  end.

Definition amq_send (sc : Z) (v : pmem_cell) (aq : abs_mqueue) : abs_mqueue :=
  let payload' := pmem_cell_join sc (amq_payload aq) v in
  let mn' :=
    match amq_cap aq with
    | None => amq_min_len aq + 1
    | Some cap => Z.min cap (amq_min_len aq + 1)
    end in
  let mx' :=
    match amq_max_len aq, amq_cap aq with
    | Some mx, Some cap => Some (Z.min cap (mx + 1))
    | Some mx, None => Some (mx + 1)
    | None, Some cap => Some cap
    | None, None => None
    end in
  mk_abs_mqueue (amq_cap aq) payload' mn' mx'.

Definition amq_recv (aq : abs_mqueue) : pmem_cell * abs_mqueue :=
  let mn' := Z.max 0 (amq_min_len aq - 1) in
  let mx' :=
    match amq_max_len aq with
    | None => None
    | Some mx => Some (Z.max 0 (mx - 1))
    end in
  (amq_payload aq, mk_abs_mqueue (amq_cap aq) (amq_payload aq) mn' mx').

Theorem cmq_send_preserves_wf : forall v q q',
  cmq_wf q -> cmq_send v q = Some q' -> cmq_wf q'.
Proof.
  intros v [cap items] q' Hwf Hs. unfold cmq_send in Hs; simpl in *.
  destruct cap as [c |].
  - destruct (Z.of_nat (length items) <? c) eqn:Hlt; [| discriminate].
    inversion Hs; subst. rewrite Z.ltb_lt in Hlt.
    unfold cmq_wf; simpl. rewrite length_app; simpl. lia.
  - inversion Hs; subst. exact I.
Qed.

Theorem cmq_fifo_order : forall v1 v2 cap,
  (match cap with None => Logic.True | Some c => 2 <= c end) ->
  exists q1 q2 q3,
    cmq_send v1 (mk_conc_mqueue cap []) = Some q1 /\
    cmq_send v2 q1 = Some q2 /\
    cmq_recv q2 = Some (v1, q3) /\
    cmq_recv q3 = Some (v2, mk_conc_mqueue cap []).
Proof.
  intros v1 v2 [c |] Hc; simpl in *.
  - exists (mk_conc_mqueue (Some c) [v1]),
           (mk_conc_mqueue (Some c) [v1; v2]),
           (mk_conc_mqueue (Some c) [v2]).
    unfold cmq_send, cmq_recv; simpl.
    replace (0 <? c) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (1 <? c) with true by (symmetry; apply Z.ltb_lt; lia).
    repeat split; reflexivity.
  - unfold cmq_send, cmq_recv; simpl.
    do 3 eexists; repeat split; reflexivity.
Qed.

Theorem amq_send_wf : forall sc v aq,
  1 <= sc ->
  (match amq_cap aq with None => Logic.True | Some c => 0 <= c end) ->
  wf_pmem_cell sc v ->
  wf_abs_mqueue sc aq ->
  wf_abs_mqueue sc (amq_send sc v aq).
Proof.
  intros sc v [cap pay mn mx] Hsc Hcap Hv [Hp [Hmn Hmx]].
  unfold wf_abs_mqueue, amq_send; simpl in *.
  repeat split.
  - apply pmem_cell_join_wf; assumption.
  - destruct cap as [c |]; lia.
  - destruct cap as [c |], mx as [m |]; simpl in *; try exact I; lia.
Qed.

Theorem amq_send_sound : forall sc v cv aq cq cq',
  1 <= sc ->
  wf_pmem_cell sc v ->
  wf_abs_mqueue sc aq ->
  gamma_pmem_cell v cv ->
  gamma_mqueue aq cq ->
  cmq_send cv cq = Some cq' ->
  gamma_mqueue (amq_send sc v aq) cq'.
Proof.
  intros sc v cv [cap pay mn mx] [ccap items] cq' Hsc Hv [Hpay [Hmn Hmx]] Hgv
    [Hcap [Hfor [Hlen_lo Hlen_hi]]] Hs.
  simpl in *. subst ccap. unfold cmq_send in Hs; simpl in Hs.
  destruct cap as [c |].
  - destruct (Z.of_nat (length items) <? c) eqn:Hlt; [| discriminate].
    rewrite Z.ltb_lt in Hlt. inversion Hs; subst cq'.
    unfold gamma_mqueue, amq_send; simpl.
    repeat split.
    + apply Forall_app; split.
      * eapply Forall_impl; [| exact Hfor].
        intros x Hx. apply pmem_cell_join_sound; [exact Hsc | exact Hpay | exact Hv | left; exact Hx].
      * constructor; [| constructor].
        apply pmem_cell_join_sound; [exact Hsc | exact Hpay | exact Hv | right; exact Hgv].
    + rewrite length_app; simpl. lia.
    + destruct mx as [m |]; simpl in *; rewrite length_app; simpl; lia.
  - inversion Hs; subst cq'.
    unfold gamma_mqueue, amq_send; simpl.
    repeat split.
    + apply Forall_app; split.
      * eapply Forall_impl; [| exact Hfor].
        intros x Hx. apply pmem_cell_join_sound; [exact Hsc | exact Hpay | exact Hv | left; exact Hx].
      * constructor; [| constructor].
        apply pmem_cell_join_sound; [exact Hsc | exact Hpay | exact Hv | right; exact Hgv].
    + rewrite length_app; simpl. lia.
    + destruct mx as [m |]; simpl in *; [rewrite length_app; simpl; lia | exact I].
Qed.

Theorem amq_recv_sound : forall aq cq cv cq',
  gamma_mqueue aq cq ->
  cmq_recv cq = Some (cv, cq') ->
  gamma_pmem_cell (fst (amq_recv aq)) cv /\
  gamma_mqueue (snd (amq_recv aq)) cq'.
Proof.
  intros [cap pay mn mx] [ccap items] cv cq' [Hcap [Hfor [Hlo Hhi]]] Hr.
  simpl in *. subst ccap. unfold cmq_recv in Hr; simpl in Hr.
  destruct items as [| hd tl]; [discriminate |].
  inversion Hr; subst hd cq'. inversion Hfor; subst.
  unfold amq_recv, gamma_mqueue; simpl in *.
  repeat split; try assumption; try lia.
  destruct mx as [m |]; simpl in *; [lia | exact I].
Qed.

(** ========================================================================= *)
(** Section 2: Nested Interrupt Masking & Priority Preemption                 *)
(** ========================================================================= *)

Record irq_state : Type := mk_irq_state {
  irq_lock_level : Z;
  irq_mutex_held : bool;
  irq_cur_prio : Z
}.

Definition wf_irq_state (st : irq_state) : Prop :=
  0 <= irq_lock_level st /\
  (irq_mutex_held st = true <-> 0 < irq_lock_level st).

(** Models [__mthread_lock_interrupts] in [mthread_interrupts.c]. *)
Definition irq_lock (st : irq_state) : irq_state :=
  if irq_lock_level st =? 0 then
    mk_irq_state 1 true (irq_cur_prio st)
  else
    mk_irq_state (irq_lock_level st + 1) (irq_mutex_held st) (irq_cur_prio st).

(** Models [__mthread_unlock_interrupts] in [mthread_interrupts.c], with
    underflow guard so lock level never drops below 0. *)
Definition irq_unlock (st : irq_state) : irq_state :=
  if irq_lock_level st <=? 0 then st
  else if irq_lock_level st =? 1 then
    mk_irq_state 0 false (irq_cur_prio st)
  else
    mk_irq_state (irq_lock_level st - 1) (irq_mutex_held st) (irq_cur_prio st).

(** An interrupt handler of priority [handler_prio] can preempt current
    execution only when interrupts are unmasked and its priority strictly
    exceeds the current priority. *)
Definition irq_can_preempt (st : irq_state) (handler_prio : Z) : bool :=
  negb (irq_mutex_held st) && (irq_cur_prio st <? handler_prio).

Theorem irq_lock_wf : forall st,
  wf_irq_state st -> wf_irq_state (irq_lock st).
Proof.
  intros [lvl held prio] [Hge Hiff].
  unfold wf_irq_state, irq_lock in *; simpl in *.
  destruct (Z.eqb_spec lvl 0) as [-> | Hne]; simpl.
  - split; [lia | split; [intros _; lia | intros _; reflexivity]].
  - split; [lia |].
    assert (Hpos : 0 < lvl) by lia.
    split; [intros _; lia | intros _; apply Hiff; exact Hpos].
Qed.

Theorem irq_unlock_wf : forall st,
  wf_irq_state st -> wf_irq_state (irq_unlock st).
Proof.
  intros [lvl held prio] [Hge Hiff].
  unfold wf_irq_state, irq_unlock in *; simpl in *.
  destruct (Z.leb_spec lvl 0) as [Hle | Hgt]; simpl; [split; assumption |].
  destruct (Z.eqb_spec lvl 1) as [Heq | Hne]; simpl.
  - split; [lia | split; [discriminate | lia]].
  - split; [lia |].
    assert (Hpos : 0 < lvl) by lia.
    split; [intros _; lia | intros _; apply Hiff; exact Hpos].
Qed.

Theorem irq_lock_unlock_cancel : forall st,
  wf_irq_state st ->
  irq_unlock (irq_lock st) = st.
Proof.
  intros [lvl held prio] [Hge Hiff].
  unfold irq_lock, irq_unlock; simpl in *.
  destruct (Z.eqb_spec lvl 0) as [-> | Hne]; simpl.
  - destruct held eqn:Hh; [exfalso; pose proof (proj1 Hiff eq_refl); lia | reflexivity].
  - replace (lvl + 1 <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
    replace (lvl + 1 =? 1) with false by (symmetry; apply Z.eqb_neq; lia).
    f_equal; lia.
Qed.

Theorem irq_masked_no_preemption : forall st hprio,
  wf_irq_state st ->
  0 < irq_lock_level st ->
  irq_can_preempt st hprio = false.
Proof.
  intros st hprio [Hge Hiff] Hpos.
  unfold irq_can_preempt.
  rewrite (proj2 Hiff Hpos). reflexivity.
Qed.

Theorem irq_preempt_requires_higher_prio : forall st hprio,
  wf_irq_state st ->
  irq_can_preempt st hprio = true ->
  irq_lock_level st = 0 /\ irq_cur_prio st < hprio.
Proof.
  intros st hprio [Hge Hiff] Hpre.
  unfold irq_can_preempt in Hpre.
  rewrite andb_true_iff, negb_true_iff, Z.ltb_lt in Hpre.
  destruct Hpre as [Hheld Hlt]. split; [| exact Hlt].
  destruct (Z.eq_dec (irq_lock_level st) 0) as [Hz | Hnz]; [exact Hz |].
  exfalso. assert (Hpos : 0 < irq_lock_level st) by lia.
  rewrite (proj2 Hiff Hpos) in Hheld. discriminate.
Qed.

(** ========================================================================= *)
(** Section 3: Pthread Lifecycle, Mutexes & Join Happens-Before Soundness     *)
(** ========================================================================= *)

Inductive thread_status : Type :=
| TCreated
| TRunning
| TExited
| TJoined.

Record thread_entry : Type := mk_thread_entry {
  te_id : thread_id;
  te_parent : thread_id;
  te_status : thread_status;
  te_writes : list (CvalTypes.base_id * Z * Z * pmem_cell)
}.

(** Happens-before edges between execution events (identified by integers). *)
Inductive hb_edge : Type :=
| HBSeq (e1 e2 : Z)
| HBSpawn (parent_e child_entry_e : Z)
| HBJoin (child_exit_e join_e : Z)
| HBMutex (unlock_e lock_e : Z).

Definition hb_edge_pair (ed : hb_edge) : Z * Z :=
  match ed with
  | HBSeq a b | HBSpawn a b | HBJoin a b | HBMutex a b => (a, b)
  end.

Inductive happens_before (edges : list hb_edge) : Z -> Z -> Prop :=
| HBStep : forall ed, In ed edges ->
    happens_before edges (fst (hb_edge_pair ed)) (snd (hb_edge_pair ed))
| HBTrans : forall a b c,
    happens_before edges a b ->
    happens_before edges b c ->
    happens_before edges a c.

(** Join synchronization soundness: if every write event [w] in thread [t]
    happens-before [t]'s exit event [exit_t], and [HBJoin exit_t join_e] is in
    [edges], and [HBSeq join_e after_e] is in [edges], then every write [w]
    of [t] happens-before [after_e] in the joining thread! *)
Theorem pthread_join_hb_visibility : forall edges w exit_t join_e after_e,
  happens_before edges w exit_t ->
  In (HBJoin exit_t join_e) edges ->
  In (HBSeq join_e after_e) edges ->
  happens_before edges w after_e.
Proof.
  intros edges w exit_t join_e after_e Hw Hjoin Hseq.
  eapply HBTrans; [exact Hw |].
  eapply HBTrans.
  - apply (HBStep edges (HBJoin exit_t join_e) Hjoin).
  - apply (HBStep edges (HBSeq join_e after_e) Hseq).
Qed.

(** Joining a thread merges all of the joined thread's writes into the
    joining thread's abstract memory state. *)
Fixpoint merge_thread_writes (writes : list (CvalTypes.base_id * Z * Z * pmem_cell))
  (st : pmem_state) : pmem_state :=
  match writes with
  | [] => st
  | (b, lo, hi, c) :: rest =>
      merge_thread_writes rest (pmem_write b lo hi c st)
  end.

Theorem merge_thread_writes_wf : forall sc writes st,
  Forall (fun w => let '(b, lo, hi, c) := w in
                   0 <= b /\ lo <= hi /\ wf_pmem_cell sc c) writes ->
  wf_pmem sc st ->
  wf_pmem sc (merge_thread_writes writes st).
Proof.
  intros sc writes. induction writes as [| [[[b lo] hi] c] rest IH];
    intros st Hfor Hwf; simpl; [exact Hwf |].
  inversion Hfor as [| ? ? Hhd Hrest]; subst.
  destruct Hhd as [Hb [Hle Hc]].
  apply IH; [exact Hrest |].
  apply pmem_write_wf; assumption.
Qed.

(** Pthread mutex state modeling [mthread_pthread.c] & [mutex.ml]. *)
Record mutex_state : Type := mk_mutex_state {
  ms_owner : option thread_id;
  ms_valid : bool
}.

Definition pthread_mutex_lock_op (tid : thread_id) (m : mutex_state)
  : Z * mutex_state :=
  if negb (ms_valid m) then (22, m) (* EINVAL *)
  else
    match ms_owner m with
    | None => (0, mk_mutex_state (Some tid) true)
    | Some _ => (16, m) (* EBUSY / blocked *)
    end.

Definition pthread_mutex_unlock_op (tid : thread_id) (m : mutex_state)
  : Z * mutex_state :=
  if negb (ms_valid m) then (22, m)
  else
    match ms_owner m with
    | Some owner =>
        if owner =? tid then (0, mk_mutex_state None true)
        else (1, m) (* EPERM *)
    | None => (1, m)
    end.

Theorem pthread_mutex_mutual_exclusion : forall t1 t2 m m1,
  t1 <> t2 ->
  pthread_mutex_lock_op t1 m = (0, m1) ->
  fst (pthread_mutex_lock_op t2 m1) <> 0.
Proof.
  intros t1 t2 [own valid] m1 Hne Hlock.
  unfold pthread_mutex_lock_op in *.
  destruct valid; simpl in *; [| inversion Hlock; lia].
  destruct own; [inversion Hlock; lia |].
  inversion Hlock; subst m1. simpl. lia.
Qed.

Theorem pthread_mutex_lock_unlock_roundtrip : forall tid m m1,
  ms_valid m = true -> ms_owner m = None ->
  pthread_mutex_lock_op tid m = (0, m1) ->
  pthread_mutex_unlock_op tid m1 = (0, m).
Proof.
  intros tid [own valid] m1 Hval Hown Hlock.
  simpl in *. subst valid own.
  unfold pthread_mutex_lock_op, pthread_mutex_unlock_op in *; simpl in *.
  inversion Hlock; subst m1. simpl. rewrite Z.eqb_refl. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 4: Multi-Chunk Shared Memory Interference Propagation             *)
(** ========================================================================= *)

Record interf_chunk : Type := mk_interf_chunk {
  ic_thread : thread_id;
  ic_locks : list mutex_id;
  ic_base : CvalTypes.base_id;
  ic_lo : Z;
  ic_hi : Z;
  ic_cell : pmem_cell
}.

Definition locks_disjoint (l1 l2 : list mutex_id) : bool :=
  forallb (fun m => negb (existsb (Z.eqb m) l2)) l1.

Definition chunk_overlaps (b : CvalTypes.base_id) (ofs : Z) (ic : interf_chunk)
  : bool :=
  (ic_base ic =? b) && (ic_lo ic <=? ofs) && (ofs <=? ic_hi ic).

Definition chunk_may_interfere (reader : thread_id) (reader_locks : list mutex_id)
  (b : CvalTypes.base_id) (ofs : Z) (ic : interf_chunk) : bool :=
  negb (ic_thread ic =? reader) &&
  locks_disjoint reader_locks (ic_locks ic) &&
  chunk_overlaps b ofs ic.

(** Join all interfering multi-chunk concurrent writes into a local read cell. *)
Fixpoint apply_interferences_multi (sc : Z) (reader : thread_id)
  (reader_locks : list mutex_id) (b : CvalTypes.base_id) (ofs : Z)
  (chunks : list interf_chunk) (local_cell : pmem_cell) : pmem_cell :=
  match chunks with
  | [] => local_cell
  | ic :: rest =>
      let acc := apply_interferences_multi sc reader reader_locks b ofs rest local_cell in
      if chunk_may_interfere reader reader_locks b ofs ic
      then pmem_cell_join sc (ic_cell ic) acc
      else acc
  end.

Lemma locks_disjoint_sound : forall l1 l2,
  locks_disjoint l1 l2 = true <-> (forall m, In m l1 -> ~ In m l2).
Proof.
  intros l1 l2. unfold locks_disjoint.
  rewrite forallb_forall. split.
  - intros H m Hm1 Hm2. specialize (H m Hm1).
    rewrite negb_true_iff in H.
    assert (Hex : existsb (Z.eqb m) l2 = true).
    { apply existsb_exists. exists m. split; [exact Hm2 | apply Z.eqb_refl]. }
    congruence.
  - intros H m Hm1. rewrite negb_true_iff.
    destruct (existsb (Z.eqb m) l2) eqn:Hex; [| reflexivity].
    apply existsb_exists in Hex. destruct Hex as [m' [Hm2 Heq]].
    apply Z.eqb_eq in Heq. subst m'. exfalso. exact (H m Hm1 Hm2).
Qed.

Theorem apply_interferences_multi_wf : forall sc reader rl b ofs chunks loc,
  1 <= sc ->
  Forall (fun ic => wf_pmem_cell sc (ic_cell ic)) chunks ->
  wf_pmem_cell sc loc ->
  wf_pmem_cell sc (apply_interferences_multi sc reader rl b ofs chunks loc).
Proof.
  intros sc reader rl b ofs chunks loc Hsc Hfor Hloc.
  induction chunks as [| ic rest IH]; simpl; [exact Hloc |].
  inversion Hfor as [| ? ? Hic Hrest]; subst.
  destruct (chunk_may_interfere reader rl b ofs ic).
  - apply pmem_cell_join_wf; [exact Hsc | exact Hic | apply IH; exact Hrest].
  - apply IH; exact Hrest.
Qed.

Theorem apply_interferences_multi_preserves_local : forall sc reader rl b ofs chunks loc v,
  1 <= sc ->
  Forall (fun ic => wf_pmem_cell sc (ic_cell ic)) chunks ->
  wf_pmem_cell sc loc ->
  gamma_pmem_cell loc v ->
  gamma_pmem_cell (apply_interferences_multi sc reader rl b ofs chunks loc) v.
Proof.
  intros sc reader rl b ofs chunks loc v Hsc Hfor Hloc Hg.
  induction chunks as [| ic rest IH]; simpl; [exact Hg |].
  inversion Hfor as [| ? ? Hic Hrest]; subst.
  destruct (chunk_may_interfere reader rl b ofs ic).
  - apply pmem_cell_join_sound;
      [exact Hsc | exact Hic | apply apply_interferences_multi_wf; assumption |
       right; apply IH; exact Hrest].
  - apply IH; exact Hrest.
Qed.

Theorem apply_interferences_multi_captures_write :
  forall sc reader rl b ofs chunks loc ic v,
  1 <= sc ->
  Forall (fun c => wf_pmem_cell sc (ic_cell c)) chunks ->
  wf_pmem_cell sc loc ->
  In ic chunks ->
  ic_thread ic <> reader ->
  (forall m, In m rl -> ~ In m (ic_locks ic)) ->
  ic_base ic = b -> ic_lo ic <= ofs <= ic_hi ic ->
  gamma_pmem_cell (ic_cell ic) v ->
  gamma_pmem_cell (apply_interferences_multi sc reader rl b ofs chunks loc) v.
Proof.
  intros sc reader rl b ofs chunks loc ic v Hsc Hfor Hloc Hin Hne Hdisj Hbase Hofs Hg.
  induction chunks as [| ic' rest IH]; simpl in *; [contradiction |].
  inversion Hfor as [| ? ? Hic' Hrest]; subst.
  destruct Hin as [Heq | Hin'].
  - subst ic'.
    assert (Hmay : chunk_may_interfere reader rl (ic_base ic) ofs ic = true).
    { unfold chunk_may_interfere, chunk_overlaps.
      repeat rewrite andb_true_iff. repeat split.
      - rewrite negb_true_iff, Z.eqb_neq. exact Hne.
      - apply locks_disjoint_sound. exact Hdisj.
      - apply Z.eqb_refl.
      - apply Z.leb_le. lia.
      - apply Z.leb_le. lia. }
    rewrite Hmay.
    apply pmem_cell_join_sound;
      [exact Hsc | exact Hic' | apply apply_interferences_multi_wf; assumption | left; exact Hg].
  - destruct (chunk_may_interfere reader rl (ic_base ic) ofs ic').
    + apply pmem_cell_join_sound;
        [exact Hsc | exact Hic' | apply apply_interferences_multi_wf; assumption |
         right; apply IH; assumption].
    + apply IH; assumption.
Qed.

(** ========================================================================= *)
(** Section 5: Mthread Fixpoint Monotonicity & Shared-Zone Convergence        *)
(** ========================================================================= *)

(** Abstract state of [mt_analysis_fixpoint.ml]:
    - [fp_shared_bases]: sorted set of shared memory base identifiers
    - [fp_threads]: sorted set of spawned/active thread identifiers
    - [fp_msg_queues]: sorted set of queues with newly received messages. *)
Record mt_fp_state : Type := mk_mt_fp_state {
  fp_shared_bases : CvalTypes.int_set;
  fp_threads : CvalTypes.int_set;
  fp_msg_queues : CvalTypes.int_set
}.

Definition wf_mt_fp (st : mt_fp_state) : Prop :=
  CvalTypes.sorted_strict (fp_shared_bases st) /\
  CvalTypes.sorted_strict (fp_threads st) /\
  CvalTypes.sorted_strict (fp_msg_queues st).

Definition mt_fp_le (s1 s2 : mt_fp_state) : Prop :=
  (forall b, In b (fp_shared_bases s1) -> In b (fp_shared_bases s2)) /\
  (forall t, In t (fp_threads s1) -> In t (fp_threads s2)) /\
  (forall q, In q (fp_msg_queues s1) -> In q (fp_msg_queues s2)).

Definition mt_fp_leb (s1 s2 : mt_fp_state) : bool :=
  IntSet.is_subset (fp_shared_bases s1) (fp_shared_bases s2) &&
  IntSet.is_subset (fp_threads s1) (fp_threads s2) &&
  IntSet.is_subset (fp_msg_queues s1) (fp_msg_queues s2).

Definition mt_fp_join (s1 s2 : mt_fp_state) : mt_fp_state :=
  mk_mt_fp_state
    (IntSet.is_union (fp_shared_bases s1) (fp_shared_bases s2))
    (IntSet.is_union (fp_threads s1) (fp_threads s2))
    (IntSet.is_union (fp_msg_queues s1) (fp_msg_queues s2)).

(** One monotone fixpoint iteration step: joins newly discovered shared bases,
    threads, and queues into the accumulated state. *)
Definition mt_fp_step (discover : mt_fp_state -> mt_fp_state)
  (st : mt_fp_state) : mt_fp_state :=
  mt_fp_join st (discover st).

Fixpoint mt_fp_iter (discover : mt_fp_state -> mt_fp_state)
  (fuel : nat) (st : mt_fp_state) : mt_fp_state :=
  match fuel with
  | O => st
  | S fuel' =>
      let next := mt_fp_step discover st in
      if mt_fp_leb next st then st
      else mt_fp_iter discover fuel' next
  end.

Theorem mt_fp_leb_iff : forall s1 s2,
  wf_mt_fp s1 -> wf_mt_fp s2 ->
  mt_fp_leb s1 s2 = true <-> mt_fp_le s1 s2.
Proof.
  intros s1 s2 [Hs1 [Ht1 Hq1]] [Hs2 [Ht2 Hq2]].
  unfold mt_fp_leb, mt_fp_le.
  repeat rewrite andb_true_iff.
  rewrite IntSet.is_subset_iff by assumption.
  rewrite IntSet.is_subset_iff by assumption.
  rewrite IntSet.is_subset_iff by assumption.
  unfold CvalTypes.gamma_int_set. tauto.
Qed.

Theorem mt_fp_join_wf : forall s1 s2,
  wf_mt_fp s1 -> wf_mt_fp s2 -> wf_mt_fp (mt_fp_join s1 s2).
Proof.
  intros s1 s2 [Hs1 [Ht1 Hq1]] [Hs2 [Ht2 Hq2]].
  unfold wf_mt_fp, mt_fp_join; simpl.
  repeat split; apply IntSet.is_union_sorted; assumption.
Qed.

Theorem mt_fp_step_extensive : forall discover st,
  mt_fp_le st (mt_fp_step discover st).
Proof.
  intros discover st. unfold mt_fp_le, mt_fp_step, mt_fp_join; simpl.
  repeat split; intros x Hin; apply IntSet.is_union_sound; left; exact Hin.
Qed.

Theorem mt_fp_step_captures_discovered : forall discover st,
  mt_fp_le (discover st) (mt_fp_step discover st).
Proof.
  intros discover st. unfold mt_fp_le, mt_fp_step, mt_fp_join; simpl.
  repeat split; intros x Hin; apply IntSet.is_union_sound; right; exact Hin.
Qed.

Theorem mt_fp_le_trans : forall s1 s2 s3,
  mt_fp_le s1 s2 -> mt_fp_le s2 s3 -> mt_fp_le s1 s3.
Proof.
  intros s1 s2 s3 [Ha1 [Hb1 Hc1]] [Ha2 [Hb2 Hc2]].
  repeat split; auto.
Qed.

Theorem mt_fp_iter_extensive : forall discover fuel st,
  mt_fp_le st (mt_fp_iter discover fuel st).
Proof.
  intros discover fuel. induction fuel as [| n IH]; intros st; simpl.
  - repeat split; auto.
  - destruct (mt_fp_leb (mt_fp_step discover st) st).
    + repeat split; auto.
    + eapply mt_fp_le_trans; [apply mt_fp_step_extensive | apply IH].
Qed.

(** Cardinality measure on [mt_fp_state]: total elements across the three sets. *)
Definition mt_fp_card (st : mt_fp_state) : nat :=
  (length (fp_shared_bases st) + length (fp_threads st) + length (fp_msg_queues st))%nat.

Lemma sorted_subset_length_le : forall l1 l2,
  CvalTypes.sorted_strict l1 -> CvalTypes.sorted_strict l2 ->
  (forall x, In x l1 -> In x l2) ->
  (length l1 <= length l2)%nat.
Proof.
  intros l1 l2 Hs1 Hs2 Hsub.
  apply NoDup_incl_length.
  - apply CvalTypes.sorted_strict_NoDup. exact Hs1.
  - exact Hsub.
Qed.

(** Constructive finite-universe convergence without classical axioms:
    if [s1 <= s2] and [mt_fp_leb s2 s1 = false], then [mt_fp_card s1 < mt_fp_card s2]. *)
Lemma list_exists_not_in_dec : forall (l1 l2 : list Z),
  (forall x, In x l1 -> In x l2) \/ (exists x, In x l1 /\ ~ In x l2).
Proof.
  induction l1 as [| a r IH]; intros l2.
  - left. intros x [].
  - destruct (in_dec Z.eq_dec a l2) as [Ha | Hna].
    + destruct (IH l2) as [Hall | [x [Hx Hnx]]].
      * left. intros x [<- | Hr]; [exact Ha | apply Hall; exact Hr].
      * right. exists x. split; [right; exact Hx | exact Hnx].
    + right. exists a. split; [left; reflexivity | exact Hna].
Qed.

Lemma nodup_strict_incl_length : forall (l1 l2 : list Z),
  NoDup l1 ->
  (forall x, In x l1 -> In x l2) ->
  (exists y, In y l2 /\ ~ In y l1) ->
  (length l1 < length l2)%nat.
Proof.
  intros l1 l2 Hnd Hsub [y [Hy Hny]].
  assert (Hnd' : NoDup (y :: l1)) by (constructor; assumption).
  assert (Hincl : incl (y :: l1) l2).
  { intros z [<- | Hz]; [exact Hy | apply Hsub; exact Hz]. }
  pose proof (NoDup_incl_length Hnd' Hincl) as Hlen.
  simpl in Hlen. lia.
Qed.

Lemma mt_fp_strict_card_increase : forall s1 s2,
  wf_mt_fp s1 -> wf_mt_fp s2 ->
  mt_fp_le s1 s2 ->
  mt_fp_leb s2 s1 = false ->
  (mt_fp_card s1 < mt_fp_card s2)%nat.
Proof.
  intros s1 s2 Hw1 Hw2 [Ha [Hb Hc]] Hnf.
  destruct Hw1 as [Hs1 [Ht1 Hq1]], Hw2 as [Hs2 [Ht2 Hq2]].
  assert (Hla : (length (fp_shared_bases s1) <= length (fp_shared_bases s2))%nat)
    by (apply sorted_subset_length_le; assumption).
  assert (Hlb : (length (fp_threads s1) <= length (fp_threads s2))%nat)
    by (apply sorted_subset_length_le; assumption).
  assert (Hlc : (length (fp_msg_queues s1) <= length (fp_msg_queues s2))%nat)
    by (apply sorted_subset_length_le; assumption).
  unfold mt_fp_card.
  destruct (list_exists_not_in_dec (fp_shared_bases s2) (fp_shared_bases s1)) as [Hsa | Hnsa].
  - destruct (list_exists_not_in_dec (fp_threads s2) (fp_threads s1)) as [Hsb | Hnsb].
    + destruct (list_exists_not_in_dec (fp_msg_queues s2) (fp_msg_queues s1)) as [Hsc | Hnsc].
      * exfalso.
        assert (Hle21 : mt_fp_le s2 s1) by (repeat split; assumption).
        assert (Htrue : mt_fp_leb s2 s1 = true).
        { apply mt_fp_leb_iff; repeat split; assumption. }
        congruence.
      * assert (Hlt : (length (fp_msg_queues s1) < length (fp_msg_queues s2))%nat).
        { apply nodup_strict_incl_length; [apply CvalTypes.sorted_strict_NoDup; exact Hq1 | exact Hc | exact Hnsc]. }
        lia.
    + assert (Hlt : (length (fp_threads s1) < length (fp_threads s2))%nat).
      { apply nodup_strict_incl_length; [apply CvalTypes.sorted_strict_NoDup; exact Ht1 | exact Hb | exact Hnsb]. }
      lia.
  - assert (Hlt : (length (fp_shared_bases s1) < length (fp_shared_bases s2))%nat).
    { apply nodup_strict_incl_length; [apply CvalTypes.sorted_strict_NoDup; exact Hs1 | exact Ha | exact Hnsa]. }
    lia.
Qed.

(** Finite-bound convergence theorem: if every reachable state has cardinality
    at most [cap], then [mt_fp_iter] reaches a post-fixpoint (shared-zone
    stability: [discover res <= res]) within [S (cap - mt_fp_card st)] steps! *)
Theorem mt_fp_iter_converges : forall discover cap fuel st,
  (forall s, wf_mt_fp s -> wf_mt_fp (discover s)) ->
  (forall s, wf_mt_fp s -> (mt_fp_card (mt_fp_step discover s) <= cap)%nat) ->
  wf_mt_fp st ->
  (cap - mt_fp_card st < fuel)%nat ->
  let res := mt_fp_iter discover fuel st in
  wf_mt_fp res /\ mt_fp_le (discover res) res.
Proof.
  intros discover cap fuel.
  induction fuel as [| fuel' IH]; intros st Hwf_d Hcap Hwf Hfuel; [lia |].
  simpl.
  destruct (mt_fp_leb (mt_fp_step discover st) st) eqn:Hleb.
  - split; [exact Hwf |].
    assert (Hwf_step : wf_mt_fp (mt_fp_step discover st)).
    { unfold mt_fp_step. apply mt_fp_join_wf; [exact Hwf | apply Hwf_d; exact Hwf]. }
    apply mt_fp_leb_iff in Hleb; [| exact Hwf_step | exact Hwf].
    eapply mt_fp_le_trans; [apply mt_fp_step_captures_discovered | exact Hleb].
  - assert (Hwf_step : wf_mt_fp (mt_fp_step discover st)).
    { unfold mt_fp_step. apply mt_fp_join_wf; [exact Hwf | apply Hwf_d; exact Hwf]. }
    assert (Hlt : (mt_fp_card st < mt_fp_card (mt_fp_step discover st))%nat).
    { apply mt_fp_strict_card_increase;
        [exact Hwf | exact Hwf_step | apply mt_fp_step_extensive | exact Hleb]. }
    pose proof (Hcap st Hwf) as Hbound.
    apply IH; [exact Hwf_d | exact Hcap | exact Hwf_step | lia].
Qed.

(** ========================================================================= *)
(** Section 5b: EG-5 (#434) Mthread Pthreads Trylock and Join Models          *)
(** ========================================================================= *)

(** Buggy upstream [mthread_pthread.c:50-53]: calls blocking lock and only
    returns [0] or [EINVAL = 22], never [EBUSY = 16] on contention. *)
Definition buggy_pthread_mutex_trylock (m : mutex_state) : list Z :=
  if negb (ms_valid m) then [22]
  else [0].

(** Fixed [pthread_mutex_trylock]: returns [EINVAL = 22] if invalid,
    [EBUSY = 16] if held (or under concurrent contention), and [0] if acquired. *)
Definition fixed_pthread_mutex_trylock (concurrent : bool) (m : mutex_state)
  : list Z :=
  if negb (ms_valid m) then [22]
  else
    match ms_owner m with
    | Some _ => [16]
    | None => if concurrent then [0; 16] else [0]
    end.

(** Buggy upstream [mthread_pthread.c:66-72]: overwrites [*thread_return]
    with [int NON_DET_JOIN], destroying base pointers returned by thread. *)
Definition buggy_pthread_join_ret (_ret_val : CvalTypes.cval)
  (non_det_int : CvalTypes.cval) : CvalTypes.cval :=
  non_det_int.

(** Fixed [pthread_join]: preserves the joined thread's full [Cvalue.V]
    return value (including base pointers). *)
Definition fixed_pthread_join_ret (ret_val : CvalTypes.cval) : CvalTypes.cval :=
  ret_val.

Theorem fixed_pthread_trylock_ebusy_reachable : forall m,
  ms_valid m = true ->
  (ms_owner m <> None \/ True) ->
  (ms_owner m <> None -> In 16 (fixed_pthread_mutex_trylock false m)) /\
  In 16 (fixed_pthread_mutex_trylock true m).
Proof.
  intros [own valid] Hval _. simpl in *. subst valid.
  unfold fixed_pthread_mutex_trylock; simpl.
  destruct own as [tid |]; simpl.
  - split; [intros _; left; reflexivity | left; reflexivity].
  - split; [intros H; exfalso; apply H; reflexivity | right; left; reflexivity].
Qed.

Theorem fixed_pthread_join_ret_preserves_ptr : forall ret_val b ofs,
  CvalTypes.gamma_cval ret_val (CvalTypes.CCPtr b ofs) ->
  CvalTypes.gamma_cval (fixed_pthread_join_ret ret_val) (CvalTypes.CCPtr b ofs).
Proof.
  intros ret_val b ofs H. exact H.
Qed.

(** ========================================================================= *)
(** Section 6: Clean API Exports for EvaGapApi.v                              *)
(** ========================================================================= *)

Definition api_amq_send (sc : Z) (v : pmem_cell) (aq : abs_mqueue) : abs_mqueue :=
  amq_send sc v aq.

Definition api_amq_recv (aq : abs_mqueue) : pmem_cell * abs_mqueue :=
  amq_recv aq.

Definition api_irq_lock (st : irq_state) : irq_state := irq_lock st.
Definition api_irq_unlock (st : irq_state) : irq_state := irq_unlock st.
Definition api_irq_can_preempt (st : irq_state) (hprio : Z) : bool :=
  irq_can_preempt st hprio.

Definition api_pthread_mutex_lock (tid : thread_id) (m : mutex_state) : Z * mutex_state :=
  pthread_mutex_lock_op tid m.

Definition api_pthread_mutex_unlock (tid : thread_id) (m : mutex_state) : Z * mutex_state :=
  pthread_mutex_unlock_op tid m.

Definition api_pthread_mutex_trylock (concurrent : bool) (m : mutex_state) : list Z :=
  fixed_pthread_mutex_trylock concurrent m.

Definition api_pthread_join_ret (ret_val : CvalTypes.cval) : CvalTypes.cval :=
  fixed_pthread_join_ret ret_val.

Definition api_apply_interferences_multi (sc : Z) (reader : thread_id)
  (rl : list mutex_id) (b : CvalTypes.base_id) (ofs : Z)
  (chunks : list interf_chunk) (loc : pmem_cell) : pmem_cell :=
  apply_interferences_multi sc reader rl b ofs chunks loc.

Definition api_mt_fp_join (s1 s2 : mt_fp_state) : mt_fp_state := mt_fp_join s1 s2.
Definition api_mt_fp_leb (s1 s2 : mt_fp_state) : bool := mt_fp_leb s1 s2.
