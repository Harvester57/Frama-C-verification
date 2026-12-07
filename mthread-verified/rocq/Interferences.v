(** * Interferences: verified concurrent write-interference maps and injection.

    Formalizes Frama-C 34.0~beta Eva's concurrency interference engine
    ([engine/concurrency/interferences.ml], [mthread/mt_interferences.ml],
    [mthread/mt_shared_vars.ml]):
    - Per-write [interference] records pairing abstract memory, must-lockset,
      and [ModelVerified.MemoryZone] access footprints;
    - Sound [interf_is_included] checking state, write-access footprint, and
      must-lockset inclusion (fixing #98);
    - [by_pos_add_and_widen] widening loop with delay/period counters;
    - Multiplicity-aware [can_thread_interfere] allowing self-interference for
      [MReplicated] threads (fixing #97);
    - Lockset-filtered [applicable_interferences], [inject_interferences],
      [inject_after_change] (retaining non-global shared bases, fixing #100),
      and [inject_after_unlock] (injecting into all domains on unlock,
      fixing #101);
    - Unconditional read-write + write-write shared-base discovery (fixing #99). *)

From Stdlib Require Import ZArith List Bool Lia.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.
From MthreadVerified Require Import MthreadTypes LocksetDomain.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Interference records and lattice operations                    *)
(** ========================================================================= *)

Record interference : Type := mk_interf {
  if_mem : abs_mem;
  if_locks : zset;
  if_access : access_fp;
}.

Definition wf_interf (i : interference) : Prop :=
  wf_abs_mem (if_mem i) /\ wf_zset (if_locks i) /\ wf_access (if_access i).

(** Verified inclusion test ([interferences.ml:42-43] fixed for #98):
    checks state inclusion, write-access footprint inclusion, AND reverse
    must-lockset inclusion (fewer guaranteed locks = more permissive). *)
Definition interf_is_included (l r : interference) : bool :=
  am_is_included (if_mem l) (if_mem r) &&
  z_is_included (acc_write (if_access l)) (acc_write (if_access r)) &&
  zset_subset (if_locks r) (if_locks l).

Definition interf_join (l r : interference) : interference :=
  mk_interf
    (am_join (if_mem l) (if_mem r))
    (zset_inter (if_locks l) (if_locks r))
    (access_join (if_access l) (if_access r)).

Definition interf_widen (cap : nat) (l r : interference) : interference :=
  mk_interf
    (am_widen cap (if_mem l) (if_mem r))
    (zset_inter (if_locks l) (if_locks r))
    (access_join (if_access l) (if_access r)).

Theorem interf_join_wf : forall l r,
  wf_interf l -> wf_interf r -> wf_interf (interf_join l r).
Proof.
  intros [ml ll al] [mr lr ar] [Hml [Hll Hal]] [Hmr [Hlr Har]].
  split; [| split].
  - apply am_join_wf; assumption.
  - apply zset_inter_wf; assumption.
  - apply access_join_wf; assumption.
Qed.

Theorem interf_widen_wf : forall cap l r,
  wf_interf l -> wf_interf r -> wf_interf (interf_widen cap l r).
Proof.
  intros cap [ml ll al] [mr lr ar] [Hml [Hll Hal]] [Hmr [Hlr Har]].
  split; [| split].
  - apply am_widen_wf; assumption.
  - apply zset_inter_wf; assumption.
  - apply access_join_wf; assumption.
Qed.

(** An interference [i] covers a concrete write of value [v] to base [b] at bit
    offset [p] performed by instance [inst] under concrete mutex state [cme]. *)
Definition interf_covers_write (cme : conc_mutex_env) (inst : inst_id)
  (b : base_id) (p : Z) (v : Z) (i : interference) : Prop :=
  0 <= b /\
  gamma_aval v (am_get b (if_mem i)) /\
  gamma_zone (acc_write (if_access i)) b p /\
  (forall m, In m (if_locks i) -> cme_held_by cme inst m = true).

Theorem interf_is_included_sound : forall cme inst b p v l r,
  wf_interf l -> wf_interf r ->
  interf_is_included l r = true ->
  interf_covers_write cme inst b p v l ->
  interf_covers_write cme inst b p v r.
Proof.
  intros cme inst b p v [ml ll al] [mr lr ar]
    [Hml [Hll [_ Halw]]] [Hmr [Hlr [_ Harw]]] Hinc [Hb [Hgv [Hz Hlk]]].
  unfold interf_is_included in Hinc; simpl in Hinc.
  apply andb_true_iff in Hinc. destruct Hinc as [H12 H3].
  apply andb_true_iff in H12. destruct H12 as [H1 H2].
  unfold interf_covers_write; simpl. repeat split; [exact Hb | | |].
  - destruct mr as [| m2]; [exact I |].
    simpl in Hmr. destruct Hmr as [Hs2 _].
    unfold am_get. destruct (am_find b m2) as [v2 |] eqn:E2; [| exact I].
    destruct ml as [| m1]; simpl in H1.
    + rewrite forallb_forall in H1.
      apply (am_find_In aval b v2 m2 Hs2) in E2.
      pose proof (H1 (b, v2) E2) as Hbi. simpl in Hbi.
      apply (aval_is_included_sound v ATop v2 Hbi). exact I.
    + rewrite forallb_forall in H1.
      apply (am_find_In aval b v2 m2 Hs2) in E2.
      pose proof (H1 (b, v2) E2) as Hbi. simpl in Hbi.
      apply (aval_is_included_sound v _ v2 Hbi). exact Hgv.
  - exact (z_is_included_sound (acc_write al) (acc_write ar) Halw Harw H2 b p Hz).
  - intros m Hin. apply Hlk. exact (proj1 (zset_subset_spec lr ll) H3 m Hin).
Qed.

Theorem interf_join_covers_l : forall cme inst b p v l r,
  wf_interf l -> wf_interf r ->
  interf_covers_write cme inst b p v l ->
  interf_covers_write cme inst b p v (interf_join l r).
Proof.
  intros cme inst b p v [ml ll al] [mr lr ar]
    [Hml [Hll [_ Halw]]] [Hmr [Hlr [_ Harw]]] [Hb [Hgv [Hz Hlk]]].
  unfold interf_covers_write, interf_join; simpl. repeat split; [exact Hb | | |].
  - destruct ml as [| m1]; destruct mr as [| m2]; simpl in *; try exact I.
    destruct Hml as [Hs1 Ha1]. destruct Hmr as [Hs2 Ha2].
    rewrite am_find_merge by assumption.
    destruct (am_find b m1) as [v1 |] eqn:E1;
    destruct (am_find b m2) as [v2 |] eqn:E2; simpl; try exact I.
    rewrite Forall_forall in Ha1, Ha2.
    assert (Hw1 : wf_aval v1) by exact (proj2 (Ha1 (b, v1) (proj1 (am_find_In aval b v1 m1 Hs1) E1))).
    assert (Hw2 : wf_aval v2) by exact (proj2 (Ha2 (b, v2) (proj1 (am_find_In aval b v2 m2 Hs2) E2))).
    pose proof (aval_join_sound_l v v1 v2 Hw1 Hw2 Hgv) as Hj.
    destruct (aval_join v1 v2) as [| ls]; [exact I | exact Hj].
  - apply z_join_sound; [exact Halw | exact Harw | left; exact Hz].
  - intros m Hin. apply zset_inter_in in Hin; auto. destruct Hin as [Hl _].
    exact (Hlk m Hl).
Qed.

Theorem interf_join_covers_r : forall cme inst b p v l r,
  wf_interf l -> wf_interf r ->
  interf_covers_write cme inst b p v r ->
  interf_covers_write cme inst b p v (interf_join l r).
Proof.
  intros cme inst b p v [ml ll al] [mr lr ar]
    [Hml [Hll [_ Halw]]] [Hmr [Hlr [_ Harw]]] [Hb [Hgv [Hz Hlk]]].
  unfold interf_covers_write, interf_join; simpl. repeat split; [exact Hb | | |].
  - destruct ml as [| m1]; destruct mr as [| m2]; simpl in *; try exact I.
    destruct Hml as [Hs1 Ha1]. destruct Hmr as [Hs2 Ha2].
    rewrite am_find_merge by assumption.
    destruct (am_find b m1) as [v1 |] eqn:E1;
    destruct (am_find b m2) as [v2 |] eqn:E2; simpl; try exact I.
    rewrite Forall_forall in Ha1, Ha2.
    assert (Hw1 : wf_aval v1) by exact (proj2 (Ha1 (b, v1) (proj1 (am_find_In aval b v1 m1 Hs1) E1))).
    assert (Hw2 : wf_aval v2) by exact (proj2 (Ha2 (b, v2) (proj1 (am_find_In aval b v2 m2 Hs2) E2))).
    pose proof (aval_join_sound_r v v1 v2 Hw1 Hw2 Hgv) as Hj.
    destruct (aval_join v1 v2) as [| ls]; [exact I | exact Hj].
  - apply z_join_sound; [exact Halw | exact Harw | right; exact Hz].
  - intros m Hin. apply zset_inter_in in Hin; auto. destruct Hin as [_ Hr].
    exact (Hlk m Hr).
Qed.

Theorem interf_widen_covers_l : forall cap cme inst b p v l r,
  wf_interf l -> wf_interf r ->
  interf_covers_write cme inst b p v l ->
  interf_covers_write cme inst b p v (interf_widen cap l r).
Proof.
  intros cap cme inst b p v [ml ll al] [mr lr ar]
    [Hml [Hll [_ Halw]]] [Hmr [Hlr [_ Harw]]] [Hb [Hgv [Hz Hlk]]].
  unfold interf_covers_write, interf_widen; simpl. repeat split; [exact Hb | | |].
  - destruct ml as [| m1]; destruct mr as [| m2]; simpl in *; try exact I.
    destruct Hml as [Hs1 Ha1]. destruct Hmr as [Hs2 Ha2].
    rewrite am_find_merge by assumption.
    destruct (am_find b m1) as [v1 |] eqn:E1;
    destruct (am_find b m2) as [v2 |] eqn:E2; simpl; try exact I.
    rewrite Forall_forall in Ha1, Ha2.
    assert (Hw1 : wf_aval v1) by exact (proj2 (Ha1 (b, v1) (proj1 (am_find_In aval b v1 m1 Hs1) E1))).
    assert (Hw2 : wf_aval v2) by exact (proj2 (Ha2 (b, v2) (proj1 (am_find_In aval b v2 m2 Hs2) E2))).
    pose proof (aval_widen_sound_l cap v v1 v2 Hw1 Hw2 Hgv) as Hw.
    destruct (aval_widen cap v1 v2) as [| ls]; [exact I | exact Hw].
  - apply z_join_sound; [exact Halw | exact Harw | left; exact Hz].
  - intros m Hin. apply zset_inter_in in Hin; auto. destruct Hin as [Hl _].
    exact (Hlk m Hl).
Qed.

Theorem interf_widen_covers_r : forall cap cme inst b p v l r,
  wf_interf l -> wf_interf r ->
  interf_covers_write cme inst b p v r ->
  interf_covers_write cme inst b p v (interf_widen cap l r).
Proof.
  intros cap cme inst b p v [ml ll al] [mr lr ar]
    [Hml [Hll [_ Halw]]] [Hmr [Hlr [_ Harw]]] [Hb [Hgv [Hz Hlk]]].
  unfold interf_covers_write, interf_widen; simpl. repeat split; [exact Hb | | |].
  - destruct ml as [| m1]; destruct mr as [| m2]; simpl in *; try exact I.
    destruct Hml as [Hs1 Ha1]. destruct Hmr as [Hs2 Ha2].
    rewrite am_find_merge by assumption.
    destruct (am_find b m1) as [v1 |] eqn:E1;
    destruct (am_find b m2) as [v2 |] eqn:E2; simpl; try exact I.
    rewrite Forall_forall in Ha1, Ha2.
    assert (Hw1 : wf_aval v1) by exact (proj2 (Ha1 (b, v1) (proj1 (am_find_In aval b v1 m1 Hs1) E1))).
    assert (Hw2 : wf_aval v2) by exact (proj2 (Ha2 (b, v2) (proj1 (am_find_In aval b v2 m2 Hs2) E2))).
    pose proof (aval_widen_sound_r cap v v1 v2 Hw1 Hw2 Hgv) as Hw.
    destruct (aval_widen cap v1 v2) as [| ls]; [exact I | exact Hw].
  - apply z_join_sound; [exact Halw | exact Harw | right; exact Hz].
  - intros m Hin. apply zset_inter_in in Hin; auto. destruct Hin as [_ Hr].
    exact (Hlk m Hr).
Qed.

(** ========================================================================= *)
(** Section 2: ByPosition map and add_and_widen ([interferences.ml:105-167])  *)
(** ========================================================================= *)

Record pos_entry : Type := mk_pos_entry {
  pe_interf : interference;
  pe_counter : nat;
}.

Definition by_pos_map : Type := list (pos_id * pos_entry).

Definition wf_by_pos (m : by_pos_map) : Prop :=
  sorted_keys m /\ Forall (fun kv => wf_interf (pe_interf (snd kv))) m.

Definition by_pos_add_and_widen (delay period cap : nat) (pos : pos_id)
  (i : interference) (m : by_pos_map) : by_pos_map :=
  match am_find pos m with
  | None => am_add pos (mk_pos_entry i delay) m
  | Some prev =>
      if interf_is_included i (pe_interf prev) then m
      else
        let joined := interf_join (pe_interf prev) i in
        match pe_counter prev with
        | S c => am_add pos (mk_pos_entry joined c) m
        | O => am_add pos (mk_pos_entry (interf_widen cap (pe_interf prev) joined) period) m
        end
  end.

Theorem by_pos_add_and_widen_wf : forall delay period cap pos i m,
  wf_interf i -> wf_by_pos m ->
  wf_by_pos (by_pos_add_and_widen delay period cap pos i m).
Proof.
  intros delay period cap pos i m Hi [Hs Ha].
  unfold by_pos_add_and_widen.
  destruct (am_find pos m) as [[pi pc] |] eqn:Ef; simpl.
  - assert (Hpi : wf_interf pi).
    { rewrite Forall_forall in Ha.
      exact (Ha (pos, mk_pos_entry pi pc) (proj1 (am_find_In pos_entry pos _ m Hs) Ef)). }
    destruct (interf_is_included i pi); [split; [exact Hs | exact Ha] |].
    destruct pc as [| c].
    + split; [apply am_add_sorted; exact Hs |].
      apply (am_forall_find pos_entry (fun _ e => wf_interf (pe_interf e)) _ (am_add_sorted pos_entry pos _ m Hs)).
      intros k e Hk. rewrite am_find_add in Hk by exact Hs.
      destruct (Z.eqb_spec pos k) as [-> | Hneq].
      * inversion Hk; subst; simpl. apply interf_widen_wf; [exact Hpi | apply interf_join_wf; assumption].
      * rewrite Forall_forall in Ha. exact (Ha (k, e) (proj1 (am_find_In pos_entry k e m Hs) Hk)).
    + split; [apply am_add_sorted; exact Hs |].
      apply (am_forall_find pos_entry (fun _ e => wf_interf (pe_interf e)) _ (am_add_sorted pos_entry pos _ m Hs)).
      intros k e Hk. rewrite am_find_add in Hk by exact Hs.
      destruct (Z.eqb_spec pos k) as [-> | Hneq].
      * inversion Hk; subst; simpl. apply interf_join_wf; assumption.
      * rewrite Forall_forall in Ha. exact (Ha (k, e) (proj1 (am_find_In pos_entry k e m Hs) Hk)).
  - split; [apply am_add_sorted; exact Hs |].
    apply (am_forall_find pos_entry (fun _ e => wf_interf (pe_interf e)) _ (am_add_sorted pos_entry pos _ m Hs)).
    intros k e Hk. rewrite am_find_add in Hk by exact Hs.
    destruct (Z.eqb_spec pos k) as [-> | Hneq].
    + inversion Hk; subst; simpl. exact Hi.
    + rewrite Forall_forall in Ha. exact (Ha (k, e) (proj1 (am_find_In pos_entry k e m Hs) Hk)).
Qed.

Theorem by_pos_add_and_widen_covers_new : forall delay period cap pos i m cme inst b p v,
  wf_interf i -> wf_by_pos m ->
  interf_covers_write cme inst b p v i ->
  exists e, am_find pos (by_pos_add_and_widen delay period cap pos i m) = Some e /\
            interf_covers_write cme inst b p v (pe_interf e).
Proof.
  intros delay period cap pos i m cme inst b p v Hi [Hs Ha] Hcov.
  unfold by_pos_add_and_widen.
  destruct (am_find pos m) as [[pi pc] |] eqn:Ef; simpl.
  - assert (Hpi : wf_interf pi).
    { rewrite Forall_forall in Ha.
      exact (Ha (pos, mk_pos_entry pi pc) (proj1 (am_find_In pos_entry pos _ m Hs) Ef)). }
    destruct (interf_is_included i pi) eqn:Einc.
    + exists (mk_pos_entry pi pc). split; [exact Ef | simpl; exact (interf_is_included_sound cme inst b p v i pi Hi Hpi Einc Hcov)].
    + destruct pc as [| c].
      * eexists. rewrite am_find_add by exact Hs. rewrite Z.eqb_refl.
        split; [reflexivity | simpl].
        apply interf_widen_covers_r; [exact Hpi | apply interf_join_wf; assumption |].
        apply interf_join_covers_r; assumption.
      * eexists. rewrite am_find_add by exact Hs. rewrite Z.eqb_refl.
        split; [reflexivity | simpl].
        apply interf_join_covers_r; assumption.
  - eexists. rewrite am_find_add by exact Hs. rewrite Z.eqb_refl.
    split; [reflexivity | simpl; exact Hcov].
Qed.

(** ========================================================================= *)
(** Section 3: Interference table, applicability, and injection               *)
(** ========================================================================= *)

Record interf_table : Type := mk_itbl {
  it_entries : list (thread_id * interference);
  it_shared : zset;
}.

Definition wf_itbl (tbl : interf_table) : Prop :=
  Forall (fun ti => wf_interf (snd ti)) (it_entries tbl) /\
  wf_zset (it_shared tbl).

Definition itbl_empty : interf_table := mk_itbl [] zset_empty.

(** Verified thread interference eligibility ([interferences.ml:306-318] fixed
    for #97): allows self-interference whenever [other_th] is [MReplicated]. *)
Definition can_thread_interfere (cur_th other_th : thread_id) (tr : thread_reg) : bool :=
  let st := tr_status other_th tr in
  tri_maybe_true (ts_running st) &&
  (negb (Z.eqb other_th cur_th) || mult_is_replicated (ts_mult st)).

Theorem can_thread_interfere_sound : forall cte tr cur_th other_th,
  gamma_tr cte tr ->
  ((other_th <> cur_th /\ (1 <= fst (cte other_th))%nat) \/
   (other_th = cur_th /\ (2 <= fst (cte other_th))%nat)) ->
  can_thread_interfere cur_th other_th tr = true.
Proof.
  intros cte tr cur_th other_th Hg Hcases.
  unfold can_thread_interfere.
  pose proof (gamma_tr_status cte tr other_th Hg) as [Hr [_ Hm]].
  apply andb_true_iff. split.
  - destruct Hcases as [[_ Hge] | [_ Hge]].
    + destruct (fst (cte other_th)) as [| k]; [lia |].
      apply tri_maybe_true_sound. exact Hr.
    + destruct (fst (cte other_th)) as [| k]; [lia |].
      apply tri_maybe_true_sound. exact Hr.
  - apply orb_true_iff. destruct Hcases as [[Hneq _] | [-> Hge]].
    + left. apply negb_true_iff. apply Z.eqb_neq. exact Hneq.
    + right. destruct (ts_mult (tr_status cur_th tr)); simpl in Hm; [lia | reflexivity].
Qed.

Fixpoint applicable_fold (cur_th : thread_id) (tr : thread_reg) (locks : zset)
  (entries : list (thread_id * interference)) (acc : option interference)
  : option interference :=
  match entries with
  | [] => acc
  | (th, i) :: r =>
      let acc' :=
        if can_thread_interfere cur_th th tr && zset_disjoint locks (if_locks i) then
          match acc with
          | None => Some i
          | Some prev => Some (interf_join prev i)
          end
        else acc
      in applicable_fold cur_th tr locks r acc'
  end.

Definition applicable_interferences (cur_th : thread_id) (st : mt_domain_state)
  (tbl : interf_table) : option interference :=
  applicable_fold cur_th (mt_threads st) (mt_locked_mutexes st) (it_entries tbl) None.

Definition inject_interferences (cur_th : thread_id) (st : mt_domain_state)
  (tbl : interf_table) (mem : abs_mem) : abs_mem :=
  match applicable_interferences cur_th st tbl with
  | None => mem
  | Some app =>
      let wb := access_write_bases (it_shared tbl) (if_access app) in
      let ov := am_overwrite_bases wb mem (if_mem app) in
      am_join mem ov
  end.

(** Verified [inject_after_change]: retains ALL bases in [acc] (including
    escaped stack-local bases, fixing #100). *)
Definition inject_after_change (cur_th : thread_id) (st : mt_domain_state)
  (tbl : interf_table) (acc : access_fp) (mem : abs_mem) : abs_mem :=
  if access_touches_shared (it_shared tbl) acc then
    inject_interferences cur_th st tbl mem
  else mem.

(** Verified [inject_after_unlock]: always injects newly exposed concurrent
    writes across the full abstract domain after releasing a mutex (fixing #101). *)
Definition inject_after_unlock (cur_th : thread_id) (st_after : mt_domain_state)
  (tbl : interf_table) (mem : abs_mem) : abs_mem :=
  inject_interferences cur_th st_after tbl mem.

Lemma applicable_fold_wf : forall cur_th tr locks entries acc,
  Forall (fun ti => wf_interf (snd ti)) entries ->
  (match acc with None => True | Some a => wf_interf a end) ->
  match applicable_fold cur_th tr locks entries acc with
  | None => True
  | Some a => wf_interf a
  end.
Proof.
  intros cur_th tr locks entries. induction entries as [| [th i] r IH]; intros acc Hall Hacc; simpl.
  - exact Hacc.
  - inversion Hall as [| ? ? Hi Hr]; subst. simpl in Hi.
    apply IH; [exact Hr |].
    destruct (can_thread_interfere cur_th th tr && zset_disjoint locks (if_locks i)); [| exact Hacc].
    destruct acc as [a |]; [apply interf_join_wf; assumption | exact Hi].
Qed.

Lemma applicable_fold_mono : forall cur_th tr locks entries acc cme inst b p v,
  Forall (fun ti => wf_interf (snd ti)) entries ->
  (match acc with None => False | Some a => wf_interf a /\ interf_covers_write cme inst b p v a end) ->
  exists res, applicable_fold cur_th tr locks entries acc = Some res /\
              wf_interf res /\
              interf_covers_write cme inst b p v res.
Proof.
  intros cur_th tr locks entries. induction entries as [| [th i] r IH]; intros acc cme inst b p v Hall Hacc; simpl.
  - destruct acc as [a |]; [| contradiction]. destruct Hacc as [Hwa Hca].
    exists a. split; [reflexivity | split; assumption].
  - inversion Hall as [| ? ? Hi Hr]; subst. simpl in Hi.
    destruct acc as [a |]; [| contradiction]. destruct Hacc as [Hwa Hca].
    destruct (can_thread_interfere cur_th th tr && zset_disjoint locks (if_locks i)).
    + apply IH; [exact Hr |]. split; [apply interf_join_wf; assumption | apply interf_join_covers_l; assumption].
    + apply IH; [exact Hr |]. split; assumption.
Qed.

Lemma applicable_fold_captures : forall cur_th tr locks entries acc th i cme inst b p v,
  Forall (fun ti => wf_interf (snd ti)) entries ->
  (match acc with None => True | Some a => wf_interf a end) ->
  In (th, i) entries ->
  can_thread_interfere cur_th th tr = true ->
  zset_disjoint locks (if_locks i) = true ->
  interf_covers_write cme inst b p v i ->
  exists res, applicable_fold cur_th tr locks entries acc = Some res /\
              wf_interf res /\
              interf_covers_write cme inst b p v res.
Proof.
  intros cur_th tr locks entries. induction entries as [| [th0 i0] r IH];
    intros acc th i cme inst b p v Hall Hacc Hin Hcan Hdisj Hcov; [inversion Hin |].
  inversion Hall as [| ? ? Hi0 Hr]; subst. simpl in Hi0. simpl.
  destruct Hin as [Heq | Hinr].
  - inversion Heq; subst. rewrite Hcan, Hdisj. simpl.
    destruct acc as [a |].
    + apply applicable_fold_mono; [exact Hr |].
      split; [apply interf_join_wf; assumption | apply interf_join_covers_r; assumption].
    + apply applicable_fold_mono; [exact Hr |]. split; assumption.
  - apply IH with (th := th) (i := i); try assumption.
    destruct (can_thread_interfere cur_th th0 tr && zset_disjoint locks (if_locks i0)); [| exact Hacc].
    destruct acc as [a |]; [apply interf_join_wf; assumption | exact Hi0].
Qed.

Theorem applicable_captures_concurrent_write : forall cur_th other_th inst1 inst2 cte cme st tbl i b p v,
  inst1 <> inst2 ->
  wf_mt_state st -> wf_itbl tbl ->
  gamma_tr cte (mt_threads st) ->
  gamma_mr inst1 cme (mt_mutexes st) ->
  ((other_th <> cur_th /\ (1 <= fst (cte other_th))%nat) \/
   (other_th = cur_th /\ (2 <= fst (cte other_th))%nat)) ->
  In (other_th, i) (it_entries tbl) ->
  interf_covers_write cme inst2 b p v i ->
  exists app, applicable_interferences cur_th st tbl = Some app /\
              wf_interf app /\
              interf_covers_write cme inst2 b p v app.
Proof.
  intros cur_th other_th inst1 inst2 cte cme st tbl i b p v
    Hneq Hwst [Hent Hsh] Hgtr Hgmr Hrun Hin Hcov.
  assert (Hcan : can_thread_interfere cur_th other_th (mt_threads st) = true)
    by (eapply can_thread_interfere_sound; eauto).
  assert (Hwi : wf_interf i).
  { rewrite Forall_forall in Hent. exact (Hent (other_th, i) Hin). }
  assert (Hdisj : zset_disjoint (mt_locked_mutexes st) (if_locks i) = true).
  { destruct Hwst as [_ [Hmr _]]. destruct Hwi as [_ [Hli _]].
    apply zset_disjoint_spec; [apply mr_locked_mutexes_wf; exact Hmr | exact Hli |].
    intros m Hm1 Hm2.
    apply mr_locked_mutexes_in in Hm1; [| exact Hmr].
    pose proof (Hgmr m MLocked Hm1) as Hh1.
    destruct Hcov as [_ [_ [_ Hlk2]]].
    pose proof (Hlk2 m Hm2) as Hh2.
    unfold gamma_mstatus, cme_held_by in Hh1, Hh2.
    destruct (cme m) as [owner |]; [| discriminate].
    apply Z.eqb_eq in Hh1. apply Z.eqb_eq in Hh2. subst. contradiction. }
  unfold applicable_interferences.
  eapply applicable_fold_captures; eauto.
Qed.

Theorem inject_interferences_wf : forall cur_th st tbl mem,
  wf_itbl tbl -> wf_abs_mem mem ->
  wf_abs_mem (inject_interferences cur_th st tbl mem).
Proof.
  intros cur_th st tbl mem [Hent Hsh] Hmem.
  unfold inject_interferences.
  pose proof (applicable_fold_wf cur_th (mt_threads st) (mt_locked_mutexes st) (it_entries tbl) None Hent I) as Happ.
  unfold applicable_interferences.
  destruct (applicable_fold cur_th (mt_threads st) (mt_locked_mutexes st) (it_entries tbl) None) as [app |]; [| exact Hmem].
  destruct Happ as [Hma [_ Haa]].
  apply am_join_wf; [exact Hmem |].
  apply am_overwrite_bases_wf; assumption.
Qed.

Theorem inject_preserves_current_mem : forall cur_th st tbl mem cm,
  wf_itbl tbl -> wf_abs_mem mem ->
  gamma_abs_mem cm mem ->
  gamma_abs_mem cm (inject_interferences cur_th st tbl mem).
Proof.
  intros cur_th st tbl mem cm [Hent Hsh] Hmem Hcm.
  unfold inject_interferences.
  pose proof (applicable_fold_wf cur_th (mt_threads st) (mt_locked_mutexes st) (it_entries tbl) None Hent I) as Happ.
  unfold applicable_interferences.
  destruct (applicable_fold cur_th (mt_threads st) (mt_locked_mutexes st) (it_entries tbl) None) as [app |]; [| exact Hcm].
  destruct Happ as [Hma [_ Haa]].
  apply am_join_sound_l; [exact Hmem | apply am_overwrite_bases_wf; assumption | exact Hcm].
Qed.

Theorem inject_sound_for_concurrent_write : forall cur_th other_th inst1 inst2 cte cme st tbl mem cm i b p v,
  inst1 <> inst2 ->
  wf_mt_state st -> wf_itbl tbl -> wf_abs_mem mem ->
  gamma_tr cte (mt_threads st) ->
  gamma_mr inst1 cme (mt_mutexes st) ->
  gamma_abs_mem cm mem ->
  ((other_th <> cur_th /\ (1 <= fst (cte other_th))%nat) \/
   (other_th = cur_th /\ (2 <= fst (cte other_th))%nat)) ->
  In (other_th, i) (it_entries tbl) ->
  In b (it_shared tbl) ->
  interf_covers_write cme inst2 b p v i ->
  gamma_abs_mem (conc_mem_write cm b v) (inject_interferences cur_th st tbl mem).
Proof.
  intros cur_th other_th inst1 inst2 cte cme st tbl mem cm i b p v
    Hneq Hwst Htbl Hmem Hgtr Hgmr Hcm Hrun Hin Hsh Hcov.
  destruct (applicable_captures_concurrent_write cur_th other_th inst1 inst2 cte cme st tbl i b p v
              Hneq Hwst Htbl Hgtr Hgmr Hrun Hin Hcov) as [app [Eapp [Hwapp Hcapp]]].
  unfold inject_interferences. rewrite Eapp.
  destruct Hwapp as [Hma [_ Haa]]. destruct Htbl as [_ Hwsh].
  assert (Hwov : wf_abs_mem (am_overwrite_bases (access_write_bases (it_shared tbl) (if_access app)) mem (if_mem app)))
    by (apply am_overwrite_bases_wf; assumption).
  intros b' Hb'. unfold conc_mem_write.
  destruct (Z.eqb_spec b' b) as [-> | Hneqb].
  - apply am_join_get_sound_r; [exact Hmem | exact Hwov |].
    rewrite am_overwrite_bases_get by assumption.
    destruct Hcapp as [_ [Hgv [Hz _]]].
    assert (Hinwb : In b (access_write_bases (it_shared tbl) (if_access app)))
      by (eapply access_write_bases_in; eauto).
    rewrite (proj2 (zset_memb_spec b _) Hinwb). exact Hgv.
  - apply am_join_get_sound_l; [exact Hmem | exact Hwov |].
    exact (Hcm b' Hb').
Qed.

Theorem inject_after_unlock_sound : forall cur_th other_th inst1 inst2 cte cme st_after tbl mem cm i b p v,
  inst1 <> inst2 ->
  wf_mt_state st_after -> wf_itbl tbl -> wf_abs_mem mem ->
  gamma_tr cte (mt_threads st_after) ->
  gamma_mr inst1 cme (mt_mutexes st_after) ->
  gamma_abs_mem cm mem ->
  ((other_th <> cur_th /\ (1 <= fst (cte other_th))%nat) \/
   (other_th = cur_th /\ (2 <= fst (cte other_th))%nat)) ->
  In (other_th, i) (it_entries tbl) ->
  In b (it_shared tbl) ->
  interf_covers_write cme inst2 b p v i ->
  gamma_abs_mem (conc_mem_write cm b v) (inject_after_unlock cur_th st_after tbl mem).
Proof.
  intros. unfold inject_after_unlock.
  eapply inject_sound_for_concurrent_write; eauto.
Qed.

(** ========================================================================= *)
(** Section 4: Shared-base discovery (RW + WW, non-globals, replicated)       *)
(** ========================================================================= *)

(** Per-thread accessed bases: [(thread_id, read_bases, write_bases)].
    Retains all bases including escaped stack-local bases (fixing #100)
    and includes write-write conflicts unconditionally (fixing #99) plus
    self-conflicts of [MReplicated] threads (fixing #97). *)
Record thread_base_access : Type := mk_tb_access {
  tba_thread : thread_id;
  tba_reads : zset;
  tba_writes : zset;
}.

Definition tba_all (a : thread_base_access) : zset :=
  zset_union (tba_reads a) (tba_writes a).

Definition pair_shared_bases (tr : thread_reg)
  (a1 a2 : thread_base_access) : zset :=
  let can_race :=
    negb (Z.eqb (tba_thread a1) (tba_thread a2)) ||
    mult_is_replicated (ts_mult (tr_status (tba_thread a1) tr))
  in
  if can_race then
    zset_union
      (zset_inter (tba_writes a1) (tba_all a2))
      (zset_inter (tba_writes a2) (tba_all a1))
  else zset_empty.

Fixpoint compute_shared_bases_aux (tr : thread_reg)
  (xs : list thread_base_access) (all : list thread_base_access) : zset :=
  match xs with
  | [] => zset_empty
  | a1 :: r =>
      let row :=
        fold_left (fun acc a2 => zset_union acc (pair_shared_bases tr a1 a2)) all zset_empty
      in zset_union row (compute_shared_bases_aux tr r all)
  end.

Definition compute_shared_bases (tr : thread_reg)
  (accesses : list thread_base_access) : zset :=
  compute_shared_bases_aux tr accesses accesses.

Definition wf_tba (a : thread_base_access) : Prop :=
  wf_zset (tba_reads a) /\ wf_zset (tba_writes a).

Lemma pair_shared_bases_wf : forall tr a1 a2,
  wf_tba a1 -> wf_tba a2 -> wf_zset (pair_shared_bases tr a1 a2).
Proof.
  intros tr a1 a2 [Hr1 Hw1] [Hr2 Hw2]. unfold pair_shared_bases, tba_all.
  destruct (negb (tba_thread a1 =? tba_thread a2) || mult_is_replicated (ts_mult (tr_status (tba_thread a1) tr))).
  - apply zset_union_wf; apply zset_inter_wf; try assumption; apply zset_union_wf; assumption.
  - apply zset_empty_wf.
Qed.

Lemma fold_union_wf : forall tr a1 ys acc,
  wf_tba a1 -> Forall wf_tba ys -> wf_zset acc ->
  wf_zset (fold_left (fun s a2 => zset_union s (pair_shared_bases tr a1 a2)) ys acc).
Proof.
  intros tr a1 ys. induction ys as [| y r IH]; intros acc Ha1 Hys Hacc; simpl; [exact Hacc |].
  inversion Hys as [| ? ? Hy Hr]; subst.
  apply IH; [exact Ha1 | exact Hr | apply zset_union_wf; [exact Hacc | apply pair_shared_bases_wf; assumption]].
Qed.

Lemma fold_union_in_acc : forall tr a1 ys acc b,
  wf_tba a1 -> Forall wf_tba ys -> wf_zset acc ->
  In b acc ->
  In b (fold_left (fun s a2 => zset_union s (pair_shared_bases tr a1 a2)) ys acc).
Proof.
  intros tr a1 ys. induction ys as [| y r IH]; intros acc b Ha1 Hys Hacc Hin; simpl; [exact Hin |].
  inversion Hys as [| ? ? Hy Hr]; subst.
  apply IH; [exact Ha1 | exact Hr | apply zset_union_wf; [exact Hacc | apply pair_shared_bases_wf; assumption] |].
  apply zset_union_in; [exact Hacc | apply pair_shared_bases_wf; assumption | left; exact Hin].
Qed.

Lemma fold_union_in_elem : forall tr a1 ys acc a2 b,
  wf_tba a1 -> Forall wf_tba ys -> wf_zset acc ->
  In a2 ys -> In b (pair_shared_bases tr a1 a2) ->
  In b (fold_left (fun s y => zset_union s (pair_shared_bases tr a1 y)) ys acc).
Proof.
  intros tr a1 ys. induction ys as [| y r IH]; intros acc a2 b Ha1 Hys Hacc Hin Hb; [inversion Hin |].
  inversion Hys as [| ? ? Hy Hr]; subst. simpl.
  destruct Hin as [-> | Hinr].
  - apply fold_union_in_acc; [exact Ha1 | exact Hr | apply zset_union_wf; [exact Hacc | apply pair_shared_bases_wf; assumption] |].
    apply zset_union_in; [exact Hacc | apply pair_shared_bases_wf; assumption | right; exact Hb].
  - apply IH with (a2 := a2); [exact Ha1 | exact Hr | apply zset_union_wf; [exact Hacc | apply pair_shared_bases_wf; assumption] | exact Hinr | exact Hb].
Qed.

Lemma compute_shared_bases_aux_wf : forall tr xs all,
  Forall wf_tba xs -> Forall wf_tba all ->
  wf_zset (compute_shared_bases_aux tr xs all).
Proof.
  intros tr xs. induction xs as [| a1 r IH]; intros all Hxs Hall; simpl; [apply zset_empty_wf |].
  inversion Hxs as [| ? ? Ha1 Hr]; subst.
  apply zset_union_wf.
  - apply fold_union_wf; [exact Ha1 | exact Hall | apply zset_empty_wf].
  - apply IH; assumption.
Qed.

Theorem compute_shared_bases_wf : forall tr accesses,
  Forall wf_tba accesses -> wf_zset (compute_shared_bases tr accesses).
Proof.
  intros tr accesses Hall. apply compute_shared_bases_aux_wf; assumption.
Qed.

Lemma compute_shared_bases_aux_complete : forall tr xs all a1 a2 b,
  Forall wf_tba xs -> Forall wf_tba all ->
  In a1 xs -> In a2 all ->
  In b (pair_shared_bases tr a1 a2) ->
  In b (compute_shared_bases_aux tr xs all).
Proof.
  intros tr xs. induction xs as [| h r IH]; intros all a1 a2 b Hxs Hall H1 H2 Hb; [inversion H1 |].
  inversion Hxs as [| ? ? Hh Hr]; subst. simpl.
  apply zset_union_in.
  - apply fold_union_wf; [exact Hh | exact Hall | apply zset_empty_wf].
  - apply compute_shared_bases_aux_wf; assumption.
  - destruct H1 as [-> | Hr1].
    + left. eapply fold_union_in_elem; [exact Hh | exact Hall | apply zset_empty_wf | exact H2 | exact Hb].
    + right. eapply IH; eauto.
Qed.

Theorem compute_shared_bases_complete : forall tr accesses a1 a2 b,
  Forall wf_tba accesses ->
  In a1 accesses -> In a2 accesses ->
  (tba_thread a1 <> tba_thread a2 \/ mult_is_replicated (ts_mult (tr_status (tba_thread a1) tr)) = true) ->
  In b (tba_writes a1) ->
  (In b (tba_reads a2) \/ In b (tba_writes a2)) ->
  In b (compute_shared_bases tr accesses).
Proof.
  intros tr accesses a1 a2 b Hall H1 H2 Hrace Hw Hrw.
  assert (Ha1 : wf_tba a1) by (rewrite Forall_forall in Hall; exact (Hall a1 H1)).
  assert (Ha2 : wf_tba a2) by (rewrite Forall_forall in Hall; exact (Hall a2 H2)).
  destruct Ha1 as [Hr1 Hw1]. destruct Ha2 as [Hr2 Hw2].
  eapply compute_shared_bases_aux_complete; try assumption; [exact H1 | exact H2 |].
  unfold pair_shared_bases.
  assert (Hcr : (negb (tba_thread a1 =? tba_thread a2) ||
                 mult_is_replicated (ts_mult (tr_status (tba_thread a1) tr))) = true).
  { apply orb_true_iff. destruct Hrace as [Hneq | Hrep].
    - left. apply negb_true_iff. apply Z.eqb_neq. exact Hneq.
    - right. exact Hrep. }
  rewrite Hcr.
  apply zset_union_in.
  - apply zset_inter_wf; [exact Hw1 | apply zset_union_wf; assumption].
  - apply zset_inter_wf; [exact Hw2 | apply zset_union_wf; assumption].
  - left. apply zset_inter_in; [exact Hw1 | apply zset_union_wf; assumption |].
    split; [exact Hw | apply zset_union_in; assumption].
Qed.

