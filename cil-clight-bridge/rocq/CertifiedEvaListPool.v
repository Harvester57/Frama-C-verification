From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import Values Memory AST.
From compcert.cfrontend Require Import Ctypes Clight Cop.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaArithAux CertifiedEvaFloat CertifiedEvaDomain
  CertifiedEvaExprSound CertifiedEvaMemSound CertifiedEvaRelState.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* CertifiedEvaListPool.v                                                    *)
(*                                                                           *)
(* Sound cyclic-ring doubly-linked list pool domain for C99 intrusive lists  *)
(* (48-byte 8-aligned List header with num_items@0, index@8, end_marker@16;  *)
(*  32-byte 8-aligned ListItem with item_value@0, next@8, prev@16,           *)
(*  owner_id@24).                                                            *)
(*                                                                           *)
(* Every validity property is defined directly over CompCert 3.18 Memory.    *)
(* ========================================================================= *)

(* ========================================================================= *)
(* 1. Layout constants and memory region predicates                          *)
(* ========================================================================= *)

Definition list_hdr_size : Z := 48.
Definition list_item_size : Z := 32.
Definition list_off_num : Z := 0.
Definition list_off_idx : Z := 8.
Definition list_off_sent : Z := 16.
Definition item_off_val : Z := 0.
Definition item_off_next : Z := 8.
Definition item_off_prev : Z := 16.
Definition item_off_owner : Z := 24.

Definition node_addr : Type := (block * Z)%type.

Definition region_disj (b1 : block) (o1 sz1 : Z) (b2 : block) (o2 sz2 : Z) : Prop :=
  b1 <> b2 \/ o1 + sz1 <= o2 \/ o2 + sz2 <= o1.

Lemma region_disj_sym : forall b1 o1 sz1 b2 o2 sz2,
  region_disj b1 o1 sz1 b2 o2 sz2 ->
  region_disj b2 o2 sz2 b1 o1 sz1.
Proof.
  intros b1 o1 sz1 b2 o2 sz2 [H | [H | H]].
  - left; congruence.
  - right; right; exact H.
  - right; left; exact H.
Qed.

Lemma region_disj_sub : forall b1 o1 sz1 b2 o2 sz2 o1' sz1' o2' sz2',
  region_disj b1 o1 sz1 b2 o2 sz2 ->
  o1 <= o1' -> o1' + sz1' <= o1 + sz1 ->
  o2 <= o2' -> o2' + sz2' <= o2 + sz2 ->
  region_disj b1 o1' sz1' b2 o2' sz2'.
Proof.
  intros b1 o1 sz1 b2 o2 sz2 o1' sz1' o2' sz2' [H | [H | H]] H1 H2 H3 H4.
  - left; exact H.
  - right; left; lia.
  - right; right; lia.
Qed.

Lemma region_disj_load_store_other : forall chunk m b ofs v m' chunk' b' ofs',
  Mem.store chunk m b ofs v = Some m' ->
  region_disj b ofs (size_chunk chunk) b' ofs' (size_chunk chunk') ->
  Mem.load chunk' m' b' ofs' = Mem.load chunk' m b' ofs'.
Proof.
  intros chunk m b ofs v m' chunk' b' ofs' Hst [Hneq | [H1 | H2]].
  - eapply Mem.load_store_other; [exact Hst | left; congruence].
  - eapply Mem.load_store_other; [exact Hst | right; right; exact H1].
  - eapply Mem.load_store_other; [exact Hst | right; left; exact H2].
Qed.

Definition valid_item_region (bs : block -> Z) (m : mem) (nd : node_addr) : Prop :=
  let (b, off) := nd in
  0 <= off /\
  off + list_item_size <= bs b /\
  bs b <= u64_max /\
  (8 | off) /\
  Mem.range_perm m b off (off + list_item_size) Cur Writable.

Definition valid_list_hdr (bs : block -> Z) (m : mem) (hdr : node_addr) : Prop :=
  let (b, off) := hdr in
  0 <= off /\
  off + list_hdr_size <= bs b /\
  bs b <= u64_max /\
  (8 | off) /\
  Mem.range_perm m b off (off + list_hdr_size) Cur Writable.

Lemma valid_list_hdr_sentinel : forall bs m hb ho,
  valid_list_hdr bs m (hb, ho) ->
  valid_item_region bs m (hb, ho + list_off_sent).
Proof.
  intros bs m hb ho [H0 [Hle [Hbm [Hal Hrp]]]].
  unfold valid_item_region, list_hdr_size, list_item_size, list_off_sent in *.
  repeat split; try lia.
  - destruct Hal as [q ->]; exists (q + 2); lia.
  - intros p Hp; apply Hrp; lia.
Qed.

Lemma valid_item_region_access_val : forall bs m b off perm,
  valid_item_region bs m (b, off) ->
  (perm = Readable \/ perm = Writable) ->
  Mem.valid_access m Mint32 b (off + item_off_val) perm.
Proof.
  intros bs m b off perm [H0 [Hle [Hbm [[q ->] Hrp]]]] Hperm.
  split.
  - intros p Hp; simpl in Hp; unfold item_off_val in Hp.
    eapply Mem.perm_implies; [apply Hrp; unfold list_item_size; lia |].
    destruct Hperm as [-> | ->]; constructor.
  - simpl; unfold item_off_val; exists (2 * q); lia.
Qed.

Lemma valid_item_region_access_next : forall bs m b off perm,
  valid_item_region bs m (b, off) ->
  (perm = Readable \/ perm = Writable) ->
  Mem.valid_access m Mptr b (off + item_off_next) perm.
Proof.
  intros bs m b off perm [H0 [Hle [Hbm [[q ->] Hrp]]]] Hperm.
  split.
  - intros p Hp; unfold Mptr in Hp; change Archi.ptr64 with true in Hp; simpl in Hp; unfold item_off_next in Hp.
    eapply Mem.perm_implies; [apply Hrp; unfold list_item_size; lia |].
    destruct Hperm as [-> | ->]; constructor.
  - change (align_chunk Mptr) with 8; unfold item_off_next; exists (q + 1); lia.
Qed.

Lemma valid_item_region_access_prev : forall bs m b off perm,
  valid_item_region bs m (b, off) ->
  (perm = Readable \/ perm = Writable) ->
  Mem.valid_access m Mptr b (off + item_off_prev) perm.
Proof.
  intros bs m b off perm [H0 [Hle [Hbm [[q ->] Hrp]]]] Hperm.
  split.
  - intros p Hp; unfold Mptr in Hp; change Archi.ptr64 with true in Hp; simpl in Hp; unfold item_off_prev in Hp.
    eapply Mem.perm_implies; [apply Hrp; unfold list_item_size; lia |].
    destruct Hperm as [-> | ->]; constructor.
  - change (align_chunk Mptr) with 8; unfold item_off_prev; exists (q + 2); lia.
Qed.

Lemma valid_item_region_access_owner : forall bs m b off perm,
  valid_item_region bs m (b, off) ->
  (perm = Readable \/ perm = Writable) ->
  Mem.valid_access m Mint32 b (off + item_off_owner) perm.
Proof.
  intros bs m b off perm [H0 [Hle [Hbm [[q ->] Hrp]]]] Hperm.
  split.
  - intros p Hp; simpl in Hp; unfold item_off_owner in Hp.
    eapply Mem.perm_implies; [apply Hrp; unfold list_item_size; lia |].
    destruct Hperm as [-> | ->]; constructor.
  - simpl; unfold item_off_owner; exists (2 * q + 6); lia.
Qed.

Lemma valid_list_hdr_access_num : forall bs m b off perm,
  valid_list_hdr bs m (b, off) ->
  (perm = Readable \/ perm = Writable) ->
  Mem.valid_access m Mint32 b (off + list_off_num) perm.
Proof.
  intros bs m b off perm [H0 [Hle [Hbm [[q ->] Hrp]]]] Hperm.
  split.
  - intros p Hp; simpl in Hp; unfold list_off_num in Hp.
    eapply Mem.perm_implies; [apply Hrp; unfold list_hdr_size; lia |].
    destruct Hperm as [-> | ->]; constructor.
  - simpl; unfold list_off_num; exists (2 * q); lia.
Qed.

Lemma valid_list_hdr_access_idx : forall bs m b off perm,
  valid_list_hdr bs m (b, off) ->
  (perm = Readable \/ perm = Writable) ->
  Mem.valid_access m Mptr b (off + list_off_idx) perm.
Proof.
  intros bs m b off perm [H0 [Hle [Hbm [[q ->] Hrp]]]] Hperm.
  split.
  - intros p Hp; unfold Mptr in Hp; change Archi.ptr64 with true in Hp; simpl in Hp; unfold list_off_idx in Hp.
    eapply Mem.perm_implies; [apply Hrp; unfold list_hdr_size; lia |].
    destruct Hperm as [-> | ->]; constructor.
  - change (align_chunk Mptr) with 8; unfold list_off_idx; exists (q + 1); lia.
Qed.

Lemma valid_item_region_store : forall bs m nd chunk b ofs v m',
  Mem.store chunk m b ofs v = Some m' ->
  valid_item_region bs m nd ->
  valid_item_region bs m' nd.
Proof.
  intros bs m [b0 o0] chunk b ofs v m' Hst [H0 [Hle [Hbm [Hal Hrp]]]].
  repeat split; try assumption.
  intros p Hp; eapply Mem.perm_store_1; [exact Hst | apply Hrp; exact Hp].
Qed.

Lemma valid_list_hdr_store : forall bs m hdr chunk b ofs v m',
  Mem.store chunk m b ofs v = Some m' ->
  valid_list_hdr bs m hdr ->
  valid_list_hdr bs m' hdr.
Proof.
  intros bs m [b0 o0] chunk b ofs v m' Hst [H0 [Hle [Hbm [Hal Hrp]]]].
  repeat split; try assumption.
  intros p Hp; eapply Mem.perm_store_1; [exact Hst | apply Hrp; exact Hp].
Qed.

Lemma valid_item_region_alloc : forall bs bs' m nd b_new sz m',
  Mem.alloc m 0 sz = (m', b_new) ->
  (forall b, b <> b_new -> bs' b = bs b) ->
  fst nd <> b_new ->
  valid_item_region bs m nd ->
  valid_item_region bs' m' nd.
Proof.
  intros bs bs' m [b0 o0] b_new sz m' Halloc Hbs Hne [H0 [Hle [Hbm [Hal Hrp]]]].
  simpl in Hne; unfold valid_item_region; rewrite Hbs by exact Hne; repeat split; try assumption.
  intros p Hp; eapply Mem.perm_alloc_1; [exact Halloc | apply Hrp; exact Hp].
Qed.

Lemma valid_list_hdr_alloc : forall bs bs' m hdr b_new sz m',
  Mem.alloc m 0 sz = (m', b_new) ->
  (forall b, b <> b_new -> bs' b = bs b) ->
  fst hdr <> b_new ->
  valid_list_hdr bs m hdr ->
  valid_list_hdr bs' m' hdr.
Proof.
  intros bs bs' m [b0 o0] b_new sz m' Halloc Hbs Hne [H0 [Hle [Hbm [Hal Hrp]]]].
  simpl in Hne; unfold valid_list_hdr; rewrite Hbs by exact Hne; repeat split; try assumption.
  intros p Hp; eapply Mem.perm_alloc_1; [exact Halloc | apply Hrp; exact Hp].
Qed.

(* ========================================================================= *)
(* 2. Cyclic ring algebra                                                    *)
(* ========================================================================= *)

Definition ring_next_idx (n i : nat) : nat :=
  Nat.modulo (i + 1) n.

Definition ring_prev_idx (n i : nat) : nat :=
  Nat.modulo (i + n - 1) n.

Definition ring_next (ring : list node_addr) (d : node_addr) (i : nat) : node_addr :=
  nth (ring_next_idx (length ring) i) ring d.

Definition ring_prev (ring : list node_addr) (d : node_addr) (i : nat) : node_addr :=
  nth (ring_prev_idx (length ring) i) ring d.

Definition ring_insert_after (ring : list node_addr) (k : nat) (new_nd : node_addr) : list node_addr :=
  firstn (k + 1) ring ++ new_nd :: skipn (k + 1) ring.

Definition ring_remove_at (ring : list node_addr) (k : nat) : list node_addr :=
  firstn k ring ++ skipn (k + 1) ring.

Lemma nat_mod_add_1 : forall (a n : nat), ((a + n) mod n = a mod n)%nat.
Proof.
  intros a n; replace (a + n)%nat with (a + 1 * n)%nat by lia; apply Nat.Div0.mod_add.
Qed.

Lemma ring_next_idx_lt : forall n i, (0 < n)%nat -> (ring_next_idx n i < n)%nat.
Proof.
  intros n i Hn; unfold ring_next_idx; apply Nat.mod_upper_bound; lia.
Qed.

Lemma ring_prev_idx_lt : forall n i, (0 < n)%nat -> (ring_prev_idx n i < n)%nat.
Proof.
  intros n i Hn; unfold ring_prev_idx; apply Nat.mod_upper_bound; lia.
Qed.

Lemma ring_next_prev_id : forall n i,
  (i < n)%nat ->
  ring_next_idx n (ring_prev_idx n i) = i.
Proof.
  intros n i Hi.
  unfold ring_next_idx, ring_prev_idx.
  destruct i as [|i'].
  - replace (0 + n - 1)%nat with (n - 1)%nat by lia.
    rewrite (Nat.mod_small (n - 1) n) by lia.
    replace (n - 1 + 1)%nat with n by lia.
    apply Nat.Div0.mod_same.
  - replace (S i' + n - 1)%nat with (i' + n)%nat by lia.
    rewrite nat_mod_add_1.
    rewrite (Nat.mod_small i' n) by lia.
    replace (i' + 1)%nat with (S i') by lia.
    apply Nat.mod_small; lia.
Qed.

Lemma ring_prev_next_id : forall n i,
  (i < n)%nat ->
  ring_prev_idx n (ring_next_idx n i) = i.
Proof.
  intros n i Hi.
  unfold ring_next_idx, ring_prev_idx.
  destruct (Nat.eq_dec (i + 1) n) as [Heq | Hne].
  - rewrite Heq, Nat.Div0.mod_same.
    replace (0 + n - 1)%nat with i by lia.
    apply Nat.mod_small; lia.
  - rewrite (Nat.mod_small (i + 1) n) by lia.
    replace (i + 1 + n - 1)%nat with (i + n)%nat by lia.
    rewrite nat_mod_add_1.
    apply Nat.mod_small; lia.
Qed.

Lemma ring_insert_after_length : forall ring k new_nd,
  (k < length ring)%nat ->
  length (ring_insert_after ring k new_nd) = S (length ring).
Proof.
  intros ring k new_nd Hk.
  unfold ring_insert_after.
  rewrite length_app; simpl; rewrite firstn_length_le, length_skipn by lia; lia.
Qed.

Lemma ring_insert_after_hd : forall sent xs k new_nd,
  ring_insert_after (sent :: xs) k new_nd =
  sent :: (firstn k xs ++ new_nd :: skipn k xs).
Proof.
  intros sent xs k new_nd.
  unfold ring_insert_after; replace (k + 1)%nat with (S k) by lia; reflexivity.
Qed.

Lemma ring_insert_after_in : forall ring k new_nd x,
  (k < length ring)%nat ->
  In x (ring_insert_after ring k new_nd) <-> x = new_nd \/ In x ring.
Proof.
  intros ring k new_nd x Hk.
  unfold ring_insert_after.
  rewrite in_app_iff; simpl.
  pose proof (firstn_skipn (k + 1) ring) as Hfs.
  split.
  - intros [H1 | [-> | H2]].
    + right; rewrite <- Hfs, in_app_iff; left; exact H1.
    + left; reflexivity.
    + right; rewrite <- Hfs, in_app_iff; right; exact H2.
  - intros [-> | Hin].
    + right; left; reflexivity.
    + rewrite <- Hfs, in_app_iff in Hin; destruct Hin; [left | right; right]; assumption.
Qed.

Lemma ring_insert_after_nth_lt : forall ring k new_nd d i,
  (k < length ring)%nat ->
  (i <= k)%nat ->
  nth i (ring_insert_after ring k new_nd) d = nth i ring d.
Proof.
  intros ring k new_nd d i Hk Hi.
  unfold ring_insert_after.
  rewrite app_nth1 by (rewrite firstn_length_le; lia).
  rewrite nth_firstn; rewrite (proj2 (Nat.ltb_lt _ _)) by lia; reflexivity.
Qed.

Lemma ring_insert_after_nth_eq : forall ring k new_nd d,
  (k < length ring)%nat ->
  nth (k + 1) (ring_insert_after ring k new_nd) d = new_nd.
Proof.
  intros ring k new_nd d Hk.
  unfold ring_insert_after.
  rewrite app_nth2 by (rewrite firstn_length_le; lia).
  rewrite firstn_length_le by lia.
  replace (k + 1 - (k + 1))%nat with 0%nat by lia; reflexivity.
Qed.

Lemma ring_insert_after_nth_gt : forall ring k new_nd d i,
  (k < length ring)%nat ->
  (k + 1 < i)%nat ->
  nth i (ring_insert_after ring k new_nd) d = nth (i - 1) ring d.
Proof.
  intros ring k new_nd d i Hk Hi.
  unfold ring_insert_after.
  rewrite app_nth2 by (rewrite firstn_length_le; lia).
  rewrite firstn_length_le by lia.
  destruct (i - (k + 1))%nat as [|m] eqn:Em; [lia|].
  simpl; rewrite nth_skipn; f_equal; lia.
Qed.

Lemma nodup_app_iff : forall (A : Type) (l1 l2 : list A),
  NoDup (l1 ++ l2) <->
  NoDup l1 /\ NoDup l2 /\ (forall x, In x l1 -> ~ In x l2) /\ (forall x, In x l2 -> ~ In x l1).
Proof.
  induction l1 as [|a l1 IH]; intros l2; simpl; split.
  - intros H; repeat split; [constructor | exact H | intros ? [] | intros ? _ []].
  - intros [_ [H _]]; exact H.
  - intros H; inversion H; subst; rewrite in_app_iff in H2; apply IH in H3.
    destruct H3 as [H1 [H2' [H12 H21]]]; repeat split; try assumption.
    + constructor; [intro; apply H2; left; assumption | exact H1].
    + intros x [<- | Hx] Hx2; [apply H2; right; exact Hx2 | exact (H12 x Hx Hx2)].
    + intros x Hx2 [<- | Hx]; [apply H2; right; exact Hx2 | exact (H21 x Hx2 Hx)].
  - intros [H1 [H2 [H12 H21]]]; inversion H1; subst; constructor.
    + rewrite in_app_iff; intros [Hin | Hin]; [exact (H3 Hin) | exact (H12 a (or_introl eq_refl) Hin)].
    + apply IH; repeat split; try assumption.
      * intros x Hx; apply H12; right; exact Hx.
      * intros x Hx2 Hx; apply (H21 x Hx2); right; exact Hx.
Qed.

Lemma ring_insert_after_nodup : forall ring k new_nd,
  (k < length ring)%nat ->
  NoDup ring ->
  ~ In new_nd ring ->
  NoDup (ring_insert_after ring k new_nd).
Proof.
  intros ring k new_nd Hk Hnd Hnin.
  pose proof (firstn_skipn (k + 1) ring) as Hfs.
  rewrite <- Hfs in Hnd, Hnin.
  unfold ring_insert_after.
  rewrite nodup_app_iff in Hnd |- *.
  destruct Hnd as [Hnd1 [Hnd2 [Hd12 Hd21]]].
  repeat split; try assumption.
  - constructor; [intro Hin; apply Hnin; rewrite in_app_iff; right; exact Hin | exact Hnd2].
  - intros x Hx [-> | Hx2]; [apply Hnin; rewrite in_app_iff; left; exact Hx | exact (Hd12 x Hx Hx2)].
  - intros x [-> | Hx2] Hx; [apply Hnin; rewrite in_app_iff; left; exact Hx | exact (Hd21 x Hx2 Hx)].
Qed.

Lemma ring_remove_at_length : forall ring k,
  (k < length ring)%nat ->
  length (ring_remove_at ring k) = (length ring - 1)%nat.
Proof.
  intros ring k Hk.
  unfold ring_remove_at; rewrite length_app, firstn_length_le, length_skipn by lia; lia.
Qed.

Lemma ring_remove_at_hd : forall sent xs k,
  (1 <= k)%nat ->
  ring_remove_at (sent :: xs) k = sent :: ring_remove_at xs (k - 1).
Proof.
  intros sent xs [|k'] Hk; [lia|].
  unfold ring_remove_at; replace (S k' - 1)%nat with k' by lia;
  replace (S k' + 1)%nat with (S (S k')) by lia; replace (k' + 1)%nat with (S k') by lia; reflexivity.
Qed.

Lemma ring_remove_at_nth_lt : forall ring k d i,
  (k < length ring)%nat ->
  (i < k)%nat ->
  nth i (ring_remove_at ring k) d = nth i ring d.
Proof.
  intros ring k d i Hk Hi.
  unfold ring_remove_at; rewrite app_nth1 by (rewrite firstn_length_le; lia); rewrite nth_firstn; rewrite (proj2 (Nat.ltb_lt _ _)) by lia; reflexivity.
Qed.

Lemma ring_remove_at_nth_ge : forall ring k d i,
  (k < length ring)%nat ->
  (k <= i)%nat ->
  nth i (ring_remove_at ring k) d = nth (i + 1) ring d.
Proof.
  intros ring k d i Hk Hi.
  unfold ring_remove_at; rewrite app_nth2 by (rewrite firstn_length_le; lia).
  rewrite firstn_length_le by lia; rewrite nth_skipn; f_equal; lia.
Qed.

Lemma ring_remove_at_in : forall ring k d x,
  (k < length ring)%nat ->
  NoDup ring ->
  In x (ring_remove_at ring k) <-> In x ring /\ x <> nth k ring d.
Proof.
  intros ring k d x Hk Hnd.
  split.
  - intros Hin.
    apply (In_nth _ _ d) in Hin; destruct Hin as [i [Hi Hxi]].
    rewrite ring_remove_at_length in Hi by exact Hk.
    destruct (lt_dec i k) as [Hlt | Hge].
    + rewrite ring_remove_at_nth_lt in Hxi by lia; subst x.
      split; [apply nth_In; lia|].
      intro Heq; pose proof (NoDup_nth ring d) as [Himp _].
      pose proof (Himp Hnd i k ltac:(lia) Hk Heq); lia.
    + rewrite ring_remove_at_nth_ge in Hxi by lia; subst x.
      split; [apply nth_In; lia|].
      intro Heq; pose proof (NoDup_nth ring d) as [Himp _].
      pose proof (Himp Hnd (i + 1)%nat k ltac:(lia) Hk Heq); lia.
  - intros [Hin Hne].
    apply (In_nth _ _ d) in Hin; destruct Hin as [i [Hi Hxi]]; subst x.
    assert (Hik : i <> k) by (intro; subst; exact (Hne eq_refl)).
    destruct (lt_dec i k) as [Hlt | Hge].
    + rewrite <- (ring_remove_at_nth_lt ring k d i Hk Hlt).
      apply nth_In; rewrite ring_remove_at_length; lia.
    + replace i with ((i - 1) + 1)%nat by lia.
      rewrite <- (ring_remove_at_nth_ge ring k d (i - 1)%nat Hk ltac:(lia)).
      apply nth_In; rewrite ring_remove_at_length; lia.
Qed.

Lemma ring_remove_at_nodup : forall ring k,
  (k < length ring)%nat ->
  NoDup ring ->
  NoDup (ring_remove_at ring k).
Proof.
  intros ring k Hk Hnd.
  pose proof (firstn_skipn k ring) as Hfs.
  destruct (skipn k ring) as [|hd tl] eqn:Esk.
  - pose proof (length_skipn k ring) as Hl; rewrite Esk in Hl; simpl in Hl; lia.
  - assert (Hsk1 : skipn (k + 1) ring = tl).
    { replace (k + 1)%nat with (1 + k)%nat by lia; rewrite <- skipn_skipn, Esk; reflexivity. }
    unfold ring_remove_at; rewrite Hsk1.
    rewrite <- Hfs in Hnd.
    rewrite nodup_app_iff in Hnd |- *.
    destruct Hnd as [H1 [H2 [H12 H21]]]; inversion H2; subst.
    repeat split; try assumption.
    + intros x Hx Hxt; apply (H12 x Hx); right; exact Hxt.
    + intros x Hxt Hx; apply (H21 x); [right; exact Hxt | exact Hx].
Qed.

(* ========================================================================= *)
(* 3. Doubly-linked list structural invariant on CompCert Memory             *)
(* ========================================================================= *)

Definition ring_pairwise_disj (ring : list node_addr) : Prop :=
  forall i j d,
    (i < length ring)%nat ->
    (j < length ring)%nat ->
    i <> j ->
    region_disj (fst (nth i ring d)) (snd (nth i ring d)) list_item_size
                (fst (nth j ring d)) (snd (nth j ring d)) list_item_size.

Definition ring_nodes_disj_hdr (hb : block) (ho : Z) (xs : list node_addr) : Prop :=
  forall nd, In nd xs -> region_disj hb ho list_hdr_size (fst nd) (snd nd) list_item_size.

Definition valid_dlist_geom (bs : block -> Z) (m : mem)
  (hb : block) (ho : Z) (xs : list node_addr) (hi : Z) : Prop :=
  let ring := (hb, ho + list_off_sent) :: xs in
  valid_list_hdr bs m (hb, ho) /\
  NoDup ring /\
  (forall nd, In nd xs -> valid_item_region bs m nd) /\
  ring_nodes_disj_hdr hb ho xs /\
  ring_pairwise_disj ring /\
  Z.of_nat (length xs) <= hi /\
  hi <= u32_max.

Definition valid_dlist_links (m : mem) (hb : block) (ho : Z) (xs : list node_addr) : Prop :=
  let sent := (hb, ho + list_off_sent) in
  let ring := sent :: xs in
  (exists idx_nd,
     In idx_nd ring /\
     Mem.load Mptr m hb (ho + list_off_idx) = Some (Vptr (fst idx_nd) (Ptrofs.repr (snd idx_nd)))) /\
  (exists n_i,
     Mem.load Mint32 m hb (ho + list_off_num) = Some (Vint n_i) /\
     Int.unsigned n_i = Z.of_nat (length xs)) /\
  (forall i, (i < length ring)%nat ->
     let nd := nth i ring sent in
     let nxt := ring_next ring sent i in
     let prv := ring_prev ring sent i in
     Mem.load Mptr m (fst nd) (snd nd + item_off_next) =
       Some (Vptr (fst nxt) (Ptrofs.repr (snd nxt))) /\
     Mem.load Mptr m (fst nd) (snd nd + item_off_prev) =
       Some (Vptr (fst prv) (Ptrofs.repr (snd prv)))).

Definition valid_dlist (bs : block -> Z) (m : mem)
  (hb : block) (ho : Z) (xs : list node_addr) (hi : Z) : Prop :=
  valid_dlist_geom bs m hb ho xs hi /\
  valid_dlist_links m hb ho xs.

Lemma valid_dlist_ring_item_valid : forall bs m hb ho xs hi nd,
  valid_dlist_geom bs m hb ho xs hi ->
  In nd ((hb, ho + list_off_sent) :: xs) ->
  valid_item_region bs m nd.
Proof.
  intros bs m hb ho xs hi nd [Hhdr [_ [Hxs _]]] [<- | Hin].
  - apply valid_list_hdr_sentinel; exact Hhdr.
  - exact (Hxs nd Hin).
Qed.

Lemma valid_dlist_nonempty_sent_next : forall bs m hb ho xs hi,
  valid_dlist bs m hb ho xs hi ->
  xs <> nil ->
  exists nd,
    In nd xs /\
    Mem.load Mptr m hb (ho + list_off_sent + item_off_next) =
      Some (Vptr (fst nd) (Ptrofs.repr (snd nd))).
Proof.
  intros bs m hb ho xs hi [_ [_ [_ Hlnk]]] Hne.
  destruct xs as [|x0 xs']; [contradiction|].
  specialize (Hlnk 0%nat ltac:(simpl; lia)).
  destruct Hlnk as [Hnxt _].
  unfold ring_next, ring_next_idx in Hnxt; cbn [length] in Hnxt.
  replace (0 + 1)%nat with 1%nat in Hnxt by lia.
  rewrite (Nat.mod_small 1 (S (S (length xs')))) in Hnxt by lia.
  simpl in Hnxt; exists x0; split; [left; reflexivity | exact Hnxt].
Qed.

(* Promotion lemmas: init, insert, remove *)

Lemma valid_dlist_init_ok : forall bs m hb ho,
  valid_list_hdr bs m (hb, ho) ->
  Mem.load Mptr m hb (ho + list_off_idx) = Some (Vptr hb (Ptrofs.repr (ho + list_off_sent))) ->
  Mem.load Mptr m hb (ho + list_off_sent + item_off_next) = Some (Vptr hb (Ptrofs.repr (ho + list_off_sent))) ->
  Mem.load Mptr m hb (ho + list_off_sent + item_off_prev) = Some (Vptr hb (Ptrofs.repr (ho + list_off_sent))) ->
  Mem.load Mint32 m hb (ho + list_off_num) = Some (Vint Int.zero) ->
  valid_dlist bs m hb ho nil 0.
Proof.
  intros bs m hb ho Hhdr Hidx Hnxt Hprv Hnum.
  unfold valid_dlist, valid_dlist_geom, valid_dlist_links.
  split.
  - split; [exact Hhdr | split; [|split; [|split; [|split; [|split]]]]].
    + constructor; [intros [] | constructor].
    + intros _ [].
    + intros _ [].
    + intros i j d Hi Hj Hne; simpl in *; lia.
    + simpl; lia.
    + unfold u32_max; lia.
  - split; [|split].
    + exists (hb, ho + list_off_sent); split; [left; reflexivity | exact Hidx].
    + exists Int.zero; split; [exact Hnum | reflexivity].
    + intros i Hi; simpl in Hi; assert (i = 0%nat) by lia; subst i.
      unfold ring_next, ring_prev, ring_next_idx, ring_prev_idx; simpl; split; assumption.
Qed.

Lemma valid_dlist_insert_ok : forall bs m hb ho xs hi new_nd k,
  valid_dlist_geom bs m hb ho xs hi ->
  hi < u32_max ->
  valid_item_region bs m new_nd ->
  region_disj hb ho list_hdr_size (fst new_nd) (snd new_nd) list_item_size ->
  (forall nd, In nd ((hb, ho + list_off_sent) :: xs) ->
     region_disj (fst new_nd) (snd new_nd) list_item_size (fst nd) (snd nd) list_item_size) ->
  (k < length ((hb, (ho + list_off_sent)%Z) :: xs))%nat ->
  let sent := (hb, ho + list_off_sent) in
  let ring := sent :: xs in
  let p_nd := nth k ring sent in
  let n_nd := ring_next ring sent k in
  (exists idx_nd,
     In idx_nd ring /\
     Mem.load Mptr m hb (ho + list_off_idx) = Some (Vptr (fst idx_nd) (Ptrofs.repr (snd idx_nd)))) ->
  (exists n_i,
     Mem.load Mint32 m hb (ho + list_off_num) = Some (Vint n_i) /\
     Int.unsigned n_i = Z.of_nat (length xs) + 1) ->
  Mem.load Mptr m (fst new_nd) (snd new_nd + item_off_next) =
    Some (Vptr (fst n_nd) (Ptrofs.repr (snd n_nd))) ->
  Mem.load Mptr m (fst new_nd) (snd new_nd + item_off_prev) =
    Some (Vptr (fst p_nd) (Ptrofs.repr (snd p_nd))) ->
  (forall i, (i < length ring)%nat ->
     let nd := nth i ring sent in
     let nxt := if Nat.eqb i k then new_nd else ring_next ring sent i in
     let prv := if Nat.eqb i (ring_next_idx (length ring) k) then new_nd else ring_prev ring sent i in
     Mem.load Mptr m (fst nd) (snd nd + item_off_next) =
       Some (Vptr (fst nxt) (Ptrofs.repr (snd nxt))) /\
     Mem.load Mptr m (fst nd) (snd nd + item_off_prev) =
       Some (Vptr (fst prv) (Ptrofs.repr (snd prv)))) ->
  valid_dlist bs m hb ho (firstn k xs ++ new_nd :: skipn k xs) (hi + 1).
Proof.
  intros bs m hb ho xs hi new_nd k Hgeom Hhi Hnew Hdisj_hdr Hdisj_ring Hk sent ring p_nd n_nd
         Hidx Hnum Hnew_nxt Hnew_prv Hlnks.
  destruct Hgeom as [Hhdr [Hnd [Hxs [Hdh [Hpw [Hlen _]]]]]].
  change ((hb, ho + list_off_sent) :: xs) with ring in *.
  assert (Hring_eq : (hb, ho + list_off_sent) :: (firstn k xs ++ new_nd :: skipn k xs) =
                     ring_insert_after ring k new_nd)
    by (symmetry; apply ring_insert_after_hd).
  assert (Hnin : ~ In new_nd ring).
  { intro Hin; specialize (Hdisj_ring new_nd Hin).
    unfold region_disj, list_item_size in Hdisj_ring; lia. }
  assert (Hlen_new : length (firstn k xs ++ new_nd :: skipn k xs) = S (length xs)).
  { pose proof (ring_insert_after_length ring k new_nd Hk) as Hl.
    rewrite <- Hring_eq in Hl; simpl in Hl; lia. }
  unfold valid_dlist, valid_dlist_geom, valid_dlist_links.
  split.
  - split; [exact Hhdr | split; [|split; [|split; [|split; [|split]]]]].
    + rewrite Hring_eq; apply ring_insert_after_nodup; assumption.
    + intros nd Hin.
      assert (Hin' : In nd (ring_insert_after ring k new_nd)) by (rewrite <- Hring_eq; right; exact Hin).
      apply (ring_insert_after_in ring k new_nd nd Hk) in Hin'.
      destruct Hin' as [-> | [<- | Hin2]]; [exact Hnew | apply valid_list_hdr_sentinel; exact Hhdr | exact (Hxs nd Hin2)].
    + intros nd Hin.
      assert (Hin' : In nd (ring_insert_after ring k new_nd)) by (rewrite <- Hring_eq; right; exact Hin).
      apply (ring_insert_after_in ring k new_nd nd Hk) in Hin'.
      destruct Hin' as [-> | [Heq | Hin2]]; [exact Hdisj_hdr | | exact (Hdh nd Hin2)].
      exfalso; assert (Hnd' : NoDup (ring_insert_after ring k new_nd))
        by (apply ring_insert_after_nodup; assumption).
      rewrite <- Hring_eq in Hnd'; inversion Hnd' as [|? ? Hns _]; subst; exact (Hns Hin).
    + rewrite Hring_eq; intros i j d Hi Hj Hneq.
      rewrite ring_insert_after_length in Hi, Hj by exact Hk.
      destruct (Nat.eq_dec i (k + 1)) as [-> | Hi_ne];
      destruct (Nat.eq_dec j (k + 1)) as [-> | Hj_ne]; try contradiction.
      * rewrite ring_insert_after_nth_eq by exact Hk.
        destruct (le_lt_dec j k) as [Hjle | Hjgt].
        -- rewrite ring_insert_after_nth_lt by lia; apply Hdisj_ring, nth_In; lia.
        -- rewrite ring_insert_after_nth_gt by lia; apply Hdisj_ring, nth_In; lia.
      * rewrite ring_insert_after_nth_eq by exact Hk; apply region_disj_sym.
        destruct (le_lt_dec i k) as [Hile | Higt].
        -- rewrite ring_insert_after_nth_lt by lia; apply Hdisj_ring, nth_In; lia.
        -- rewrite ring_insert_after_nth_gt by lia; apply Hdisj_ring, nth_In; lia.
      * destruct (le_lt_dec i k) as [Hile | Higt]; destruct (le_lt_dec j k) as [Hjle | Hjgt].
        -- rewrite !(ring_insert_after_nth_lt ring k new_nd d i Hk Hile), !(ring_insert_after_nth_lt ring k new_nd d j Hk Hjle);
           apply (Hpw i j d); [exact (Nat.le_lt_trans _ _ _ Hile Hk) | exact (Nat.le_lt_trans _ _ _ Hjle Hk) | exact Hneq].
        -- rewrite !(ring_insert_after_nth_lt ring k new_nd d i Hk Hile), !(ring_insert_after_nth_gt ring k new_nd d j Hk ltac:(lia));
           apply (Hpw i (j - 1)%nat d); [exact (Nat.le_lt_trans _ _ _ Hile Hk) | change (length ((hb, ho + list_off_sent) :: xs)) with (length ring); clear - Hj Hjgt Hj_ne; lia | clear - Hile Hjgt Hj_ne; lia].
        -- rewrite !(ring_insert_after_nth_gt ring k new_nd d i Hk ltac:(lia)), !(ring_insert_after_nth_lt ring k new_nd d j Hk Hjle);
           apply (Hpw (i - 1)%nat j d); [change (length ((hb, ho + list_off_sent) :: xs)) with (length ring); clear - Hi Higt Hi_ne; lia | exact (Nat.le_lt_trans _ _ _ Hjle Hk) | clear - Higt Hi_ne Hjle; lia].
        -- rewrite !(ring_insert_after_nth_gt ring k new_nd d i Hk ltac:(lia)), !(ring_insert_after_nth_gt ring k new_nd d j Hk ltac:(lia));
           apply (Hpw (i - 1)%nat (j - 1)%nat d); [change (length ((hb, ho + list_off_sent) :: xs)) with (length ring); clear - Hi Higt Hi_ne; lia | change (length ((hb, ho + list_off_sent) :: xs)) with (length ring); clear - Hj Hjgt Hj_ne; lia | clear - Higt Hjgt Hneq; lia].
    + rewrite Hlen_new; lia.
    + lia.
  - split; [|split].
    + destruct Hidx as [idx_nd [Hini Hldi]]; exists idx_nd; split; [|exact Hldi].
      rewrite Hring_eq; apply (ring_insert_after_in ring k new_nd idx_nd Hk); right; exact Hini.
    + destruct Hnum as [n_i [Hldn Hn]]; exists n_i; split; [exact Hldn | rewrite Hlen_new; lia].
    + rewrite Hring_eq; intros i Hi; cbv zeta; fold sent.
      rewrite ring_insert_after_length in Hi by exact Hk.
      remember (length ring) as N eqn:EN.
      assert (HlenN : @length node_addr ring = N) by (rewrite EN; reflexivity).
      assert (Hk_orig : (k < length ring)%nat) by (rewrite <- EN; exact Hk).
      assert (HiN : (i < S N)%nat) by (rewrite EN; exact Hi).
      assert (HN : (0 < N)%nat) by (rewrite EN; unfold ring; simpl; lia).
      destruct (Nat.eq_dec i (k + 1)) as [-> | Hine].
      * rewrite ring_insert_after_nth_eq by exact Hk_orig.
        unfold ring_next, ring_prev, ring_next_idx, ring_prev_idx.
        rewrite ring_insert_after_length by exact Hk_orig; rewrite HlenN.
        split.
        -- destruct (Nat.eq_dec (k + 1) N) as [Heq | Hne].
           ++ replace (k + 1 + 1)%nat with (S N) by lia.
              rewrite Nat.Div0.mod_same.
              rewrite ring_insert_after_nth_lt by lia.
              assert (Hnx0 : ring_next ring sent k = nth 0 ring sent)
                by (unfold ring_next, ring_next_idx; rewrite HlenN, Heq, Nat.Div0.mod_same; reflexivity).
              unfold n_nd in Hnew_nxt; rewrite Hnx0 in Hnew_nxt; exact Hnew_nxt.
           ++ rewrite Nat.mod_small by lia.
              rewrite ring_insert_after_nth_gt by lia.
              replace (k + 1 + 1 - 1)%nat with (k + 1)%nat by lia.
              assert (Hnxk : ring_next ring sent k = nth (k + 1) ring sent)
                by (unfold ring_next, ring_next_idx; rewrite HlenN, Nat.mod_small; [reflexivity | lia]).
              unfold n_nd in Hnew_nxt; rewrite Hnxk in Hnew_nxt; exact Hnew_nxt.
        -- replace (k + 1 + S N - 1)%nat with (k + S N)%nat by lia.
           rewrite nat_mod_add_1; rewrite Nat.mod_small by lia.
           rewrite ring_insert_after_nth_lt by lia; exact Hnew_prv.
      * destruct (le_lt_dec i k) as [Hile | Higt].
        -- rewrite ring_insert_after_nth_lt by lia.
           destruct (Hlnks i ltac:(lia)) as [Hni Hpi].
           unfold n_nd, p_nd, ring_next, ring_prev, ring_next_idx, ring_prev_idx in *.
           rewrite ring_insert_after_length by exact Hk_orig; rewrite HlenN in *.
           split.
           ++ destruct (Nat.eq_dec i k) as [-> | Hik].
              ** rewrite Nat.eqb_refl in Hni.
                 rewrite Nat.mod_small by lia.
                 rewrite ring_insert_after_nth_eq by exact Hk_orig; exact Hni.
              ** rewrite (proj2 (Nat.eqb_neq _ _) Hik) in Hni.
                 rewrite Nat.mod_small in Hni by lia; rewrite Nat.mod_small by lia.
                 rewrite ring_insert_after_nth_lt by lia; exact Hni.
           ++ destruct (Nat.eq_dec i 0) as [-> | Hi0].
              ** destruct (Nat.eq_dec (k + 1) N) as [HkN | HkN].
                 --- assert (Hkn : ((k + 1) mod N = 0)%nat) by (rewrite HkN; apply Nat.Div0.mod_same).
                     rewrite Hkn in Hpi; simpl in Hpi.
                     replace (0 + S N - 1)%nat with (k + 1)%nat by lia.
                     rewrite Nat.mod_small by lia; rewrite ring_insert_after_nth_eq by exact Hk_orig; exact Hpi.
                 --- assert (Hkn : (0 <> (k + 1) mod N)%nat) by (rewrite Nat.mod_small; lia).
                     rewrite (proj2 (Nat.eqb_neq _ _) Hkn) in Hpi.
                     replace (0 + N - 1)%nat with (N - 1)%nat in Hpi by lia.
                     rewrite Nat.mod_small in Hpi by lia.
                     replace (0 + S N - 1)%nat with N by lia.
                     rewrite Nat.mod_small by lia.
                     rewrite ring_insert_after_nth_gt by lia; exact Hpi.
              ** assert (Hkn : (i <> (k + 1) mod N)%nat).
                 { destruct (Nat.eq_dec (k + 1) N) as [HkN | HkN];
                   [rewrite HkN, Nat.Div0.mod_same; lia | rewrite Nat.mod_small; lia]. }
                 rewrite (proj2 (Nat.eqb_neq _ _) Hkn) in Hpi.
                 replace (i + N - 1)%nat with ((i - 1) + N)%nat in Hpi by lia.
                 rewrite nat_mod_add_1 in Hpi; rewrite Nat.mod_small in Hpi by lia.
                 replace (i + S N - 1)%nat with ((i - 1) + S N)%nat by lia.
                 rewrite nat_mod_add_1; rewrite Nat.mod_small by lia.
                 rewrite ring_insert_after_nth_lt by lia; exact Hpi.
        -- rewrite ring_insert_after_nth_gt by lia.
           destruct (Hlnks (i - 1)%nat ltac:(lia)) as [Hni Hpi].
           unfold n_nd, p_nd, ring_next, ring_prev, ring_next_idx, ring_prev_idx in *.
           rewrite ring_insert_after_length by exact Hk_orig; rewrite HlenN in *.
           assert (Hik : (i - 1 <> k)%nat) by lia.
           rewrite (proj2 (Nat.eqb_neq _ _) Hik) in Hni.
           split.
           ++ destruct (Nat.eq_dec i N) as [-> | HiN_ne].
              ** replace (N - 1 + 1)%nat with N in Hni by lia.
                 rewrite Nat.Div0.mod_same in Hni.
                 replace (N + 1)%nat with (S N) by lia; rewrite Nat.Div0.mod_same.
                 rewrite ring_insert_after_nth_lt by lia; exact Hni.
              ** replace (i - 1 + 1)%nat with i in Hni by lia.
                 rewrite Nat.mod_small in Hni by lia; rewrite Nat.mod_small by lia.
                 rewrite ring_insert_after_nth_gt by lia.
                 replace (i + 1 - 1)%nat with i by lia; exact Hni.
           ++ destruct (Nat.eq_dec (i - 1) (k + 1)) as [Heq | Hne2].
              ** assert (Hkm : ((k + 1) mod N = k + 1)%nat) by (apply Nat.mod_small; lia).
                 rewrite Hkm, Heq, Nat.eqb_refl in Hpi.
                 replace (i + S N - 1)%nat with ((k + 1) + S N)%nat by lia.
                 rewrite nat_mod_add_1; rewrite Nat.mod_small by lia.
                 rewrite ring_insert_after_nth_eq by exact Hk_orig; rewrite Heq; exact Hpi.
              ** assert (Hkm : ((i - 1) <> (k + 1) mod N)%nat) by (rewrite Nat.mod_small; lia).
                 rewrite (proj2 (Nat.eqb_neq _ _) Hkm) in Hpi.
                 replace (i - 1 + N - 1)%nat with ((i - 2) + N)%nat in Hpi by lia.
                 rewrite nat_mod_add_1 in Hpi; rewrite Nat.mod_small in Hpi by lia.
                 replace (i + S N - 1)%nat with ((i - 1) + S N)%nat by lia.
                 rewrite nat_mod_add_1; rewrite Nat.mod_small by lia.
                 rewrite ring_insert_after_nth_gt by lia.
                 replace (i - 1 - 1)%nat with (i - 2)%nat by lia; exact Hpi.
Qed.

Lemma valid_dlist_remove_ok : forall bs m hb ho xs hi k,
  valid_dlist_geom bs m hb ho xs hi ->
  (1 <= k < length ((hb, (ho + list_off_sent)%Z) :: xs))%nat ->
  let sent := (hb, ho + list_off_sent) in
  let ring := sent :: xs in
  let item_nd := nth k ring sent in
  let p_nd := ring_prev ring sent k in
  let n_nd := ring_next ring sent k in
  (exists idx_nd,
     In idx_nd ring /\
     idx_nd <> item_nd /\
     Mem.load Mptr m hb (ho + list_off_idx) = Some (Vptr (fst idx_nd) (Ptrofs.repr (snd idx_nd)))) ->
  (exists n_i,
     Mem.load Mint32 m hb (ho + list_off_num) = Some (Vint n_i) /\
     Int.unsigned n_i = Z.of_nat (length xs) - 1) ->
  (forall i, (i < length ring)%nat -> i <> k ->
     let nd := nth i ring sent in
     let nxt := if Nat.eqb i (ring_prev_idx (length ring) k) then n_nd else ring_next ring sent i in
     let prv := if Nat.eqb i (ring_next_idx (length ring) k) then p_nd else ring_prev ring sent i in
     Mem.load Mptr m (fst nd) (snd nd + item_off_next) =
       Some (Vptr (fst nxt) (Ptrofs.repr (snd nxt))) /\
     Mem.load Mptr m (fst nd) (snd nd + item_off_prev) =
       Some (Vptr (fst prv) (Ptrofs.repr (snd prv)))) ->
  valid_dlist bs m hb ho (ring_remove_at xs (k - 1)) hi /\
  valid_item_region bs m item_nd /\
  region_disj hb ho list_hdr_size (fst item_nd) (snd item_nd) list_item_size /\
  (forall nd, In nd ((hb, ho + list_off_sent) :: ring_remove_at xs (k - 1)) ->
     region_disj (fst item_nd) (snd item_nd) list_item_size (fst nd) (snd nd) list_item_size).
Proof.
  intros bs m hb ho xs hi k Hgeom Hk sent ring item_nd p_nd n_nd Hidx Hnum Hlnks.
  destruct Hgeom as [Hhdr [Hnd [Hxs [Hdh [Hpw [Hlen Hhi]]]]]].
  change ((hb, ho + list_off_sent) :: xs) with ring in *.
  assert (Hk_xs : (1 <= k < S (length xs))%nat) by (exact Hk).
  assert (Hk_ring : (k < @length node_addr ring)%nat) by (exact (proj2 Hk)).
  assert (Hring_eq : (hb, ho + list_off_sent) :: ring_remove_at xs (k - 1) =
                     ring_remove_at ring k)
    by (symmetry; apply ring_remove_at_hd; lia).
  assert (Hitem_in_xs : In item_nd xs).
  { unfold item_nd, ring; destruct k as [|k']; [lia | simpl; apply nth_In; unfold ring in Hk; simpl in Hk; lia]. }
  assert (Hlen_rem : length (ring_remove_at xs (k - 1)) = (length xs - 1)%nat).
  { apply ring_remove_at_length; unfold ring in Hk; simpl in Hk; lia. }
  split; [unfold valid_dlist, valid_dlist_geom, valid_dlist_links; split;
          [split; [exact Hhdr | split; [|split; [|split; [|split; [|split]]]]] | split; [|split]]
         | split; [|split]].
  - rewrite Hring_eq; apply ring_remove_at_nodup; [lia | exact Hnd].
  - intros nd Hin.
    assert (Hin' : In nd (ring_remove_at ring k)) by (rewrite <- Hring_eq; right; exact Hin).
    apply (ring_remove_at_in ring k sent nd ltac:(lia) Hnd) in Hin'.
    destruct Hin' as [[<- | Hin2] _]; [apply valid_list_hdr_sentinel; exact Hhdr | exact (Hxs nd Hin2)].
  - intros nd Hin.
    assert (Hin' : In nd (ring_remove_at ring k)) by (rewrite <- Hring_eq; right; exact Hin).
    apply (ring_remove_at_in ring k sent nd ltac:(lia) Hnd) in Hin'.
    destruct Hin' as [[Heq | Hin2] _]; [|exact (Hdh nd Hin2)].
    exfalso; pose proof (ring_remove_at_nodup ring k ltac:(lia) Hnd) as Hnd'.
    rewrite <- Hring_eq in Hnd'; inversion Hnd' as [|? ? Hns _]; subst; exact (Hns Hin).
  - rewrite Hring_eq; intros i j d Hi Hj Hneq.
    rewrite ring_remove_at_length in Hi, Hj by lia.
    destruct (lt_dec i k) as [Hilt | Hige]; destruct (lt_dec j k) as [Hjlt | Hjge].
    + rewrite !(ring_remove_at_nth_lt ring k d i ltac:(lia) Hilt), !(ring_remove_at_nth_lt ring k d j ltac:(lia) Hjlt);
      apply (Hpw i j d); change (length ((hb, ho + list_off_sent) :: xs)) with (length ring); lia.
    + rewrite !(ring_remove_at_nth_lt ring k d i ltac:(lia) Hilt), !(ring_remove_at_nth_ge ring k d j ltac:(lia) ltac:(lia));
      apply (Hpw i (j + 1)%nat d); change (length ((hb, ho + list_off_sent) :: xs)) with (length ring); lia.
    + rewrite !(ring_remove_at_nth_ge ring k d i ltac:(lia) ltac:(lia)), !(ring_remove_at_nth_lt ring k d j ltac:(lia) Hjlt);
      apply (Hpw (i + 1)%nat j d); change (length ((hb, ho + list_off_sent) :: xs)) with (length ring); lia.
    + rewrite !(ring_remove_at_nth_ge ring k d i ltac:(lia) ltac:(lia)), !(ring_remove_at_nth_ge ring k d j ltac:(lia) ltac:(lia));
      apply (Hpw (i + 1)%nat (j + 1)%nat d); change (length ((hb, ho + list_off_sent) :: xs)) with (length ring); lia.
  - rewrite Hlen_rem; lia.
  - exact Hhi.
  - destruct Hidx as [idx_nd [Hini [Hne Hldi]]]; exists idx_nd; split; [|exact Hldi].
    rewrite Hring_eq; apply (ring_remove_at_in ring k sent idx_nd ltac:(lia) Hnd); split; assumption.
  - destruct Hnum as [n_i [Hldn Hn]]; exists n_i; split; [exact Hldn | rewrite Hlen_rem; unfold ring in Hk; simpl in Hk; lia].
  - rewrite Hring_eq; intros i Hi; cbv zeta; fold sent.
    rewrite ring_remove_at_length in Hi by lia.
    remember (length ring) as N eqn:EN.
    assert (HlenN : @length node_addr ring = N) by (rewrite EN; reflexivity).
    assert (Hk_orig : (1 <= k < length ring)%nat) by (rewrite <- EN; exact Hk).
    assert (HiN : (i < N - 1)%nat) by (rewrite EN; exact Hi).
    assert (HN : (2 <= N)%nat) by (rewrite EN; unfold ring; simpl in *; lia).
    destruct (lt_dec i k) as [Hilt | Hige].
    + rewrite ring_remove_at_nth_lt by lia.
      destruct (Hlnks i ltac:(lia) ltac:(lia)) as [Hni Hpi].
      unfold n_nd, p_nd, ring_next, ring_prev, ring_next_idx, ring_prev_idx in *.
      rewrite ring_remove_at_length by lia; rewrite HlenN in *.
      split.
      * destruct (Nat.eq_dec (i + 1) k) as [Heqk | Hnek].
        -- assert (Hp_eq : ((k + N - 1) mod N = i)%nat).
           { replace (k + N - 1)%nat with (i + N)%nat by lia.
             rewrite nat_mod_add_1; apply Nat.mod_small; lia. }
           rewrite Hp_eq, Nat.eqb_refl in Hni.
           destruct (Nat.eq_dec (k + 1) N) as [HkN | HkN].
           ++ rewrite HkN, Nat.Div0.mod_same in Hni.
              replace (i + 1)%nat with (N - 1)%nat by lia; rewrite Nat.Div0.mod_same.
              rewrite ring_remove_at_nth_lt by lia; exact Hni.
           ++ rewrite Nat.mod_small in Hni by lia.
              rewrite Nat.mod_small by lia.
              rewrite ring_remove_at_nth_ge by lia.
              replace (i + 1 + 1)%nat with (k + 1)%nat by lia; exact Hni.
        -- assert (Hp_ne : (i <> (k + N - 1) mod N)%nat).
           { replace (k + N - 1)%nat with ((k - 1) + N)%nat by lia.
             rewrite nat_mod_add_1; rewrite Nat.mod_small by lia; lia. }
           rewrite (proj2 (Nat.eqb_neq _ _) Hp_ne) in Hni.
           rewrite Nat.mod_small in Hni by lia; rewrite Nat.mod_small by lia.
           rewrite ring_remove_at_nth_lt by lia; exact Hni.
      * destruct (Nat.eq_dec i 0) as [-> | Hi0].
        -- destruct (Nat.eq_dec (k + 1) N) as [HkN | HkN].
           ++ rewrite HkN, Nat.Div0.mod_same in Hpi; simpl in Hpi.
              replace (k + N - 1)%nat with ((k - 1) + N)%nat in Hpi by lia.
              rewrite nat_mod_add_1 in Hpi; rewrite Nat.mod_small in Hpi by lia.
              replace (0 + (N - 1) - 1)%nat with (k - 1)%nat by lia.
              rewrite Nat.mod_small by lia; rewrite ring_remove_at_nth_lt by lia; exact Hpi.
           ++ assert (Hn_ne : (0 <> (k + 1) mod N)%nat) by (rewrite Nat.mod_small; lia).
              rewrite (proj2 (Nat.eqb_neq _ _) Hn_ne) in Hpi.
              replace (0 + N - 1)%nat with (N - 1)%nat in Hpi by lia; rewrite Nat.mod_small in Hpi by lia.
              replace (0 + (N - 1) - 1)%nat with (N - 2)%nat by lia; rewrite Nat.mod_small by lia.
              rewrite ring_remove_at_nth_ge by lia; replace (N - 2 + 1)%nat with (N - 1)%nat by lia; exact Hpi.
        -- assert (Hn_ne : (i <> (k + 1) mod N)%nat).
           { destruct (Nat.eq_dec (k + 1) N) as [HkN | HkN];
             [rewrite HkN, Nat.Div0.mod_same; lia | rewrite Nat.mod_small; lia]. }
           rewrite (proj2 (Nat.eqb_neq _ _) Hn_ne) in Hpi.
           replace (i + N - 1)%nat with ((i - 1) + N)%nat in Hpi by lia.
           rewrite nat_mod_add_1 in Hpi; rewrite Nat.mod_small in Hpi by lia.
           replace (i + (N - 1) - 1)%nat with ((i - 1) + (N - 1))%nat by lia.
           rewrite nat_mod_add_1; rewrite Nat.mod_small by lia.
           rewrite ring_remove_at_nth_lt by lia; exact Hpi.
    + rewrite ring_remove_at_nth_ge by lia.
      destruct (Hlnks (i + 1)%nat ltac:(lia) ltac:(lia)) as [Hni Hpi].
      unfold n_nd, p_nd, ring_next, ring_prev, ring_next_idx, ring_prev_idx in *.
      rewrite ring_remove_at_length by lia; rewrite HlenN in *.
      assert (Hp_ne : (i + 1 <> (k + N - 1) mod N)%nat).
      { replace (k + N - 1)%nat with ((k - 1) + N)%nat by lia.
        rewrite nat_mod_add_1; rewrite Nat.mod_small by lia; lia. }
      rewrite (proj2 (Nat.eqb_neq _ _) Hp_ne) in Hni.
      split.
      * destruct (Nat.eq_dec (i + 1) (N - 1)) as [Heq | Hne].
        -- replace (i + 1 + 1)%nat with N in Hni by lia; rewrite Nat.Div0.mod_same in Hni.
           replace (i + 1)%nat with (N - 1)%nat by lia; rewrite Nat.Div0.mod_same.
           rewrite ring_remove_at_nth_lt by lia; rewrite <- Heq; exact Hni.
        -- rewrite Nat.mod_small in Hni by lia; rewrite Nat.mod_small by lia.
           rewrite ring_remove_at_nth_ge by lia; exact Hni.
      * destruct (Nat.eq_dec i k) as [-> | Hik].
        -- assert (Hn_eq : ((k + 1) mod N = k + 1)%nat) by (apply Nat.mod_small; lia).
           rewrite Hn_eq, Nat.eqb_refl in Hpi.
           replace (k + N - 1)%nat with ((k - 1) + N)%nat in Hpi by lia.
           rewrite nat_mod_add_1 in Hpi; rewrite Nat.mod_small in Hpi by lia.
           replace (k + (N - 1) - 1)%nat with ((k - 1) + (N - 1))%nat by lia.
           rewrite nat_mod_add_1; rewrite Nat.mod_small by lia.
           rewrite ring_remove_at_nth_lt by lia; exact Hpi.
        -- assert (Hn_ne : (i + 1 <> (k + 1) mod N)%nat).
           { destruct (Nat.eq_dec (k + 1) N) as [HkN | HkN];
             [rewrite HkN, Nat.Div0.mod_same; lia | rewrite Nat.mod_small; lia]. }
           rewrite (proj2 (Nat.eqb_neq _ _) Hn_ne) in Hpi.
           replace (i + 1 + N - 1)%nat with (i + N)%nat in Hpi by lia.
           rewrite nat_mod_add_1 in Hpi; rewrite Nat.mod_small in Hpi by lia.
           replace (i + (N - 1) - 1)%nat with ((i - 1) + (N - 1))%nat by lia.
           rewrite nat_mod_add_1; rewrite Nat.mod_small by lia.
           rewrite ring_remove_at_nth_ge by lia.
           replace (i - 1 + 1)%nat with i by lia; exact Hpi.
  - exact (Hxs item_nd Hitem_in_xs).
  - exact (Hdh item_nd Hitem_in_xs).
  - intros nd Hin.
    rewrite Hring_eq in Hin; apply (In_nth _ _ sent) in Hin; destruct Hin as [j [Hj <-]].
    rewrite ring_remove_at_length in Hj by lia.
    destruct (lt_dec j k) as [Hjlt | Hjge].
    + rewrite ring_remove_at_nth_lt by lia; apply Hpw; lia.
    + rewrite ring_remove_at_nth_ge by lia; apply Hpw; lia.
Qed.

(* ========================================================================= *)
(* 4. Abstract list-pool state, world semantics, and phase invariants        *)
(* ========================================================================= *)

Record dl_list_entry : Type := mk_dl_list_entry {
  dle_id : Z;
  dle_var : Z;
  dle_off : Z;
  dle_hi : Z;
  dle_nonempty : bool;
}.

Record dl_list_alias : Type := mk_dl_list_alias {
  dla_var : Z;
  dla_lids : list Z;
  dla_nonempty : bool;
}.

Record dl_raw_entry : Type := mk_dl_raw_entry {
  dre_id : Z;
  dre_var : Z;
  dre_off : Z;
}.

Record dl_free_entry : Type := mk_dl_free_entry {
  dfe_id : Z;
  dfe_var : Z;
  dfe_off : Z;
}.

Record dl_node_var : Type := mk_dl_node_var {
  dnv_var : Z;
  dnv_lids : list Z;
  dnv_non_sent : bool;
  dnv_alias_var : Z; (* >0 means same active list as dla_var = dnv_alias_var *)
}.

Inductive dlist_phase : Type :=
  | DPNone
  | DPInit (rid : Z) (b_idx b_nxt b_prv b_num : bool)
  | DPInsert (lid fid : Z) (p_vars n_vars : list Z)
             (w_new_nxt w_new_prv w_n_prv w_p_nxt w_num : bool)
  | DPRemove (lid : Z) (item_vars p_vars n_vars : list Z)
             (w_n_prv w_p_nxt idx_safe item_cleared w_num : bool).

Record dlist_state : Type := mk_dlist_state {
  dl_lists : list dl_list_entry;
  dl_aliases : list dl_list_alias;
  dl_raws : list dl_raw_entry;
  dl_frees : list dl_free_entry;
  dl_nodes : list dl_node_var;
  dl_adj : list (Z * Z * Z);        (* (lid, p_var, n_var): n = p->next in lid *)
  dl_idx_vars : list (Z * Z);       (* (var, lid): var holds list->index of lid *)
  dl_num_vars : list (Z * Z * Z);   (* (var, lid, delta): var = list->num_items + delta (delta in {-1, 0, 1}) *)
  dl_num_alias : list (Z * Z);      (* (var, alias_var): var = alias_var->num_items *)
  dl_frames : list (Z * Z * Z);     (* (var, lo, hi): byte range disjoint from all lists/raws/frees *)
  dl_phase : dlist_phase;
}.

Definition empty_dlist_state : dlist_state :=
  mk_dlist_state nil nil nil nil nil nil nil nil nil nil DPNone.

(* Concrete witness world *)
Record dl_world_list : Type := mk_dl_world_list {
  dwl_id : Z;
  dwl_b : block;
  dwl_off : Z;
  dwl_xs : list node_addr;
  dwl_hi : Z;
}.

Record dl_world_reg : Type := mk_dl_world_reg {
  dwr_id : Z;
  dwr_b : block;
  dwr_off : Z;
}.

Record dlist_world : Type := mk_dlist_world {
  dw_lists : list dl_world_list;
  dw_raws : list dl_world_reg;
  dw_frees : list dl_world_reg;
}.

Definition find_wl (id : Z) (ls : list dl_world_list) : option dl_world_list :=
  find (fun w => Z.eqb (dwl_id w) id) ls.

Definition find_wr (id : Z) (rs : list dl_world_reg) : option dl_world_reg :=
  find (fun w => Z.eqb (dwr_id w) id) rs.

Definition wl_disj_reg (w : dl_world_list) (b : block) (o sz : Z) : Prop :=
  region_disj (dwl_b w) (dwl_off w) list_hdr_size b o sz /\
  forall nd, In nd (dwl_xs w) -> region_disj (fst nd) (snd nd) list_item_size b o sz.

Definition wl_disj_wl (w1 w2 : dl_world_list) : Prop :=
  wl_disj_reg w1 (dwl_b w2) (dwl_off w2) list_hdr_size /\
  forall nd, In nd (dwl_xs w2) -> wl_disj_reg w1 (fst nd) (snd nd) list_item_size.

Definition world_disj_ok (w : dlist_world) : Prop :=
  NoDup (map dwl_id (dw_lists w)) /\
  NoDup (map dwr_id (dw_raws w)) /\
  NoDup (map dwr_id (dw_frees w)) /\
  (forall w1 w2, In w1 (dw_lists w) -> In w2 (dw_lists w) -> dwl_id w1 <> dwl_id w2 -> wl_disj_wl w1 w2) /\
  (forall r1 r2, In r1 (dw_raws w) -> In r2 (dw_raws w) -> dwr_id r1 <> dwr_id r2 ->
     region_disj (dwr_b r1) (dwr_off r1) list_hdr_size (dwr_b r2) (dwr_off r2) list_hdr_size) /\
  (forall f1 f2, In f1 (dw_frees w) -> In f2 (dw_frees w) -> dwr_id f1 <> dwr_id f2 ->
     region_disj (dwr_b f1) (dwr_off f1) list_item_size (dwr_b f2) (dwr_off f2) list_item_size) /\
  (forall wl wr, In wl (dw_lists w) -> In wr (dw_raws w) ->
     dwl_id wl <> dwr_id wr /\ wl_disj_reg wl (dwr_b wr) (dwr_off wr) list_hdr_size) /\
  (forall wl wf, In wl (dw_lists w) -> In wf (dw_frees w) ->
     wl_disj_reg wl (dwr_b wf) (dwr_off wf) list_item_size) /\
  (forall wr wf, In wr (dw_raws w) -> In wf (dw_frees w) ->
     region_disj (dwr_b wr) (dwr_off wr) list_hdr_size (dwr_b wf) (dwr_off wf) list_item_size).

Definition phase_active_lid (ph : dlist_phase) : option Z :=
  match ph with
  | DPNone | DPInit _ _ _ _ _ => None
  | DPInsert lid _ _ _ _ _ _ _ _ => Some lid
  | DPRemove lid _ _ _ _ _ _ _ _ => Some lid
  end.

Definition gamma_dlist_phase (bs : block -> Z) (le : Clight.temp_env) (m : mem)
  (w : dlist_world) (ph : dlist_phase) : Prop :=
  match ph with
  | DPNone => True
  | DPInit rid b_idx b_nxt b_prv b_num =>
      exists wr,
        find_wr rid (dw_raws w) = Some wr /\
        (b_idx = true -> Mem.load Mptr m (dwr_b wr) (dwr_off wr + list_off_idx) =
                         Some (Vptr (dwr_b wr) (Ptrofs.repr (dwr_off wr + list_off_sent)))) /\
        (b_nxt = true -> Mem.load Mptr m (dwr_b wr) (dwr_off wr + list_off_sent + item_off_next) =
                         Some (Vptr (dwr_b wr) (Ptrofs.repr (dwr_off wr + list_off_sent)))) /\
        (b_prv = true -> Mem.load Mptr m (dwr_b wr) (dwr_off wr + list_off_sent + item_off_prev) =
                         Some (Vptr (dwr_b wr) (Ptrofs.repr (dwr_off wr + list_off_sent)))) /\
        (b_num = true -> Mem.load Mint32 m (dwr_b wr) (dwr_off wr + list_off_num) =
                         Some (Vint Int.zero))
  | DPInsert lid fid p_vars n_vars w_new_nxt w_new_prv w_n_prv w_p_nxt w_num =>
      exists wl wf k,
        find_wl lid (dw_lists w) = Some wl /\
        find_wr fid (dw_frees w) = Some wf /\
        dwl_hi wl < u32_max /\
        let sent := (dwl_b wl, dwl_off wl + list_off_sent) in
        let ring := sent :: dwl_xs wl in
        let new_nd := (dwr_b wf, dwr_off wf) in
        (k < length ring)%nat /\
        let p_nd := nth k ring sent in
        let n_nd := ring_next ring sent k in
        (forall v, In v p_vars -> v > 0 /\ Maps.PTree.get (pos_of_z v) le = Some (Vptr (fst p_nd) (Ptrofs.repr (snd p_nd)))) /\
        (forall v, In v n_vars -> v > 0 /\ Maps.PTree.get (pos_of_z v) le = Some (Vptr (fst n_nd) (Ptrofs.repr (snd n_nd)))) /\
        (exists idx_nd, In idx_nd ring /\
           Mem.load Mptr m (dwl_b wl) (dwl_off wl + list_off_idx) =
             Some (Vptr (fst idx_nd) (Ptrofs.repr (snd idx_nd)))) /\
        (exists n_i, Mem.load Mint32 m (dwl_b wl) (dwl_off wl + list_off_num) = Some (Vint n_i) /\
           Int.unsigned n_i = Z.of_nat (length (dwl_xs wl)) + (if w_num then 1 else 0)) /\
        (w_new_nxt = true ->
           Mem.load Mptr m (fst new_nd) (snd new_nd + item_off_next) =
             Some (Vptr (fst n_nd) (Ptrofs.repr (snd n_nd)))) /\
        (w_new_prv = true ->
           Mem.load Mptr m (fst new_nd) (snd new_nd + item_off_prev) =
             Some (Vptr (fst p_nd) (Ptrofs.repr (snd p_nd)))) /\
        (forall i, (i < length ring)%nat ->
           let nd := nth i ring sent in
           let nxt := if w_p_nxt && Nat.eqb i k then new_nd else ring_next ring sent i in
           let prv := if w_n_prv && Nat.eqb i (ring_next_idx (length ring) k) then new_nd else ring_prev ring sent i in
           Mem.load Mptr m (fst nd) (snd nd + item_off_next) =
             Some (Vptr (fst nxt) (Ptrofs.repr (snd nxt))) /\
           Mem.load Mptr m (fst nd) (snd nd + item_off_prev) =
             Some (Vptr (fst prv) (Ptrofs.repr (snd prv))))
  | DPRemove lid item_vars p_vars n_vars w_n_prv w_p_nxt idx_safe item_cleared w_num =>
      exists wl k,
        find_wl lid (dw_lists w) = Some wl /\
        let sent := (dwl_b wl, dwl_off wl + list_off_sent) in
        let ring := sent :: dwl_xs wl in
        (1 <= k < length ring)%nat /\
        let item_nd := nth k ring sent in
        let p_nd := ring_prev ring sent k in
        let n_nd := ring_next ring sent k in
        (forall v, In v item_vars -> v > 0 /\ Maps.PTree.get (pos_of_z v) le = Some (Vptr (fst item_nd) (Ptrofs.repr (snd item_nd)))) /\
        (forall v, In v p_vars -> v > 0 /\ Maps.PTree.get (pos_of_z v) le = Some (Vptr (fst p_nd) (Ptrofs.repr (snd p_nd)))) /\
        (forall v, In v n_vars -> v > 0 /\ Maps.PTree.get (pos_of_z v) le = Some (Vptr (fst n_nd) (Ptrofs.repr (snd n_nd)))) /\
        (exists idx_nd, In idx_nd ring /\
           (idx_safe = true -> idx_nd <> item_nd) /\
           Mem.load Mptr m (dwl_b wl) (dwl_off wl + list_off_idx) =
             Some (Vptr (fst idx_nd) (Ptrofs.repr (snd idx_nd)))) /\
        (exists n_i, Mem.load Mint32 m (dwl_b wl) (dwl_off wl + list_off_num) = Some (Vint n_i) /\
           Int.unsigned n_i = Z.of_nat (length (dwl_xs wl)) - (if w_num then 1 else 0)) /\
        (item_cleared = false ->
           Mem.load Mptr m (fst item_nd) (snd item_nd + item_off_next) =
             Some (Vptr (fst n_nd) (Ptrofs.repr (snd n_nd))) /\
           Mem.load Mptr m (fst item_nd) (snd item_nd + item_off_prev) =
             Some (Vptr (fst p_nd) (Ptrofs.repr (snd p_nd)))) /\
        (forall i, (i < length ring)%nat -> i <> k ->
           let nd := nth i ring sent in
           let nxt := if w_p_nxt && Nat.eqb i (ring_prev_idx (length ring) k) then n_nd else ring_next ring sent i in
           let prv := if w_n_prv && Nat.eqb i (ring_next_idx (length ring) k) then p_nd else ring_prev ring sent i in
           Mem.load Mptr m (fst nd) (snd nd + item_off_next) =
             Some (Vptr (fst nxt) (Ptrofs.repr (snd nxt))) /\
           Mem.load Mptr m (fst nd) (snd nd + item_off_prev) =
             Some (Vptr (fst prv) (Ptrofs.repr (snd prv))))
  end.

Definition gamma_dlist_world (bs : block -> Z) (le : Clight.temp_env) (m : mem)
  (dls : dlist_state) (w : dlist_world) : Prop :=
  world_disj_ok w /\
  (forall wl, In wl (dw_lists w) ->
     valid_dlist_geom bs m (dwl_b wl) (dwl_off wl) (dwl_xs wl) (dwl_hi wl) /\
     (phase_active_lid (dl_phase dls) <> Some (dwl_id wl) ->
        valid_dlist_links m (dwl_b wl) (dwl_off wl) (dwl_xs wl))) /\
  (forall wr, In wr (dw_raws w) -> valid_list_hdr bs m (dwr_b wr, dwr_off wr)) /\
  (forall wf, In wf (dw_frees w) -> valid_item_region bs m (dwr_b wf, dwr_off wf)) /\
  gamma_dlist_phase bs le m w (dl_phase dls) /\
  (forall e, In e (dl_lists dls) ->
     dle_var e > 0 /\ 0 <= dle_off e /\
     exists wl o,
       find_wl (dle_id e) (dw_lists w) = Some wl /\
       Maps.PTree.get (pos_of_z (dle_var e)) le = Some (Vptr (dwl_b wl) o) /\
       Ptrofs.unsigned o + dle_off e = dwl_off wl /\
       dwl_hi wl <= dle_hi e /\ dle_hi e <= u32_max /\
       (dle_nonempty e = true -> dwl_xs wl <> nil)) /\
  (forall a, In a (dl_aliases dls) ->
     dla_var a > 0 /\
     exists lid wl,
       In lid (dla_lids a) /\
       find_wl lid (dw_lists w) = Some wl /\
       Maps.PTree.get (pos_of_z (dla_var a)) le = Some (Vptr (dwl_b wl) (Ptrofs.repr (dwl_off wl))) /\
       (dla_nonempty a = true -> dwl_xs wl <> nil)) /\
  (forall r, In r (dl_raws dls) ->
     dre_var r > 0 /\ 0 <= dre_off r /\
     exists wr o,
       find_wr (dre_id r) (dw_raws w) = Some wr /\
       Maps.PTree.get (pos_of_z (dre_var r)) le = Some (Vptr (dwr_b wr) o) /\
       Ptrofs.unsigned o + dre_off r = dwr_off wr) /\
  (forall f, In f (dl_frees dls) ->
     dfe_var f > 0 /\ 0 <= dfe_off f /\
     exists wf o,
       find_wr (dfe_id f) (dw_frees w) = Some wf /\
       Maps.PTree.get (pos_of_z (dfe_var f)) le = Some (Vptr (dwr_b wf) o) /\
       Ptrofs.unsigned o + dfe_off f = dwr_off wf) /\
  (forall nv, In nv (dl_nodes dls) ->
     dnv_var nv > 0 /\
     exists lid wl nd,
       In lid (dnv_lids nv) /\
       find_wl lid (dw_lists w) = Some wl /\
       (if dnv_non_sent nv then In nd (dwl_xs wl)
        else In nd ((dwl_b wl, dwl_off wl + list_off_sent) :: dwl_xs wl)) /\
       Maps.PTree.get (pos_of_z (dnv_var nv)) le = Some (Vptr (fst nd) (Ptrofs.repr (snd nd))) /\
       (dnv_alias_var nv > 0 ->
          Maps.PTree.get (pos_of_z (dnv_alias_var nv)) le =
            Some (Vptr (dwl_b wl) (Ptrofs.repr (dwl_off wl))))) /\
  (forall lid pv nv, In (lid, pv, nv) (dl_adj dls) ->
     pv > 0 /\ nv > 0 /\
     exists wl k,
       find_wl lid (dw_lists w) = Some wl /\
       let sent := (dwl_b wl, dwl_off wl + list_off_sent) in
       let ring := sent :: dwl_xs wl in
       (k < length ring)%nat /\
       let p_nd := nth k ring sent in
       let n_nd := ring_next ring sent k in
       Maps.PTree.get (pos_of_z pv) le = Some (Vptr (fst p_nd) (Ptrofs.repr (snd p_nd))) /\
       Maps.PTree.get (pos_of_z nv) le = Some (Vptr (fst n_nd) (Ptrofs.repr (snd n_nd)))) /\
  (forall v lid, In (v, lid) (dl_idx_vars dls) ->
     v > 0 /\
     exists wl idx_nd,
       find_wl lid (dw_lists w) = Some wl /\
       Mem.load Mptr m (dwl_b wl) (dwl_off wl + list_off_idx) =
         Some (Vptr (fst idx_nd) (Ptrofs.repr (snd idx_nd))) /\
       Maps.PTree.get (pos_of_z v) le = Some (Vptr (fst idx_nd) (Ptrofs.repr (snd idx_nd)))) /\
  (forall v lid delta, In (v, lid, delta) (dl_num_vars dls) ->
     v > 0 /\ (-1 <= delta <= 1) /\
     exists wl n_i,
       find_wl lid (dw_lists w) = Some wl /\
       Mem.load Mint32 m (dwl_b wl) (dwl_off wl + list_off_num) = Some (Vint n_i) /\
       0 <= Int.unsigned n_i + delta <= u32_max /\
       Maps.PTree.get (pos_of_z v) le = Some (Vint (Int.repr (Int.unsigned n_i + delta)))) /\
  (forall v av, In (v, av) (dl_num_alias dls) ->
     v > 0 /\ av > 0 /\
     exists lid wl n_i,
       find_wl lid (dw_lists w) = Some wl /\
       Maps.PTree.get (pos_of_z av) le = Some (Vptr (dwl_b wl) (Ptrofs.repr (dwl_off wl))) /\
       Mem.load Mint32 m (dwl_b wl) (dwl_off wl + list_off_num) = Some (Vint n_i) /\
       Maps.PTree.get (pos_of_z v) le = Some (Vint n_i)) /\
  (forall v lo hi, In (v, lo, hi) (dl_frames dls) ->
     v > 0 /\ 0 <= lo <= hi /\
     exists b,
       Maps.PTree.get (pos_of_z v) le = Some (Vptr b Ptrofs.zero) /\
       (forall wl, In wl (dw_lists w) -> wl_disj_reg wl b lo (hi - lo)) /\
       (forall wr, In wr (dw_raws w) -> region_disj (dwr_b wr) (dwr_off wr) list_hdr_size b lo (hi - lo)) /\
       (forall wf, In wf (dw_frees w) -> region_disj (dwr_b wf) (dwr_off wf) list_item_size b lo (hi - lo))).

Definition gamma_dlist_state (bs : block -> Z) (le : Clight.temp_env) (m : mem)
  (dls : dlist_state) : Prop :=
  exists w, gamma_dlist_world bs le m dls w.

