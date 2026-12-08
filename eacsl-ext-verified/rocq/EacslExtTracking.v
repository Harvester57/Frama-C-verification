(** * EacslExtTracking: Memory Tracking Relevance, Global Observer, RTE, Temporal Validity

    Models and verifies:
    - [analyses/memory_tracking.ml]: relevance dataflow aliasing soundness,
      recursive fixpoint tracking (#266), and [main] contract seeding (#267).
    - [code_generator/global_observer.ml]: address-of [const] global
      [mark_readonly] (#268).
    - [analyses/rte_analysis.ml]: retaining nested RTE guards on C array
      comparisons (#269).
    - [code_generator/temporal.ml] and
      [share/e-acsl/instrumentation_model/e_acsl_temporal.c]: origin and
      referent timestamp semantics, UAF reuse detection, one-past-the-end
      base extraction (#270), FIFO VLA [store_block]/[temporal_store] order
      (#271), and function-pointer return referent propagation (#272).

    Every theorem in this module is closed under the global context. *)

From Stdlib Require Import ZArith Bool List Lia PeanoNat.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: Static relevance dataflow & recursive fixpoint (#266, #267)    *)
(* ========================================================================= *)

Fixpoint nat_mem (x : nat) (s : list nat) : bool :=
  match s with
  | [] => false
  | h :: t => if Nat.eqb x h then true else nat_mem x t
  end.

Lemma nat_mem_true_iff : forall x s, nat_mem x s = true <-> In x s.
Proof.
  intros x s. induction s as [|h t IH]; simpl; split; intros H.
  - discriminate.
  - contradiction.
  - destruct (Nat.eqb_spec x h); [left; congruence | right; apply IH; exact H].
  - destruct H as [<- | Hin]; [rewrite Nat.eqb_refl; reflexivity |].
    destruct (Nat.eqb_spec x h); [reflexivity | apply IH; exact Hin].
Qed.

Definition nat_union (a b : list nat) : list nat := a ++ b.

(** Backward relevance propagation step along pointer-alias edges [(dst, src)]:
    if [dst] is relevant, [src] becomes relevant. *)
Fixpoint back_step (edges : list (nat * nat)) (s : list nat) : list nat :=
  match edges with
  | [] => s
  | (dst, src) :: tl =>
    let s' := back_step tl s in
    if nat_mem dst s' then src :: s' else s'
  end.

Lemma back_step_monotone : forall edges s x,
  In x s -> In x (back_step edges s).
Proof.
  induction edges as [|[d r] tl IH]; intros s x Hin; simpl; [exact Hin |].
  destruct (nat_mem d (back_step tl s)); [right |]; apply IH; exact Hin.
Qed.

Lemma back_step_propagates_edge : forall edges s d r,
  In (d, r) edges -> In d s -> In r (back_step edges s).
Proof.
  induction edges as [|[d' r'] tl IH]; intros s d r Hin Hd; simpl in *.
  - contradiction.
  - destruct Hin as [Heq | Hin].
    + inversion Heq; subst.
      assert (Hmem : nat_mem d (back_step tl s) = true).
      { apply nat_mem_true_iff, back_step_monotone, Hd. }
      rewrite Hmem. left. reflexivity.
    + destruct (nat_mem d' (back_step tl s)); [right |]; eapply IH; eauto.
Qed.

Fixpoint back_iter (k : nat) (edges : list (nat * nat)) (s : list nat) : list nat :=
  match k with
  | O => s
  | S k' => back_step edges (back_iter k' edges s)
  end.

Lemma back_iter_monotone : forall k edges s x,
  In x s -> In x (back_iter k edges s).
Proof.
  induction k as [|k IH]; intros edges s x Hin; simpl; [exact Hin |].
  apply back_step_monotone, IH, Hin.
Qed.

(** Aliasing path from root [u] to pointed-to variable [v] of length [len]. *)
Inductive alias_path (edges : list (nat * nat)) : nat -> nat -> nat -> Prop :=
  | AP_Refl : forall v, alias_path edges 0 v v
  | AP_Step : forall len u w v,
      In (u, w) edges ->
      alias_path edges len w v ->
      alias_path edges (S len) u v.

Lemma back_step_mono : forall edges s1 s2,
  (forall z, In z s1 -> In z s2) ->
  forall z, In z (back_step edges s1) -> In z (back_step edges s2).
Proof.
  induction edges as [|[d' r'] tl IH]; intros s1 s2 Hsub z Hz; simpl in *.
  - apply Hsub; exact Hz.
  - destruct (nat_mem d' (back_step tl s1)) eqn:H1m.
    + apply nat_mem_true_iff in H1m.
      pose proof (IH s1 s2 Hsub d' H1m) as H2in.
      apply nat_mem_true_iff in H2in. rewrite H2in.
      destruct Hz as [<- | Hz]; [left; reflexivity | right; eapply IH; eauto].
    + destruct (nat_mem d' (back_step tl s2)); [right |]; eapply IH; eauto.
Qed.

Lemma back_iter_mono : forall edges m s1 s2,
  (forall z, In z s1 -> In z s2) ->
  forall z, In z (back_iter m edges s1) -> In z (back_iter m edges s2).
Proof.
  intros edges m. induction m as [|m IH]; intros s1 s2 Hsub z Hz; simpl in *.
  - apply Hsub; exact Hz.
  - eapply back_step_mono; [apply IH; exact Hsub | exact Hz].
Qed.

Lemma back_iter_shift : forall edges m s z,
  In z (back_iter m edges (back_step edges s)) ->
  In z (back_step edges (back_iter m edges s)).
Proof.
  intros edges m. induction m as [|m IH]; intros s z Hz; simpl in *.
  - exact Hz.
  - eapply back_step_mono; [apply IH | exact Hz].
Qed.

Theorem relevance_aliasing_sound : forall edges roots k len u v,
  In u roots ->
  alias_path edges len u v ->
  (len <= k)%nat ->
  In v (back_iter k edges roots).
Proof.
  intros edges roots k len u v Hu Hpath.
  revert k roots Hu.
  induction Hpath as [v | len u w v Hedge Hrest IH]; intros k roots Hu Hle.
  - apply back_iter_monotone. exact Hu.
  - destruct k as [|k']; [lia |].
    simpl.
    apply back_iter_shift.
    eapply back_iter_mono with (s1 := w :: roots).
    + intros z [<- | Hz]; [eapply back_step_propagates_edge; eauto | apply back_step_monotone; exact Hz].
    + apply IH; [left; reflexivity | lia].
Qed.

(** Cyclic 3-parameter rotation function [rot(n, a, b, c)]:
    return uses [a] (idx 0), recursive call passes [(b, c, a)] so edges are
    [(0, 1); (1, 2); (2, 0)].
    - Verified fixpoint iterates 3 steps -> tracks [{0, 1, 2}].
    - Upstream ([memory_tracking.ml:774-780]): memoizes before fixpoint,
      returning empty on the recursive call -> tracks only [{0}]. *)
Definition rot_edges : list (nat * nat) := [(0%nat, 1%nat); (1%nat, 2%nat); (2%nat, 0%nat)].

Definition mtrack_rec_verified (param_idx : nat) : bool :=
  nat_mem param_idx (back_iter 3 rot_edges [0%nat]).

Definition mtrack_rec_upstream (param_idx : nat) : bool :=
  nat_mem param_idx [0%nat].

Theorem mtrack_rec_verified_tracks_all_three :
  mtrack_rec_verified 0%nat = true /\
  mtrack_rec_verified 1%nat = true /\
  mtrack_rec_verified 2%nat = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Contract seeding on [main] (#267):
    - Verified: seeds contract annotations whenever [has_contract = true].
    - Upstream ([memory_tracking.ml:539]): requires [is_generated_kf = true],
      which is [false] for [main] because [prepare_ast.ml:679] names the
      contract-bearing wrapper ["main"]. *)
Definition mtrack_seed_contract_verified
    (has_contract : bool) (_is_generated_kf : bool) : bool :=
  has_contract.

Definition mtrack_seed_contract_upstream
    (has_contract : bool) (is_generated_kf : bool) : bool :=
  has_contract && is_generated_kf.

Theorem mtrack_seed_contract_verified_sound : forall hc ig,
  mtrack_seed_contract_verified hc ig = hc.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* Section 2: Global_observer const mark_readonly (#268)                     *)
(* ========================================================================= *)

(** Argument passed to [__e_acsl_mark_readonly] for a [const] global at address
    [g_addr] holding scalar value [g_val]:
    - Verified: passes [g_addr] ([Cil.mkAddrOfVi vi]).
    - Upstream ([global_observer.ml:130]): passes [g_val] ([Cil.evar vi]). *)
Definition global_mark_ro_verified (g_addr _g_val : Z) : Z := g_addr.
Definition global_mark_ro_upstream (_g_addr g_val : Z) : Z := g_val.

Theorem global_mark_ro_verified_is_addr : forall addr val,
  global_mark_ro_verified addr val = addr.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* Section 3: Rte_analysis array comparison nested guards (#269)             *)
(* ========================================================================= *)

(** Guards collected for [a[1 / d] == b]:
    [nested_div_guard] is true iff [d != 0] guard is emitted before indexing.
    - Verified: visits index subterms and emits [d != 0] RTE guard.
    - Upstream ([rte_analysis.ml:545-559,839]): [add_array_comparison] returns
      [Cil.SkipChildren], dropping all nested RTE guards. *)
Inductive rte_outcome : Type :=
  | RtePass
  | RteCleanAbort
  | RteRawUb.

Definition rte_array_cmp_verified (d : Z) : rte_outcome :=
  if Z.eqb d 0 then RteCleanAbort else RtePass.

Definition rte_array_cmp_upstream (d : Z) : rte_outcome :=
  if Z.eqb d 0 then RteRawUb else RtePass.

Theorem rte_array_cmp_verified_no_ub : forall d,
  rte_array_cmp_verified d <> RteRawUb.
Proof.
  intros d. unfold rte_array_cmp_verified. destruct (Z.eqb d 0); discriminate.
Qed.

(* ========================================================================= *)
(* Section 4: Temporal validity model & defects (#270, #271, #272)           *)
(* ========================================================================= *)

(** Temporal block record in the observation model. *)
Record tblock := mk_tblock {
  tb_base : Z;
  tb_size : Z;
  tb_origin_ts : Z;
  tb_alive : bool
}.

Record tstate := mk_tstate {
  ts_clock : Z;
  ts_blocks : list tblock
}.

Fixpoint tstate_origin_ts (blks : list tblock) (ptr : Z) : Z :=
  match blks with
  | [] => 0
  | b :: tl =>
    if tb_alive b && (tb_base b <=? ptr) && (ptr <? tb_base b + tb_size b)
    then tb_origin_ts b
    else tstate_origin_ts tl ptr
  end.

Definition tstate_alloc (st : tstate) (base sz : Z) : tstate * Z :=
  let ts := ts_clock st + 1 in
  let b := mk_tblock base sz ts true in
  (mk_tstate ts (b :: ts_blocks st), ts).

Fixpoint tblocks_free (blks : list tblock) (base : Z) : list tblock :=
  match blks with
  | [] => []
  | b :: tl =>
    if Z.eqb (tb_base b) base && tb_alive b
    then mk_tblock (tb_base b) (tb_size b) (tb_origin_ts b) false :: tl
    else b :: tblocks_free tl base
  end.

Definition tstate_free (st : tstate) (base : Z) : tstate :=
  mk_tstate (ts_clock st) (tblocks_free (ts_blocks st) base).

(** Core temporal validity predicate: a pointer [ptr] with stored referent
    timestamp [ref_ts] is temporally valid in [st] iff [origin_ts(ptr) > 0]
    and [ref_ts = origin_ts(ptr)]. *)
Definition temporal_valid (st : tstate) (ptr ref_ts : Z) : bool :=
  let ots := tstate_origin_ts (ts_blocks st) ptr in
  (0 <? ots) && (ref_ts =? ots).

Theorem temporal_alloc_valid : forall st base sz,
  0 <= ts_clock st ->
  0 < sz ->
  let '(st', ts) := tstate_alloc st base sz in
  temporal_valid st' base ts = true.
Proof.
  intros [clk blks] base sz Hclk Hsz. simpl in Hclk.
  unfold tstate_alloc, temporal_valid. simpl.
  assert (H1 : (base <=? base) = true) by (apply Z.leb_le; lia).
  assert (H2 : (base <? base + sz) = true) by (apply Z.ltb_lt; lia).
  rewrite H1, H2. simpl.
  assert (H3 : (0 <? clk + 1) = true) by (apply Z.ltb_lt; lia).
  rewrite H3, Z.eqb_refl. reflexivity.
Qed.

Theorem temporal_detects_uaf_reuse : forall st base sz,
  0 <= ts_clock st ->
  0 < sz ->
  let '(st1, ts1) := tstate_alloc st base sz in
  let st2 := tstate_free st1 base in
  let '(st3, ts2) := tstate_alloc st2 base sz in
  temporal_valid st3 base ts1 = false /\
  temporal_valid st3 base ts2 = true.
Proof.
  intros [clk blks] base sz Hclk Hsz. simpl in Hclk.
  unfold tstate_alloc, tstate_free, temporal_valid. simpl.
  rewrite Z.eqb_refl. simpl.
  assert (H1 : (base <=? base) = true) by (apply Z.leb_le; lia).
  assert (H2 : (base <? base + sz) = true) by (apply Z.ltb_lt; lia).
  rewrite H1, H2. simpl.
  assert (H3 : (0 <? clk + 1 + 1) = true) by (apply Z.ltb_lt; lia).
  assert (H4 : (clk + 1 =? clk + 1 + 1) = false) by (apply Z.eqb_neq; lia).
  rewrite H3, H4, Z.eqb_refl. split; reflexivity.
Qed.

(** One-past-the-end [AddrOf]/[StartOf] assignment (#270):
    For [int a[4]; int *end = a + 4; int *last = end - 1;],
    - Verified: [temporal.ml] uses [base = a], capturing [origin_ts(a)].
    - Upstream ([temporal.ml:139]): uses [rhs = a + 4], capturing [origin_ts(a + 4) = 0]. *)
Definition temporal_assign_end_verified (st : tstate) (base _rhs : Z) : Z :=
  tstate_origin_ts (ts_blocks st) base.

Definition temporal_assign_end_upstream (st : tstate) (_base rhs : Z) : Z :=
  tstate_origin_ts (ts_blocks st) rhs.

Theorem temporal_one_past_end_valid : forall st base sz,
  0 <= ts_clock st ->
  0 < sz ->
  let '(st1, _) := tstate_alloc st base sz in
  let ref_ts := temporal_assign_end_verified st1 base (base + sz) in
  temporal_valid st1 (base + sz - 1) ref_ts = true.
Proof.
  intros [clk blks] base sz Hclk Hsz. simpl in Hclk.
  unfold tstate_alloc, temporal_assign_end_verified, temporal_valid. simpl.
  assert (H1 : (base <=? base) = true) by (apply Z.leb_le; lia).
  assert (H2 : (base <? base + sz) = true) by (apply Z.ltb_lt; lia).
  assert (H3 : (base <=? base + sz - 1) = true) by (apply Z.leb_le; lia).
  assert (H4 : (base + sz - 1 <? base + sz) = true) by (apply Z.ltb_lt; lia).
  assert (H5 : (0 <? clk + 1) = true) by (apply Z.ltb_lt; lia).
  rewrite H1, H2, H3, H4. simpl. rewrite H5, Z.eqb_refl. reflexivity.
Qed.

(** VLA [post_stmts] ordering (#271):
    - Verified (FIFO): runs [store_block] BEFORE [temporal_store_nblock],
      capturing the VLA's fresh [origin_ts].
    - Upstream (LIFO, [env.ml:397,515]): runs [temporal_store_nblock] BEFORE
      [store_block], capturing [0]. *)
Definition temporal_vla_init_verified (st : tstate) (base sz : Z) : bool :=
  let '(st1, _) := tstate_alloc st base sz in
  let ref_ts := tstate_origin_ts (ts_blocks st1) base in
  temporal_valid st1 base ref_ts.

Definition temporal_vla_init_upstream (st : tstate) (base sz : Z) : bool :=
  let ref_ts := tstate_origin_ts (ts_blocks st) base in
  let '(st1, _) := tstate_alloc st base sz in
  temporal_valid st1 base ref_ts.

Theorem temporal_vla_init_verified_sound : forall st base sz,
  0 <= ts_clock st ->
  0 < sz ->
  temporal_vla_init_verified st base sz = true.
Proof.
  intros [clk blks] base sz Hclk Hsz. simpl in Hclk.
  unfold temporal_vla_init_verified, tstate_alloc, temporal_valid. simpl.
  assert (H1 : (base <=? base) = true) by (apply Z.leb_le; lia).
  assert (H2 : (base <? base + sz) = true) by (apply Z.ltb_lt; lia).
  assert (H3 : (0 <? clk + 1) = true) by (apply Z.ltb_lt; lia).
  rewrite H1, H2. simpl. rewrite H3, Z.eqb_refl. reflexivity.
Qed.

(** Function-pointer return referent propagation (#272):
    Calling [dangling = fp(q)] after [free(p); r = malloc(...)] returns [q]'s
    address with saved [return_referent = ts1].
    - Verified: pulls [return_referent] ([ts1]), preserving dangling detection.
    - Upstream ([temporal.ml:325,336]): treats [fp] as [alloc = true] and emits
      [store_nblock(&dangling, dangling)], overwriting with [origin_ts(r) = ts2]. *)
Definition temporal_fp_call_verified
    (_st : tstate) (_ret_addr : Z) (ret_ref_ts : Z) : Z :=
  ret_ref_ts.

Definition temporal_fp_call_upstream
    (st : tstate) (ret_addr : Z) (_ret_ref_ts : Z) : Z :=
  tstate_origin_ts (ts_blocks st) ret_addr.

Theorem temporal_fp_call_verified_preserves_dangling : forall st base sz,
  0 <= ts_clock st ->
  0 < sz ->
  let '(st1, ts1) := tstate_alloc st base sz in
  let st2 := tstate_free st1 base in
  let '(st3, _) := tstate_alloc st2 base sz in
  let res_ts := temporal_fp_call_verified st3 base ts1 in
  temporal_valid st3 base res_ts = false.
Proof.
  intros st base sz Hclk Hsz.
  unfold temporal_fp_call_verified.
  pose proof (temporal_detects_uaf_reuse st base sz Hclk Hsz) as [H1 _].
  exact H1.
Qed.
