(** * MemExecCache: Verified Frama-C Eva [Mem_exec] Cache & Replay Engine.

    Formalizes [src/plugins/eva/engine/mem_exec.ml]:
    1. [diff_base_full_zone]: removing sure-output bases completely covered
       in [under_outputs_if_termination] while keeping [BVVariable] bases.
    2. [expand_inputs_with_relations]: bounded fixpoint over [Domain.relate]
       with sound [BSLTop] fallback disabling caching when fuel expires.
    3. [store_computed_call] and [reuse_previous_call] with partition-key
       preservation and [cache_sound] invariant.
    4. Main Cache Replay Soundness Theorems ([memexec_cache_replay_sound],
       [store_computed_call_preserves_cache_sound],
       [memexec_cache_replay_sound_sure_outputs]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import IntIntervals.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.
From MemExecVerified Require Import MemExecContract.

Import ListNotations.
Open Scope Z_scope.

Lemma sorted_strict_ext_eq : forall l1 l2,
  CvalTypes.sorted_strict l1 ->
  CvalTypes.sorted_strict l2 ->
  (forall x, In x l1 <-> In x l2) ->
  l1 = l2.
Proof.
  induction l1 as [| x1 r1 IH]; intros [| x2 r2] S1 S2 Heq.
  - reflexivity.
  - exfalso. exact (proj2 (Heq x2) (or_introl eq_refl)).
  - exfalso. exact (proj1 (Heq x1) (or_introl eq_refl)).
  - assert (Hx1 : In x1 (x2 :: r2)) by (apply Heq; left; reflexivity).
    assert (Hx2 : In x2 (x1 :: r1)) by (apply Heq; left; reflexivity).
    destruct Hx1 as [Hx1 | Hx1]; destruct Hx2 as [Hx2 | Hx2].
    + subst x2. f_equal. apply IH.
      * exact (CvalTypes.sorted_strict_tail x1 r1 S1).
      * exact (CvalTypes.sorted_strict_tail x1 r2 S2).
      * intros y. split; intros Hy.
        -- assert (Hy2 : In y (x1 :: r2)) by (apply Heq; right; exact Hy).
           destruct Hy2 as [E | Hy2]; [| exact Hy2].
           subst y. exfalso. pose proof (CvalTypes.sorted_strict_hd_lt x1 r1 x1 S1 Hy). lia.
        -- assert (Hy1 : In y (x1 :: r1)) by (apply Heq; right; exact Hy).
           destruct Hy1 as [E | Hy1]; [| exact Hy1].
           subst y. exfalso. pose proof (CvalTypes.sorted_strict_hd_lt x1 r2 x1 S2 Hy). lia.
    + exfalso. pose proof (CvalTypes.sorted_strict_hd_lt x1 r1 x2 S1 Hx2). lia.
    + exfalso. pose proof (CvalTypes.sorted_strict_hd_lt x2 r2 x1 S2 Hx1). lia.
    + exfalso.
      pose proof (CvalTypes.sorted_strict_hd_lt x2 r2 x1 S2 Hx1).
      pose proof (CvalTypes.sorted_strict_hd_lt x1 r1 x2 S1 Hx2). lia.
Qed.

(** ========================================================================= *)
(** Section 1: Zone base extraction and [diff_base_full_zone]                 *)
(** ========================================================================= *)

Inductive base_validity : Type :=
| BVEmpty
| BVVariable
| BVKnown (lo hi : Z)
| BVUnknown (lo kmax hi : Z).

Definition zone_bases (z : zone) : option (list base_id) :=
  match z with
  | ZTop CvalTypes.BSTop _ => None
  | ZTop (CvalTypes.BSFin l) _ => Some l
  | ZMap m => Some (map fst m)
  end.

Lemma zone_bases_sorted : forall z l,
  wf_zone z -> zone_bases z = Some l -> CvalTypes.sorted_strict l.
Proof.
  intros [[| l'] o | m] l Hz H; simpl in *.
  - discriminate.
  - inversion H; subst. apply wf_bs_fin_iff in Hz. exact (proj1 Hz).
  - inversion H; subst. exact (proj1 Hz).
Qed.

Lemma zone_bases_nonneg : forall z l b,
  wf_zone z -> zone_bases z = Some l -> In b l -> 0 <= b.
Proof.
  intros [[| l'] o | m] l b Hz H Hin; simpl in *.
  - discriminate.
  - inversion H; subst. apply wf_bs_fin_iff in Hz. exact (proj2 Hz b Hin).
  - inversion H; subst. apply (am_keys_iff _ m b (proj1 Hz)) in Hin.
    destruct Hin as [s Hs]. exact (proj1 (wf_zmap_find m b s Hz Hs)).
Qed.

Lemma zone_bases_sound : forall z l b p,
  wf_zone z -> zone_bases z = Some l ->
  gamma_zone z b p -> In b l.
Proof.
  intros [[| l'] o | m] l b p Hz H Hg; simpl in *.
  - discriminate.
  - inversion H; subst. exact Hg.
  - inversion H; subst. destruct Hg as [s [E _]].
    exact (am_find_some_key _ b s m (proj1 Hz) E).
Qed.

Definition int_itvs_project_singleton (s : int_intervals) : option (Z * Z) :=
  match s with
  | IItvList [(lo, hi)] => Some (lo, hi)
  | _ => None
  end.

Lemma int_itvs_project_singleton_sound : forall s lo hi p,
  int_itvs_project_singleton s = Some (lo, hi) ->
  (gamma_itvs s p <-> lo <= p <= hi).
Proof.
  intros [| | [| [a b] [| c r]]] lo hi p H; simpl in *; try discriminate.
  inversion H; subst. lia.
Qed.

Definition keep_uncertain_base
  (val_fn : base_id -> base_validity)
  (under_map : list (base_id * int_intervals))
  (b : base_id) : bool :=
  match am_find b under_map with
  | None => true
  | Some range =>
      match val_fn b with
      | BVEmpty => false
      | BVVariable => true
      | BVKnown lo hi | BVUnknown lo _ hi =>
          match int_itvs_project_singleton range with
          | Some (lo', hi') => negb ((lo =? lo') && (hi =? hi'))
          | None => true
          end
      end
  end.

Definition diff_base_full_zone
  (val_fn : base_id -> base_validity)
  (bases : list base_id)
  (under_out : zone) : list base_id :=
  match under_out with
  | ZTop _ _ => bases
  | ZMap m => ls_filter (keep_uncertain_base val_fn m) bases
  end.

Theorem diff_base_full_zone_sorted : forall val_fn bases under_out,
  CvalTypes.sorted_strict bases ->
  CvalTypes.sorted_strict (diff_base_full_zone val_fn bases under_out).
Proof.
  intros val_fn bases [bs o | m] Hs; simpl; [exact Hs | apply ls_filter_sorted; exact Hs].
Qed.

Theorem diff_base_full_zone_subset : forall val_fn bases under_out b,
  CvalTypes.sorted_strict bases ->
  In b (diff_base_full_zone val_fn bases under_out) ->
  In b bases.
Proof.
  intros val_fn bases [bs o | m] b Hs Hin; simpl in *; [exact Hin |].
  apply ls_filter_in in Hin; [exact (proj2 Hin) | exact Hs].
Qed.

Theorem diff_base_full_zone_keeps_variable : forall val_fn bases under_out b,
  CvalTypes.sorted_strict bases ->
  val_fn b = BVVariable ->
  In b bases ->
  In b (diff_base_full_zone val_fn bases under_out).
Proof.
  intros val_fn bases [bs o | m] b Hs Hv Hin; simpl; [exact Hin |].
  apply ls_filter_in; [exact Hs |]. split; [| exact Hin].
  unfold keep_uncertain_base. destruct (am_find b m); [rewrite Hv |]; reflexivity.
Qed.

Theorem diff_base_full_zone_removes_only_full_known :
  forall val_fn bases m b,
    CvalTypes.sorted_strict bases ->
    In b bases ->
    ~ In b (diff_base_full_zone val_fn bases (ZMap m)) ->
    exists range,
      am_find b m = Some range /\
      (val_fn b = BVEmpty \/
       exists lo hi,
         (val_fn b = BVKnown lo hi \/ exists kmax, val_fn b = BVUnknown lo kmax hi) /\
         int_itvs_project_singleton range = Some (lo, hi)).
Proof.
  intros val_fn bases m b Hs Hin Hnot. simpl in Hnot.
  assert (Hf : keep_uncertain_base val_fn m b = false).
  { destruct (keep_uncertain_base val_fn m b) eqn:E; [| reflexivity].
    exfalso. apply Hnot. apply ls_filter_in; [exact Hs | split; assumption]. }
  unfold keep_uncertain_base in Hf.
  destruct (am_find b m) as [range |] eqn:Em; [| discriminate].
  exists range. split; [reflexivity |].
  destruct (val_fn b) as [| | lo hi | lo kmax hi] eqn:Ev; try discriminate.
  - left. reflexivity.
  - right. exists lo, hi. split; [left; reflexivity |].
    destruct (int_itvs_project_singleton range) as [[lo' hi'] |]; [| discriminate].
    apply negb_false_iff, andb_true_iff in Hf. destruct Hf as [E1 E2].
    apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
  - right. exists lo, hi. split; [right; exists kmax; reflexivity |].
    destruct (int_itvs_project_singleton range) as [[lo' hi'] |]; [| discriminate].
    apply negb_false_iff, andb_true_iff in Hf. destruct Hf as [E1 E2].
    apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: Bounded [Domain.relate] Fixpoint ([expand_inputs_with_relations])*)
(** ========================================================================= *)

Fixpoint expand_inputs_with_relations {D V : Type}
  (dom : memexec_domain D V) (fuel : nat) (bases : list base_id) (st : D)
  : base_set_lat :=
  match md_relate dom bases st with
  | BSLTop => BSLTop
  | BSLSet new_bases =>
      let expanded := ls_union new_bases bases in
      if bsl_is_included (BSLSet expanded) (BSLSet bases)
      then BSLSet expanded
      else match fuel with
           | O => BSLTop
           | S fuel' => expand_inputs_with_relations dom fuel' expanded st
           end
  end.

Theorem expand_inputs_wf : forall D V (dom : memexec_domain D V)
  (C : memexec_contract dom) fuel bases st,
  md_wf dom st ->
  CvalTypes.sorted_strict bases ->
  (forall b, In b bases -> 0 <= b) ->
  wf_bsl (expand_inputs_with_relations dom fuel bases st).
Proof.
  intros D V dom C fuel. induction fuel as [| fuel' IH]; intros bases st Hwf Hs Hnn; simpl.
  - destruct (md_relate dom bases st) as [| l] eqn:Er; [exact I |].
    pose proof (mc_relate_wf C bases st Hwf Hs) as Hrl. rewrite Er in Hrl.
    apply wf_bsl_set_iff in Hrl.
    fold (bsl_is_included (BSLSet (ls_union l bases)) (BSLSet bases)).
    destruct (bsl_is_included (BSLSet (ls_union l bases)) (BSLSet bases)); [| exact I].
    apply wf_bsl_set_iff. split; [apply ls_union_sorted; [exact (proj1 Hrl) | exact Hs] |].
    intros b Hb. apply ls_union_in in Hb; [| exact (proj1 Hrl) | exact Hs].
    destruct Hb as [Hb | Hb]; [exact (proj2 Hrl b Hb) | exact (Hnn b Hb)].
  - destruct (md_relate dom bases st) as [| l] eqn:Er; [exact I |].
    pose proof (mc_relate_wf C bases st Hwf Hs) as Hrl. rewrite Er in Hrl.
    apply wf_bsl_set_iff in Hrl.
    fold (bsl_is_included (BSLSet (ls_union l bases)) (BSLSet bases)).
    destruct (bsl_is_included (BSLSet (ls_union l bases)) (BSLSet bases)).
    + apply wf_bsl_set_iff. split; [apply ls_union_sorted; [exact (proj1 Hrl) | exact Hs] |].
      intros b Hb. apply ls_union_in in Hb; [| exact (proj1 Hrl) | exact Hs].
      destruct Hb as [Hb | Hb]; [exact (proj2 Hrl b Hb) | exact (Hnn b Hb)].
    + apply IH; [exact Hwf | apply ls_union_sorted; [exact (proj1 Hrl) | exact Hs] |].
      intros b Hb. apply ls_union_in in Hb; [| exact (proj1 Hrl) | exact Hs].
      destruct Hb as [Hb | Hb]; [exact (proj2 Hrl b Hb) | exact (Hnn b Hb)].
Qed.

Theorem expand_inputs_sound_closed : forall D V (dom : memexec_domain D V)
  (C : memexec_contract dom) fuel bases st B',
  md_wf dom st ->
  CvalTypes.sorted_strict bases ->
  (forall b, In b bases -> 0 <= b) ->
  expand_inputs_with_relations dom fuel bases st = BSLSet B' ->
  CvalTypes.sorted_strict B' /\
  (forall b, In b B' -> 0 <= b) /\
  (forall b, In b bases -> In b B') /\
  bsl_is_included (md_relate dom B' st) (BSLSet B') = true.
Proof.
  intros D V dom C fuel. induction fuel as [| fuel' IH]; intros bases st B' Hwf Hs Hnn Heq;
    simpl in Heq.
  - destruct (md_relate dom bases st) as [| l] eqn:Er; [discriminate |].
    pose proof (mc_relate_wf C bases st Hwf Hs) as Hrl. rewrite Er in Hrl.
    apply wf_bsl_set_iff in Hrl.
    fold (bsl_is_included (BSLSet (ls_union l bases)) (BSLSet bases)) in Heq.
    destruct (bsl_is_included (BSLSet (ls_union l bases)) (BSLSet bases)) eqn:Hinc;
      [| discriminate].
    inversion Heq; subst B'.
    assert (HsU : CvalTypes.sorted_strict (ls_union l bases)) by
      (apply ls_union_sorted; [exact (proj1 Hrl) | exact Hs]).
    assert (Hsub : forall b, In b (ls_union l bases) -> In b bases) by
      (apply bsl_is_included_set_iff; exact Hinc).
    assert (Hsup : forall b, In b bases -> In b (ls_union l bases)) by
      (intros b Hb; apply ls_union_in; [exact (proj1 Hrl) | exact Hs | right; exact Hb]).
    assert (Hrel_eq : forall b, In b (ls_union l bases) <-> In b bases) by
      (intros b; split; [apply Hsub | apply Hsup]).
    assert (Heq_list : ls_union l bases = bases) by
      (apply sorted_strict_ext_eq; [exact HsU | exact Hs | exact Hrel_eq]).
    repeat split.
    + exact HsU.
    + intros b Hb. apply Hsub in Hb. exact (Hnn b Hb).
    + exact Hsup.
    + rewrite Heq_list, Er. apply bsl_is_included_set_iff. intros b Hb.
      apply Hsub, ls_union_in; [exact (proj1 Hrl) | exact Hs | left; exact Hb].
  - destruct (md_relate dom bases st) as [| l] eqn:Er; [discriminate |].
    pose proof (mc_relate_wf C bases st Hwf Hs) as Hrl. rewrite Er in Hrl.
    apply wf_bsl_set_iff in Hrl.
    fold (bsl_is_included (BSLSet (ls_union l bases)) (BSLSet bases)) in Heq.
    destruct (bsl_is_included (BSLSet (ls_union l bases)) (BSLSet bases)) eqn:Hinc.
    + inversion Heq; subst B'.
      assert (HsU : CvalTypes.sorted_strict (ls_union l bases)) by
        (apply ls_union_sorted; [exact (proj1 Hrl) | exact Hs]).
      assert (Hsub : forall b, In b (ls_union l bases) -> In b bases) by
        (apply bsl_is_included_set_iff; exact Hinc).
      assert (Hsup : forall b, In b bases -> In b (ls_union l bases)) by
        (intros b Hb; apply ls_union_in; [exact (proj1 Hrl) | exact Hs | right; exact Hb]).
      assert (Heq_list : ls_union l bases = bases).
      { apply sorted_strict_ext_eq;
          [exact HsU | exact Hs | intros b; split; [apply Hsub | apply Hsup]]. }
      repeat split.
      * exact HsU.
      * intros b Hb. apply Hsub in Hb. exact (Hnn b Hb).
      * exact Hsup.
      * rewrite Heq_list, Er. apply bsl_is_included_set_iff. intros b Hb.
        apply Hsub, ls_union_in; [exact (proj1 Hrl) | exact Hs | left; exact Hb].
    + assert (HsU : CvalTypes.sorted_strict (ls_union l bases)) by
        (apply ls_union_sorted; [exact (proj1 Hrl) | exact Hs]).
      assert (HnnU : forall b, In b (ls_union l bases) -> 0 <= b).
      { intros b Hb. apply ls_union_in in Hb; [| exact (proj1 Hrl) | exact Hs].
        destruct Hb as [Hb | Hb]; [exact (proj2 Hrl b Hb) | exact (Hnn b Hb)]. }
      destruct (IH (ls_union l bases) st B' Hwf HsU HnnU Heq) as (H1 & H2 & H3 & H4).
      repeat split; try assumption.
      intros b Hb. apply H3. apply ls_union_in; [exact (proj1 Hrl) | exact Hs | right; exact Hb].
Qed.

Theorem expand_inputs_exceeded_returns_top : forall D V (dom : memexec_domain D V)
  bases st l,
  md_relate dom bases st = BSLSet l ->
  bsl_is_included (BSLSet (ls_union l bases)) (BSLSet bases) = false ->
  expand_inputs_with_relations dom 0 bases st = BSLTop.
Proof.
  intros D V dom bases st l Er Hinc. simpl. rewrite Er.
  fold (bsl_is_included (BSLSet (ls_union l bases)) (BSLSet bases)).
  rewrite Hinc. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: MemExec Cache Entries, Store, and Replay                       *)
(** ========================================================================= *)

Definition kf_id : Type := Z.

Record inout_summary : Type := mk_inout_summary {
  io_over_inputs : zone;
  io_over_logic_inputs : zone;
  io_over_outputs : zone;
  io_under_outputs : zone
}.

Record cache_entry (D K A : Type) : Type := mk_cache_entry {
  ce_kf : kf_id;
  ce_args : list A;
  ce_input_bases : list base_id;
  ce_filtered_input : D;
  ce_all_output_bases : list base_id;
  ce_outputs : list (K * D);
  ce_call_id : Z
}.

Arguments mk_cache_entry {D K A} _ _ _ _ _ _ _.
Arguments ce_kf {D K A} _.
Arguments ce_args {D K A} _.
Arguments ce_input_bases {D K A} _.
Arguments ce_filtered_input {D K A} _.
Arguments ce_all_output_bases {D K A} _.
Arguments ce_outputs {D K A} _.
Arguments ce_call_id {D K A} _.

Definition memexec_cache (D K A : Type) : Type := list (cache_entry D K A).

Definition add_opt_base (ob : option base_id) (bs : list base_id) : list base_id :=
  match ob with
  | None => bs
  | Some b => ls_add b bs
  end.

Lemma add_opt_base_sorted : forall ob bs,
  CvalTypes.sorted_strict bs -> CvalTypes.sorted_strict (add_opt_base ob bs).
Proof.
  intros [b |] bs Hs; simpl; [apply ls_add_sorted; exact Hs | exact Hs].
Qed.

Lemma add_opt_base_in : forall ob bs x,
  CvalTypes.sorted_strict bs ->
  In x bs -> In x (add_opt_base ob bs).
Proof.
  intros [b |] bs x Hs Hx; simpl; [apply ls_add_in; [exact Hs | right; exact Hx] | exact Hx].
Qed.

Definition store_computed_call {D K A V : Type}
  (dom : memexec_domain D V)
  (remove_sure_outputs : bool)
  (val_fn : base_id -> base_validity)
  (fuel : nat)
  (kf : kf_id)
  (args : list A)
  (inout : inout_summary)
  (ret_base : option base_id)
  (init_st : D)
  (call_result : list (K * D))
  (call_id : Z)
  (cache : memexec_cache D K A) : memexec_cache D K A :=
  match zone_bases (io_over_outputs inout),
        zone_bases (io_over_inputs inout),
        zone_bases (io_over_logic_inputs inout) with
  | Some out_b, Some in_b, Some logic_in_b =>
      let raw_in := ls_union in_b logic_in_b in
      let eff_in :=
        if remove_sure_outputs
        then ls_union raw_in (diff_base_full_zone val_fn out_b (io_under_outputs inout))
        else ls_union raw_in out_b
      in
      match expand_inputs_with_relations dom fuel eff_in init_st with
      | BSLTop => cache
      | BSLSet input_bases =>
          let state_input := md_filter dom input_bases init_st in
          let all_out_bases :=
            if remove_sure_outputs then ls_union input_bases out_b else input_bases
          in
          let all_out_bases := add_opt_base ret_base all_out_bases in
          let outputs := map (fun kd => (fst kd, md_filter dom all_out_bases (snd kd))) call_result in
          mk_cache_entry kf args input_bases state_input all_out_bases outputs call_id :: cache
      end
  | _, _, _ => cache
  end.

Fixpoint args_eqb {A : Type} (aeqb : A -> A -> bool) (l1 l2 : list A) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: xs, y :: ys => aeqb x y && args_eqb aeqb xs ys
  | _, _ => false
  end.

Lemma args_eqb_sound : forall A (aeqb : A -> A -> bool),
  (forall x y, aeqb x y = true -> x = y) ->
  forall l1 l2, args_eqb aeqb l1 l2 = true -> l1 = l2.
Proof.
  intros A aeqb Heq l1. induction l1 as [| x xs IH]; intros [| y ys] H; simpl in *; try discriminate.
  - reflexivity.
  - apply andb_true_iff in H. destruct H as [Hx Hxs].
    f_equal; [apply Heq; exact Hx | apply IH; exact Hxs].
Qed.

Fixpoint find_match_in_cache {D K A V : Type}
  (dom : memexec_domain D V)
  (aeqb : A -> A -> bool)
  (kf : kf_id)
  (args : list A)
  (cur_st : D)
  (cache : memexec_cache D K A) : option (list (K * D) * Z) :=
  match cache with
  | [] => None
  | e :: rest =>
      if (ce_kf e =? kf) &&
         args_eqb aeqb (ce_args e) args &&
         bsl_is_included (md_relate dom (ce_input_bases e) cur_st)
                         (BSLSet (ce_input_bases e)) &&
         md_eqb dom (md_filter dom (ce_input_bases e) cur_st) (ce_filtered_input e)
      then
        let reused :=
          map (fun kd => (fst kd, md_reuse dom (ce_all_output_bases e) cur_st (snd kd)))
              (ce_outputs e)
        in
        Some (reused, ce_call_id e)
      else find_match_in_cache dom aeqb kf args cur_st rest
  end.

Definition reuse_previous_call {D K A V : Type}
  (dom : memexec_domain D V)
  (aeqb : A -> A -> bool)
  (kf : kf_id)
  (args : list A)
  (cur_st : D)
  (cache : memexec_cache D K A) : option (list (K * D) * Z) :=
  find_match_in_cache dom aeqb kf args cur_st cache.

Theorem reuse_preserves_partition_keys : forall D K A V
  (dom : memexec_domain D V) aeqb kf args cur_st
  (cache : memexec_cache D K A) outs cid,
  reuse_previous_call dom aeqb kf args cur_st cache = Some (outs, cid) ->
  exists e, In e cache /\ map fst outs = map fst (ce_outputs e).
Proof.
  intros D K A V dom aeqb kf args cur_st cache.
  induction cache as [| e rest IH]; intros outs cid H; simpl in *; [discriminate |].
  destruct ((ce_kf e =? kf) &&
            args_eqb aeqb (ce_args e) args &&
            bsl_is_included (md_relate dom (ce_input_bases e) cur_st)
                            (BSLSet (ce_input_bases e)) &&
            md_eqb dom (md_filter dom (ce_input_bases e) cur_st) (ce_filtered_input e)).
  - inversion H; subst. exists e. split; [left; reflexivity |].
    rewrite map_map. apply map_ext. intros [k d]. reflexivity.
  - destruct (IH outs cid H) as [e' [Hin Hk]]. exists e'. split; [right; exact Hin | exact Hk].
Qed.

(** ========================================================================= *)
(** Section 4: Cache Soundness and Replay Soundness Theorem                   *)
(** ========================================================================= *)

Definition call_semantics (V A : Type) : Type :=
  kf_id -> list A -> store V -> store V -> Prop.

(** Soundness invariant for a single cache entry [e]. *)
Definition entry_sound {D K A V : Type}
  (dom : memexec_domain D V)
  (sem : call_semantics V A)
  (e : cache_entry D K A) : Prop :=
  exists orig_in R W,
    md_wf dom orig_in /\
    CvalTypes.sorted_strict (ce_input_bases e) /\
    CvalTypes.sorted_strict (ce_all_output_bases e) /\
    (forall b, W b \/ ~ W b) /\
    (forall b, In b (ce_input_bases e) -> In b (ce_all_output_bases e)) /\
    (forall b, In b (ce_all_output_bases e) -> In b (ce_input_bases e) \/ W b) /\
    (forall b, R b -> In b (ce_input_bases e)) /\
    (forall b, W b -> In b (ce_all_output_bases e)) /\
    bsl_is_included (md_relate dom (ce_input_bases e) orig_in) (BSLSet (ce_input_bases e)) = true /\
    ce_filtered_input e = md_filter dom (ce_input_bases e) orig_in /\
    (forall k d, In (k, d) (ce_outputs e) -> md_wf dom d) /\
    frame_separated R W (sem (ce_kf e)) /\
    (forall s1 s1',
      md_gamma dom orig_in s1 ->
      sem (ce_kf e) (ce_args e) s1 s1' ->
      exists k out, In (k, out) (ce_outputs e) /\
                    md_gamma dom (md_filter dom (ce_all_output_bases e) out) s1').

Definition cache_sound {D K A V : Type}
  (dom : memexec_domain D V)
  (sem : call_semantics V A)
  (cache : memexec_cache D K A) : Prop :=
  Forall (entry_sound dom sem) cache.

Lemma entry_replay_sound : forall (D K A V : Type)
  (dom : memexec_domain D V) (C : memexec_contract dom)
  (sem : call_semantics V A) (aeqb : A -> A -> bool)
  (Haeq : forall x y, aeqb x y = true -> x = y)
  (e : cache_entry D K A) kf args cur_st s_in s_out,
  entry_sound dom sem e ->
  md_wf dom cur_st ->
  (ce_kf e =? kf) = true ->
  args_eqb aeqb (ce_args e) args = true ->
  bsl_is_included (md_relate dom (ce_input_bases e) cur_st) (BSLSet (ce_input_bases e)) = true ->
  md_eqb dom (md_filter dom (ce_input_bases e) cur_st) (ce_filtered_input e) = true ->
  md_gamma dom cur_st s_in ->
  sem kf args s_in s_out ->
  exists k d_out,
    In (k, d_out) (map (fun kd => (fst kd, md_reuse dom (ce_all_output_bases e) cur_st (snd kd))) (ce_outputs e)) /\
    md_gamma dom d_out s_out.
Proof.
  intros D K A V dom C sem aeqb Haeq e kf args cur_st s_in s_out
    (orig_in & R & W & Worig & HsIn & HsOut & HWdec & HsubIO & HcovOI & HR & HW & HrelOrig & HfiltEq & Houts & Hframe & Hcov)
    Wcur Hkf Hargs HrelCur Hmatch Gin Hsem.
  apply Z.eqb_eq in Hkf. subst kf.
  apply args_eqb_sound in Hargs; [| exact Haeq]. subst args.
  assert (Gfilt_cur : md_gamma dom (md_filter dom (ce_input_bases e) cur_st) s_in) by
    (apply (mc_filter_sound C); assumption).
  assert (Gfilt_orig : md_gamma dom (md_filter dom (ce_input_bases e) orig_in) s_in).
  { rewrite <- HfiltEq.
    apply (mc_eqb_sound C (md_filter dom (ce_input_bases e) cur_st) (ce_filtered_input e)).
    - apply (mc_filter_wf C); assumption.
    - rewrite HfiltEq. apply (mc_filter_wf C); assumption.
    - exact Hmatch.
    - exact Gfilt_cur. }
  destruct (mc_relate_filter_closed C (ce_input_bases e) orig_in s_in
              Worig HsIn HrelOrig Gfilt_orig) as [s1 [Gs1 HagIn]].
  assert (HagR : agree_on R s1 s_in) by
    (eapply agree_on_mono; [exact HR | exact HagIn]).
  destruct (Hframe (ce_args e) s1 s_in s_out HagR Hsem)
    as [HagNotW [s1' [Hsem1 HagW]]].
  destruct (Hframe (ce_args e) s1 s1 s1' (agree_on_refl _ _ _) Hsem1) as [HagNotW1 _].
  assert (HagO : agree_on (mem_list (ce_all_output_bases e)) s1' s_out).
  { intros b HbO. destruct (HWdec b) as [HbW | HnW].
    - exact (HagW b HbW).
    - destruct (HcovOI b HbO) as [HbI | HbW]; [| contradiction].
      transitivity (s1 b).
      + symmetry. exact (HagNotW1 b HnW).
      + transitivity (s_in b); [exact (HagIn b HbI) | exact (HagNotW b HnW)]. }
  destruct (Hcov s1 s1' Gs1 Hsem1) as [k [out [HinOut Gout]]].
  exists k, (md_reuse dom (ce_all_output_bases e) cur_st out). split.
  - apply in_map_iff. exists (k, out). split; [reflexivity | exact HinOut].
  - assert (Wout : md_wf dom out) by (exact (Houts k out HinOut)).
    exact (mc_reuse_sound C (ce_input_bases e) (ce_all_output_bases e) W
             cur_st out s_in s1' s_out
             Wcur Wout HsIn HsOut HsubIO HW HrelCur Gin Gout HagO HagNotW).
Qed.

Theorem memexec_cache_replay_sound : forall (D K A V : Type)
  (dom : memexec_domain D V) (C : memexec_contract dom)
  (sem : call_semantics V A) (aeqb : A -> A -> bool)
  (Haeq : forall x y, aeqb x y = true -> x = y)
  (cache : memexec_cache D K A) kf args cur_st outs cid s_in s_out,
  cache_sound dom sem cache ->
  md_wf dom cur_st ->
  reuse_previous_call dom aeqb kf args cur_st cache = Some (outs, cid) ->
  md_gamma dom cur_st s_in ->
  sem kf args s_in s_out ->
  exists k d_out, In (k, d_out) outs /\ md_gamma dom d_out s_out.
Proof.
  intros D K A V dom C sem aeqb Haeq cache kf args cur_st outs cid s_in s_out Hcache Wcur.
  unfold reuse_previous_call.
  induction cache as [| e rest IH]; intros Hreuse Gin Hsem; simpl in *; [discriminate |].
  inversion Hcache as [| ? ? He Hrest]; subst.
  destruct ((ce_kf e =? kf) &&
            args_eqb aeqb (ce_args e) args &&
            bsl_is_included (md_relate dom (ce_input_bases e) cur_st)
                            (BSLSet (ce_input_bases e)) &&
            md_eqb dom (md_filter dom (ce_input_bases e) cur_st) (ce_filtered_input e)) eqn:E.
  - repeat (apply andb_true_iff in E; destruct E as [E ?]).
    inversion Hreuse; subst outs cid.
    eapply entry_replay_sound; eauto.
  - exact (IH Hrest Hreuse Gin Hsem).
Qed.

Theorem store_computed_call_preserves_cache_sound : forall (D K A V : Type)
  (dom : memexec_domain D V) (C : memexec_contract dom)
  (sem : call_semantics V A)
  remove_sure_outputs val_fn fuel kf (args : list A) inout ret_base init_st
  (call_result : list (K * D)) call_id (cache : memexec_cache D K A) R W,
  cache_sound dom sem cache ->
  md_wf dom init_st ->
  wf_zone (io_over_inputs inout) ->
  wf_zone (io_over_logic_inputs inout) ->
  wf_zone (io_over_outputs inout) ->
  wf_zone (io_under_outputs inout) ->
  (forall k d, In (k, d) call_result -> md_wf dom d) ->
  (forall b, W b \/ ~ W b) ->
  (forall rb, ret_base = Some rb -> W rb) ->
  (forall out_b b,
    remove_sure_outputs = true ->
    zone_bases (io_over_outputs inout) = Some out_b ->
    In b out_b ->
    ~ In b (diff_base_full_zone val_fn out_b (io_under_outputs inout)) ->
    W b) ->
  (forall b, R b ->
    (exists p, gamma_zone (io_over_inputs inout) b p) \/
    (exists p, gamma_zone (io_over_logic_inputs inout) b p) \/
    (if remove_sure_outputs
     then (exists out_b, zone_bases (io_over_outputs inout) = Some out_b /\
                         In b (diff_base_full_zone val_fn out_b (io_under_outputs inout)))
     else (exists p, gamma_zone (io_over_outputs inout) b p))) ->
  (forall b, W b -> exists p, gamma_zone (io_over_outputs inout) b p) ->
  frame_separated R W (sem kf) ->
  (forall s1 s1',
    md_gamma dom init_st s1 ->
    sem kf args s1 s1' ->
    exists k d, In (k, d) call_result /\ md_gamma dom d s1') ->
  cache_sound dom sem
    (store_computed_call dom remove_sure_outputs val_fn fuel kf args inout ret_base
       init_st call_result call_id cache).
Proof.
  intros D K A V dom C sem rm val_fn fuel kf args inout ret_base init_st call_result call_id
    cache R W Hcache Winit Woi Woli Woo Wuo HwfRes HWdec HretW HsureW HR HW Hframe Hcov.
  unfold store_computed_call.
  destruct (zone_bases (io_over_outputs inout)) as [out_b |] eqn:Eo; [| exact Hcache].
  destruct (zone_bases (io_over_inputs inout)) as [in_b |] eqn:Ei; [| exact Hcache].
  destruct (zone_bases (io_over_logic_inputs inout)) as [lin_b |] eqn:Eli; [| exact Hcache].
  pose proof (zone_bases_sorted _ _ Woo Eo) as Hs_out.
  pose proof (zone_bases_sorted _ _ Woi Ei) as Hs_in.
  pose proof (zone_bases_sorted _ _ Woli Eli) as Hs_lin.
  set (raw_in := ls_union in_b lin_b).
  assert (Hs_raw : CvalTypes.sorted_strict raw_in) by
    (apply ls_union_sorted; assumption).
  assert (Hnn_raw : forall b, In b raw_in -> 0 <= b).
  { intros b Hb. apply ls_union_in in Hb; [| exact Hs_in | exact Hs_lin].
    destruct Hb as [Hb | Hb].
    - exact (zone_bases_nonneg _ _ b Woi Ei Hb).
    - exact (zone_bases_nonneg _ _ b Woli Eli Hb). }
  set (eff_in := if rm
                 then ls_union raw_in (diff_base_full_zone val_fn out_b (io_under_outputs inout))
                 else ls_union raw_in out_b).
  assert (Hs_eff : CvalTypes.sorted_strict eff_in).
  { unfold eff_in. destruct rm.
    - apply ls_union_sorted; [exact Hs_raw | apply diff_base_full_zone_sorted; exact Hs_out].
    - apply ls_union_sorted; [exact Hs_raw | exact Hs_out]. }
  assert (Hnn_eff : forall b, In b eff_in -> 0 <= b).
  { unfold eff_in. intros b Hb. destruct rm.
    - apply ls_union_in in Hb; [| exact Hs_raw | apply diff_base_full_zone_sorted; exact Hs_out].
      destruct Hb as [Hb | Hb]; [exact (Hnn_raw b Hb) |].
      apply diff_base_full_zone_subset in Hb; [| exact Hs_out].
      exact (zone_bases_nonneg _ _ b Woo Eo Hb).
    - apply ls_union_in in Hb; [| exact Hs_raw | exact Hs_out].
      destruct Hb as [Hb | Hb]; [exact (Hnn_raw b Hb) |].
      exact (zone_bases_nonneg _ _ b Woo Eo Hb). }
  destruct (expand_inputs_with_relations dom fuel eff_in init_st) as [| input_bases] eqn:Eexp;
    [exact Hcache |].
  destruct (expand_inputs_sound_closed D V dom C fuel eff_in init_st input_bases
              Winit Hs_eff Hnn_eff Eexp) as (Hs_ib & _ & Hsub_eff & Hrel_ib).
  constructor; [| exact Hcache].
  exists init_st, R, W. simpl.
  set (all_out := add_opt_base ret_base (if rm then ls_union input_bases out_b else input_bases)).
  assert (Hs_all : CvalTypes.sorted_strict all_out).
  { unfold all_out. apply add_opt_base_sorted.
    destruct rm; [apply ls_union_sorted; assumption | exact Hs_ib]. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Winit.
  - exact Hs_ib.
  - exact Hs_all.
  - exact HWdec.
  - intros b Hb. unfold all_out. apply add_opt_base_in.
    + destruct rm; [apply ls_union_sorted; assumption | exact Hs_ib].
    + destruct rm; [apply ls_union_in; [exact Hs_ib | exact Hs_out | left; exact Hb] | exact Hb].
  - intros b Hb. unfold all_out in Hb.
    destruct ret_base as [rb |] eqn:Erb; simpl in Hb.
    + apply ls_add_in in Hb; [| destruct rm; [apply ls_union_sorted; assumption | exact Hs_ib]].
      destruct Hb as [Hb | Hb].
      * subst rb. right. exact (HretW b eq_refl).
      * destruct rm eqn:Erm.
        -- apply ls_union_in in Hb; [| exact Hs_ib | exact Hs_out].
           destruct Hb as [Hb | Hb]; [left; exact Hb |].
           destruct (in_dec Z.eq_dec b input_bases) as [HinI | HnotI]; [left; exact HinI |].
           right. apply (HsureW out_b b eq_refl eq_refl Hb).
           intros HinD. apply HnotI. apply Hsub_eff. unfold eff_in.
           apply ls_union_in; [exact Hs_raw | apply diff_base_full_zone_sorted; exact Hs_out | right; exact HinD].
        -- left. exact Hb.
    + destruct rm eqn:Erm.
      * apply ls_union_in in Hb; [| exact Hs_ib | exact Hs_out].
        destruct Hb as [Hb | Hb]; [left; exact Hb |].
        destruct (in_dec Z.eq_dec b input_bases) as [HinI | HnotI]; [left; exact HinI |].
        right. apply (HsureW out_b b eq_refl eq_refl Hb).
        intros HinD. apply HnotI. apply Hsub_eff. unfold eff_in.
        apply ls_union_in; [exact Hs_raw | apply diff_base_full_zone_sorted; exact Hs_out | right; exact HinD].
      * left. exact Hb.
  - intros b HbR. apply Hsub_eff.
    destruct (HR b HbR) as [[p Hp] | [[p Hp] | Hextra]].
    + unfold eff_in. destruct rm.
      * apply ls_union_in; [exact Hs_raw | apply diff_base_full_zone_sorted; exact Hs_out |].
        left. apply ls_union_in; [exact Hs_in | exact Hs_lin |].
        left. exact (zone_bases_sound _ _ b p Woi Ei Hp).
      * apply ls_union_in; [exact Hs_raw | exact Hs_out |].
        left. apply ls_union_in; [exact Hs_in | exact Hs_lin |].
        left. exact (zone_bases_sound _ _ b p Woi Ei Hp).
    + unfold eff_in. destruct rm.
      * apply ls_union_in; [exact Hs_raw | apply diff_base_full_zone_sorted; exact Hs_out |].
        left. apply ls_union_in; [exact Hs_in | exact Hs_lin |].
        right. exact (zone_bases_sound _ _ b p Woli Eli Hp).
      * apply ls_union_in; [exact Hs_raw | exact Hs_out |].
        left. apply ls_union_in; [exact Hs_in | exact Hs_lin |].
        right. exact (zone_bases_sound _ _ b p Woli Eli Hp).
    + unfold eff_in in *. destruct rm.
      * destruct Hextra as [out_b' [Eo' HinD]].
        inversion Eo'; subst out_b'.
        apply ls_union_in; [exact Hs_raw | apply diff_base_full_zone_sorted; exact Hs_out |].
        right. exact HinD.
      * destruct Hextra as [p Hp].
        apply ls_union_in; [exact Hs_raw | exact Hs_out |].
        right. exact (zone_bases_sound _ _ b p Woo Eo Hp).
  - intros b HbW. destruct (HW b HbW) as [p Hp].
    pose proof (zone_bases_sound _ _ b p Woo Eo Hp) as Hin_out.
    unfold all_out. apply add_opt_base_in.
    + destruct rm; [apply ls_union_sorted; assumption | exact Hs_ib].
    + destruct rm.
      * apply ls_union_in; [exact Hs_ib | exact Hs_out | right; exact Hin_out].
      * apply Hsub_eff. unfold eff_in.
        apply ls_union_in; [exact Hs_raw | exact Hs_out | right; exact Hin_out].
  - exact Hrel_ib.
  - reflexivity.
  - intros k d Hkd. apply in_map_iff in Hkd. destruct Hkd as [[k' d'] [Heq Hin']].
    inversion Heq; subst k d.
    apply (mc_filter_wf C); [exact (HwfRes k' d' Hin') | exact Hs_all].
  - exact Hframe.
  - intros s1 s1' Gs1 Hsem1.
    destruct (Hcov s1 s1' Gs1 Hsem1) as [k [d [HinD Gd]]].
    exists k, (md_filter dom all_out d). split.
    + apply in_map_iff. exists (k, d). split; [reflexivity | exact HinD].
    + apply (mc_filter_sound C); [| exact Hs_all |].
      * apply (mc_filter_wf C); [exact (HwfRes k d HinD) | exact Hs_all].
      * apply (mc_filter_sound C); [exact (HwfRes k d HinD) | exact Hs_all | exact Gd].
Qed.

(** End-to-end soundness of storing with [remove_sure_outputs = true]
    under [sure_write U R_read W sem] when [under_outputs] under-approximates
    the full-base writes [U]. *)
Theorem memexec_cache_replay_sound_sure_outputs : forall (D K A V : Type)
  (dom : memexec_domain D V) (C : memexec_contract dom)
  (sem : call_semantics V A) (aeqb : A -> A -> bool)
  (Haeq : forall x y, aeqb x y = true -> x = y)
  val_fn fuel kf (args : list A) inout ret_base init_st
  (call_result : list (K * D)) call_id (cache : memexec_cache D K A)
  U R_read W cur_st outs cid s_in s_out,
  cache_sound dom sem cache ->
  md_wf dom init_st ->
  md_wf dom cur_st ->
  wf_zone (io_over_inputs inout) ->
  wf_zone (io_over_logic_inputs inout) ->
  wf_zone (io_over_outputs inout) ->
  wf_zone (io_under_outputs inout) ->
  (forall k d, In (k, d) call_result -> md_wf dom d) ->
  (forall b, W b \/ ~ W b) ->
  (forall rb, ret_base = Some rb -> W rb) ->
  (forall b, R_read b ->
    (exists p, gamma_zone (io_over_inputs inout) b p) \/
    (exists p, gamma_zone (io_over_logic_inputs inout) b p)) ->
  (forall b, W b -> exists p, gamma_zone (io_over_outputs inout) b p) ->
  (forall out_b b,
    zone_bases (io_over_outputs inout) = Some out_b ->
    In b out_b ->
    ~ In b (diff_base_full_zone val_fn out_b (io_under_outputs inout)) ->
    U b) ->
  sure_write U R_read W (sem kf) ->
  (forall s1 s1',
    md_gamma dom init_st s1 ->
    sem kf args s1 s1' ->
    exists k d, In (k, d) call_result /\ md_gamma dom d s1') ->
  reuse_previous_call dom aeqb kf args cur_st
    (store_computed_call dom true val_fn fuel kf args inout ret_base
       init_st call_result call_id cache) = Some (outs, cid) ->
  md_gamma dom cur_st s_in ->
  sem kf args s_in s_out ->
  exists k d_out, In (k, d_out) outs /\ md_gamma dom d_out s_out.
Proof.
  intros D K A V dom C sem aeqb Haeq val_fn fuel kf args inout ret_base init_st
    call_result call_id cache U R_read W cur_st outs cid s_in s_out
    Hcache Winit Wcur Woi Woli Woo Wuo HwfRes HWdec HretW HR_read HW Hdiff Hsure Hcov Hreuse Gin Hsem.
  destruct (zone_bases (io_over_outputs inout)) as [out_b |] eqn:Eo.
  2:{ unfold store_computed_call in Hreuse. rewrite Eo in Hreuse.
      eapply memexec_cache_replay_sound; try eassumption. }
  eapply memexec_cache_replay_sound with
    (cache := store_computed_call dom true val_fn fuel kf args inout ret_base
                init_st call_result call_id cache);
    try eassumption.
  eapply store_computed_call_preserves_cache_sound with
    (R := fun b => R_read b \/ (W b /\ ~ U b)) (W := W);
    try eassumption.
  - intros out_b' b _ Eo' Hin HnotD. rewrite Eo in Eo'. apply (proj1 Hsure). exact (Hdiff out_b' b Eo' Hin HnotD).
  - intros b [HbR | [HbW HnU]].
    + destruct (HR_read b HbR) as [H1 | H2]; [left; exact H1 | right; left; exact H2].
    + right. right. exists out_b. split; [exact Eo |].
      destruct (HW b HbW) as [p Hp].
      pose proof (zone_bases_sound _ _ b p Woo Eo Hp) as Hin_out.
      destruct (in_dec Z.eq_dec b (diff_base_full_zone val_fn out_b (io_under_outputs inout)))
        as [HinD | HnotD]; [exact HinD |].
      exfalso. apply HnU. exact (Hdiff out_b b eq_refl Hin_out HnotD).
  - exact (sure_write_implies_frame_separated _ _ U R_read W (sem kf) Hsure).
Qed.
