(** * LogicEvalApi: the extracted interface of LogicEval_core.

    Every [api_*] definition below is extracted to
    [extracted/logic_eval_core_rocq.{ml,mli}].  The theorems restate, on
    the API names, the soundness results proved in [LogicTypes],
    [MemPredicates], [EvalTerms], [SpecTransfer] and [UpstreamModels].  The
    [_upstream] operations are the transcriptions of the Frama-C
    34.0~beta code paths refuted in [NegativeWitnesses]; no soundness
    theorem is stated on them. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice IvalArith IvalBackward IvalBitwise.
From OffsetmapVerified Require Import BitVal TrOffset.
From ModelVerified Require Import ModelTypes.
From LogicEvalVerified Require Import LogicTypes MemPredicates EvalTerms SpecTransfer
  UpstreamModels.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Intervals, values, cells and states                                       *)
(** ========================================================================= *)

Definition api_itv_single (z : Z) : itv := IvalSpec.inject_singleton z.
Definition api_itv_range (lo hi : option Z) : itv := IvalSpec.inject_range lo hi.
Definition api_itv_mem (z : Z) (i : itv) : bool := IvalSpec.mem z i.
Definition api_itv_bounds (i : itv) : option Z * option Z :=
  (IvalSpec.min i, IvalSpec.max i).

Definition api_aval_int (i : itv) : aval := AInt i.
Definition api_aval_ptr (l : list (base_id * itv)) : aval := APtr l.

Definition api_cell_val (v : aval) : acell := ACVal v.
Definition api_cell_uninit : acell := ACUninit.

Definition api_state_empty : astate := [].
Definition api_state_set (b o : Z) (c : acell) (s : astate) : astate := aset b o c s.
Definition api_state_find (b o : Z) (s : astate) : option acell := afind b o s.

(** ========================================================================= *)
(** Environments                                                              *)
(** ========================================================================= *)

Definition api_base_valid (size_bytes : Z) (read_only : bool) : base_info :=
  mk_base_info BKGlobal (VKnown 0 (8 * size_bytes - 1)) read_only.
Definition api_base_invalid : base_info := mk_base_info BKGlobal VInvalid false.

Definition api_env_make (env : model_env) (here pre : astate) (vars : list itv) : aenv :=
  mk_aenv env here pre vars.
Definition api_env_here (A : aenv) : astate := ae_here A.

Definition api_cenv_make (env : model_env) (here pre : cmem) (vars : list Z) : cenv :=
  mk_cenv env here pre vars.

(** ========================================================================= *)
(** Evaluation                                                                *)
(** ========================================================================= *)

Definition api_etype (t : term) : lty := etype t.

Definition api_eval_term (A : aenv) (t : term) : option aval := aeval false A t.
Definition api_eval_pred (A : aenv) (p : pred) : status := apred false A p.

Definition api_eval_term_upstream (A : aenv) (t : term) : option aval := aeval true A t.
Definition api_eval_pred_upstream (A : aenv) (p : pred) : status := apred true A p.

Definition api_concrete_term (E : cenv) (t : term) : option lval := ceval E t.
Definition api_concrete_pred (E : cenv) (p : pred) : option bool := peval E p.

Definition api_valid (env : model_env) (w : bool) (es : Z)
    (l : list (base_id * itv)) (il ih : itv) : status :=
  a_valid env w es l il ih.
Definition api_separated (es1 : Z) (l1 : list (base_id * itv)) (il1 ih1 : itv)
    (es2 : Z) (l2 : list (base_id * itv)) (il2 ih2 : itv) : status :=
  a_separated es1 l1 il1 ih1 es2 l2 il2 ih2.
Definition api_initialized (st : astate) (l : list (base_id * itv)) : status :=
  a_initialized st l.

Definition api_concrete_valid (env : model_env) (w : bool) (es b o l h : Z) : bool :=
  c_valid env w es b o l h.
Definition api_concrete_separated (es1 b1 o1 l1 h1 es2 b2 o2 l2 h2 : Z) : bool :=
  c_separated es1 b1 o1 l1 h1 es2 b2 o2 l2 h2.

(** ========================================================================= *)
(** Reduction, annotations, contracts                                         *)
(** ========================================================================= *)

Definition api_reduce (A : aenv) (pos : bool) (p : pred) : option aenv := reduce A pos p.

Definition api_annot (k : annot_kind) (A : aenv) (p : pred) : status * option aenv :=
  annot_transfer k A p.

Definition api_locs_zone (A : aenv) (ts : list term) : option (list (base_id * itv)) :=
  locs_zone A ts.
Definition api_in_zone (z : list (base_id * itv)) (b o : Z) : bool := in_zone z b o.

Definition api_call (A : aenv) (c : contract) : option aenv := call_transfer A c.

Definition api_complete (A : aenv) (bs : list behavior) : status := complete_status A bs.
Definition api_disjoint (A : aenv) (bs : list behavior) : status := disjoint_status A bs.

(** ========================================================================= *)
(** Soundness, on the API names                                               *)
(** ========================================================================= *)

Theorem api_itv_single_sound : forall z,
  iwf (api_itv_single z) /\ forall x, igamma (api_itv_single z) x <-> x = z.
Proof.
  intro z. split; [apply IvalSpec.inject_singleton_wf|].
  intro x. apply IvalSpec.inject_singleton_sound.
Qed.

Theorem api_itv_range_sound : forall lo hi x,
  lo <= hi -> lo <= x <= hi ->
  iwf (api_itv_range (Some lo) (Some hi)) /\ igamma (api_itv_range (Some lo) (Some hi)) x.
Proof.
  intros lo hi x Hl Hx. split; [apply IvalSpec.inject_range_wf; exact Hl|].
  apply IvalSpec.inject_range_sound. unfold IvalSpec.bound_le, IvalSpec.bound_ge. lia.
Qed.

Theorem api_itv_mem_sound : forall z i, api_itv_mem z i = true <-> igamma i z.
Proof. intros z i. apply IvalSpec.mem_iff. Qed.

Theorem api_state_empty_sound : forall m, wf_state api_state_empty /\ gamma_state api_state_empty m.
Proof. intro m. split; [apply wf_state_nil | apply gamma_state_nil]. Qed.

Theorem api_state_set_sound : forall b o c s m,
  wf_cell c -> wf_state s -> gamma_state s m -> cell_holds c (m b o) ->
  wf_state (api_state_set b o c s) /\ gamma_state (api_state_set b o c s) m.
Proof.
  intros b o c s m Wc Ws Gs Hc. split; [apply aset_wf | apply aset_sound]; assumption.
Qed.

Theorem api_eval_term_sound : forall t A E av,
  wf_aenv A -> gamma_env A E -> api_eval_term A t = Some av ->
  wf_aval av /\ exists v, api_concrete_term E t = Some v /\ gamma_aval av v.
Proof. exact aeval_sound. Qed.

Theorem api_eval_pred_sound : forall p A E,
  wf_aenv A -> gamma_env A E ->
  status_sound (api_eval_pred A p) (api_concrete_pred E p).
Proof. exact apred_sound. Qed.

Theorem api_valid_sound : forall env w es pl il ih b o l h,
  iwf il -> iwf ih ->
  (exists i, In (b, i) pl /\ igamma i o) -> igamma il l -> igamma ih h ->
  status_sound (api_valid env w es pl il ih) (Some (api_concrete_valid env w es b o l h)).
Proof. exact a_valid_sound. Qed.

Theorem api_separated_sound : forall es1 l1 il1 ih1 es2 l2 il2 ih2 b1 o1 a1 h1 b2 o2 a2 h2,
  iwf il1 -> iwf ih1 -> iwf il2 -> iwf ih2 ->
  (exists i, In (b1, i) l1 /\ igamma i o1) -> igamma il1 a1 -> igamma ih1 h1 ->
  (exists i, In (b2, i) l2 /\ igamma i o2) -> igamma il2 a2 -> igamma ih2 h2 ->
  status_sound (api_separated es1 l1 il1 ih1 es2 l2 il2 ih2)
    (Some (api_concrete_separated es1 b1 o1 a1 h1 es2 b2 o2 a2 h2)).
Proof. exact a_separated_sound. Qed.

Theorem api_initialized_sound : forall st m l b o,
  gamma_state st m -> (exists i, In (b, i) l /\ igamma i o) ->
  status_sound (api_initialized st l)
    (Some (match m b o with Some _ => true | None => false end)).
Proof. exact a_initialized_sound. Qed.

Theorem api_reduce_sound : forall p A E pos,
  wf_aenv A -> gamma_env A E -> api_concrete_pred E p = Some pos ->
  exists A', api_reduce A pos p = Some A' /\ wf_aenv A' /\ gamma_env A' E.
Proof. exact reduce_sound. Qed.

Theorem api_annot_sound : forall k p A E,
  wf_aenv A -> gamma_env A E ->
  status_sound (fst (api_annot k A p)) (api_concrete_pred E p) /\
  (api_concrete_pred E p = Some true ->
   exists A', snd (api_annot k A p) = Some A' /\ wf_aenv A' /\ gamma_env A' E).
Proof.
  intros k p A E W G. split.
  - apply annot_status_sound; assumption.
  - intro H. apply annot_transfer_sound; assumption.
Qed.

Theorem api_annot_check_identity : forall p A, snd (api_annot KCheck A p) = Some A.
Proof. reflexivity. Qed.

Theorem api_locs_zone_sound : forall ts A E z b o,
  wf_aenv A -> gamma_env A E -> api_locs_zone A ts = Some z ->
  assigned E ts b o -> api_in_zone z b o = true.
Proof. exact locs_zone_sound. Qed.

Theorem api_call_sound : forall c A E m',
  wf_aenv A -> gamma_env A E ->
  api_concrete_pred E (ct_requires c) = Some true -> callee_ok c E m' ->
  exists A', api_call A c = Some A' /\ wf_aenv A' /\ gamma_env A' (post_cenv E m').
Proof. exact call_transfer_sound. Qed.

Theorem api_complete_sound : forall bs A E,
  wf_aenv A -> gamma_env A E -> api_complete A bs = STrue ->
  exists bh, In bh bs /\ api_concrete_pred E (bh_assumes bh) = Some true.
Proof. exact complete_status_sound. Qed.

Theorem api_disjoint_sound : forall b1 r A E b2,
  wf_aenv A -> gamma_env A E -> api_disjoint A (b1 :: r) = STrue ->
  In b2 r -> api_concrete_pred E (bh_assumes b1) = Some true ->
  api_concrete_pred E (bh_assumes b2) = Some false.
Proof. exact disjoint_status_sound. Qed.

(** ========================================================================= *)
(** Local decisions of the upstream evaluator and their verified counterparts *)
(** ========================================================================= *)

Definition api_reduce_nexists (A : aenv) (lo hi : Z) (q : pred) : option aenv :=
  reduce_nexists A lo hi q.
Definition api_reduce_nexists_upstream (A : aenv) (lo hi : Z) (q : pred) : option aenv :=
  reduce_nexists_upstream A lo hi q.

Definition api_bottom_to_option (r : IvalSpec.or_bottom itv) : option itv :=
  match r with
  | IvalSpec.Value t => Some t
  | IvalSpec.Bottom => None
  end.

Definition api_reduce_aligned (pos : bool) (i : itv) (n : Z) : option itv :=
  api_bottom_to_option (reduce_aligned pos i n).
Definition api_reduce_aligned_upstream (pos : bool) (i : itv) (n : Z) : option itv :=
  api_bottom_to_option (reduce_aligned_upstream pos i n).

Definition api_set_make (over under : option itv) (empty : bool) : set_res :=
  mk_set_res over under empty.
Definition api_subset (l r : set_res) : status := subset_status l r.
Definition api_subset_upstream (l r : set_res) : status := subset_upstream l r.
Definition api_comprehension (body : set_res) : set_res := comprehension body.
Definition api_comprehension_upstream (body : set_res) : set_res :=
  comprehension_upstream body.
Definition api_set_separated (l r : set_res) : status := set_separated l r.

Definition api_reduce_not_initialized (l : list iflag) : option (list iflag) :=
  reduce_not_initialized l.
Definition api_reduce_not_initialized_upstream (l : list iflag) : option (list iflag) :=
  reduce_not_initialized_upstream l.

Definition api_cast_bool (src_bits : Z) (src_signed : bool) (i : itv) : itv :=
  cast_bool src_bits src_signed i.
Definition api_cast_bool_upstream (src_bits : Z) (src_signed : bool) (i : itv) : itv :=
  cast_bool_upstream src_bits src_signed i.

Definition api_int_only_res_type (ty : lty) : option lty := int_only_res_type ty.
Definition api_block_length_etype : lty := block_length_etype.
Definition api_block_length_etype_upstream : lty := block_length_etype_upstream.

Definition api_cast_f2i (bits : Z) (i : itv) : option itv := cast_f2i bits i.
Definition api_cast_f2i_upstream (bits : Z) (i : itv) : option itv :=
  cast_f2i_upstream bits i.

Definition api_narrow_by_real (v : num) : num := narrow_by_real v.
Definition api_narrow_by_real_upstream (v : num) : num := narrow_by_real_upstream v.
Definition api_num_add_int (v : num) (k : Z) : option num := num_add_int v k.

Definition api_valid_const (is_const : bool) (env : model_env) (w : bool) (es : Z)
    (l : list (base_id * itv)) (il ih : itv) : status :=
  valid_const is_const env w es l il ih.
Definition api_valid_const_upstream (is_const : bool) (env : model_env) (w : bool) (es : Z)
    (l : list (base_id * itv)) (il ih : itv) : status :=
  valid_const_upstream is_const env w es l il ih.

Definition api_valid_at (env_here env_at : model_env) (w : bool) (es : Z)
    (l : list (base_id * itv)) (il ih : itv) : status :=
  valid_at env_here env_at w es l il ih.
Definition api_valid_at_upstream (env_here env_at : model_env) (w : bool) (es : Z)
    (l : list (base_id * itv)) (il ih : itv) : status :=
  valid_at_upstream env_here env_at w es l il ih.

Definition api_behavior_clause (sa se : status) : status := behavior_clause_status sa se.
Definition api_behavior_clause_upstream (sa se : status) : status :=
  behavior_clause_status_upstream sa se.

Theorem api_reduce_nexists_sound : nexists_reduce_spec api_reduce_nexists.
Proof. exact reduce_nexists_sound. Qed.

Theorem api_reduce_aligned_sound : forall pos i n x,
  0 < n -> iwf i -> igamma i x -> (x mod n =? 0) = pos ->
  exists t, api_reduce_aligned pos i n = Some t /\ igamma t x.
Proof.
  intros pos i n x Hn Wi Gx Hp.
  destruct (reduce_aligned_sound pos i n x Hn Wi Gx Hp) as [t [Et Gt]].
  exists t. unfold api_reduce_aligned. rewrite Et. split; [reflexivity | exact Gt].
Qed.

Theorem api_subset_sound : subset_sound_spec api_subset.
Proof. exact subset_status_sound. Qed.

Theorem api_comprehension_sound : comprehension_spec api_comprehension.
Proof. exact comprehension_sound. Qed.

Theorem api_set_separated_sound : forall l r L R,
  wf_set l -> wf_set r -> gamma_set l L -> gamma_set r R ->
  status_sound (api_set_separated l r) (Some (disjoint_b L R)).
Proof. exact set_separated_sound. Qed.

Theorem api_reduce_not_initialized_sound : not_initialized_spec api_reduce_not_initialized.
Proof. exact reduce_not_initialized_sound. Qed.

Theorem api_cast_bool_sound : cast_bool_spec api_cast_bool.
Proof. exact cast_bool_sound. Qed.

Theorem api_block_length_etype_sound : block_length_total_spec api_block_length_etype.
Proof. exact block_length_etype_sound. Qed.

Theorem api_cast_f2i_sound : cast_f2i_spec api_cast_f2i.
Proof. exact cast_f2i_sound. Qed.

Theorem api_narrow_by_real_sound : narrow_by_real_spec api_narrow_by_real.
Proof. exact narrow_by_real_sound. Qed.

Theorem api_valid_const_sound : valid_const_spec api_valid_const.
Proof. exact valid_const_sound. Qed.

Theorem api_valid_at_sound : valid_at_spec api_valid_at.
Proof. exact valid_at_sound. Qed.

Theorem api_behavior_clause_sound : behavior_clause_spec api_behavior_clause.
Proof. exact behavior_clause_status_sound. Qed.
