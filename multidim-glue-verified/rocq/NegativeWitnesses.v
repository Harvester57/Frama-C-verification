(** * NegativeWitnesses: upgraded refutation and fix theorems stated directly
    on the real [MultidimGlue_core] types and exported operations.

    Upgrades all 5 reduced-model glue defects and all 3 unexported-guard
    defects from [multidim-verified] to full theorems over [cm_state],
    [bexp], [cloc], and the exported [MultidimGlueApi] operations, plus the
    latent [narrow_drops_referers] invariant defect discovered during the
    upstream [cell_memory.ml] audit.

    All theorems in this file are closed under the global context.

    WITNESS stem=bound_unsigned_wrap class=bug file=segmentation.ml lines=166-184 diff=bug_multidim_unsigned_wrap_bound
    WITNESS stem=incr_unsigned_wrap class=bug file=cell_memory.ml lines=234-249 diff=bug_multidim_unsigned_wrap_incr
    WITNESS stem=add_index_out_of_range class=bug file=abstract_offset.ml lines=96-115 diff=bug_multidim_pointer_index_range
    WITNESS stem=copy_loses_referers class=bug file=cell_memory.ml lines=310-343,626-637 diff=bug_multidim_copy_loses_referers
    WITNESS stem=scope_drops_referers class=bug file=cell_memory.ml lines=212-217,741-747 diff=bug_multidim_scope_drops_referers
    WITNESS stem=memexec_stale_bounds class=bug file=cell_memory.ml lines=446-452,774-780 diff=bug_multidim_memexec_stale_bounds
    WITNESS stem=linearity_addrof class=bug file=segmentation.ml lines=137-160 diff=bug_multidim_linearity_addrof
    WITNESS stem=oracle_addrof_crash class=bug file=cell_oracle.ml lines=42-45 diff=bug_multidim_oracle_addrof_crash
    WITNESS stem=narrow_drops_referers class=design file=cell_memory.ml lines=73,395-401 diff=none *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes AbstractOffset Segmentation TypedMemory.
From HptmapVerified Require Import HptTree HptTreeOps HptCombine HptSet.
From MultidimGlueVerified Require Import BoundExp CellLocation CellMemory MultidimDomain
  MultidimGlueApi.

Import ListNotations.
Open Scope Z_scope.

(** Shared concrete fixtures on the real [MultidimGlue_core] types. *)
Definition w_cfg : cfg := mk_cfg false 8 (fun _ => []).
Definition w_int : mtyp := TInt 32 true.
Definition w_arr_typ : mtyp := TArr w_int (Some 10).
Definition w_matrix_typ : mtyp := TArr (TArr w_int (Some 4)) (Some 4).
Definition w_no_weak (_ : base_id) : bool := false.

(** A real [cm_state] where base [1] holds an array segmented at symbolic
    bound [var 0] (value [7] at [a[i]], [0] elsewhere), and base [0] records
    [1] as its referer. *)
Definition w_arr_mem : mem :=
  MArray w_int (BConst 0, 0)
    [(MRaw bit_zero, (BVar 0 0, 0));
     (MScalar (mv_of_int 7) w_int, (BVar 0 1, 0));
     (MRaw bit_zero, (BConst 10, 0))]
    bit_zero.

Definition w_cm_state : cm_state :=
  cm_write_base cm_top 1 w_arr_mem.

Lemma w_cm_state_wf : wf_cm_state w_cm_state.
Proof. apply cm_write_base_wf, cm_top_wf. Qed.

Lemma w_cm_state_ref_inv : ref_inv w_cm_state.
Proof. apply cm_write_base_ref_inv; [apply cm_top_wf | apply cm_top_ref_inv]. Qed.

(** ========================================================================= *)
(** 1. bound_unsigned_wrap (exported [api_glue_bound_of_exp_guarded])         *)
(** ========================================================================= *)

Definition bound_of_exp_spec (tr : oracle -> bexp -> option mbound) : Prop :=
  forall o e ex bd,
    oracle_sound o e -> tr o ex = Some bd -> eval_bound e bd = be_eval e ex.

(** Upstream [Bound.of_exp] (segmentation.ml:166-184): emits [BVar x c]
    without checking unsigned wraparound. *)
Definition bound_of_exp_upstream (_ : oracle) (ex : bexp) : option mbound :=
  match ex with
  | BEConst c => Some (BConst c)
  | BEVar x => Some (BVar x 0)
  | BEAdd _ (BEVar x) (BEConst c) | BEAdd _ (BEConst c) (BEVar x) => Some (BVar x c)
  | BESub _ (BEVar x) (BEConst c) => Some (BVar x (- c))
  | _ => None
  end.

Definition w_wrap_exp : bexp := BEAdd (IUnsigned 32) (BEVar 0) (BEConst 4294967295).

Theorem refute_bound_unsigned_wrap : ~ bound_of_exp_spec bound_of_exp_upstream.
Proof.
  intros H.
  specialize (H o_top (fun _ => 1) w_wrap_exp (BVar 0 4294967295) (o_top_sound _) eq_refl).
  cbv in H. discriminate H.
Qed.

Theorem fixed_bound_unsigned_wrap_satisfies_spec :
  bound_of_exp_spec api_glue_bound_of_exp_guarded.
Proof. intros o e ex bd. apply bound_of_exp_guarded_sound. Qed.

(** ========================================================================= *)
(** 2. incr_unsigned_wrap (exported [api_glue_incr_of_exp_guarded])           *)
(** ========================================================================= *)

Definition incr_of_exp_spec (tr : oracle -> var_id -> bexp -> option Z) : Prop :=
  forall o e e' dst ex d,
    oracle_sound o e ->
    (forall y, y <> dst -> e' y = e y) ->
    e' dst = be_eval e ex ->
    tr o dst ex = Some d ->
    env_incr e e' dst (Some d).

(** Upstream [update_var_references] (cell_memory.ml:234-249): extracts [Some c]
    or [Some (-c)] without checking unsigned wraparound. *)
Definition incr_of_exp_upstream (_ : oracle) (dst : var_id) (ex : bexp) : option Z :=
  match ex with
  | BEAdd _ (BEVar x) (BEConst c) | BEAdd _ (BEConst c) (BEVar x) =>
    if Z.eqb x dst then Some c else None
  | BESub _ (BEVar x) (BEConst c) =>
    if Z.eqb x dst then Some (- c) else None
  | _ => None
  end.

Definition w_decr_exp : bexp := BESub (IUnsigned 32) (BEVar 0) (BEConst 1).
Definition w_env_wrapped : env := fun y => if Z.eqb y 0 then 4294967295 else 0.

Theorem refute_incr_unsigned_wrap : ~ incr_of_exp_spec incr_of_exp_upstream.
Proof.
  intros H.
  assert (Hother : forall y, y <> 0 -> w_env_wrapped y = (fun _ => 0) y).
  { intros y Hy. unfold w_env_wrapped. destruct (Z.eqb_spec y 0); [contradiction | reflexivity]. }
  specialize (H o_top (fun _ => 0) w_env_wrapped 0 w_decr_exp (-1)
                (o_top_sound _) Hother eq_refl eq_refl).
  destruct H as [_ H]. cbv in H. discriminate H.
Qed.

Theorem fixed_incr_unsigned_wrap_satisfies_spec :
  incr_of_exp_spec api_glue_incr_of_exp_guarded.
Proof. intros o e e' dst ex d. apply incr_of_exp_guarded_sound. Qed.

(** ========================================================================= *)
(** 3. add_index_out_of_range (exported [api_glue_add_index_checked])         *)
(** ========================================================================= *)

Definition add_index_spec (addi : oracle -> mtyp -> aoffset -> mbound -> option aoffset) : Prop :=
  forall o e ty base d o' p,
    addi o ty base d = Some o' -> oracle_sound o e -> gamma_off e o' p -> path_in_bounds ty p.

Definition add_index_upstream (o : oracle) (_ : mtyp) (base : aoffset) (d : mbound) :
    option aoffset :=
  ao_add_index o base d.

Definition w_m00 : aoffset :=
  AIndex (BConst 0) (BConst 0) (TArr w_int (Some 4))
    (AIndex (BConst 0) (BConst 0) w_int (ANoOffset w_int)).

Theorem refute_add_index_out_of_range : ~ add_index_spec add_index_upstream.
Proof.
  intros H.
  specialize (H o_top (fun _ => 0) w_matrix_typ w_m00 (BConst 5) _ [PIdx 0; PIdx 5]
                eq_refl (o_top_sound _)).
  assert (Hg : gamma_off (fun _ => 0)
                 (AIndex (BConst 0) (BConst 0) (TArr w_int (Some 4))
                    (AIndex (BConst 5) (BConst 5) w_int (ANoOffset w_int)))
                 [PIdx 0; PIdx 5]).
  { simpl. repeat split; lia. }
  specialize (H Hg). simpl in H. lia.
Qed.

Theorem fixed_add_index_out_of_range_satisfies_spec :
  add_index_spec api_glue_add_index_checked.
Proof. intros o e ty base d o' p. apply add_index_checked_sound. Qed.

(** ========================================================================= *)
(** 4. copy_loses_referers (directly on [cm_state] and [api_glue_cm_replace]) *)
(** ========================================================================= *)

Definition cm_ref_inv_spec (op : cm_state -> cm_state) : Prop :=
  forall st, wf_cm_state st -> ref_inv st -> ref_inv (op st).

(** Upstream [cell_memory.ml:310-343]: writes the copied memory to [dst]
    without registering [mem_vars] of the copied source in the referer map. *)
Definition cm_replace_upstream (c : cfg) (iw : base_id -> bool) (o : oracle)
    (st : cm_state) (dst src : cloc) : cm_state :=
  match cm_extract c o st src with
  | None => st
  | Some v =>
    let weak := negb (cloc_is_singleton iw o dst) in
    let step s '(b, off) :=
      if cm_covers_base (cm_tracked s) b then
        let m' := bm_replace c o weak v (cm_find_mem s b) off in
        let '(_, refs) := cm_find_entry s b in
        mk_cm_state (pt_add b (m', refs) (cm_map s)) (cm_tracked s)
      else s
    in
    fold_left step dst st
  end.

Theorem refute_copy_loses_referers :
  ~ cm_ref_inv_spec (fun st =>
      cm_replace_upstream w_cfg w_no_weak o_top st
        (cloc_of_var 2 w_arr_typ) (cloc_of_var 1 w_arr_typ)).
Proof.
  intros H.
  specialize (H w_cm_state w_cm_state_wf w_cm_state_ref_inv 2 0).
  assert (Hx : In 0 (mem_vars (cm_find_mem
    (cm_replace_upstream w_cfg w_no_weak o_top w_cm_state
      (cloc_of_var 2 w_arr_typ) (cloc_of_var 1 w_arr_typ)) 2))).
  { vm_compute. left. reflexivity. }
  specialize (H Hx). vm_compute in H. discriminate H.
Qed.

Theorem fixed_copy_loses_referers_satisfies_spec : forall c iw o dst src,
  cm_ref_inv_spec (fun st => api_glue_cm_replace c iw o st dst src).
Proof. intros c iw o dst src st Hwf Hinv. apply cm_replace_ref_inv; assumption. Qed.

(** ========================================================================= *)
(** 5. scope_drops_referers (directly on [cm_state] and                       *)
(**    [api_glue_cm_set_tracking])                                            *)
(** ========================================================================= *)

(** Upstream [cell_memory.ml:212-217]: [inter_with_shape tracked base_map]
    drops untracked entries completely, deleting their referer sets. *)
Definition cm_set_tracking_upstream (st : cm_state) (bases : list base_id) : cm_state :=
  let tracked' :=
    match cm_tracked st with
    | None => ps_of_list bases
    | Some prev => ps_union (fun _ _ => false) prev (ps_of_list bases)
    end
  in
  mk_cm_state (pt_inter_with_shape tracked' (cm_map st)) (Some tracked').

Theorem refute_scope_drops_referers :
  ~ cm_ref_inv_spec (fun st => cm_set_tracking_upstream st [1]).
Proof.
  intros H.
  specialize (H w_cm_state w_cm_state_wf w_cm_state_ref_inv 1 0).
  assert (Hx : In 0 (mem_vars (cm_find_mem (cm_set_tracking_upstream w_cm_state [1]) 1))).
  { vm_compute. left. reflexivity. }
  specialize (H Hx). vm_compute in H. discriminate H.
Qed.

Theorem fixed_scope_drops_referers_satisfies_spec : forall bases,
  cm_ref_inv_spec (fun st => api_glue_cm_set_tracking st bases).
Proof. intros bases st Hwf Hinv. apply cm_set_tracking_ref_inv; assumption. Qed.

(** ========================================================================= *)
(** 6. memexec_stale_bounds (directly on [cm_state] and                       *)
(**    [api_glue_cm_overwrite])                                               *)
(** ========================================================================= *)

Definition cm_overwrite_spec
    (ov : cfg -> list base_id -> cm_state -> cm_state -> cm_state) : Prop :=
  forall c modified on_st by_st e e' cs cs',
    wf_cm_state on_st ->
    ref_inv on_st ->
    gamma_cm e on_st cs ->
    (forall y, ~ In y modified -> e' y = e y) ->
    (forall b, ~ In b modified -> cs' b = cs b) ->
    (forall b, In b modified -> gamma e' (cm_find_mem by_st b) (cs' b)) ->
    gamma_cm e' (ov c modified on_st by_st) cs'.

(** Upstream [cell_memory.ml:446-452,774-780]: overwrites [modified] bases
    from [by_st] onto [on_st] without invalidating caller symbolic bounds. *)
Definition cm_overwrite_upstream (_ : cfg) (modified : list base_id)
    (on_st by_st : cm_state) : cm_state :=
  let mods := ps_of_list modified in
  let m1 := pt_diff_with_shape mods (cm_map on_st) in
  let step m b := pt_add b (cm_find_entry by_st b) m in
  mk_cm_state (fold_left step modified m1)
    (merge_tracked_hc cm_hc_id (cm_tracked on_st) (cm_tracked by_st)).

Definition w_cstore : cstore :=
  fun b =>
    if Z.eqb b 1 then
      CArr (fun i => if Z.eqb i 3 then CLeaf (CInt 7) else CLeaf (CInt 0))
    else CLeaf (CInt 0).

Lemma w_cm_state_gamma : gamma_cm (fun _ => 3) w_cm_state w_cstore.
Proof.
  intros b. unfold w_cm_state, w_cstore.
  destruct (Z.eqb_spec b 1) as [Heq|Hne].
  - subst b. rewrite cm_write_base_mem_eq; [| apply cm_top_wf]. unfold w_arr_mem.
    cbn [gamma as_arr]. unfold seg_sat. simpl. repeat split; try lia; try exact I.
    + intros i Hi. destruct (Z.eqb_spec i 3); [lia | simpl; reflexivity].
    + intros i Hi. destruct (Z.eqb_spec i 3);
        [unfold mv_of_int, gamma_mval, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge;
         simpl; repeat split; try lia; try reflexivity; try exact I | lia].
    + intros i Hi. destruct (Z.eqb_spec i 3); [lia | simpl; reflexivity].
    + intros i Hi. destruct (Z.eqb_spec i 3); [lia | simpl; reflexivity].
  - rewrite cm_write_base_mem_neq; [exact (cm_top_sound (fun _ => 3) (fun _ => CLeaf (CInt 0)) b) | apply cm_top_wf | exact Hne].
Qed.

Theorem refute_memexec_stale_bounds : ~ cm_overwrite_spec cm_overwrite_upstream.
Proof.
  intros H.
  set (e := fun _ : var_id => 3).
  set (e' := fun y : var_id => if Z.eqb y 0 then 5 else 3).
  assert (Heq : forall y, ~ In y [0] -> e' y = e y).
  { intros y Hny. unfold e, e'. destruct (Z.eqb_spec y 0); [exfalso; apply Hny; left; symmetry; exact e0 | reflexivity]. }
  assert (Hby : forall b, In b [0] -> gamma e' (cm_find_mem cm_top b) (w_cstore b)).
  { intros b _. apply cm_top_sound. }
  specialize (H w_cfg [0] w_cm_state cm_top e e' w_cstore w_cstore
                w_cm_state_wf w_cm_state_ref_inv w_cm_state_gamma Heq (fun _ _ => eq_refl) Hby 1).
  assert (Hm : cm_find_mem (cm_overwrite_upstream w_cfg [0] w_cm_state cm_top) 1 = w_arr_mem)
    by (vm_compute; reflexivity).
  rewrite Hm in H. simpl in H.
  destruct H as [[_ [Hseg1 _]] _].
  cbv [eval_bound e'] in Hseg1. simpl in Hseg1.
  specialize (Hseg1 3 ltac:(lia)). cbv in Hseg1. discriminate Hseg1.
Qed.

Theorem fixed_memexec_stale_bounds_satisfies_spec :
  cm_overwrite_spec api_glue_cm_overwrite.
Proof. intros c modified on_st by_st e e' cs cs'. apply cm_overwrite_sound. Qed.

(** ========================================================================= *)
(** 7. linearity_addrof (directly on [bexp] and [api_glue_be_linearity])      *)
(** ========================================================================= *)

Definition linearity_spec (lin : var_id -> bexp -> option Z) : Prop :=
  forall x ex e e' d k,
    env_incr e e' x (Some d) ->
    lin x ex = Some k ->
    be_eval e' ex = be_eval e ex + k * d.

(** Upstream [Bound.linearity] (segmentation.ml:137-160): stops at [AddrOf],
    [StartOf], and [AddrDiff] and returns [Some 0]. *)
Fixpoint be_linearity_upstream (x : var_id) (ex : bexp) : option Z :=
  match ex with
  | BEConst _ => Some 0
  | BEVar y => Some (if Z.eqb y x then 1 else 0)
  | BENeg _ a => option_map Z.opp (be_linearity_upstream x a)
  | BEAdd _ a b =>
    match be_linearity_upstream x a, be_linearity_upstream x b with
    | Some l1, Some l2 => Some (l1 + l2)
    | _, _ => None
    end
  | BESub _ a b =>
    match be_linearity_upstream x a, be_linearity_upstream x b with
    | Some l1, Some l2 => Some (l1 - l2)
    | _, _ => None
    end
  | BEAddrOf _ _ | BEStartOf _ _ | BEAddrDiff _ _ _ => Some 0
  | BECast _ a => be_linearity_upstream x a
  | BEOther _ => Some 0
  end.

Definition w_addrdiff : bexp := BEAddrDiff 10 [BEVar 0] [BEConst 0].

Theorem refute_linearity_addrof : ~ linearity_spec be_linearity_upstream.
Proof.
  intros H.
  assert (He : env_incr (fun _ => 0) (fun y => if Z.eqb y 0 then 1 else 0) 0 (Some 1)).
  { split; [| reflexivity]. intros y Hy. destruct (Z.eqb_spec y 0); [contradiction | reflexivity]. }
  specialize (H 0 w_addrdiff _ _ 1 0 He eq_refl).
  cbv in H. discriminate H.
Qed.

Theorem fixed_linearity_addrof_satisfies_spec :
  linearity_spec api_glue_be_linearity.
Proof. intros x ex e e' d k. apply be_linearity_sound. Qed.

(** ========================================================================= *)
(** 8. oracle_addrof_crash (directly on [bexp] and [api_glue_co_eval_exp])    *)
(** ========================================================================= *)

(** The oracle answers an interval for every expression, and under a sound
    variable oracle that interval contains the expression's value. *)
Definition oracle_total_spec (orc : oracle -> bexp -> option IvalSpec.itv) : Prop :=
  forall o e ex, oracle_sound o e ->
    exists i, orc o ex = Some i /\ IvalSpec.gamma i (be_eval e ex).

(** Upstream [Cell_oracle.default_oracle] (cell_oracle.ml:42-45): aborts
    ([None]) on [AddrOf], [StartOf], [AddrDiff], and unsupported nodes. *)
Fixpoint co_eval_exp_upstream (o : oracle) (ex : bexp) : option IvalSpec.itv :=
  match ex with
  | BEConst c => Some (itv_singleton c)
  | BEVar x => Some (o x)
  | BENeg _ a => option_map (fun _ => IvalSpec.top) (co_eval_exp_upstream o a)
  | BEAdd _ a b | BESub _ a b =>
    match co_eval_exp_upstream o a, co_eval_exp_upstream o b with
    | Some _, Some _ => Some IvalSpec.top
    | _, _ => None
    end
  | BECast _ a => option_map (fun _ => IvalSpec.top) (co_eval_exp_upstream o a)
  | BEAddrOf _ _ | BEStartOf _ _ | BEAddrDiff _ _ _ | BEOther _ => None
  end.

Theorem refute_oracle_addrof_crash : ~ oracle_total_spec co_eval_exp_upstream.
Proof.
  intros H. destruct (H o_top (fun _ => 0) w_addrdiff (o_top_sound _)) as [i [Hi _]].
  cbv in Hi. discriminate Hi.
Qed.

Theorem fixed_oracle_addrof_crash_satisfies_spec :
  oracle_total_spec (fun o ex => Some (api_glue_co_eval_exp o ex)).
Proof.
  intros o e ex Ho. exists (api_glue_co_eval_exp o ex). split; [reflexivity |].
  exact (co_eval_exp_sound o e ex Ho).
Qed.

(** ========================================================================= *)
(** 9. narrow_drops_referers (design / latent defect in cell_memory.ml:395)   *)
(** ========================================================================= *)

Definition cm_narrow_ref_inv_spec (nr : cm_state -> cm_state -> cm_state) : Prop :=
  forall st1 st2, wf_cm_state st1 -> wf_cm_state st2 -> ref_inv st1 -> ref_inv st2 -> ref_inv (nr st1 st2).

(** Upstream [cell_memory.ml:73,395-401]: [MemoryMap.join] with
    [decide _ v1 v2 = v1] keeps [m2]-only array bases while dropping [r2]
    on shared bound-variable keys. *)
Definition cm_narrow_upstream (st1 st2 : cm_state) : cm_state :=
  mk_cm_state
    (pt_join (fun _ _ => false) (fun _ _ => false) (fun _ v1 _ => v1) (cm_map st1) (cm_map st2))
    (merge_tracked_hc cm_hc_id (cm_tracked st1) (cm_tracked st2)).

Definition w_cm_state_var_only : cm_state :=
  cm_write_base cm_top 0 (MScalar (mv_of_int 3) w_int).

Lemma w_cm_state_var_only_wf : wf_cm_state w_cm_state_var_only.
Proof. apply cm_write_base_wf, cm_top_wf. Qed.

Lemma w_cm_state_var_only_ref_inv : ref_inv w_cm_state_var_only.
Proof. apply cm_write_base_ref_inv; [apply cm_top_wf | apply cm_top_ref_inv]. Qed.

Theorem refute_narrow_drops_referers : ~ cm_narrow_ref_inv_spec cm_narrow_upstream.
Proof.
  intros H.
  specialize (H w_cm_state_var_only w_cm_state
                w_cm_state_var_only_wf w_cm_state_wf
                w_cm_state_var_only_ref_inv w_cm_state_ref_inv 1 0).
  assert (Hx : In 0 (mem_vars (cm_find_mem (cm_narrow_upstream w_cm_state_var_only w_cm_state) 1))).
  { vm_compute. left. reflexivity. }
  specialize (H Hx). vm_compute in H. discriminate H.
Qed.

Theorem fixed_narrow_drops_referers_satisfies_spec :
  cm_narrow_ref_inv_spec api_glue_cm_narrow.
Proof. intros st1 st2 Hw1 Hw2 Hi1 Hi2. apply cm_narrow_ref_inv; assumption. Qed.
