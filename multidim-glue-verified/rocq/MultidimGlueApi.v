(** * MultidimGlueApi: the non-dependent extraction interface of MultidimGlue_core

    Plain wrappers ([api_glue_<name>]) over the verified Eva glue operations:
    - [BoundExp] / [CellOracle]: total expression oracle, linearity/vars
      extraction, unsigned wraparound guard, guarded bound and increment
      extraction;
    - [CellLocation]: checked inner-array indexing ([add_index_checked]),
      multi-base abstract locations;
    - [CellMemory]: Patricia-backed multi-base memory map with referer-set
      invariant, tracking scope, parametric hash-consing ([*_hc]) and O(1)
      [fast_eq] hooks, lattice ops ([join]/[widen]/[narrow]/[is_included]),
      shape filtering, and memexec [overwrite];
    - [MultidimDomain]: Eva domain transfer entrypoints ([assign], [assume],
      [start_call], [finalize_call], [enter_scope], [leave_scope],
      [array_partition], [eva_domain_scope], [memexec_reuse]) and their
      parametric [*_hc] variants. *)

From Stdlib Require Import ZArith Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes AbstractOffset Segmentation TypedMemory.
From HptmapVerified Require Import HptTree HptSet.
From MultidimGlueVerified Require Import BoundExp CellLocation CellMemory MultidimDomain MultidimGlueCexp.

Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** 1. BoundExp and CellOracle                                                *)
(** ------------------------------------------------------------------------- *)

Definition api_glue_ityp_eval : ityp -> Z -> Z := ityp_eval.
Definition api_glue_be_eval : env -> bexp -> Z := be_eval.
Definition api_glue_be_vars : bexp -> list var_id := be_vars.
Definition api_glue_be_linearity : var_id -> bexp -> option Z := be_linearity.
Definition api_glue_co_eval_exp : oracle -> bexp -> IvalSpec.itv := co_eval_exp.
Definition api_glue_guard_no_wrap : Z -> oracle -> var_id -> Z -> bool := guard_no_wrap.
Definition api_glue_bound_of_exp_guarded : oracle -> bexp -> option mbound := bound_of_exp_guarded.
Definition api_glue_incr_of_exp_guarded : oracle -> var_id -> bexp -> option Z :=
  incr_of_exp_guarded.

(** ------------------------------------------------------------------------- *)
(** 2. CellLocation                                                           *)
(** ------------------------------------------------------------------------- *)

Definition api_glue_ao_in_bounds : oracle -> mtyp -> aoffset -> bool := ao_in_bounds.
Definition api_glue_add_index_checked : oracle -> mtyp -> aoffset -> mbound -> option aoffset :=
  add_index_checked.
Definition api_glue_cloc_empty : cloc := cloc_empty.
Definition api_glue_cloc_singleton : base_id -> option aoffset -> cloc := cloc_singleton.
Definition api_glue_cloc_of_var : base_id -> mtyp -> cloc := cloc_of_var.
Definition api_glue_cloc_bases : cloc -> list base_id := cloc_bases.
Definition api_glue_cloc_to_singleton : cloc -> option (base_id * option aoffset) :=
  cloc_to_singleton.
Definition api_glue_cloc_is_singleton : (base_id -> bool) -> oracle -> cloc -> bool :=
  cloc_is_singleton.
Definition api_glue_cloc_to_singleton_var : (base_id -> option mtyp) -> cloc -> option base_id :=
  cloc_to_singleton_var.
Definition api_glue_cloc_references : cloc -> list var_id := cloc_references.
Definition api_glue_cloc_append_offset_checked :
  comp_env -> oracle -> mtyp -> mtyp -> IvalSpec.itv -> option mbound -> option aoffset ->
  option aoffset := cloc_append_offset_checked.
Definition api_glue_cloc_of_lval_var : base_id -> option aoffset -> cloc := cloc_of_lval_var.
Definition api_glue_cloc_of_lval_mem :
  comp_env -> (base_id -> option mtyp) -> oracle -> mtyp -> option mbound -> option aoffset ->
  list (base_id * IvalSpec.itv) -> cloc := cloc_of_lval_mem.

(** ------------------------------------------------------------------------- *)
(** 3. CellMemory (standard + parametric hash-consing [_hc] hooks)            *)
(** ------------------------------------------------------------------------- *)

Definition api_glue_mk_cm_hc :
  (ptree cm_entry -> ptree cm_entry) ->
  (ptree cm_entry -> ptree cm_entry -> bool) ->
  (pset -> pset) ->
  (pset -> pset -> bool) ->
  (mem -> mem) ->
  (mem -> mem -> bool) ->
  (cm_entry -> cm_entry) ->
  (cm_entry -> cm_entry -> bool) ->
  cm_hc := mk_cm_hc.

Definition api_glue_ps_empty : pset := ps_empty.
Definition api_glue_ps_add_hc : (pset -> pset) -> Z -> pset -> pset := ps_add_hc.

Definition api_glue_mem_vars : mem -> list var_id := mem_vars.
Definition api_glue_cm_top : cm_state := cm_top.
Definition api_glue_cm_is_empty : cm_state -> bool := cm_is_empty.
Definition api_glue_cm_cardinal : cm_state -> nat := cm_cardinal.
Definition api_glue_cm_find_mem : cm_state -> base_id -> mem := cm_find_mem.
Definition api_glue_cm_find_refs : cm_state -> var_id -> list base_id := cm_find_refs.
Definition api_glue_cm_add_references : cm_state -> base_id -> list base_id -> cm_state :=
  cm_add_references.
Definition api_glue_cm_add_references_hc :
  cm_hc -> cm_state -> base_id -> list base_id -> cm_state := cm_add_references_hc.
Definition api_glue_cm_write_base : cm_state -> base_id -> mem -> cm_state := cm_write_base.
Definition api_glue_cm_write_base_hc : cm_hc -> cm_state -> base_id -> mem -> cm_state :=
  cm_write_base_hc.
Definition api_glue_cm_update_var_references :
  cfg -> oracle -> var_id -> option Z -> cm_state -> cm_state := cm_update_var_references_nodup.
Definition api_glue_cm_update_var_references_hc :
  cm_hc -> cfg -> oracle -> var_id -> option Z -> cm_state -> cm_state :=
  cm_update_var_references_hc.
Definition api_glue_cm_update_references :
  cfg -> oracle -> (base_id -> option mtyp) -> cloc -> option bexp -> cm_state -> cm_state :=
  cm_update_references.
Definition api_glue_cm_update_references_hc :
  cm_hc -> cfg -> oracle -> (base_id -> option mtyp) -> cloc -> option bexp -> cm_state -> cm_state :=
  cm_update_references_hc.
Definition api_glue_cm_get : oracle -> cm_state -> cloc -> option mval := cm_get.
Definition api_glue_cm_extract : cfg -> oracle -> cm_state -> cloc -> option mem := cm_extract.
Definition api_glue_cm_set :
  cfg -> (base_id -> bool) -> oracle -> cm_state -> cloc -> mval -> cm_state := cm_set.
Definition api_glue_cm_set_hc :
  cm_hc -> cfg -> (base_id -> bool) -> oracle -> cm_state -> cloc -> mval -> cm_state := cm_set_hc.
Definition api_glue_cm_replace :
  cfg -> (base_id -> bool) -> oracle -> cm_state -> cloc -> cloc -> cm_state := cm_replace.
Definition api_glue_cm_replace_hc :
  cm_hc -> cfg -> (base_id -> bool) -> oracle -> cm_state -> cloc -> cloc -> cm_state :=
  cm_replace_hc.
Definition api_glue_cm_erase :
  cfg -> (base_id -> bool) -> oracle -> option bool -> cm_state -> cloc -> bit -> cm_state :=
  cm_erase.
Definition api_glue_cm_erase_hc :
  cm_hc -> cfg -> (base_id -> bool) -> oracle -> option bool -> cm_state -> cloc -> bit -> cm_state :=
  cm_erase_hc.
Definition api_glue_cm_reinforce :
  cfg -> oracle -> (mval -> option mval) -> cm_state -> cloc -> option cm_state := cm_reinforce.
Definition api_glue_cm_reinforce_hc :
  cm_hc -> cfg -> oracle -> (mval -> option mval) -> cm_state -> cloc -> option cm_state :=
  cm_reinforce_hc.
Definition api_glue_cm_segmentation_hint :
  cfg -> oracle -> cm_state -> cloc -> list mbound -> cm_state := cm_segmentation_hint.
Definition api_glue_cm_segmentation_hint_hc :
  cm_hc -> cfg -> oracle -> cm_state -> cloc -> list mbound -> cm_state := cm_segmentation_hint_hc.
Definition api_glue_cm_remove : cfg -> oracle -> base_id -> cm_state -> cm_state := cm_remove.
Definition api_glue_cm_remove_hc : cm_hc -> cfg -> oracle -> base_id -> cm_state -> cm_state :=
  cm_remove_hc.
Definition api_glue_cm_set_tracking : cm_state -> list base_id -> cm_state := cm_set_tracking.
Definition api_glue_cm_set_tracking_hc : cm_hc -> cm_state -> list base_id -> cm_state :=
  cm_set_tracking_hc.
Definition api_glue_cm_filter_ps_hc : cm_hc -> pset -> cm_state -> cm_state := cm_filter_ps_hc.
Definition api_glue_cm_is_included : cm_state -> cm_state -> bool := cm_is_included.
Definition api_glue_cm_is_included_hc : cm_hc -> cm_state -> cm_state -> bool := cm_is_included_hc.
Definition api_glue_cm_join : cfg -> bioracle -> cm_state -> cm_state -> cm_state := cm_join.
Definition api_glue_cm_join_hc : cm_hc -> cfg -> bioracle -> cm_state -> cm_state -> cm_state :=
  cm_join_hc.
Definition api_glue_cm_widen :
  cfg -> bioracle -> (base_id -> list Z) -> cm_state -> cm_state -> cm_state := cm_widen.
Definition api_glue_cm_widen_hc :
  cm_hc -> cfg -> bioracle -> (base_id -> list Z) -> cm_state -> cm_state -> cm_state := cm_widen_hc.
Definition api_glue_cm_narrow : cm_state -> cm_state -> cm_state := cm_narrow.
Definition api_glue_cm_narrow_hc : cm_hc -> cm_state -> cm_state -> cm_state := cm_narrow_hc.
Definition api_glue_cm_overwrite : cfg -> list base_id -> cm_state -> cm_state -> cm_state :=
  cm_overwrite_sound_op.
Definition api_glue_cm_overwrite_hc :
  cm_hc -> cfg -> list base_id -> cm_state -> cm_state -> cm_state := cm_overwrite_sound_op_hc.
Definition api_glue_cm_overwrite_ps_hc :
  cm_hc -> cfg -> pset -> cm_state -> cm_state -> cm_state := cm_overwrite_ps_hc.

(** ------------------------------------------------------------------------- *)
(** 4. MultidimDomain transfer entrypoints (standard + [_hc])                 *)
(** ------------------------------------------------------------------------- *)

Definition api_glue_dom_assign :
  cfg -> (base_id -> bool) -> (base_id -> option mtyp) -> oracle ->
  option cloc -> option bexp -> dom_assigned_val -> cm_state -> cm_state := dom_assign.
Definition api_glue_dom_assign_hc :
  cm_hc -> cfg -> (base_id -> bool) -> (base_id -> option mtyp) -> oracle ->
  option cloc -> option bexp -> dom_assigned_val -> cm_state -> cm_state := dom_assign_hc.
Definition api_glue_dom_assume :
  cfg -> (base_id -> bool) -> oracle ->
  option cloc -> (mval -> option mval) -> cm_state -> option cm_state := dom_assume.
Definition api_glue_dom_assume_hc :
  cm_hc -> cfg -> (base_id -> bool) -> oracle ->
  option cloc -> (mval -> option mval) -> cm_state -> option cm_state := dom_assume_hc.
Definition api_glue_dom_start_call :
  cfg -> (base_id -> bool) -> (base_id -> option mtyp) -> oracle ->
  list dom_arg -> cm_state -> cm_state := dom_start_call.
Definition api_glue_dom_start_call_hc :
  cm_hc -> cfg -> (base_id -> bool) -> (base_id -> option mtyp) -> oracle ->
  list dom_arg -> cm_state -> cm_state := dom_start_call_hc.
Definition api_glue_dom_finalize_call :
  cfg -> (base_id -> bool) -> (base_id -> option mtyp) -> oracle ->
  option (base_id * mtyp * mval) -> cm_state -> cm_state := dom_finalize_call.
Definition api_glue_dom_finalize_call_hc :
  cm_hc -> cfg -> (base_id -> bool) -> (base_id -> option mtyp) -> oracle ->
  option (base_id * mtyp * mval) -> cm_state -> cm_state := dom_finalize_call_hc.
Definition api_glue_dom_enter_scope :
  cfg -> (base_id -> bool) -> oracle -> list (base_id * mtyp) -> cm_state -> cm_state :=
  dom_enter_scope.
Definition api_glue_dom_enter_scope_hc :
  cm_hc -> cfg -> (base_id -> bool) -> oracle -> list (base_id * mtyp) -> cm_state -> cm_state :=
  dom_enter_scope_hc.
Definition api_glue_dom_leave_scope :
  cfg -> oracle -> list base_id -> cm_state -> cm_state := dom_leave_scope.
Definition api_glue_dom_leave_scope_hc :
  cm_hc -> cfg -> oracle -> list base_id -> cm_state -> cm_state := dom_leave_scope_hc.
Definition api_glue_dom_array_partition :
  cfg -> oracle -> option cloc -> list bexp -> cm_state -> cm_state := dom_array_partition.
Definition api_glue_dom_array_partition_hc :
  cm_hc -> cfg -> oracle -> option cloc -> list bexp -> cm_state -> cm_state :=
  dom_array_partition_hc.
Definition api_glue_dom_eva_domain_scope : list base_id -> cm_state -> cm_state :=
  dom_eva_domain_scope.
Definition api_glue_dom_eva_domain_scope_hc : cm_hc -> list base_id -> cm_state -> cm_state :=
  dom_eva_domain_scope_hc.
Definition api_glue_dom_memexec_reuse :
  cfg -> list base_id -> cm_state -> cm_state -> cm_state := dom_memexec_reuse.
Definition api_glue_dom_memexec_reuse_hc :
  cm_hc -> cfg -> list base_id -> cm_state -> cm_state -> cm_state := dom_memexec_reuse_hc.

(** ------------------------------------------------------------------------- *)
(** 5. MultidimGlueCexp verified lowering and transfer dispatch               *)
(** ------------------------------------------------------------------------- *)

Definition api_glue_cexp_bound_bounds :
  oracle -> bexp -> option IvalSpec.itv -> option (mbound * mbound) := md_cexp_bound_bounds.
Definition api_glue_cexp_aoffset_of_raw :
  oracle -> md_raw_offset -> option aoffset := md_cexp_aoffset_of_raw.
Definition api_glue_cexp_bits_pts :
  list (base_id * option IvalSpec.itv) -> option (list (base_id * IvalSpec.itv)) := md_cexp_bits_pts.
Definition api_glue_cexp_cloc_of_var_raw :
  oracle -> base_id -> md_raw_offset -> cloc := md_cexp_cloc_of_var_raw.
Definition api_glue_cexp_cloc_of_mem_raw :
  comp_env -> (base_id -> option mtyp) -> oracle -> mtyp -> option mbound ->
  md_raw_offset -> list (base_id * option IvalSpec.itv) -> option cloc := md_cexp_cloc_of_mem_raw.
Definition api_glue_cexp_cloc_of_bases : list base_id -> option cloc := md_cexp_cloc_of_bases.
Definition api_glue_cexp_extract_lval :
  bool -> bool -> oracle -> cm_state -> option cloc -> md_extract_res := md_cexp_extract_lval.
Definition api_glue_cexp_assume_step_hc :
  cm_hc -> cfg -> (base_id -> bool) -> oracle -> option cloc -> mval -> bool ->
  cm_state -> option cm_state := md_cexp_assume_step_hc.
Definition api_glue_cexp_assign_hc :
  cm_hc -> cfg -> (base_id -> bool) -> (base_id -> option mtyp) -> oracle -> bool ->
  option cloc -> option bexp -> dom_assigned_val -> cm_state -> cm_state := md_cexp_assign_hc.
Definition api_glue_cexp_start_call_hc :
  cm_hc -> cfg -> (base_id -> bool) -> (base_id -> option mtyp) -> oracle -> bool ->
  list dom_arg -> cm_state -> cm_state := md_cexp_start_call_hc.
Definition api_glue_cexp_finalize_call_hc : bool -> cm_state -> cm_state := md_cexp_finalize_call_hc.
Definition api_glue_cexp_logic_assign_hc :
  cm_hc -> cfg -> (base_id -> bool) -> (base_id -> option mtyp) -> oracle ->
  option cloc -> bool -> cm_state -> cm_state := md_cexp_logic_assign_hc.
Definition api_glue_cexp_init_var_hc :
  cm_hc -> cfg -> (base_id -> bool) -> (base_id -> option mtyp) -> oracle ->
  option cloc -> bool -> cm_state -> cm_state := md_cexp_init_var_hc.
Definition api_glue_cexp_init_var_type_hc :
  cm_hc -> cfg -> (base_id -> bool) -> (base_id -> option mtyp) -> oracle ->
  base_id -> mtyp -> cm_state -> cm_state := md_cexp_init_var_type_hc.

(** ========================================================================= *)
(** Frama-C-facing compositions of the entry points above                      *)
(** ========================================================================= *)

(** Join, widening and narrowing that first apply the caller's equality test.
    The right-hand soundness theorems ask that the test imply equality. *)
Definition api_glue_cm_join_fast_hc (hc : cm_hc) (eq : cm_state -> cm_state -> bool)
    (c : cfg) (bo : bioracle) (st1 st2 : cm_state) : cm_state :=
  if eq st1 st2 then st1 else cm_join_hc hc c bo st1 st2.

Definition api_glue_cm_widen_fast_hc (hc : cm_hc) (eq : cm_state -> cm_state -> bool)
    (c : cfg) (bo : bioracle) (hints : base_id -> list Z) (st1 st2 : cm_state) : cm_state :=
  if eq st1 st2 then st1 else cm_widen_hc hc c bo hints st1 st2.

Definition api_glue_cm_narrow_fast_hc (hc : cm_hc) (eq : cm_state -> cm_state -> bool)
    (st1 st2 : cm_state) : cm_state :=
  if eq st1 st2 then st1 else cm_narrow_hc hc st1 st2.

(** [api_glue_cexp_cloc_of_mem_raw] for a pointer whose bases may be unknown:
    [None] (no location) when they are. *)
Definition api_glue_cexp_cloc_of_mem_raw_opt (cenv : comp_env) (btf : base_id -> option mtyp)
    (o : oracle) (ty : mtyp) (idx : option mbound) (off : md_raw_offset)
    (entries : option (list (base_id * option IvalSpec.itv))) : option cloc :=
  match entries with
  | None => None
  | Some es => md_cexp_cloc_of_mem_raw cenv btf o ty idx off es
  end.

Theorem api_glue_cm_join_fast_hc_sound_l : forall hc eq e c bo st1 st2 cs,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  oracle_sound (bo SLeft) e -> gamma_cm e st1 cs ->
  gamma_cm e (api_glue_cm_join_fast_hc hc eq c bo st1 st2) cs.
Proof.
  intros hc eq e c bo st1 st2 cs Hhc Hw1 Hw2 Ho Hg. unfold api_glue_cm_join_fast_hc.
  destruct (eq st1 st2); [exact Hg | exact (cm_join_hc_sound_l hc e c bo st1 st2 cs Hhc Hw1 Hw2 Ho Hg)].
Qed.

Theorem api_glue_cm_join_fast_hc_sound_r : forall hc eq e c bo st1 st2 cs,
  cm_hc_spec hc -> (forall a b, eq a b = true -> a = b) ->
  wf_cm_state st1 -> wf_cm_state st2 ->
  oracle_sound (bo SRight) e -> gamma_cm e st2 cs ->
  gamma_cm e (api_glue_cm_join_fast_hc hc eq c bo st1 st2) cs.
Proof.
  intros hc eq e c bo st1 st2 cs Hhc Heq Hw1 Hw2 Ho Hg. unfold api_glue_cm_join_fast_hc.
  destruct (eq st1 st2) eqn:E.
  - rewrite (Heq st1 st2 E). exact Hg.
  - exact (cm_join_hc_sound_r hc e c bo st1 st2 cs Hhc Hw1 Hw2 Ho Hg).
Qed.

Theorem api_glue_cm_widen_fast_hc_sound_l : forall hc eq e c bo hints st1 st2 cs,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  oracle_sound (bo SLeft) e -> gamma_cm e st1 cs ->
  gamma_cm e (api_glue_cm_widen_fast_hc hc eq c bo hints st1 st2) cs.
Proof.
  intros hc eq e c bo hints st1 st2 cs Hhc Hw1 Hw2 Ho Hg. unfold api_glue_cm_widen_fast_hc.
  destruct (eq st1 st2);
    [exact Hg | exact (cm_widen_hc_sound_l hc e c bo hints st1 st2 cs Hhc Hw1 Hw2 Ho Hg)].
Qed.

Theorem api_glue_cm_widen_fast_hc_sound_r : forall hc eq e c bo hints st1 st2 cs,
  cm_hc_spec hc -> (forall a b, eq a b = true -> a = b) ->
  wf_cm_state st1 -> wf_cm_state st2 ->
  oracle_sound (bo SRight) e -> gamma_cm e st2 cs ->
  gamma_cm e (api_glue_cm_widen_fast_hc hc eq c bo hints st1 st2) cs.
Proof.
  intros hc eq e c bo hints st1 st2 cs Hhc Heq Hw1 Hw2 Ho Hg. unfold api_glue_cm_widen_fast_hc.
  destruct (eq st1 st2) eqn:E.
  - rewrite (Heq st1 st2 E). exact Hg.
  - exact (cm_widen_hc_sound_r hc e c bo hints st1 st2 cs Hhc Hw1 Hw2 Ho Hg).
Qed.

Theorem api_glue_cm_narrow_fast_hc_sound : forall hc eq e st1 st2 cs,
  cm_hc_spec hc -> wf_cm_state st1 -> wf_cm_state st2 ->
  gamma_cm e st1 cs -> gamma_cm e st2 cs ->
  gamma_cm e (api_glue_cm_narrow_fast_hc hc eq st1 st2) cs.
Proof.
  intros hc eq e st1 st2 cs Hhc Hw1 Hw2 Hg1 Hg2. unfold api_glue_cm_narrow_fast_hc.
  destruct (eq st1 st2); [exact Hg1 | exact (cm_narrow_hc_sound hc e st1 st2 cs Hhc Hw1 Hw2 Hg1 Hg2)].
Qed.
