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

(** ========================================================================= *)
(** Transfer functions whose identity cases are decided here                  *)
(** ========================================================================= *)

(** Assumption of Eva's valuation, one entry after the other. The adapter gives one
    closure per entry, in the order Eva's fold visits them; each reads the state the
    previous entries left. A closure answers [None] for an entry that is not a reduced
    scalar lvalue, and the state is kept; otherwise it answers the oracle, the location,
    the incoming value and the escaping flag of [api_glue_cexp_assume_step_hc]. A step
    that answers [None] (bottom) ends the fold with [None]. *)
Definition api_glue_cexp_assume_step_hc_fold (hc : cm_hc) (c : cfg) (iw : base_id -> bool)
    (steps : list (cm_state -> option (oracle * option cloc * mval * bool)))
    (st : cm_state) : option cm_state :=
  (fix go (l : list (cm_state -> option (oracle * option cloc * mval * bool)))
       (s : cm_state) {struct l} : option cm_state :=
     match l with
     | [] => Some s
     | step :: rest =>
       match step s with
       | None => go rest s
       | Some (o, cl, inc, esc) =>
         match api_glue_cexp_assume_step_hc hc c iw o cl inc esc s with
         | None => None
         | Some s' => go rest s'
         end
       end
     end) steps st.

(** Assignment: a zero-size lvalue keeps the state; otherwise the valuation is assumed
    (bottom gives [None]) and [api_glue_cexp_assign_hc] runs on the result, with the
    arguments [mk] reads from it. *)
Definition api_glue_cexp_assign_hc_after_steps (hc : cm_hc) (c : cfg) (iw : base_id -> bool)
    (bt : base_id -> option mtyp) (z0 : bool)
    (steps : list (cm_state -> option (oracle * option cloc * mval * bool)))
    (mk : cm_state -> oracle * option cloc * option bexp * dom_assigned_val)
    (st : cm_state) : option cm_state :=
  if z0 then Some st
  else
    match api_glue_cexp_assume_step_hc_fold hc c iw steps st with
    | None => None
    | Some st' =>
      let '(o, dst, se, av) := mk st' in
      Some (api_glue_cexp_assign_hc hc c iw bt o false dst se av st')
    end.

(** An ACSL extension, as the adapter reads it: an [array_partition], an
    [eva_domain_scope] naming this domain, or any other extension. *)
Inductive md_acsl_ext : Type :=
| ExtArrayPartition (o : oracle) (dst : option cloc) (bounds : list bexp)
| ExtDomainScope (bases : list base_id)
| ExtOther.

Definition api_glue_dom_acsl_extension_hc (hc : cm_hc) (c : cfg) (ext : md_acsl_ext)
    (st : cm_state) : cm_state :=
  match ext with
  | ExtArrayPartition o dst bounds => api_glue_dom_array_partition_hc hc c o dst bounds st
  | ExtDomainScope bases => api_glue_dom_eva_domain_scope_hc hc bases st
  | ExtOther => st
  end.

Theorem api_glue_cexp_assume_step_hc_fold_nil : forall hc c iw st,
  api_glue_cexp_assume_step_hc_fold hc c iw [] st = Some st.
Proof. reflexivity. Qed.

Theorem api_glue_cexp_assume_step_hc_fold_skip : forall hc c iw step rest st,
  step st = None ->
  api_glue_cexp_assume_step_hc_fold hc c iw (step :: rest) st =
  api_glue_cexp_assume_step_hc_fold hc c iw rest st.
Proof.
  intros hc c iw step rest st Hs. unfold api_glue_cexp_assume_step_hc_fold at 1. simpl.
  rewrite Hs. reflexivity.
Qed.

Theorem api_glue_cexp_assume_step_hc_fold_step : forall hc c iw step rest st o cl inc esc,
  step st = Some (o, cl, inc, esc) ->
  api_glue_cexp_assume_step_hc_fold hc c iw (step :: rest) st =
  match api_glue_cexp_assume_step_hc hc c iw o cl inc esc st with
  | None => None
  | Some st' => api_glue_cexp_assume_step_hc_fold hc c iw rest st'
  end.
Proof.
  intros hc c iw step rest st o cl inc esc Hs. unfold api_glue_cexp_assume_step_hc_fold at 1. simpl.
  rewrite Hs. reflexivity.
Qed.

Theorem api_glue_cexp_assume_step_hc_fold_wf : forall hc c iw steps st st',
  cm_hc_spec hc -> wf_cm_state st ->
  api_glue_cexp_assume_step_hc_fold hc c iw steps st = Some st' -> wf_cm_state st'.
Proof.
  intros hc c iw steps. induction steps as [|step rest IH]; intros st st' Hhc Hwf H.
  - rewrite api_glue_cexp_assume_step_hc_fold_nil in H. inversion H; subst. exact Hwf.
  - destruct (step st) as [[[[o cl] inc] esc]|] eqn:Hs.
    + rewrite (api_glue_cexp_assume_step_hc_fold_step hc c iw step rest st o cl inc esc Hs) in H.
      destruct (api_glue_cexp_assume_step_hc hc c iw o cl inc esc st) as [s1|] eqn:Hs1;
        [| discriminate H].
      apply (IH s1 st' Hhc); [| exact H].
      exact (md_cexp_assume_step_hc_wf hc c iw o cl inc esc st s1 Hhc Hwf Hs1).
    + rewrite (api_glue_cexp_assume_step_hc_fold_skip hc c iw step rest st Hs) in H.
      exact (IH st st' Hhc Hwf H).
Qed.

Theorem api_glue_cexp_assume_step_hc_fold_ref_inv : forall hc c iw steps st st',
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  api_glue_cexp_assume_step_hc_fold hc c iw steps st = Some st' -> ref_inv st'.
Proof.
  intros hc c iw steps. induction steps as [|step rest IH]; intros st st' Hhc Hwf Hinv H.
  - rewrite api_glue_cexp_assume_step_hc_fold_nil in H. inversion H; subst. exact Hinv.
  - destruct (step st) as [[[[o cl] inc] esc]|] eqn:Hs.
    + rewrite (api_glue_cexp_assume_step_hc_fold_step hc c iw step rest st o cl inc esc Hs) in H.
      destruct (api_glue_cexp_assume_step_hc hc c iw o cl inc esc st) as [s1|] eqn:Hs1;
        [| discriminate H].
      apply (IH s1 st' Hhc); [| | exact H].
      * exact (md_cexp_assume_step_hc_wf hc c iw o cl inc esc st s1 Hhc Hwf Hs1).
      * exact (md_cexp_assume_step_hc_ref_inv hc c iw o cl inc esc st s1 Hhc Hwf Hinv Hs1).
    + rewrite (api_glue_cexp_assume_step_hc_fold_skip hc c iw step rest st Hs) in H.
      exact (IH st st' Hhc Hwf Hinv H).
Qed.

Theorem api_glue_cexp_assign_hc_after_steps_z0 : forall hc c iw bt steps mk st,
  api_glue_cexp_assign_hc_after_steps hc c iw bt true steps mk st = Some st.
Proof. reflexivity. Qed.

Theorem api_glue_cexp_assign_hc_after_steps_assign : forall hc c iw bt steps mk st,
  api_glue_cexp_assign_hc_after_steps hc c iw bt false steps mk st =
  match api_glue_cexp_assume_step_hc_fold hc c iw steps st with
  | None => None
  | Some st' =>
    let '(o, dst, se, av) := mk st' in
    Some (api_glue_cexp_assign_hc hc c iw bt o false dst se av st')
  end.
Proof. reflexivity. Qed.

Theorem api_glue_cexp_assign_hc_after_steps_wf : forall hc c iw bt z0 steps mk st st',
  cm_hc_spec hc -> wf_cm_state st ->
  api_glue_cexp_assign_hc_after_steps hc c iw bt z0 steps mk st = Some st' -> wf_cm_state st'.
Proof.
  intros hc c iw bt z0 steps mk st st' Hhc Hwf H. unfold api_glue_cexp_assign_hc_after_steps in H.
  destruct z0; [inversion H; subst; exact Hwf |].
  destruct (api_glue_cexp_assume_step_hc_fold hc c iw steps st) as [s1|] eqn:Hf; [| discriminate H].
  destruct (mk s1) as [[[o dst] se] av]. injection H as <-.
  exact (md_cexp_assign_hc_wf hc c iw bt o false dst se av s1 Hhc
           (api_glue_cexp_assume_step_hc_fold_wf hc c iw steps st s1 Hhc Hwf Hf)).
Qed.

Theorem api_glue_cexp_assign_hc_after_steps_ref_inv : forall hc c iw bt z0 steps mk st st',
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  api_glue_cexp_assign_hc_after_steps hc c iw bt z0 steps mk st = Some st' -> ref_inv st'.
Proof.
  intros hc c iw bt z0 steps mk st st' Hhc Hwf Hinv H. unfold api_glue_cexp_assign_hc_after_steps in H.
  destruct z0; [inversion H; subst; exact Hinv |].
  destruct (api_glue_cexp_assume_step_hc_fold hc c iw steps st) as [s1|] eqn:Hf; [| discriminate H].
  destruct (mk s1) as [[[o dst] se] av]. injection H as <-.
  exact (md_cexp_assign_hc_ref_inv hc c iw bt o false dst se av s1 Hhc
           (api_glue_cexp_assume_step_hc_fold_wf hc c iw steps st s1 Hhc Hwf Hf)
           (api_glue_cexp_assume_step_hc_fold_ref_inv hc c iw steps st s1 Hhc Hwf Hinv Hf)).
Qed.

Theorem api_glue_dom_acsl_extension_hc_other : forall hc c st,
  api_glue_dom_acsl_extension_hc hc c ExtOther st = st.
Proof. reflexivity. Qed.

Theorem api_glue_dom_acsl_extension_hc_array_partition : forall hc c o dst bounds st,
  api_glue_dom_acsl_extension_hc hc c (ExtArrayPartition o dst bounds) st =
  api_glue_dom_array_partition_hc hc c o dst bounds st.
Proof. reflexivity. Qed.

Theorem api_glue_dom_acsl_extension_hc_domain_scope : forall hc c bases st,
  api_glue_dom_acsl_extension_hc hc c (ExtDomainScope bases) st =
  api_glue_dom_eva_domain_scope_hc hc bases st.
Proof. reflexivity. Qed.

Theorem api_glue_dom_acsl_extension_hc_wf : forall hc c ext st,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (api_glue_dom_acsl_extension_hc hc c ext st).
Proof.
  intros hc c [o dst bounds|bases|] st Hhc Hwf.
  - exact (dom_array_partition_hc_wf hc c o dst bounds st Hhc Hwf).
  - exact (dom_eva_domain_scope_hc_wf hc bases st Hhc Hwf).
  - exact Hwf.
Qed.

Theorem api_glue_dom_acsl_extension_hc_ref_inv : forall hc c ext st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (api_glue_dom_acsl_extension_hc hc c ext st).
Proof.
  intros hc c [o dst bounds|bases|] st Hhc Hwf Hinv.
  - exact (dom_array_partition_hc_ref_inv hc c o dst bounds st Hhc Hwf Hinv).
  - exact (dom_eva_domain_scope_hc_ref_inv hc bases st Hhc Hwf Hinv).
  - exact Hinv.
Qed.

(** No soundness statement covers [array_partition]: [dom_array_partition_hc] has none. *)
Theorem api_glue_dom_acsl_extension_hc_sound : forall hc c ext e st cs,
  cm_hc_spec hc -> wf_cm_state st ->
  (forall o dst bounds, ext <> ExtArrayPartition o dst bounds) ->
  gamma_cm e st cs -> gamma_cm e (api_glue_dom_acsl_extension_hc hc c ext st) cs.
Proof.
  intros hc c [o dst bounds|bases|] e st cs Hhc Hwf Hext Hg.
  - exfalso. exact (Hext o dst bounds eq_refl).
  - exact (dom_eva_domain_scope_hc_sound hc e bases st cs Hhc Hwf Hg).
  - exact Hg.
Qed.
