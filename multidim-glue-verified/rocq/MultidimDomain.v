From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes AbstractOffset Segmentation TypedMemory.
From HptmapVerified Require Import HptSet.
From MultidimGlueVerified Require Import BoundExp CellLocation CellMemory.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** MultidimDomain: verified Eva domain transfer entrypoints on top of        *)
(** [BoundExp], [CellLocation], and Patricia-backed [CellMemory].             *)
(**                                                                           *)
(** Mirrors Frama-C 34.0~beta                                                 *)
(** [src/plugins/eva/domains/multidim/cell_memory.ml] ([Make_Generic_Domain]) *)
(** and [multidim.ml]: [assign], [assume], [start_call], [finalize_call],     *)
(** [enter_scope], [leave_scope], [array_partition], [eva_domain_scope], and  *)
(** [memexec] [reuse], with parametric [_hc] hash-consing variants.           *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Assignment payload ([dom_assigned_val]) and [dom_assign]               *)
(** ------------------------------------------------------------------------- *)

Inductive dom_assigned_val : Type :=
| DAssign (v : mval)
| DCopy (src : cloc)
| DErase (b : bit).

Definition dom_assign_hc (hc : cm_hc) (c : cfg) (iw : base_id -> bool)
    (bt : base_id -> option mtyp) (o : oracle) (dst : option cloc)
    (src_exp : option bexp) (av : dom_assigned_val) (st : cm_state) : cm_state :=
  match dst with
  | None => cm_top
  | Some dloc =>
    let st1 := cm_update_references_hc hc c o bt dloc src_exp st in
    match av with
    | DAssign v => cm_set_hc hc c iw o st1 dloc v
    | DCopy sloc => cm_replace_hc hc c iw o st1 dloc sloc
    | DErase b => cm_erase_hc hc c iw o None st1 dloc b
    end
  end.

Definition dom_assign (c : cfg) (iw : base_id -> bool) (bt : base_id -> option mtyp)
    (o : oracle) (dst : option cloc) (src_exp : option bexp)
    (av : dom_assigned_val) (st : cm_state) : cm_state :=
  dom_assign_hc cm_hc_id c iw bt o dst src_exp av st.

Theorem dom_assign_hc_wf : forall hc c iw bt o dst src_exp av st,
  cm_hc_spec hc -> wf_cm_state st ->
  wf_cm_state (dom_assign_hc hc c iw bt o dst src_exp av st).
Proof.
  intros hc c iw bt o dst src_exp av st Hhc Hwf. unfold dom_assign_hc.
  destruct dst as [dloc|]; [| apply cm_top_wf].
  assert (Hwf1 : wf_cm_state (cm_update_references_hc hc c o bt dloc src_exp st))
    by (apply cm_update_references_hc_wf; assumption).
  destruct av as [v|sloc|b];
    [apply cm_set_hc_wf | apply cm_replace_hc_wf | apply cm_erase_hc_wf]; assumption.
Qed.

Theorem dom_assign_hc_ref_inv : forall hc c iw bt o dst src_exp av st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (dom_assign_hc hc c iw bt o dst src_exp av st).
Proof.
  intros hc c iw bt o dst src_exp av st Hhc Hwf Hinv. unfold dom_assign_hc.
  destruct dst as [dloc|]; [| apply cm_top_ref_inv].
  assert (Hwf1 : wf_cm_state (cm_update_references_hc hc c o bt dloc src_exp st))
    by (apply cm_update_references_hc_wf; assumption).
  assert (Hinv1 : ref_inv (cm_update_references_hc hc c o bt dloc src_exp st))
    by (apply cm_update_references_hc_ref_inv; assumption).
  destruct av as [v|sloc|b];
    [apply cm_set_hc_ref_inv | apply cm_replace_hc_ref_inv | apply cm_erase_hc_ref_inv]; assumption.
Qed.

Theorem dom_assign_ref_inv : forall c iw bt o dst src_exp av st,
  wf_cm_state st -> ref_inv st -> ref_inv (dom_assign c iw bt o dst src_exp av st).
Proof. intros. apply dom_assign_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Assume / valuation reinforcement ([dom_assume])                        *)
(** ------------------------------------------------------------------------- *)

Definition dom_assume_hc (hc : cm_hc) (c : cfg) (iw : base_id -> bool) (o : oracle)
    (lv : option cloc) (red : mval -> option mval) (st : cm_state) : option cm_state :=
  match lv with
  | None => Some st
  | Some loc =>
    if cloc_is_singleton iw o loc then cm_reinforce_hc hc c o red st loc
    else Some st
  end.

Definition dom_assume (c : cfg) (iw : base_id -> bool) (o : oracle)
    (lv : option cloc) (red : mval -> option mval) (st : cm_state) : option cm_state :=
  dom_assume_hc cm_hc_id c iw o lv red st.

Theorem dom_assume_hc_wf : forall hc c iw o lv red st st',
  cm_hc_spec hc -> wf_cm_state st ->
  dom_assume_hc hc c iw o lv red st = Some st' -> wf_cm_state st'.
Proof.
  intros hc c iw o lv red st st' Hhc Hwf H. unfold dom_assume_hc in H.
  destruct lv as [loc|]; [| inversion H; subst; exact Hwf].
  destruct (cloc_is_singleton iw o loc);
    [eapply cm_reinforce_hc_wf; eassumption | inversion H; subst; exact Hwf].
Qed.

Theorem dom_assume_hc_ref_inv : forall hc c iw o lv red st st',
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  dom_assume_hc hc c iw o lv red st = Some st' -> ref_inv st'.
Proof.
  intros hc c iw o lv red st st' Hhc Hwf Hinv H. unfold dom_assume_hc in H.
  destruct lv as [loc|]; [| inversion H; subst; exact Hinv].
  destruct (cloc_is_singleton iw o loc);
    [eapply cm_reinforce_hc_ref_inv; eassumption | inversion H; subst; exact Hinv].
Qed.

Theorem dom_assume_ref_inv : forall c iw o lv red st st',
  wf_cm_state st -> ref_inv st -> dom_assume c iw o lv red st = Some st' -> ref_inv st'.
Proof. intros. eapply dom_assume_hc_ref_inv; [apply cm_hc_id_spec | ..]; eassumption. Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Call lifecycle ([dom_start_call], [dom_finalize_call])                 *)
(** ------------------------------------------------------------------------- *)

Definition dom_arg : Type := (base_id * mtyp * option bexp * dom_assigned_val)%type.

Definition dom_start_call_hc (hc : cm_hc) (c : cfg) (iw : base_id -> bool)
    (bt : base_id -> option mtyp) (o : oracle) (args : list dom_arg) (st : cm_state) : cm_state :=
  fold_left (fun s '(formal, ftyp, concrete, av) =>
               dom_assign_hc hc c iw bt o (Some (cloc_of_var formal ftyp)) concrete av s)
            args st.

Definition dom_start_call (c : cfg) (iw : base_id -> bool) (bt : base_id -> option mtyp)
    (o : oracle) (args : list dom_arg) (st : cm_state) : cm_state :=
  dom_start_call_hc cm_hc_id c iw bt o args st.

Definition dom_finalize_call_hc (hc : cm_hc) (c : cfg) (iw : base_id -> bool)
    (bt : base_id -> option mtyp) (o : oracle)
    (ret : option (base_id * mtyp * mval)) (st : cm_state) : cm_state :=
  match ret with
  | None => st
  | Some (rvar, rtyp, rval) =>
    dom_assign_hc hc c iw bt o (Some (cloc_of_var rvar rtyp)) None (DAssign rval) st
  end.

Definition dom_finalize_call (c : cfg) (iw : base_id -> bool) (bt : base_id -> option mtyp)
    (o : oracle) (ret : option (base_id * mtyp * mval)) (st : cm_state) : cm_state :=
  dom_finalize_call_hc cm_hc_id c iw bt o ret st.

Theorem dom_start_call_hc_wf : forall hc c iw bt o args st,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (dom_start_call_hc hc c iw bt o args st).
Proof.
  intros hc c iw bt o args. induction args as [|[[[f ft] ce] av] q IH]; intros st Hhc Hwf;
    cbn [dom_start_call_hc fold_left]; [exact Hwf |].
  apply IH; [exact Hhc | apply dom_assign_hc_wf; assumption].
Qed.

Theorem dom_start_call_hc_ref_inv : forall hc c iw bt o args st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (dom_start_call_hc hc c iw bt o args st).
Proof.
  intros hc c iw bt o args. induction args as [|[[[f ft] ce] av] q IH]; intros st Hhc Hwf Hinv;
    cbn [dom_start_call_hc fold_left]; [exact Hinv |].
  apply IH; [exact Hhc | apply dom_assign_hc_wf; assumption | apply dom_assign_hc_ref_inv; assumption].
Qed.

Theorem dom_start_call_ref_inv : forall c iw bt o args st,
  wf_cm_state st -> ref_inv st -> ref_inv (dom_start_call c iw bt o args st).
Proof. intros. apply dom_start_call_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Theorem dom_finalize_call_hc_wf : forall hc c iw bt o ret st,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (dom_finalize_call_hc hc c iw bt o ret st).
Proof.
  intros hc c iw bt o ret st Hhc Hwf. unfold dom_finalize_call_hc.
  destruct ret as [[[rv rt] rval]|]; [apply dom_assign_hc_wf; assumption | exact Hwf].
Qed.

Theorem dom_finalize_call_hc_ref_inv : forall hc c iw bt o ret st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (dom_finalize_call_hc hc c iw bt o ret st).
Proof.
  intros hc c iw bt o ret st Hhc Hwf Hinv. unfold dom_finalize_call_hc.
  destruct ret as [[[rv rt] rval]|]; [apply dom_assign_hc_ref_inv; assumption | exact Hinv].
Qed.

Theorem dom_finalize_call_ref_inv : forall c iw bt o ret st,
  wf_cm_state st -> ref_inv st -> ref_inv (dom_finalize_call c iw bt o ret st).
Proof. intros. apply dom_finalize_call_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

(** ------------------------------------------------------------------------- *)
(** 4. Scope lifecycle ([dom_enter_scope], [dom_leave_scope])                 *)
(** ------------------------------------------------------------------------- *)

Definition dom_enter_scope_hc (hc : cm_hc) (c : cfg) (iw : base_id -> bool) (o : oracle)
    (vars : list (base_id * mtyp)) (st : cm_state) : cm_state :=
  fold_left (fun s '(vi, ty) => cm_erase_hc hc c iw o None s (cloc_of_var vi ty) bit_uninit)
            vars st.

Definition dom_enter_scope (c : cfg) (iw : base_id -> bool) (o : oracle)
    (vars : list (base_id * mtyp)) (st : cm_state) : cm_state :=
  dom_enter_scope_hc cm_hc_id c iw o vars st.

Definition dom_leave_scope_hc (hc : cm_hc) (c : cfg) (o : oracle)
    (vars : list base_id) (st : cm_state) : cm_state :=
  fold_left (fun s vi => cm_remove_hc hc c o vi s) vars st.

Definition dom_leave_scope (c : cfg) (o : oracle)
    (vars : list base_id) (st : cm_state) : cm_state :=
  dom_leave_scope_hc cm_hc_id c o vars st.

Theorem dom_enter_scope_hc_wf : forall hc c iw o vars st,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (dom_enter_scope_hc hc c iw o vars st).
Proof.
  intros hc c iw o vars. induction vars as [|[vi ty] q IH]; intros st Hhc Hwf;
    cbn [dom_enter_scope_hc fold_left]; [exact Hwf |].
  apply IH; [exact Hhc | apply cm_erase_hc_wf; assumption].
Qed.

Theorem dom_enter_scope_hc_ref_inv : forall hc c iw o vars st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (dom_enter_scope_hc hc c iw o vars st).
Proof.
  intros hc c iw o vars. induction vars as [|[vi ty] q IH]; intros st Hhc Hwf Hinv;
    cbn [dom_enter_scope_hc fold_left]; [exact Hinv |].
  apply IH; [exact Hhc | apply cm_erase_hc_wf; assumption | apply cm_erase_hc_ref_inv; assumption].
Qed.

Theorem dom_enter_scope_ref_inv : forall c iw o vars st,
  wf_cm_state st -> ref_inv st -> ref_inv (dom_enter_scope c iw o vars st).
Proof. intros. apply dom_enter_scope_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Theorem dom_leave_scope_hc_wf : forall hc c o vars st,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (dom_leave_scope_hc hc c o vars st).
Proof.
  intros hc c o vars. induction vars as [|vi q IH]; intros st Hhc Hwf;
    cbn [dom_leave_scope_hc fold_left]; [exact Hwf |].
  apply IH; [exact Hhc | apply cm_remove_hc_wf; assumption].
Qed.

Theorem dom_leave_scope_hc_ref_inv : forall hc c o vars st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (dom_leave_scope_hc hc c o vars st).
Proof.
  intros hc c o vars. induction vars as [|vi q IH]; intros st Hhc Hwf Hinv;
    cbn [dom_leave_scope_hc fold_left]; [exact Hinv |].
  apply IH; [exact Hhc | apply cm_remove_hc_wf; assumption | apply cm_remove_hc_ref_inv; assumption].
Qed.

Theorem dom_leave_scope_ref_inv : forall c o vars st,
  wf_cm_state st -> ref_inv st -> ref_inv (dom_leave_scope c o vars st).
Proof. intros. apply dom_leave_scope_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

(** ------------------------------------------------------------------------- *)
(** 5. ACSL extensions ([dom_array_partition], [dom_eva_domain_scope]) and    *)
(**    memexec replay ([dom_memexec_reuse])                                   *)
(** ------------------------------------------------------------------------- *)

Fixpoint map_some {A B : Type} (f : A -> option B) (l : list A) : list B :=
  match l with
  | [] => []
  | h :: t =>
    match f h with
    | Some b => b :: map_some f t
    | None => map_some f t
    end
  end.

Definition dom_array_partition_hc (hc : cm_hc) (c : cfg) (o : oracle)
    (dst : option cloc) (bound_exps : list bexp) (st : cm_state) : cm_state :=
  match dst with
  | None => st
  | Some dloc =>
    let bounds := map_some (bound_of_exp_guarded o) bound_exps in
    cm_segmentation_hint_hc hc c o st dloc bounds
  end.

Definition dom_array_partition (c : cfg) (o : oracle)
    (dst : option cloc) (bound_exps : list bexp) (st : cm_state) : cm_state :=
  dom_array_partition_hc cm_hc_id c o dst bound_exps st.

Definition dom_eva_domain_scope_hc (hc : cm_hc) (bases : list base_id) (st : cm_state) : cm_state :=
  cm_set_tracking_hc hc st bases.

Definition dom_eva_domain_scope (bases : list base_id) (st : cm_state) : cm_state :=
  dom_eva_domain_scope_hc cm_hc_id bases st.

Definition dom_memexec_reuse_hc (hc : cm_hc) (c : cfg) (modified : list base_id)
    (current_input previous_output : cm_state) : cm_state :=
  cm_overwrite_sound_op_hc hc c modified current_input previous_output.

Definition dom_memexec_reuse (c : cfg) (modified : list base_id)
    (current_input previous_output : cm_state) : cm_state :=
  dom_memexec_reuse_hc cm_hc_id c modified current_input previous_output.

Theorem dom_array_partition_hc_wf : forall hc c o dst exps st,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (dom_array_partition_hc hc c o dst exps st).
Proof.
  intros hc c o dst exps st Hhc Hwf. unfold dom_array_partition_hc.
  destruct dst as [dloc|]; [apply cm_segmentation_hint_hc_wf; assumption | exact Hwf].
Qed.

Theorem dom_array_partition_hc_ref_inv : forall hc c o dst exps st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (dom_array_partition_hc hc c o dst exps st).
Proof.
  intros hc c o dst exps st Hhc Hwf Hinv. unfold dom_array_partition_hc.
  destruct dst as [dloc|]; [apply cm_segmentation_hint_hc_ref_inv; assumption | exact Hinv].
Qed.

Theorem dom_array_partition_ref_inv : forall c o dst exps st,
  wf_cm_state st -> ref_inv st -> ref_inv (dom_array_partition c o dst exps st).
Proof. intros. apply dom_array_partition_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Theorem dom_eva_domain_scope_hc_wf : forall hc bases st,
  cm_hc_spec hc -> wf_cm_state st -> wf_cm_state (dom_eva_domain_scope_hc hc bases st).
Proof. intros. apply cm_set_tracking_hc_wf; assumption. Qed.

Theorem dom_eva_domain_scope_hc_ref_inv : forall hc bases st,
  cm_hc_spec hc -> wf_cm_state st -> ref_inv st ->
  ref_inv (dom_eva_domain_scope_hc hc bases st).
Proof. intros. apply cm_set_tracking_hc_ref_inv; assumption. Qed.

Theorem dom_eva_domain_scope_ref_inv : forall bases st,
  wf_cm_state st -> ref_inv st -> ref_inv (dom_eva_domain_scope bases st).
Proof. intros. apply dom_eva_domain_scope_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Theorem dom_eva_domain_scope_hc_sound : forall hc e bases st cs,
  cm_hc_spec hc -> wf_cm_state st ->
  gamma_cm e st cs -> gamma_cm e (dom_eva_domain_scope_hc hc bases st) cs.
Proof. intros. apply cm_set_tracking_hc_sound; assumption. Qed.

Theorem dom_eva_domain_scope_sound : forall e bases st cs,
  wf_cm_state st -> gamma_cm e st cs -> gamma_cm e (dom_eva_domain_scope bases st) cs.
Proof. intros. apply dom_eva_domain_scope_hc_sound; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Theorem dom_memexec_reuse_hc_wf : forall hc c modified on_st by_st,
  cm_hc_spec hc -> wf_cm_state on_st -> wf_cm_state by_st ->
  wf_cm_state (dom_memexec_reuse_hc hc c modified on_st by_st).
Proof. intros. apply cm_overwrite_sound_op_hc_wf; assumption. Qed.

Theorem dom_memexec_reuse_hc_ref_inv : forall hc c modified on_st by_st,
  cm_hc_spec hc -> wf_cm_state on_st -> ref_inv on_st ->
  ref_inv (dom_memexec_reuse_hc hc c modified on_st by_st).
Proof. intros. apply cm_overwrite_sound_op_hc_ref_inv; assumption. Qed.

Theorem dom_memexec_reuse_ref_inv : forall c modified on_st by_st,
  wf_cm_state on_st -> ref_inv on_st -> ref_inv (dom_memexec_reuse c modified on_st by_st).
Proof. intros. apply dom_memexec_reuse_hc_ref_inv; [apply cm_hc_id_spec | assumption | assumption]. Qed.

Theorem dom_memexec_reuse_hc_sound : forall hc c modified on_st by_st e e' cs cs',
  cm_hc_spec hc -> wf_cm_state on_st ->
  ref_inv on_st ->
  gamma_cm e on_st cs ->
  (forall y, ~ In y modified -> e' y = e y) ->
  (forall b, ~ In b modified -> cs' b = cs b) ->
  (forall b, In b modified -> gamma e' (cm_find_mem by_st b) (cs' b)) ->
  gamma_cm e' (dom_memexec_reuse_hc hc c modified on_st by_st) cs'.
Proof. intros. eapply cm_overwrite_hc_sound; eassumption. Qed.

Theorem dom_memexec_reuse_sound : forall c modified on_st by_st e e' cs cs',
  wf_cm_state on_st ->
  ref_inv on_st ->
  gamma_cm e on_st cs ->
  (forall y, ~ In y modified -> e' y = e y) ->
  (forall b, ~ In b modified -> cs' b = cs b) ->
  (forall b, In b modified -> gamma e' (cm_find_mem by_st b) (cs' b)) ->
  gamma_cm e' (dom_memexec_reuse c modified on_st by_st) cs'.
Proof. intros. eapply cm_overwrite_sound; eassumption. Qed.
