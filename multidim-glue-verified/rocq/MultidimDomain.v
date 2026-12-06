From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes AbstractOffset Segmentation TypedMemory.
From MultidimGlueVerified Require Import BoundExp CellLocation CellMemory.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** MultidimDomain: verified Eva domain transfer entrypoints on top of        *)
(** [BoundExp], [CellLocation], and [CellMemory].                             *)
(**                                                                           *)
(** Mirrors Frama-C 34.0~beta                                                 *)
(** [src/plugins/eva/domains/multidim/cell_memory.ml] ([Make_Generic_Domain]) *)
(** and [multidim.ml]: [assign], [assume], [start_call], [finalize_call],     *)
(** [enter_scope], [leave_scope], [array_partition], [eva_domain_scope], and  *)
(** [memexec] [reuse].                                                        *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Assignment payload ([dom_assigned_val]) and [dom_assign]               *)
(** ------------------------------------------------------------------------- *)

Inductive dom_assigned_val : Type :=
| DAssign (v : mval)
| DCopy (src : cloc)
| DErase (b : bit).

Definition dom_assign (c : cfg) (iw : base_id -> bool) (bt : base_id -> option mtyp)
    (o : oracle) (dst : option cloc) (src_exp : option bexp)
    (av : dom_assigned_val) (st : cm_state) : cm_state :=
  match dst with
  | None => cm_top
  | Some dloc =>
    let st1 := cm_update_references c o bt dloc src_exp st in
    match av with
    | DAssign v => cm_set c iw o st1 dloc v
    | DCopy sloc => cm_replace c iw o st1 dloc sloc
    | DErase b => cm_erase c iw o None st1 dloc b
    end
  end.

Theorem dom_assign_ref_inv : forall c iw bt o dst src_exp av st,
  ref_inv st -> ref_inv (dom_assign c iw bt o dst src_exp av st).
Proof.
  intros c iw bt o dst src_exp av st Hinv. unfold dom_assign.
  destruct dst as [dloc|]; [| apply cm_top_ref_inv].
  assert (Hinv1 : ref_inv (cm_update_references c o bt dloc src_exp st))
    by (apply cm_update_references_ref_inv; exact Hinv).
  destruct av as [v|sloc|b].
  - apply cm_set_ref_inv. exact Hinv1.
  - apply cm_replace_ref_inv. exact Hinv1.
  - apply cm_erase_ref_inv. exact Hinv1.
Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Assume / valuation reinforcement ([dom_assume])                        *)
(** ------------------------------------------------------------------------- *)

Definition dom_assume (c : cfg) (iw : base_id -> bool) (o : oracle)
    (lv : option cloc) (red : mval -> option mval) (st : cm_state) : option cm_state :=
  match lv with
  | None => Some st
  | Some loc =>
    if cloc_is_singleton iw o loc then cm_reinforce c o red st loc
    else Some st
  end.

Theorem dom_assume_ref_inv : forall c iw o lv red st st',
  ref_inv st -> dom_assume c iw o lv red st = Some st' -> ref_inv st'.
Proof.
  intros c iw o lv red st st' Hinv H. unfold dom_assume in H.
  destruct lv as [loc|]; [| inversion H; subst; exact Hinv].
  destruct (cloc_is_singleton iw o loc).
  - eapply cm_reinforce_ref_inv; eassumption.
  - inversion H. subst. exact Hinv.
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Call lifecycle ([dom_start_call], [dom_finalize_call])                 *)
(** ------------------------------------------------------------------------- *)

Definition dom_arg : Type := (base_id * mtyp * option bexp * dom_assigned_val)%type.

Definition dom_start_call (c : cfg) (iw : base_id -> bool) (bt : base_id -> option mtyp)
    (o : oracle) (args : list dom_arg) (st : cm_state) : cm_state :=
  fold_left (fun s '(formal, ftyp, concrete, av) =>
               dom_assign c iw bt o (Some (cloc_of_var formal ftyp)) concrete av s)
            args st.

Definition dom_finalize_call (c : cfg) (iw : base_id -> bool) (bt : base_id -> option mtyp)
    (o : oracle) (ret : option (base_id * mtyp * mval)) (st : cm_state) : cm_state :=
  match ret with
  | None => st
  | Some (rvar, rtyp, rval) =>
    dom_assign c iw bt o (Some (cloc_of_var rvar rtyp)) None (DAssign rval) st
  end.

Theorem dom_start_call_ref_inv : forall c iw bt o args st,
  ref_inv st -> ref_inv (dom_start_call c iw bt o args st).
Proof.
  intros c iw bt o args. induction args as [|[[[f ft] ce] av] q IH]; intros st Hinv;
    cbn [dom_start_call fold_left]; [exact Hinv |].
  apply IH. apply dom_assign_ref_inv. exact Hinv.
Qed.

Theorem dom_finalize_call_ref_inv : forall c iw bt o ret st,
  ref_inv st -> ref_inv (dom_finalize_call c iw bt o ret st).
Proof.
  intros c iw bt o ret st Hinv. unfold dom_finalize_call.
  destruct ret as [[[rv rt] rval]|]; [apply dom_assign_ref_inv |]; exact Hinv.
Qed.

(** ------------------------------------------------------------------------- *)
(** 4. Scope lifecycle ([dom_enter_scope], [dom_leave_scope])                 *)
(** ------------------------------------------------------------------------- *)

Definition dom_enter_scope (c : cfg) (iw : base_id -> bool) (o : oracle)
    (vars : list (base_id * mtyp)) (st : cm_state) : cm_state :=
  fold_left (fun s '(vi, ty) => cm_erase c iw o None s (cloc_of_var vi ty) bit_uninit)
            vars st.

Definition dom_leave_scope (c : cfg) (o : oracle)
    (vars : list base_id) (st : cm_state) : cm_state :=
  fold_left (fun s vi => cm_remove c o vi s) vars st.

Theorem dom_enter_scope_ref_inv : forall c iw o vars st,
  ref_inv st -> ref_inv (dom_enter_scope c iw o vars st).
Proof.
  intros c iw o vars. induction vars as [|[vi ty] q IH]; intros st Hinv;
    cbn [dom_enter_scope fold_left]; [exact Hinv |].
  apply IH. apply cm_erase_ref_inv. exact Hinv.
Qed.

Theorem dom_leave_scope_ref_inv : forall c o vars st,
  ref_inv st -> ref_inv (dom_leave_scope c o vars st).
Proof.
  intros c o vars. induction vars as [|vi q IH]; intros st Hinv;
    cbn [dom_leave_scope fold_left]; [exact Hinv |].
  apply IH. apply cm_remove_ref_inv. exact Hinv.
Qed.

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

Definition dom_array_partition (c : cfg) (o : oracle)
    (dst : option cloc) (bound_exps : list bexp) (st : cm_state) : cm_state :=
  match dst with
  | None => st
  | Some dloc =>
    let bounds := map_some (bound_of_exp_guarded o) bound_exps in
    cm_segmentation_hint c o st dloc bounds
  end.

Definition dom_eva_domain_scope (bases : list base_id) (st : cm_state) : cm_state :=
  cm_set_tracking st bases.

Definition dom_memexec_reuse (c : cfg) (modified : list base_id)
    (current_input previous_output : cm_state) : cm_state :=
  cm_overwrite_sound_op c modified current_input previous_output.

Theorem dom_array_partition_ref_inv : forall c o dst exps st,
  ref_inv st -> ref_inv (dom_array_partition c o dst exps st).
Proof.
  intros c o dst exps st Hinv. unfold dom_array_partition.
  destruct dst as [dloc|]; [apply cm_segmentation_hint_ref_inv |]; exact Hinv.
Qed.

Theorem dom_eva_domain_scope_ref_inv : forall bases st,
  ref_inv st -> ref_inv (dom_eva_domain_scope bases st).
Proof. intros. apply cm_set_tracking_ref_inv. assumption. Qed.

Theorem dom_eva_domain_scope_sound : forall e bases st cs,
  gamma_cm e st cs -> gamma_cm e (dom_eva_domain_scope bases st) cs.
Proof. intros. apply cm_set_tracking_sound. assumption. Qed.

Theorem dom_memexec_reuse_ref_inv : forall c modified on_st by_st,
  ref_inv on_st -> ref_inv (dom_memexec_reuse c modified on_st by_st).
Proof. intros. apply cm_overwrite_sound_op_ref_inv. assumption. Qed.

Theorem dom_memexec_reuse_sound : forall c modified on_st by_st e e' cs cs',
  ref_inv on_st ->
  gamma_cm e on_st cs ->
  (forall y, ~ In y modified -> e' y = e y) ->
  (forall b, ~ In b modified -> cs' b = cs b) ->
  (forall b, In b modified -> gamma e' (cm_find_mem by_st b) (cs' b)) ->
  gamma_cm e' (dom_memexec_reuse c modified on_st by_st) cs'.
Proof. intros. eapply cm_overwrite_sound; eassumption. Qed.
