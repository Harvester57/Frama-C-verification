(** * DomainProductApi: the extracted [DOMAIN_PRODUCT_CORE] surface.

    Every [api_*] definition is a monomorphic (or ML-polymorphic)
    composition of the polymorphic operators of [ValueProduct],
    [DomainProduct], [DomainModeLift] and the leaf instances of
    [DomainInstances]; none of them goes through the proof-only [Dom] /
    [ValDom] records, so the extraction is free of [Obj.magic].  The
    [api_*_is_*] theorems tie each extracted function to the record field
    whose soundness is proved, and the [api_*_sound] theorems restate the
    contracts on the concrete products used by the differential suite. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice.
From ModelVerified Require Import ModelTypes.
From DomainProductVerified Require Import ProductTypes ValueProduct DomainProduct
  DomainInstances DomainModeLift.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Concrete products                                              *)
(** ========================================================================= *)

Definition ce_dom : Dom vd_ival := prod_dom cvd eqd.
Definition ct_dom : Dom vd_ival := prod_dom cvd taint_dom.
Definition cet_dom : Dom vd_ival := prod_dom cvd (prod_dom eqd taint_dom).

Theorem ce_dom_ok : DomOk ce_dom.
Proof. exact (prod_dom_ok vd_ival cvd eqd vd_ival_ok cvd_ok eqd_ok). Qed.

Theorem ct_dom_ok : DomOk ct_dom.
Proof. exact (prod_dom_ok vd_ival cvd taint_dom vd_ival_ok cvd_ok taint_dom_ok). Qed.

Theorem cet_dom_ok : DomOk cet_dom.
Proof.
  exact (prod_dom_ok vd_ival cvd _ vd_ival_ok cvd_ok
           (prod_dom_ok vd_ival eqd taint_dom vd_ival_ok eqd_ok taint_dom_ok)).
Qed.

Theorem et_absent_top : AbsentTop (prod_dom eqd taint_dom).
Proof. exact (prod_absent_top vd_ival eqd taint_dom eqd_absent_top taint_dom_absent_top). Qed.

(** ========================================================================= *)
(** Section 2: Value layer                                                    *)
(** ========================================================================= *)

Definition api_status_inter (a b : status) : option status := status_inter a b.

Definition api_merge_ival (e1 e2 : option itv * status)
    : option (itv * (reductness * reductness)) * status :=
  dp_merge ival_narrow IvalSpec.itv_eqb IvalSpec.top e1 e2.

Definition api_eval_pred (a b : status) : status := dp_eval_pred a b.

Definition api_vp_narrow_cs (x y : itv * sign) : option (itv * sign) :=
  vp_narrow ival_narrow sign_narrow x y.

Definition api_vp_join_cs (x y : itv * sign) : itv * sign :=
  vp_join ival_join sign_join x y.

Definition api_narrow_truth_cs (x : itv * truth itv) (y : sign * truth sign) : truth (itv * sign) :=
  narrow_truth x y.

Definition api_reduce_cs (p : itv * sign) : itv * sign := reduce_cs p.

Definition api_ival_const (n : Z) : itv := ival_const n.
Definition api_ival_range (lo hi : option Z) : itv := ival_range lo hi.
Definition api_ival_join (a b : itv) : itv := ival_join a b.
Definition api_ival_narrow (a b : itv) : option itv := ival_narrow a b.
Definition api_ival_mem (x : Z) (t : itv) : bool := IvalSpec.mem x t.
Definition api_sign_of_z (x : Z) : sign := sign_of_z x.

(** ========================================================================= *)
(** Section 3: cvalue x equality and cvalue x taint products                  *)
(** ========================================================================= *)

Definition api_ce_join (x y : cv_state * eq_state) : cv_state * eq_state :=
  vp_join cv_join eq_join x y.

Definition api_ce_narrow (x y : cv_state * eq_state) : option (cv_state * eq_state) :=
  vp_narrow cv_narrow eq_narrow x y.

Definition api_ce_incl (x y : cv_state * eq_state) : bool := dp_incl cv_incl eq_incl x y.

Definition api_ce_extract (s : cv_state * eq_state) (b : base_id)
    : option (itv * (reductness * reductness)) * status :=
  dp_extract ival_narrow IvalSpec.itv_eqb IvalSpec.top cv_extract eq_extract s b.

Definition api_ce_assign (b : base_id) (srcs : list base_id) (v : itv) (s : cv_state * eq_state)
    : option (cv_state * eq_state) :=
  dp_assign cv_assign eq_assign b srcs v s.

Definition api_ce_havoc (b : base_id) (s : cv_state * eq_state) : cv_state * eq_state :=
  dp_pair (cv_havoc b) (eq_havoc b) s.

Definition api_ce_relate (bs : list base_id) (s : cv_state * eq_state) : option (list base_id) :=
  dp_relate cv_relate eq_relate bs s.

Definition api_ce_reuse (bs : list base_id) (cur out : cv_state * eq_state) : cv_state * eq_state :=
  dp_reuse cv_reuse eq_reuse bs cur out.

Definition api_eq_copy (x y : base_id) (s : eq_state) : eq_state := eq_copy x y s.

Definition api_ct_assign (b : base_id) (srcs : list base_id) (v : itv) (s : cv_state * taint_state)
    : option (cv_state * taint_state) :=
  dp_assign cv_assign taint_assign b srcs v s.

Definition api_ct_join (x y : cv_state * taint_state) : cv_state * taint_state :=
  vp_join cv_join taint_join x y.

Definition api_taint_mem (s : taint_state) (b : base_id) : bool := taint_mem s b.
Definition api_taint_havoc_fixed (b : base_id) (s : taint_state) : taint_state := taint_havoc_fixed b s.
Definition api_taint_havoc_upstream (b : base_id) (s : taint_state) : taint_state := taint_havoc_upstream b s.

Definition api_store_get_prod_ce (l : tb cv_state) (r : tb eq_state) : tb (cv_state * eq_state) :=
  store_get_prod [] [] l r.

Definition api_store_get_cv (computed : bool) (tbl : list (Z * cv_state)) (k : Z) : tb cv_state :=
  store_get computed tbl k.

Definition api_store_set_cv (tbl : list (Z * cv_state)) (k : Z) (s : cv_state) : list (Z * cv_state) :=
  store_set tbl k s.

Theorem api_ce_extract_is_product : forall s b,
  dp_drop_origin (api_ce_extract s b) = dextract ce_dom s b.
Proof. reflexivity. Qed.

Theorem api_ce_assign_is_product : forall b srcs v s,
  api_ce_assign b srcs v s = dassign ce_dom b srcs v s.
Proof. reflexivity. Qed.

Theorem api_ce_assign_sound : forall s c b srcs a v,
  dg ce_dom s c -> ival_g a v ->
  exists s', api_ce_assign b srcs a s = Some s' /\ dg ce_dom s' (cassign c b srcs v).
Proof. intros. exact (ok_assign ce_dom ce_dom_ok s c b srcs a v H H0). Qed.

Theorem api_ce_extract_sound : forall s c b,
  dg ce_dom s c -> cv_bound (fst s) b = true ->
  extract_ok (V := vd_ival) (dp_drop_origin (api_ce_extract s b)) c b.
Proof.
  intros s c b Hs Hb. rewrite api_ce_extract_is_product.
  apply (ok_extract ce_dom ce_dom_ok s c b Hs).
  change (cv_bound (fst s) b && true = true). rewrite Hb. reflexivity.
Qed.

Theorem api_ct_assign_sound : forall s c b srcs a v,
  dg ct_dom s c -> ival_g a v ->
  exists s', api_ct_assign b srcs a s = Some s' /\ dg ct_dom s' (cassign c b srcs v).
Proof. intros. exact (ok_assign ct_dom ct_dom_ok s c b srcs a v H H0). Qed.

(** ========================================================================= *)
(** Section 4: Domain modes and [Restrict]                                    *)
(** ========================================================================= *)

Definition api_mode_join (a b : mode) : mode := mode_join a b.
Definition api_mode_narrow (a b : mode) : mode := mode_narrow a b.
Definition api_mode_of_chars (cs : list mchar) : option mode := mode_of_chars cs.
Definition api_mode_to_chars (m : mode) : list mchar := mode_to_chars m.
Definition api_fmode_parse (s : fsuffix) : option mode := fmode_parse s.
Definition api_fmode_print_upstream (m : mode) : fsuffix := fmode_print_upstream m.
Definition api_fmode_print_fixed (m : mode) : fsuffix := fmode_print_fixed m.

(** Restricted taint domain: verified and upstream [logic_assign None]. *)
Definition api_rt_assign_fixed (b : base_id) (srcs : list base_id) (v : itv)
    (x : option (taint_state * mode)) : option (option (taint_state * mode)) :=
  rd_assign taint_assign taint_havoc_fixed b srcs v x.

Definition api_rt_assign_upstream (b : base_id) (srcs : list base_id) (v : itv)
    (x : option (taint_state * mode)) : option (option (taint_state * mode)) :=
  rd_assign taint_assign taint_havoc_upstream b srcs v x.

Definition api_rt_finalize (pre post : option (taint_state * mode)) : option (option (taint_state * mode)) :=
  rd_finalize taint_finalize pre post.

(** Restricted cvalue domain ([-eva-domains-function cvalue:f+r]). *)
Fixpoint start_formals_f {S A : Type} (assign : base_id -> list base_id -> A -> S -> option S)
    (fs : list (base_id * list base_id * A)) (s : S) : option S :=
  match fs with
  | [] => Some s
  | (f, srcs, a) :: rest =>
    match assign f srcs a s with
    | Some s' => start_formals_f assign rest s'
    | None => None
    end
  end.

Theorem start_formals_f_eq : forall (V : ValDom) (D : Dom V) fs s,
  start_formals_f (dassign D) fs s = start_formals D fs s.
Proof.
  intros V D fs. induction fs as [| [[f srcs] a] rest IH]; intros s; [reflexivity |].
  simpl. destruct (dassign D f srcs a s); [apply IH | reflexivity].
Qed.

Definition api_rc_start_call (fm : list (Z * mode)) (kf : Z)
    (afs : list (base_id * list base_id * itv)) (formals : list base_id)
    (x : option (cv_state * mode)) : option (option (cv_state * mode)) :=
  rd_start_call fm kf (start_formals_f cv_assign afs) (cv_enter formals) [] x.

Definition api_rc_extract (x : option (cv_state * mode)) (b : base_id) : option itv * status :=
  rd_extract IvalSpec.top cv_extract x b.

Definition api_re_start_call (fm : list (Z * mode)) (kf : Z)
    (afs : list (base_id * list base_id * itv)) (formals : list base_id)
    (x : option (eq_state * mode)) : option (option (eq_state * mode)) :=
  rd_start_call fm kf (start_formals_f eq_assign afs) (eq_kill formals) [] x.

Definition api_re_extract (x : option (eq_state * mode)) (b : base_id) : option itv * status :=
  rd_extract IvalSpec.top eq_extract x b.

Definition api_mode_lookup (fm : list (Z * mode)) (kf : Z) : option mode := mode_lookup fm kf.

Definition api_cfg_upstream (main : Z) (regs : list reg) : list cfg_entry :=
  cfg_configure_upstream main regs.

Definition api_cfg_fixed (main : Z) (regs : list reg) : option (list cfg_entry) :=
  cfg_configure_fixed main regs.

Theorem api_rt_assign_fixed_sound : forall x c b srcs a v,
  rd_g taint_g x c -> ival_g a v ->
  exists r, api_rt_assign_fixed b srcs a x = Some r /\ rd_g taint_g r (cassign c b srcs v).
Proof.
  intros x c b srcs a v Hx Hv.
  exact (restrict_assign_sound vd_ival taint_dom taint_dom_ok x c b srcs a v Hx Hv).
Qed.

Theorem api_re_extract_sound : forall x c b,
  rd_g eq_g x c -> extract_ok (V := vd_ival) (api_re_extract x b) c b.
Proof.
  intros x c b Hx. apply (restrict_extract_sound vd_ival eqd vd_ival_ok eqd_ok x c b Hx).
  apply (restrict_bound_absent_top vd_ival eqd eqd_absent_top).
Qed.

(** An equality state with no fact on the formals stays sound when the
    callee runs without write permission. *)
Definition eq_free (vs : list base_id) (s : eq_state) : Prop :=
  forall x y, In (x, y) s -> ~ In x vs /\ ~ In y vs.

Lemma eq_free_unconstrained : forall vs s, eq_free vs s -> unconstrained eqd vs s.
Proof.
  intros vs s Hf c c' Hs Hag x y Hin. destruct (Hf x y Hin) as [Hx Hy].
  simpl. unfold cval. rewrite <- (Hag x Hx), <- (Hag y Hy). exact (Hs x y Hin).
Qed.

Theorem api_re_start_call_sound : forall fm kf afs cfs x c,
  formals_ok (V := vd_ival) afs cfs -> rd_g eq_g x c ->
  (forall s pm, x = Some (s, pm) -> eq_free (formal_bases cfs) s) ->
  exists r, api_re_start_call fm kf afs (formal_bases cfs) x = Some r /\
            rd_g eq_g r (bind_formals c cfs) /\
            forall b, extract_ok (V := vd_ival) (api_re_extract r b) (bind_formals c cfs) b.
Proof.
  intros fm kf afs cfs x c Hf Hx Hfree.
  unfold api_re_start_call.
  destruct (restrict_start_call_sound vd_ival eqd eqd_ok fm kf (start_formals_f eq_assign afs) cfs [] x c)
    as [r [E Hr]].
  - intros s c0 Hs. rewrite (start_formals_f_eq vd_ival eqd).
    exact (start_formals_sound vd_ival eqd eqd_ok afs cfs s c0 Hf Hs).
  - exact Hx.
  - intros c0 x0 y0 Hin. contradiction.
  - intros s pm Hs. apply eq_free_unconstrained. exact (Hfree s pm Hs).
  - apply eq_free_unconstrained. intros x0 y0 Hin. contradiction.
  - exists r. split; [exact E |]. split; [exact Hr |]. intros b.
    apply (restrict_extract_sound vd_ival eqd vd_ival_ok eqd_ok r _ b Hr).
    apply (restrict_bound_absent_top vd_ival eqd eqd_absent_top).
Qed.

(** ========================================================================= *)
(** Section 5: Number of exported operations                                  *)
(** ========================================================================= *)

Definition api_exported_ops : Z := 47.
