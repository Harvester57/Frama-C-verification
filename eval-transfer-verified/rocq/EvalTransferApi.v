(** * EvalTransferApi: the [EVAL_TRANSFER_CORE] interface.

    A non-dependent interface over [ValuationTypes] / [ForwardEval] /
    [BackwardEval] / [TransferStmt], extracted to OCaml:
    - abstract states built from explicit cell lists, and their observation
      as plain data;
    - [et_eval] (forward evaluation from an empty valuation:
      [Results.eval_exp]), [et_valuation] and record observations
      ([reductness], volatile flag) for the differential suite;
    - [et_assume], [et_assign], [et_copy_struct], [et_switch_cases],
      [et_switch_default], [et_call];
    - a small statement interpreter [exec] ([Compute_functions] for one
      function body without loops: sequences, conditionals by [assume] on
      both branches and join, assignments, struct copies and guards), with
      its soundness theorem against a big-step semantics. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice IvalArith IvalBackward.
From EngineVerified Require EngineTypes.
From EvalTransferVerified Require Import ValuationTypes ForwardEval BackwardEval TransferStmt.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: states and observations                                        *)
(** ========================================================================= *)

(** The default cell of a state: any value, possibly indeterminate. *)
Definition et_top_cell : acell := mk_acell (Some IvalSpec.top) true.

Definition et_state (cells : list (Z * Z * acell)) : amem :=
  fold_left (fun S c => let '(b, o, ac) := c in astore S b o ac) cells (fun _ _ => et_top_cell).

Definition et_cell_range (lo hi : Z) : acell :=
  mk_acell (Some (IvalSpec.inject_range (Some lo) (Some hi))) false.

Definition et_cell_const (z : Z) : acell := mk_acell (Some (singleton z)) false.

Definition et_env (vars : list (Z * Z * bool)) : venv :=
  map (fun v => let '(x, n, vol) := v in (x, mk_vi n vol)) vars.

(** A cell as plain data: bounds of its value (if any), presence of a
    value, may-be-indeterminate flag. *)
Record cell_obs : Type := mk_cobs {
  co_lo : option Z;
  co_hi : option Z;
  co_has_value : bool;
  co_uninit : bool
}.

Definition et_obs_cell (c : acell) : cell_obs :=
  match ac_val c with
  | Some t => mk_cobs (IvalSpec.min t) (IvalSpec.max t) true (ac_uninit c)
  | None => mk_cobs None None false (ac_uninit c)
  end.

Definition et_cell (S : amem) (b off : Z) : cell_obs := et_obs_cell (S b off).

Definition et_mem_member (S : amem) (b off z : Z) : bool :=
  match ac_val (S b off) with
  | Some t => IvalSpec.mem z t
  | None => false
  end.

Inductive state_obs : Type :=
| SOBottom
| SOState (st : amem).

Definition obs_state (o : IvalSpec.or_bottom amem) : state_obs :=
  match o with
  | IvalSpec.Bottom => SOBottom
  | IvalSpec.Value st => SOState st
  end.

Definition et_is_bottom (o : state_obs) : bool :=
  match o with SOBottom => true | SOState _ => false end.

Definition et_alarm_code (a : alarm) : Z :=
  match a with
  | AEva k => EngineTypes.alarm_kind_index k
  | AOverlap => 100
  end.

(** ========================================================================= *)
(** Section 2: expression queries ([Results])                                 *)
(** ========================================================================= *)

Record eval_obs : Type := mk_eobs {
  eo_bottom : bool;
  eo_lo : option Z;
  eo_hi : option Z;
  eo_alarms : list Z;
  eo_volatile : bool
}.

Definition et_eval (E : venv) (S : amem) (e : expr) : eval_obs :=
  let '(_, r) := fwd E S [] e in
  match fr_val r with
  | IvalSpec.Bottom => mk_eobs true None None (map et_alarm_code (fr_alarms r)) (fr_vol r)
  | IvalSpec.Value v =>
    mk_eobs false (IvalSpec.min v) (IvalSpec.max v) (map et_alarm_code (fr_alarms r)) (fr_vol r)
  end.

Definition et_eval_member (E : venv) (S : amem) (e : expr) (z : Z) : bool :=
  match fr_val (snd (fwd E S [] e)) with
  | IvalSpec.Value v => IvalSpec.mem z v
  | IvalSpec.Bottom => false
  end.

Definition et_valuation (E : venv) (S : amem) (e : expr) : valuation := fst (fwd E S [] e).

Definition reductness_code (r : reductness) : Z :=
  match r with Unreduced => 0 | Reduced => 1 | Created => 2 | Dull => 3 end.

(** The record of a sub-expression in a valuation: reductness code,
    volatile flag, bounds. *)
Definition et_record (V : valuation) (e : expr) : option (Z * bool * option Z * option Z) :=
  match vfind V e with
  | Some r => Some (reductness_code (vr_reductness r), vr_volatile r,
                    IvalSpec.min (vr_value r), IvalSpec.max (vr_value r))
  | None => None
  end.

(** The valuation after the backward reduction of [assume] (before the
    write-back). *)
Definition et_reduce_valuation (E : venv) (S : amem) (e : expr) (positive : bool) : option valuation :=
  let c := cond_expr e positive in
  let '(V, r) := fwd E S [] c in
  match fr_val r with
  | IvalSpec.Bottom => None
  | IvalSpec.Value _ =>
    match bwd E S V c (Some (singleton 0)) with
    | IvalSpec.Bottom => None
    | IvalSpec.Value V' => Some V'
    end
  end.

(** ========================================================================= *)
(** Section 3: statement transfers                                            *)
(** ========================================================================= *)

Definition et_assume (E : venv) (S : amem) (e : expr) (positive : bool) : state_obs :=
  obs_state (fst (reduce E S e positive)).

Definition et_assume_alarms (E : venv) (S : amem) (e : expr) (positive : bool) : list Z :=
  map et_alarm_code (snd (reduce E S e positive)).

Definition et_assign (E : venv) (S : amem) (lv : lval) (e : expr) (copy : bool) : state_obs :=
  obs_state (fst (assign E S lv e copy)).

Definition et_assign_alarms (E : venv) (S : amem) (lv : lval) (e : expr) (copy : bool) : list Z :=
  map et_alarm_code (snd (assign E S lv e copy)).

Definition et_copy_struct (E : venv) (S : amem) (dst src : lhost) (doff soff n : Z) : state_obs :=
  obs_state (fst (copy_struct E S dst src doff soff n)).

Definition et_copy_struct_alarms (E : venv) (S : amem) (dst src : lhost) (doff soff n : Z) : list Z :=
  map et_alarm_code (snd (copy_struct E S dst src doff soff n)).

Definition et_switch_cases (E : venv) (S : amem) (e : expr) (cases : list Z) : list state_obs :=
  map obs_state (switch_cases E S e cases).

Definition et_switch_default (E : venv) (S : amem) (e : expr) (cases : list Z) : state_obs :=
  obs_state (switch_default E S e cases).

Definition et_case_conv (k : ikind) (c : Z) : Z := case_conv k c.

(** A callee whose summary havocs its written cells (any value, possibly
    indeterminate) on the given cells, and sets the return cell. *)
Definition et_havoc_callee (formals : list Z) (ret : Z) (written : list (Z * Z))
    (ret_cell : acell) : callee :=
  mk_callee formals ret (ret :: map fst written)
    (fun S => IvalSpec.Value
       (astore (fold_left (fun S' bo => let '(b, o) := bo in astore S' b o et_top_cell) written S)
               ret 0 ret_cell)).

Definition et_call (E : venv) (S : amem) (f : callee) (args : list expr) (ret : option lval)
  : state_obs :=
  obs_state (fst (call E S f args ret)).

(** ========================================================================= *)
(** Section 4: a statement interpreter                                        *)
(** ========================================================================= *)

Inductive stmt : Type :=
| SSkip
| SAssign (lv : lval) (e : expr) (copy : bool)
| SCopy (dst src : lhost) (doff soff n : Z)
| SAssume (e : expr) (positive : bool)
| SSeq (s1 s2 : stmt)
| SIf (e : expr) (s1 s2 : stmt).

(** A decidable well-formedness check for interval values, and the state
    sanitizer that replaces an ill-formed cell value by [top] before a join
    (both branches of a conditional need well-formed cells). *)
Definition wfb (t : itv) : bool :=
  (0 <? IvalSpec.modu t) && (0 <=? IvalSpec.rem t) && (IvalSpec.rem t <? IvalSpec.modu t) &&
  match IvalSpec.min t with
  | Some a => Z.eqb (Z.modulo a (IvalSpec.modu t)) (IvalSpec.rem t)
  | None => true
  end &&
  match IvalSpec.max t with
  | Some b => Z.eqb (Z.modulo b (IvalSpec.modu t)) (IvalSpec.rem t)
  | None => true
  end &&
  match IvalSpec.min t, IvalSpec.max t with
  | Some a, Some b => a <=? b
  | _, _ => true
  end.

Lemma wfb_sound : forall t, wfb t = true -> IvalSpec.wf t.
Proof.
  intros [mn mx r m] H. unfold wfb in H; simpl in H.
  repeat rewrite andb_true_iff in H.
  destruct H as [[[[[H1 H2] H3] H4] H5] H6].
  apply Z.ltb_lt in H1. apply Z.leb_le in H2. apply Z.ltb_lt in H3.
  unfold IvalSpec.wf; simpl. repeat split; try lia.
  - destruct mn; [apply Z.eqb_eq; exact H4 | exact I].
  - destruct mx; [apply Z.eqb_eq; exact H5 | exact I].
  - destruct mn, mx; try exact I. apply Z.leb_le; exact H6.
Qed.

Definition sanitize (S : amem) : amem :=
  fun b o =>
    let c := S b o in
    match ac_val c with
    | Some t => if wfb t then c else mk_acell (Some IvalSpec.top) (ac_uninit c)
    | None => c
    end.

Lemma sanitize_wf : forall S, wf_amem (sanitize S).
Proof.
  intros S b o. unfold sanitize, wf_cell.
  destruct (ac_val (S b o)) as [t|] eqn:Ht.
  - destruct (wfb t) eqn:Hw; simpl; [rewrite Ht; apply wfb_sound; exact Hw | apply IvalSpec.top_wf].
  - rewrite Ht. exact I.
Qed.

Lemma sanitize_sound : forall E S M, gamma_mem E S M -> gamma_mem E (sanitize S) M.
Proof.
  intros E S M HM b o Hv Hvol. pose proof (HM b o Hv Hvol) as G. unfold sanitize.
  destruct (ac_val (S b o)) as [t|] eqn:Ht; [destruct (wfb t) |]; try exact G.
  destruct (M b o) as [| z]; simpl in *; [exact G |].
  eexists; split; [reflexivity | apply IvalSpec.top_sound].
Qed.

Definition join_obot (a b : IvalSpec.or_bottom amem) : IvalSpec.or_bottom amem :=
  match a, b with
  | IvalSpec.Bottom, x => x
  | x, IvalSpec.Bottom => x
  | IvalSpec.Value S1, IvalSpec.Value S2 => IvalSpec.Value (join_amem (sanitize S1) (sanitize S2))
  end.

Fixpoint exec (E : venv) (S : amem) (s : stmt) : IvalSpec.or_bottom amem :=
  match s with
  | SSkip => IvalSpec.Value S
  | SAssign lv e copy => fst (assign E S lv e copy)
  | SCopy dst src doff soff n => fst (copy_struct E S dst src doff soff n)
  | SAssume e positive => fst (reduce E S e positive)
  | SSeq s1 s2 =>
    match exec E S s1 with
    | IvalSpec.Bottom => IvalSpec.Bottom
    | IvalSpec.Value S1 => exec E S1 s2
    end
  | SIf e s1 s2 =>
    let b1 := match fst (reduce E S e true) with
              | IvalSpec.Bottom => IvalSpec.Bottom
              | IvalSpec.Value S1 => exec E S1 s1
              end in
    let b2 := match fst (reduce E S e false) with
              | IvalSpec.Bottom => IvalSpec.Bottom
              | IvalSpec.Value S2 => exec E S2 s2
              end in
    join_obot b1 b2
  end.

Definition et_exec (E : venv) (S : amem) (s : stmt) : state_obs := obs_state (exec E S s).

Inductive cexec (E : venv) : cmem -> stmt -> cmem -> Prop :=
| CX_skip : forall M, cexec E M SSkip M
| CX_assign : forall M lv e copy M',
    cassign E M lv e copy M' -> cexec E M (SAssign lv e copy) M'
| CX_copy : forall M dst src doff soff n bd bs M',
    cloc E M (mk_lv dst doff k_int None) bd -> cloc E M (mk_lv src soff k_int None) bs ->
    (forall i, 0 <= i < n -> validb E bs (soff + i) = true) ->
    ccopy_rel E M bd doff bs soff n M' -> cexec E M (SCopy dst src doff soff n) M'
| CX_assume : forall M e positive z,
    ceval E M e (RVal z) -> truthy positive z -> cexec E M (SAssume e positive) M
| CX_seq : forall M s1 s2 M1 M2,
    cexec E M s1 M1 -> cexec E M1 s2 M2 -> cexec E M (SSeq s1 s2) M2
| CX_if : forall M e s1 s2 z positive M',
    ceval E M e (RVal z) -> truthy positive z ->
    cexec E M (if positive then s1 else s2) M' -> cexec E M (SIf e s1 s2) M'.

Fixpoint wf_stmt (s : stmt) : Prop :=
  match s with
  | SSkip => True
  | SAssign lv e _ => wf_lval lv /\ wf_expr e
  | SCopy dst src doff soff _ =>
    wf_lval (mk_lv dst doff k_int None) /\ wf_lval (mk_lv src soff k_int None)
  | SAssume e _ => wf_expr e
  | SSeq s1 s2 => wf_stmt s1 /\ wf_stmt s2
  | SIf e s1 s2 => wf_expr e /\ wf_stmt s1 /\ wf_stmt s2
  end.

Lemma join_obot_l : forall E a b S M,
  a = IvalSpec.Value S -> wf_amem S -> gamma_mem E S M ->
  exists S'', join_obot a b = IvalSpec.Value S'' /\ wf_amem S'' /\ gamma_mem E S'' M.
Proof.
  intros E a b S M -> W G. destruct b as [| S2]; simpl; [exists S; auto |].
  exists (join_amem (sanitize S) (sanitize S2)). split; [reflexivity |].
  split; [apply join_amem_wf; apply sanitize_wf |].
  apply join_amem_sound; [apply sanitize_wf | apply sanitize_wf | left; apply sanitize_sound; exact G].
Qed.

Lemma join_obot_r : forall E a b S M,
  b = IvalSpec.Value S -> wf_amem S -> gamma_mem E S M ->
  exists S'', join_obot a b = IvalSpec.Value S'' /\ wf_amem S'' /\ gamma_mem E S'' M.
Proof.
  intros E a b S M -> W G. destruct a as [| S1]; simpl; [exists S; auto |].
  exists (join_amem (sanitize S1) (sanitize S)). split; [reflexivity |].
  split; [apply join_amem_wf; apply sanitize_wf |].
  apply join_amem_sound; [apply sanitize_wf | apply sanitize_wf | right; apply sanitize_sound; exact G].
Qed.

(** ========================================================================= *)
(** Section 5: soundness of the interface                                     *)
(** ========================================================================= *)

(** Every concrete execution of a statement ends in a state of the abstract
    result. *)
Theorem exec_sound : forall E M s M',
  cexec E M s M' ->
  forall S, wf_amem S -> gamma_mem E S M -> wf_stmt s ->
  exists S', exec E S s = IvalSpec.Value S' /\ wf_amem S' /\ gamma_mem E S' M'.
Proof.
  intros E M s M' Hx. induction Hx as [M | M lv e copy M' Ha | M dst src doff soff n bd bs M' Hd Hs Hv Hr
                                     | M e positive z Hz Ht | M s1 s2 M1 M2 H1 IH1 H2 IH2
                                     | M e s1 s2 z positive M' Hz Ht Hb IH];
    intros S HS HM Hw; simpl in *.
  - exists S. auto.
  - destruct Hw as [Hwl Hwe]. exact (assign_sound E S M lv e copy M' HS HM Hwl Hwe Ha).
  - destruct Hw as [Hwd Hws].
    destruct (copy_struct_sound E S M dst src doff soff n bd bs M' HS HM Hwd Hws Hd Hs Hv Hr)
      as [S' [H [W [G _]]]].
    exists S'. auto.
  - exact (reduce_sound E S M e positive z HS HM Hw Hz Ht).
  - destruct Hw as [W1 W2]. destruct (IH1 S HS HM W1) as [S1 [-> [WS1 GS1]]].
    exact (IH2 S1 WS1 GS1 W2).
  - destruct Hw as [We [W1 W2]].
    destruct (reduce_sound E S M e positive z HS HM We Hz Ht) as [Sb [Hrb [Wb Gb]]].
    destruct positive.
    + rewrite Hrb. destruct (IH Sb Wb Gb W1) as [S' [Hx [W' G']]].
      eapply join_obot_l; [exact Hx | exact W' | exact G'].
    + rewrite Hrb. destruct (IH Sb Wb Gb W2) as [S' [Hx [W' G']]].
      eapply join_obot_r; [exact Hx | exact W' | exact G'].
Qed.

(** [Results.eval_exp]: the observed bounds contain every defined run, and
    an undefined run is reported by an alarm. *)
Theorem et_eval_sound : forall E S M e z,
  wf_amem S -> gamma_mem E S M -> wf_expr e -> ceval E M e (RVal z) ->
  et_eval_member E S e z = true.
Proof.
  intros E S M e z HS HM Hw Hz. unfold et_eval_member.
  pose proof (fwd_sound E S M e [] HS HM Hw (vsound_nil E M)) as [_ [_ Hval]].
  destruct (fwd E S [] e) as [V r]. simpl in *.
  destruct (Hval z Hz) as [_ [v [rc [Hv [Hg _]]]]]. rewrite Hv. apply mem_gamma; exact Hg.
Qed.

Theorem et_eval_alarms : forall E S M e a,
  wf_amem S -> gamma_mem E S M -> wf_expr e -> ceval E M e (RUB a) ->
  eo_alarms (et_eval E S e) <> [].
Proof.
  intros E S M e a HS HM Hw Ha. unfold et_eval.
  pose proof (fwd_sound E S M e [] HS HM Hw (vsound_nil E M)) as [_ [Hal _]].
  destruct (fwd E S [] e) as [V r]. simpl in *. specialize (Hal a Ha).
  destruct (fr_val r); simpl; destruct (fr_alarms r); simpl; congruence.
Qed.

Lemma et_state_wf : forall cells, Forall (fun c => wf_cell (snd c)) cells -> wf_amem (et_state cells).
Proof.
  intros cells H. unfold et_state.
  assert (G : forall l S, Forall (fun c => wf_cell (snd c)) l -> wf_amem S ->
            wf_amem (fold_left (fun S c => let '(b, o, ac) := c in astore S b o ac) l S)).
  { induction l as [| [[b o] ac] l IH]; intros S Hl HS; simpl; [exact HS |].
    inversion Hl; subst. apply IH; [assumption | apply astore_wf; assumption]. }
  apply G; [exact H |]. intros b o. apply IvalSpec.top_wf.
Qed.

(** The number of values of the [EVAL_TRANSFER_CORE] interface (checked by
    the OCaml signature test of [verify.sh]). *)
Definition et_exported_ops : Z := 30.
