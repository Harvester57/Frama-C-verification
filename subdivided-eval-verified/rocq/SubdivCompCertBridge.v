(** * SubdivCompCertBridge: End-to-End CompCert 3.18 Clight Soundness Bridge

    Proves that [SubdividedEvalVerified] subdivided evaluation and
    [reduce_by_enumeration] are sound directly against upstream CompCert 3.18
    [compcert.cfrontend.{Ctypes,Cop,Clight}] (zero manual CompCert mirrors),
    composing read-only on [IvalVerified], [FvalVerified], [OffsetmapVerified],
    [CvalueVerified], [ModelVerified], [EngineVerified], [SubdivSplit], and
    [SubdivEval].

    Coverage:
    - Section 1: CompCert value concretization, multi-variable temporary
      hypothesis updates, and general [Clight.eval_expr] subdivided evaluation
      soundness, definedness, and hypothesis-reduction preservation.
    - Section 2: Integer arithmetic and wraparound (signed/unsigned overflow,
      division/modulo, shifts), progress ("no alarm implies defined"), and
      contrapositive UB-implies-alarm theorems ([Cop.sem_binary_operation = None]).
    - Section 3: IEEE-754 binary64/binary32 float expressions, including
      [-0.0]/[+0.0]/[+/-inf]/[NaN] split preservation and direct [Clight.eval_expr]
      theorems for [x - x] and [x * (1.0 - x)].
    - Section 4: Pointer differences and multi-base pointer arithmetic under
      subdivision.
    - Section 5: Memory load progress and alarm-covering lifting.
    - Section 6: [reduce_by_enumeration] soundness against [Clight.eval_expr]
      and [Cop.bool_val] across all CompCert scalar and pointer types. *)

From Stdlib Require Import ZArith List Bool Lia.
From Flocq Require Import Core.Core IEEE754.BinarySingleNaN.
From Flocq Require IEEE754.Binary.
From compcert.lib Require Import Coqlib Maps Integers Floats.
From compcert.common Require Import AST Values Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From IvalVerified Require IvalSpec IvalCompCertBridge.
From FvalVerified Require FvalFloat FvalSpec FvalCompCertBridge.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalCompCertBridge.
From ModelVerified Require Import ModelTypes.
From EngineVerified Require Import EngineTypes AlarmsetSpec.
From EngineVerified Require EvalExprs TransferStmt ClightBridge.
From SubdividedEvalVerified Require Import SubdivSplit SubdivEval.

Import ListNotations.
Open Scope Z_scope.

Local Abbreviation eops := EvalExprs.engine_eval_ops.
Local Abbreviation gops := (TransferStmt.ts_guard_ops EvalExprs.engine_eval_ops).
Local Abbreviation gcc := (CvalCompCertBridge.gamma_cc_val engine_bm).
Local Abbreviation only_true := AlarmsetSpec.as_only_true.

(** ========================================================================= *)
(** Section 1: CompCert Value Bridge and General Clight Subdivided Evaluation *)
(** ========================================================================= *)

(** Map a defined CompCert [Values.val] at signedness [sg] to [CvalTypes.conc_val]. *)
Definition cc_val_to_cval (sg : bool) (v : Values.val) : option CvalTypes.cval_conc :=
  match v with
  | Values.Vundef => None
  | Values.Vint i =>
      Some (CvalTypes.CCInt (if sg then Int.signed i else Int.unsigned i))
  | Values.Vlong l =>
      Some (CvalTypes.CCInt (if sg then Int64.signed l else Int64.unsigned l))
  | Values.Vfloat f =>
      Some (CvalTypes.CCFloat64 (Binary.B2BSN 53 1024 f))
  | Values.Vsingle f =>
      Some (CvalTypes.CCFloat32 (Binary.B2BSN 24 128 f))
  | Values.Vptr b ofs =>
      Some (CvalTypes.CCPtr (engine_bm b) (Ptrofs.unsigned ofs))
  end.

Lemma gamma_cc_val_of_conc : forall sg cv v c,
  cc_val_to_cval sg v = Some c ->
  (gcc sg cv v <-> CvalTypes.gamma_cval cv c).
Proof.
  intros sg cv v c H.
  destruct v; simpl in H; try discriminate H;
    inversion H; subst; reflexivity.
Qed.

Lemma gamma_cc_val_iff_conc : forall sg cv v,
  gcc sg cv v <->
  exists c, cc_val_to_cval sg v = Some c /\ CvalTypes.gamma_cval cv c.
Proof.
  intros sg cv v. destruct v; simpl; split.
  - intros [].
  - intros [c [H _]]. discriminate H.
  - intros H. eexists. split; [reflexivity | exact H].
  - intros [c [Heq Hg]]. inversion Heq; subst. exact Hg.
  - intros H. eexists. split; [reflexivity | exact H].
  - intros [c [Heq Hg]]. inversion Heq; subst. exact Hg.
  - intros H. eexists. split; [reflexivity | exact H].
  - intros [c [Heq Hg]]. inversion Heq; subst. exact Hg.
  - intros H. eexists. split; [reflexivity | exact H].
  - intros [c [Heq Hg]]. inversion Heq; subst. exact Hg.
  - intros H. eexists. split; [reflexivity | exact H].
  - intros [c [Heq Hg]]. inversion Heq; subst. exact Hg.
Qed.

Lemma engine_sc_ge_1 : 1 <= engine_sc.
Proof. exact EvalExprs.sc_ge1. Qed.

(** A Clight temporary variable [(id, sg)] matches concrete value [c] in [le]. *)
Definition var_conc_ok (le : Clight.temp_env) (vs : positive * bool)
  (c : CvalTypes.cval_conc) : Prop :=
  forall v, le ! (fst vs) = Some v -> cc_val_to_cval (snd vs) v = Some c.

(** Update a single temporary in [temp_map] and [abs_state]. *)
Definition set_temp_map (tm : temp_map) (id : positive) (sg : bool)
  (cv : CvalTypes.cval) : temp_map :=
  am_add (Z.pos id) (mk_tval sg cv) tm.

Definition set_temp_state (st : abs_state) (id : positive) (sg : bool)
  (cv : CvalTypes.cval) : abs_state :=
  match st with
  | ASBottom => ASBottom
  | ASState tm mem al => ASState (set_temp_map tm id sg cv) mem al
  end.

(** Update a list of temporaries from a parallel list of hypothesis [cval]s. *)
Fixpoint set_temps_from_hyps (tm : temp_map) (vars : list (positive * bool))
  (hyps : list CvalTypes.cval) : temp_map :=
  match vars, hyps with
  | (id, sg) :: vr, cv :: hr =>
      set_temps_from_hyps (set_temp_map tm id sg cv) vr hr
  | _, _ => tm
  end.

Definition update_state_hyps (st : abs_state) (vars : list (positive * bool))
  (hyps : list CvalTypes.cval) : abs_state :=
  match st with
  | ASBottom => ASBottom
  | ASState tm mem al => ASState (set_temps_from_hyps tm vars hyps) mem al
  end.

Lemma am_add_Forall : forall A (P : Z * A -> Prop) k v m,
  P (k, v) ->
  Forall P m ->
  Forall P (am_add k v m).
Proof.
  intros A P k v m Hp Hm.
  induction m as [| [k' v'] r IH]; simpl.
  - constructor; [exact Hp | constructor].
  - inversion Hm as [| ? ? Hhd Htl]; subst.
    destruct (Z.ltb k k').
    + constructor; [exact Hp | exact Hm].
    + destruct (Z.eqb k k').
      * constructor; [exact Hp | exact Htl].
      * constructor; [exact Hhd | apply IH; exact Htl].
Qed.

Lemma set_temp_map_wf : forall tm id sg cv,
  wf_temps tm ->
  CvalTypes.wf_cval engine_sc cv ->
  wf_temps (set_temp_map tm id sg cv).
Proof.
  intros tm id sg cv [Hs Hf] Wcv.
  unfold set_temp_map, wf_temps. split.
  - apply am_add_sorted. exact Hs.
  - apply am_add_Forall; [| exact Hf].
    simpl. split; [lia | exact Wcv].
Qed.

Lemma set_temp_state_wf : forall ax st id sg cv,
  wf_state ax st ->
  CvalTypes.wf_cval engine_sc cv ->
  wf_state ax (set_temp_state st id sg cv).
Proof.
  intros ax [| tm mem al] id sg cv Wst Wcv; simpl in *; [exact I |].
  destruct Wst as [Wtm [Wm Wal]].
  split; [apply set_temp_map_wf; assumption | split; [exact Wm | exact Wal]].
Qed.

Lemma set_temp_map_sound : forall tm le id sg cv c,
  wf_temps tm ->
  gamma_temps tm le ->
  var_conc_ok le (id, sg) c ->
  CvalTypes.gamma_cval cv c ->
  gamma_temps (set_temp_map tm id sg cv) le.
Proof.
  intros tm le id sg cv c [Hs _] Gtm Hok Hgam id2 tv v Hfind Hle.
  unfold set_temp_map in Hfind.
  rewrite am_find_lin_eq in Hfind by (apply am_add_sorted; exact Hs).
  rewrite am_find_lin_add in Hfind.
  destruct (Z.eqb_spec (Z.pos id) (Z.pos id2)) as [E | Hne].
  - inversion E; subst id2. inversion Hfind; subst tv.
    unfold gamma_tval; simpl.
    specialize (Hok v Hle).
    apply (proj2 (gamma_cc_val_of_conc sg cv v c Hok)). exact Hgam.
  - rewrite <- am_find_lin_eq in Hfind by exact Hs.
    exact (Gtm id2 tv v Hfind Hle).
Qed.

Lemma set_temp_state_sound : forall ax st id sg cv c e le m,
  wf_state ax st ->
  gamma_state ax st (mk_conc e le m) ->
  var_conc_ok le (id, sg) c ->
  CvalTypes.gamma_cval cv c ->
  gamma_state ax (set_temp_state st id sg cv) (mk_conc e le m).
Proof.
  intros ax [| tm mem al] id sg cv c e le m Wst Gst Hok Hgam; simpl in *; [exact Gst |].
  destruct Wst as [Wtm _]. destruct Gst as [Gtm Gm].
  split; [eapply set_temp_map_sound; eassumption | exact Gm].
Qed.

Lemma set_temps_from_hyps_wf : forall vars hyps tm,
  wf_temps tm ->
  Forall (CvalTypes.wf_cval engine_sc) hyps ->
  wf_temps (set_temps_from_hyps tm vars hyps).
Proof.
  intros vars. induction vars as [| [id sg] vr IH]; intros [| cv hr] tm Wtm Whyps;
    simpl; try exact Wtm.
  inversion Whyps as [| ? ? Wcv Whr]; subst.
  apply IH; [apply set_temp_map_wf; assumption | exact Whr].
Qed.

Lemma update_state_hyps_wf : forall ax st vars hyps,
  wf_state ax st ->
  Forall (CvalTypes.wf_cval engine_sc) hyps ->
  wf_state ax (update_state_hyps st vars hyps).
Proof.
  intros ax [| tm mem al] vars hyps Wst Whyps; simpl in *; [exact I |].
  destruct Wst as [Wtm [Wm Wal]].
  split; [apply set_temps_from_hyps_wf; assumption | split; [exact Wm | exact Wal]].
Qed.

Lemma set_temps_from_hyps_sound : forall vars hyps cs tm le,
  wf_temps tm ->
  Forall (CvalTypes.wf_cval engine_sc) hyps ->
  gamma_temps tm le ->
  Forall2 (var_conc_ok le) vars cs ->
  Forall2 CvalTypes.gamma_cval hyps cs ->
  gamma_temps (set_temps_from_hyps tm vars hyps) le.
Proof.
  intros vars. induction vars as [| [id sg] vr IH]; intros hyps cs tm le Wtm Whyps Gtm Hv Hh.
  - simpl. exact Gtm.
  - inversion Hv as [| ? ? ? ? Hok Hv']; subst.
    inversion Hh as [| cv ? hr ? Hgam Hh']; subst.
    inversion Whyps as [| ? ? Wcv Whr]; subst.
    simpl.
    eapply (IH hr _ (set_temp_map tm id sg cv) le).
    + apply set_temp_map_wf; assumption.
    + exact Whr.
    + eapply set_temp_map_sound; eassumption.
    + exact Hv'.
    + exact Hh'.
Qed.

Lemma update_state_hyps_sound : forall ax st vars hyps cs e le m,
  wf_state ax st ->
  Forall (CvalTypes.wf_cval engine_sc) hyps ->
  gamma_state ax st (mk_conc e le m) ->
  Forall2 (var_conc_ok le) vars cs ->
  Forall2 CvalTypes.gamma_cval hyps cs ->
  gamma_state ax (update_state_hyps st vars hyps) (mk_conc e le m).
Proof.
  intros ax [| tm mem al] vars hyps cs e le m Wst Whyps Gst Hv Hh; simpl in *; [exact Gst |].
  destruct Wst as [Wtm _]. destruct Gst as [Gtm Gm].
  split; [eapply set_temps_from_hyps_sound; eassumption | exact Gm].
Qed.

(** Evaluation callback for [SubdivEval.subdiv_evaluate] over Clight expressions,
    using the guarded engine evaluator [gops]. *)
Definition clight_subdiv_compute (ax : actx) (site : Z) (a : Clight.expr)
  (st : abs_state) (vars : list (positive * bool))
  (hyps : list CvalTypes.cval) : subdiv_disjunct :=
  let st' := update_state_hyps st vars hyps in
  let r := ev_expr gops ax site a st' in
  mk_disjunct hyps (fst r) (snd r).

(** Top-level Clight subdivided expression evaluation. *)
Definition clight_subdiv_eval (ax : actx) (site : Z) (a : Clight.expr)
  (st : abs_state) (vars : list (positive * bool))
  (init_hyps : list CvalTypes.cval) (subdivnb : nat) : subdiv_disjunct :=
  subdiv_evaluate engine_sc subdivnb
    (clight_subdiv_compute ax site a st vars) init_hyps.

Lemma clight_subdiv_compute_wf : forall ax site a st vars n,
  wf_actx ax ->
  wf_state ax st ->
  compute_wf engine_sc n (clight_subdiv_compute ax site a st vars).
Proof.
  intros ax site a st vars n Wax Wst hyps Hlen Whyps.
  unfold clight_subdiv_compute; simpl.
  destruct (TransferStmt.ts_guard_ops_wf eops) as [Hwe _].
  destruct (Hwe ax site a (update_state_hyps st vars hyps) Wax
              (update_state_hyps_wf ax st vars hyps Wst Whyps)) as [Wv Wa].
  split; [reflexivity | split; [exact Wv | exact Wa]].
Qed.

(** Well-formedness of Clight subdivided evaluation. *)
Theorem clight_subdiv_eval_wf : forall ax site a st vars init_hyps subdivnb,
  wf_actx ax ->
  wf_state ax st ->
  Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
  wf_disjunct engine_sc (length init_hyps)
    (clight_subdiv_eval ax site a st vars init_hyps subdivnb).
Proof.
  intros ax site a st vars init_hyps subdivnb Wax Wst Winit.
  unfold clight_subdiv_eval.
  apply subdiv_evaluate_wf; [exact engine_sc_ge_1 | | exact Winit].
  apply clight_subdiv_compute_wf; assumption.
Qed.

(** Main Clight expression soundness theorem for subdivided evaluation:
    every concrete [Clight.eval_expr] result is either [Vundef] or belongs
    to the CompCert concretization of the joined subdivided value. *)
Theorem clight_subdiv_eval_expr_sound :
  forall ge ax site a st vars init_hyps subdivnb e le m cs v,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    Clight.eval_expr ge e le m a v ->
    v = Vundef \/
    gcc (sg_of_type (typeof a))
      (clight_subdiv_eval ax site a st vars init_hyps subdivnb).(sd_val) v.
Proof.
  intros ge ax site a st vars init_hyps subdivnb e le m cs v
    Wax Wst Hctx Gst Winit Hv Hinit Hev.
  destruct v eqn:Ev; [left; reflexivity | right ..].
  all: destruct (gamma_cc_val_iff_conc (sg_of_type (typeof a))
                   (clight_subdiv_eval ax site a st vars init_hyps subdivnb).(sd_val) v) as [_ Hiff];
       subst v; apply Hiff;
       match goal with
       | |- exists c, cc_val_to_cval ?sg ?vv = Some c /\ _ =>
           remember (cc_val_to_cval sg vv) as oc eqn:Hoc;
           destruct oc as [c_res|]; [| simpl in Hoc; discriminate Hoc];
           exists c_res; split; [reflexivity |]
       end;
       unfold clight_subdiv_eval;
       eapply subdiv_evaluate_value_sound;
       [ exact engine_sc_ge_1
       | apply clight_subdiv_compute_wf; assumption
       | exact Winit
       | exact Hinit
       | intros hyps Hlen Whyps Hhyps;
         unfold clight_subdiv_compute; simpl;
         destruct (TransferStmt.ts_guard_ops_sound eops EvalExprs.engine_eval_ops_sound) as [Hes _];
         destruct (Hes ge ax site (update_state_hyps st vars hyps) e le m a _
                     Wax (update_state_hyps_wf ax st vars hyps Wst Whyps) Hctx
                     (update_state_hyps_sound ax st vars hyps cs e le m Wst Whyps Gst Hv Hhyps)
                     Hev) as (_ & _ & [Hu | Hg]);
         [ discriminate Hu
         | exact (proj1 (gamma_cc_val_of_conc _ _ _ _ (eq_sym Hoc)) Hg) ] ].
Qed.

(** Definedness under subdivision: if the [AKInitialization] alarm at [site]
    is [STTrue] in the joined subdivided alarmset, [v <> Vundef]. *)
Theorem clight_subdiv_eval_defined :
  forall ge ax site a st vars init_hyps subdivnb e le m cs v,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    Clight.eval_expr ge e le m a v ->
    as_find (alarm_key AKInitialization site)
      (clight_subdiv_eval ax site a st vars init_hyps subdivnb).(sd_alarms) = STTrue ->
    v <> Vundef.
Proof.
  intros ge ax site a st vars init_hyps subdivnb e le m cs v
    Wax Wst Hctx Gst Winit Hv Hinit Hev Hal.
  unfold clight_subdiv_eval in Hal.
  destruct (subdiv_evaluate_alarm_true_covering engine_sc subdivnb
              (clight_subdiv_compute ax site a st vars) init_hyps cs
              (alarm_key AKInitialization site)
              engine_sc_ge_1 (clight_subdiv_compute_wf ax site a st vars _ Wax Wst)
              Winit Hinit Hal)
    as [hyps [_ [Whyps [Hhyps Hcov_al]]]].
  unfold clight_subdiv_compute in Hcov_al; simpl in Hcov_al.
  destruct (TransferStmt.ts_guard_ops_sound eops EvalExprs.engine_eval_ops_sound)
    as (_ & _ & _ & _ & Hed).
  eapply (Hed ge ax site (update_state_hyps st vars hyps) e le m a v);
    [exact Wax | apply update_state_hyps_wf; assumption | exact Hctx | | exact Hev | exact Hcov_al].
  eapply update_state_hyps_sound; eassumption.
Qed.

(** Combined value + definedness soundness under subdivision. *)
Theorem clight_subdiv_eval_sound_defined :
  forall ge ax site a st vars init_hyps subdivnb e le m cs v,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    Clight.eval_expr ge e le m a v ->
    as_find (alarm_key AKInitialization site)
      (clight_subdiv_eval ax site a st vars init_hyps subdivnb).(sd_alarms) = STTrue ->
    gcc (sg_of_type (typeof a))
      (clight_subdiv_eval ax site a st vars init_hyps subdivnb).(sd_val) v.
Proof.
  intros ge ax site a st vars init_hyps subdivnb e le m cs v
    Wax Wst Hctx Gst Winit Hv Hinit Hev Hal.
  destruct (clight_subdiv_eval_expr_sound ge ax site a st vars init_hyps subdivnb
              e le m cs v Wax Wst Hctx Gst Winit Hv Hinit Hev) as [Hu | Hg];
    [| exact Hg].
  exfalso.
  exact (clight_subdiv_eval_defined ge ax site a st vars init_hyps subdivnb
           e le m cs v Wax Wst Hctx Gst Winit Hv Hinit Hev Hal Hu).
Qed.

(** Hypothesis reduction soundness: when the expression evaluates to a defined
    value [v <> Vundef], the reduced variable hypotheses [(sd_hyps res)] still
    cover all concrete variable values and preserve [gamma_state]. *)
Theorem clight_subdiv_eval_hyps_sound :
  forall ge ax site a st vars init_hyps subdivnb e le m cs v,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    Clight.eval_expr ge e le m a v ->
    v <> Vundef ->
    Forall2 CvalTypes.gamma_cval
      (clight_subdiv_eval ax site a st vars init_hyps subdivnb).(sd_hyps) cs /\
    gamma_state ax
      (update_state_hyps st vars
         (clight_subdiv_eval ax site a st vars init_hyps subdivnb).(sd_hyps))
      (mk_conc e le m).
Proof.
  intros ge ax site a st vars init_hyps subdivnb e le m cs v
    Wax Wst Hctx Gst Winit Hv Hinit Hev Hdef.
  assert (Hres : Forall2 CvalTypes.gamma_cval
                   (clight_subdiv_eval ax site a st vars init_hyps subdivnb).(sd_hyps) cs).
  { destruct v eqn:Ev; [congruence | ..].
    all: subst v;
         match goal with
         | Hev : Clight.eval_expr _ _ _ _ _ ?vv |- _ =>
           remember (cc_val_to_cval (sg_of_type (typeof a)) vv) as oc eqn:Hoc;
           destruct oc as [c_res|]; [| simpl in Hoc; discriminate Hoc];
           unfold clight_subdiv_eval;
           eapply (subdiv_evaluate_hyps_sound engine_sc subdivnb _ init_hyps cs c_res);
           [ exact engine_sc_ge_1
           | apply clight_subdiv_compute_wf; assumption
           | exact Winit
           | exact Hinit
           | intros hyps Hlen Whyps Hhyps;
             unfold clight_subdiv_compute; simpl;
             destruct (TransferStmt.ts_guard_ops_sound eops EvalExprs.engine_eval_ops_sound) as [Hes _];
             destruct (Hes ge ax site (update_state_hyps st vars hyps) e le m a vv
                         Wax (update_state_hyps_wf ax st vars hyps Wst Whyps) Hctx
                         (update_state_hyps_sound ax st vars hyps cs e le m Wst Whyps Gst Hv Hhyps)
                         Hev) as (_ & _ & [Hu | Hg]);
             [ congruence
             | exact (proj1 (gamma_cc_val_of_conc _ _ _ _ (eq_sym Hoc)) Hg) ] ]
         end. }
  split; [exact Hres |].
  pose proof (clight_subdiv_eval_wf ax site a st vars init_hyps subdivnb Wax Wst Winit) as [_ [Wrh _]].
  eapply update_state_hyps_sound; eassumption.
Qed.

(** ========================================================================= *)
(** Section 2: Integer Arithmetic, Wraparound, Division/Modulo, and Shifts    *)
(** ========================================================================= *)

Lemma ts_guard_alarms_only_true : forall al,
  only_true (TransferStmt.ts_guard_alarms al) = true ->
  only_true al = true.
Proof.
  intros al H. unfold TransferStmt.ts_guard_alarms in H.
  destruct (TransferStmt.ts_wf_alarmset_b al); [exact H | discriminate H].
Qed.

(** Lift [as_only_true] on the joined subdivided alarmset to a covering
    well-formed disjunct evaluated by the underlying engine evaluator [eops]. *)
Theorem clight_subdiv_only_true_covering :
  forall ax site a st vars init_hyps subdivnb cs,
    wf_actx ax ->
    wf_state ax st ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    only_true (clight_subdiv_eval ax site a st vars init_hyps subdivnb).(sd_alarms) = true ->
    exists hyps,
      length hyps = length init_hyps /\
      Forall (CvalTypes.wf_cval engine_sc) hyps /\
      Forall2 CvalTypes.gamma_cval hyps cs /\
      only_true (snd (ev_expr eops ax site a (update_state_hyps st vars hyps))) = true.
Proof.
  intros ax site a st vars init_hyps subdivnb cs Wax Wst Winit Hinit Hot.
  unfold clight_subdiv_eval, subdiv_evaluate in Hot.
  assert (Hcw : compute_wf engine_sc (length init_hyps) (clight_subdiv_compute ax site a st vars))
    by (apply clight_subdiv_compute_wf; assumption).
  destruct subdivnb as [| s'].
  - exists init_hyps. repeat split; auto.
    unfold clight_subdiv_compute in Hot; simpl in Hot.
    apply ts_guard_alarms_only_true. exact Hot.
  - destruct init_hyps as [| h0 hs].
    + exists []. repeat split; auto.
      unfold clight_subdiv_compute in Hot; simpl in Hot.
      apply ts_guard_alarms_only_true. exact Hot.
    + set (hyps0 := h0 :: hs) in *.
      set (budget := scale_budget (S s') (length hyps0)).
      destruct (subdiv_two_pass_props engine_sc budget (clight_subdiv_compute ax site a st vars)
                  hyps0 Hcw Winit) as [Hds [Hfc Hcov]].
      destruct (Hcov cs Hinit) as [d [Hd_in Hd_gam]].
      assert (Hd_wf : wf_disjunct engine_sc (length hyps0) d)
        by (rewrite Forall_forall in Hds; exact (Hds d Hd_in)).
      assert (Hd_fc : d = clight_subdiv_compute ax site a st vars d.(sd_hyps))
        by (rewrite Forall_forall in Hfc; exact (Hfc d Hd_in)).
      assert (Hacc_wf : wf_disjunct engine_sc (length hyps0)
                          (mk_disjunct (bottom_hyps (length hyps0)) CvalSpec.cv_bottom as_none)).
      { destruct (bottom_hyps_wf engine_sc (length hyps0)) as [Hbl Hbf].
        unfold wf_disjunct; simpl.
        split; [exact Hbl | split; [exact Hbf | split; [apply CvalSpec.cv_bottom_wf | apply as_none_wf]]]. }
      assert (Hall_k : forall k, as_find k d.(sd_alarms) = STTrue).
      { intros k.
        pose proof (as_only_true_find _ k Hot) as Hk.
        unfold flatten_disjuncts in Hk.
        destruct (fold_flatten_alarms_true engine_sc (length hyps0) _ _ k
                    engine_sc_ge_1 Hacc_wf Hds Hk) as [_ Hall].
        exact (Hall d Hd_in). }
      assert (Hd_ot : only_true d.(sd_alarms) = true).
      { apply as_only_true_complete; [exact (proj2 (proj2 (proj2 Hd_wf))) | exact Hall_k]. }
      rewrite Hd_fc in Hd_ot. unfold clight_subdiv_compute in Hd_ot; simpl in Hd_ot.
      exists d.(sd_hyps).
      repeat split; [exact (proj1 Hd_wf) | exact (proj1 (proj2 Hd_wf)) | exact Hd_gam |].
      apply ts_guard_alarms_only_true. exact Hd_ot.
Qed.

(** General binary operation soundness (integer arithmetic, wraparound, bitwise,
    comparisons, floats, pointers) under subdivided evaluation. *)
Theorem clight_subdiv_binop_sound :
  forall ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2 v,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    Clight.eval_expr ge e le m a1 v1 ->
    Clight.eval_expr ge e le m a2 v2 ->
    Cop.sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = Some v ->
    v = Vundef \/
    gcc (sg_of_type ty)
      (clight_subdiv_eval ax site (Ebinop op a1 a2 ty) st vars init_hyps subdivnb).(sd_val) v.
Proof.
  intros ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2 v
    Wax Wst Hctx Gst Winit Hv Hinit Hev1 Hev2 Hsem.
  eapply clight_subdiv_eval_expr_sound; try eassumption.
  eapply eval_Ebinop; eassumption.
Qed.

Lemma clight_subdiv_no_alarm_sem_div :
  forall ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    op = Odiv \/ op = Omod ->
    Clight.eval_expr ge e le m a1 v1 ->
    Clight.eval_expr ge e le m a2 v2 ->
    ((exists sg n1 n2,
        classify_binarith (typeof a1) (typeof a2) = bin_case_i sg /\
        sem_cast v1 (typeof a1) (Tint I32 sg noattr) m = Some (Vint n1) /\
        sem_cast v2 (typeof a2) (Tint I32 sg noattr) m = Some (Vint n2)) \/
     (exists sg n1 n2,
        classify_binarith (typeof a1) (typeof a2) = bin_case_l sg /\
        sem_cast v1 (typeof a1) (Tlong sg noattr) m = Some (Vlong n1) /\
        sem_cast v2 (typeof a2) (Tlong sg noattr) m = Some (Vlong n2))) ->
    only_true (clight_subdiv_eval ax site (Ebinop op a1 a2 ty) st vars init_hyps subdivnb).(sd_alarms) = true ->
    exists v, Cop.sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = Some v.
Proof.
  intros ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2
    Wax Wst Hctx Gst Winit Hv Hinit Hop Hev1 Hev2 Hcase Hot.
  destruct (clight_subdiv_only_true_covering ax site (Ebinop op a1 a2 ty) st vars
              init_hyps subdivnb cs Wax Wst Winit Hinit Hot)
    as [hyps [_ [Whyps [Hhyps Hot_cov]]]].
  set (st' := update_state_hyps st vars hyps) in *.
  assert (Wst' : wf_state ax st') by (apply update_state_hyps_wf; assumption).
  assert (Gst' : gamma_state ax st' (mk_conc e le m)) by (eapply update_state_hyps_sound; eassumption).
  destruct st' as [| tm mem al]; [contradiction |].
  assert (Hk : forall k,
            as_find k
              (EvalExprs.binop_alarms site op (typeof a1) (typeof a2)
                 (fst (ev_expr eops ax site a1 (ASState tm mem al)))
                 (fst (ev_expr eops ax site a2 (ASState tm mem al)))) = STTrue).
  { intros k. eapply ClightBridge.cb_binop_alarm_true; try eassumption.
    apply as_only_true_find. exact Hot_cov. }
  destruct (ClightBridge.cb_res_ok ge ax site tm mem al e le m a1 v1 Wax Wst' Hctx Gst' Hev1) as [R1 _].
  destruct (ClightBridge.cb_res_ok ge ax site tm mem al e le m a2 v2 Wax Wst' Hctx Gst' Hev2) as [R2 _].
  cbn [ev_expr EvalExprs.engine_eval_ops EvalExprs.engine_ev_expr fst snd] in Hk.
  destruct Hcase as [(sg & n1 & n2 & Hc & C1 & C2) | (sg & n1 & n2 & Hc & C1 & C2)].
  - assert (D1 : v1 <> Vundef) by (eapply ClightBridge.cb_cast_def; [exact C1 | discriminate]).
    assert (D2 : v2 <> Vundef) by (eapply ClightBridge.cb_cast_def; [exact C2 | discriminate]).
    exact (EvalExprs.ev_progress_div_int ge site op (typeof a1) (typeof a2) _ _ v1 v2 m
             sg n1 n2 Hop (proj1 R1) (proj1 R2)
             (EvalExprs.rsound_strong _ _ _ _ R1 D1)
             (EvalExprs.rsound_strong _ _ _ _ R2 D2) Hc C1 C2 (Hk _) (Hk _)).
  - assert (D1 : v1 <> Vundef) by (eapply ClightBridge.cb_cast_def; [exact C1 | discriminate]).
    assert (D2 : v2 <> Vundef) by (eapply ClightBridge.cb_cast_def; [exact C2 | discriminate]).
    exact (EvalExprs.ev_progress_div_long ge site op (typeof a1) (typeof a2) _ _ v1 v2 m
             sg n1 n2 Hop (proj1 R1) (proj1 R2)
             (EvalExprs.rsound_strong _ _ _ _ R1 D1)
             (EvalExprs.rsound_strong _ _ _ _ R2 D2) Hc C1 C2 (Hk _) (Hk _)).
Qed.

(** Progress for division and modulo under subdivision: if every alarm in the
    joined subdivided result is [STTrue], then [a1 op a2] evaluates without UB. *)
Theorem clight_subdiv_no_alarm_progress_div :
  forall ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    op = Odiv \/ op = Omod ->
    Clight.eval_expr ge e le m a1 v1 ->
    Clight.eval_expr ge e le m a2 v2 ->
    ((exists sg n1 n2,
        classify_binarith (typeof a1) (typeof a2) = bin_case_i sg /\
        sem_cast v1 (typeof a1) (Tint I32 sg noattr) m = Some (Vint n1) /\
        sem_cast v2 (typeof a2) (Tint I32 sg noattr) m = Some (Vint n2)) \/
     (exists sg n1 n2,
        classify_binarith (typeof a1) (typeof a2) = bin_case_l sg /\
        sem_cast v1 (typeof a1) (Tlong sg noattr) m = Some (Vlong n1) /\
        sem_cast v2 (typeof a2) (Tlong sg noattr) m = Some (Vlong n2))) ->
    only_true (clight_subdiv_eval ax site (Ebinop op a1 a2 ty) st vars init_hyps subdivnb).(sd_alarms) = true ->
    exists v, Clight.eval_expr ge e le m (Ebinop op a1 a2 ty) v.
Proof.
  intros ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2
    Wax Wst Hctx Gst Winit Hv Hinit Hop Hev1 Hev2 Hcase Hot.
  destruct (clight_subdiv_no_alarm_sem_div ge ax site op a1 a2 ty st vars init_hyps subdivnb
              e le m cs v1 v2 Wax Wst Hctx Gst Winit Hv Hinit Hop Hev1 Hev2 Hcase Hot) as [v Hv'].
  exists v. eapply eval_Ebinop; eassumption.
Qed.

(** Contrapositive UB-implies-alarm theorem for division/modulo: if
    [Cop.sem_binary_operation] returns [None] (division by zero or [INT_MIN / -1]),
    then subdivided evaluation records an alarm ([as_only_true = false]). *)
Theorem clight_subdiv_div_ub_implies_alarm :
  forall ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    op = Odiv \/ op = Omod ->
    Clight.eval_expr ge e le m a1 v1 ->
    Clight.eval_expr ge e le m a2 v2 ->
    ((exists sg n1 n2,
        classify_binarith (typeof a1) (typeof a2) = bin_case_i sg /\
        sem_cast v1 (typeof a1) (Tint I32 sg noattr) m = Some (Vint n1) /\
        sem_cast v2 (typeof a2) (Tint I32 sg noattr) m = Some (Vint n2)) \/
     (exists sg n1 n2,
        classify_binarith (typeof a1) (typeof a2) = bin_case_l sg /\
        sem_cast v1 (typeof a1) (Tlong sg noattr) m = Some (Vlong n1) /\
        sem_cast v2 (typeof a2) (Tlong sg noattr) m = Some (Vlong n2))) ->
    Cop.sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = None ->
    only_true (clight_subdiv_eval ax site (Ebinop op a1 a2 ty) st vars init_hyps subdivnb).(sd_alarms) = false.
Proof.
  intros ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2
    Wax Wst Hctx Gst Winit Hv Hinit Hop Hev1 Hev2 Hcase Hub.
  destruct (only_true (clight_subdiv_eval ax site (Ebinop op a1 a2 ty) st vars init_hyps subdivnb).(sd_alarms))
    eqn:Eot; [| reflexivity].
  exfalso.
  destruct (clight_subdiv_no_alarm_sem_div ge ax site op a1 a2 ty st vars init_hyps subdivnb
              e le m cs v1 v2 Wax Wst Hctx Gst Winit Hv Hinit Hop Hev1 Hev2 Hcase Eot) as [v Hsem].
  congruence.
Qed.

Lemma clight_subdiv_no_alarm_sem_shift :
  forall ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    op = Oshl \/ op = Oshr ->
    Clight.eval_expr ge e le m a1 v1 ->
    Clight.eval_expr ge e le m a2 v2 ->
    ((exists sg i1 i2,
        classify_shift (typeof a1) (typeof a2) = shift_case_ii sg /\
        v1 = Vint i1 /\ v2 = Vint i2) \/
     (exists sg i1 i2,
        classify_shift (typeof a1) (typeof a2) = shift_case_ll sg /\
        v1 = Vlong i1 /\ v2 = Vlong i2)) ->
    only_true (clight_subdiv_eval ax site (Ebinop op a1 a2 ty) st vars init_hyps subdivnb).(sd_alarms) = true ->
    exists v, Cop.sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = Some v.
Proof.
  intros ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2
    Wax Wst Hctx Gst Winit Hv Hinit Hop Hev1 Hev2 Hcase Hot.
  destruct (clight_subdiv_only_true_covering ax site (Ebinop op a1 a2 ty) st vars
              init_hyps subdivnb cs Wax Wst Winit Hinit Hot)
    as [hyps [_ [Whyps [Hhyps Hot_cov]]]].
  set (st' := update_state_hyps st vars hyps) in *.
  assert (Wst' : wf_state ax st') by (apply update_state_hyps_wf; assumption).
  assert (Gst' : gamma_state ax st' (mk_conc e le m)) by (eapply update_state_hyps_sound; eassumption).
  destruct st' as [| tm mem al]; [contradiction |].
  assert (Hk : forall k,
            as_find k
              (EvalExprs.binop_alarms site op (typeof a1) (typeof a2)
                 (fst (ev_expr eops ax site a1 (ASState tm mem al)))
                 (fst (ev_expr eops ax site a2 (ASState tm mem al)))) = STTrue).
  { intros k. eapply ClightBridge.cb_binop_alarm_true; try eassumption.
    apply as_only_true_find. exact Hot_cov. }
  destruct (ClightBridge.cb_res_ok ge ax site tm mem al e le m a2 v2 Wax Wst' Hctx Gst' Hev2) as [R2 _].
  cbn [ev_expr EvalExprs.engine_eval_ops EvalExprs.engine_ev_expr fst snd] in Hk.
  destruct Hcase as [(sg & i1 & i2 & Hc & E1 & E2) | (sg & i1 & i2 & Hc & E1 & E2)];
    subst v1 v2.
  - exact (EvalExprs.ev_progress_shift_int ge site op (typeof a1) (typeof a2) _ _ i1 i2 m
             sg Hop (proj1 R2)
             (EvalExprs.rsound_strong _ _ _ _ R2 ltac:(discriminate)) Hc (Hk _)).
  - exact (EvalExprs.ev_progress_shift_long ge site op (typeof a1) (typeof a2) _ _ i1 i2 m
             sg Hop (proj1 R2)
             (EvalExprs.rsound_strong _ _ _ _ R2 ltac:(discriminate)) Hc (Hk _)).
Qed.

(** Progress for shifts under subdivision. *)
Theorem clight_subdiv_no_alarm_progress_shift :
  forall ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    op = Oshl \/ op = Oshr ->
    Clight.eval_expr ge e le m a1 v1 ->
    Clight.eval_expr ge e le m a2 v2 ->
    ((exists sg i1 i2,
        classify_shift (typeof a1) (typeof a2) = shift_case_ii sg /\
        v1 = Vint i1 /\ v2 = Vint i2) \/
     (exists sg i1 i2,
        classify_shift (typeof a1) (typeof a2) = shift_case_ll sg /\
        v1 = Vlong i1 /\ v2 = Vlong i2)) ->
    only_true (clight_subdiv_eval ax site (Ebinop op a1 a2 ty) st vars init_hyps subdivnb).(sd_alarms) = true ->
    exists v, Clight.eval_expr ge e le m (Ebinop op a1 a2 ty) v.
Proof.
  intros ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2
    Wax Wst Hctx Gst Winit Hv Hinit Hop Hev1 Hev2 Hcase Hot.
  destruct (clight_subdiv_no_alarm_sem_shift ge ax site op a1 a2 ty st vars init_hyps subdivnb
              e le m cs v1 v2 Wax Wst Hctx Gst Winit Hv Hinit Hop Hev1 Hev2 Hcase Hot) as [v Hv'].
  exists v. eapply eval_Ebinop; eassumption.
Qed.

(** Contrapositive UB-implies-alarm theorem for shifts: if
    [Cop.sem_binary_operation] returns [None] (out-of-range shift amount),
    then subdivided evaluation records an alarm ([as_only_true = false]). *)
Theorem clight_subdiv_shift_ub_implies_alarm :
  forall ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    op = Oshl \/ op = Oshr ->
    Clight.eval_expr ge e le m a1 v1 ->
    Clight.eval_expr ge e le m a2 v2 ->
    ((exists sg i1 i2,
        classify_shift (typeof a1) (typeof a2) = shift_case_ii sg /\
        v1 = Vint i1 /\ v2 = Vint i2) \/
     (exists sg i1 i2,
        classify_shift (typeof a1) (typeof a2) = shift_case_ll sg /\
        v1 = Vlong i1 /\ v2 = Vlong i2)) ->
    Cop.sem_binary_operation ge op v1 (typeof a1) v2 (typeof a2) m = None ->
    only_true (clight_subdiv_eval ax site (Ebinop op a1 a2 ty) st vars init_hyps subdivnb).(sd_alarms) = false.
Proof.
  intros ge ax site op a1 a2 ty st vars init_hyps subdivnb e le m cs v1 v2
    Wax Wst Hctx Gst Winit Hv Hinit Hop Hev1 Hev2 Hcase Hub.
  destruct (only_true (clight_subdiv_eval ax site (Ebinop op a1 a2 ty) st vars init_hyps subdivnb).(sd_alarms))
    eqn:Eot; [| reflexivity].
  exfalso.
  destruct (clight_subdiv_no_alarm_sem_shift ge ax site op a1 a2 ty st vars init_hyps subdivnb
              e le m cs v1 v2 Wax Wst Hctx Gst Winit Hv Hinit Hop Hev1 Hev2 Hcase Eot) as [v Hsem].
  congruence.
Qed.

(** ========================================================================= *)
(** Section 3: IEEE-754 Float Expressions (-0.0/+0.0/+/-inf/NaN, x-x, x*(1-x))*)
(** ========================================================================= *)

(** [split_fval] preserves CompCert binary64 [FvalCompCertBridge.gamma_cc64]
    for every [Floats.float] (including [-0.0], [+0.0], [+inf], [-inf], [NaN]). *)
Theorem split_fval_cc64_cover : forall fv fv1 fv2 (x : float),
  FvalSpec.wf fv ->
  FvalCompCertBridge.gamma_cc64 fv x ->
  split_fval 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax fv = Some (fv1, fv2) ->
  FvalCompCertBridge.gamma_cc64 fv1 x \/ FvalCompCertBridge.gamma_cc64 fv2 x.
Proof.
  intros fv fv1 fv2 x Hwf Hgam Hsp.
  unfold FvalCompCertBridge.gamma_cc64 in *.
  eapply split_fval_cover; eassumption.
Qed.

(** [split_fval] preserves CompCert binary32 [FvalCompCertBridge.gamma_cc32]
    for every [Floats.float32] (including [-0.0], [+0.0], [+inf], [-inf], [NaN]). *)
Theorem split_fval_cc32_cover : forall fv fv1 fv2 (x : float32),
  FvalSpec.wf fv ->
  FvalCompCertBridge.gamma_cc32 fv x ->
  split_fval 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax fv = Some (fv1, fv2) ->
  FvalCompCertBridge.gamma_cc32 fv1 x \/ FvalCompCertBridge.gamma_cc32 fv2 x.
Proof.
  intros fv fv1 fv2 x Hwf Hgam Hsp.
  unfold FvalCompCertBridge.gamma_cc32 in *.
  eapply split_fval_cover; eassumption.
Qed.

(** General IEEE-754 binary64 Clight expression soundness under subdivision
    (covers [-0.0], [+0.0], [+inf], [-inf], [NaN], subnormals, and finite floats). *)
Theorem clight_subdiv_float64_eval_sound :
  forall ge ax site a st vars init_hyps subdivnb e le m cs (f : float),
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    Clight.eval_expr ge e le m a (Vfloat f) ->
    CvalTypes.gamma_cval
      (clight_subdiv_eval ax site a st vars init_hyps subdivnb).(sd_val)
      (CvalTypes.CCFloat64 (Binary.B2BSN 53 1024 f)).
Proof.
  intros ge ax site a st vars init_hyps subdivnb e le m cs f
    Wax Wst Hctx Gst Winit Hv Hinit Hev.
  destruct (clight_subdiv_eval_expr_sound ge ax site a st vars init_hyps subdivnb
              e le m cs (Vfloat f) Wax Wst Hctx Gst Winit Hv Hinit Hev) as [Hu | Hg];
    [discriminate Hu | exact Hg].
Qed.

(** General IEEE-754 binary32 Clight expression soundness under subdivision. *)
Theorem clight_subdiv_float32_eval_sound :
  forall ge ax site a st vars init_hyps subdivnb e le m cs (f : float32),
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    Clight.eval_expr ge e le m a (Vsingle f) ->
    CvalTypes.gamma_cval
      (clight_subdiv_eval ax site a st vars init_hyps subdivnb).(sd_val)
      (CvalTypes.CCFloat32 (Binary.B2BSN 24 128 f)).
Proof.
  intros ge ax site a st vars init_hyps subdivnb e le m cs f
    Wax Wst Hctx Gst Winit Hv Hinit Hev.
  destruct (clight_subdiv_eval_expr_sound ge ax site a st vars init_hyps subdivnb
              e le m cs (Vsingle f) Wax Wst Hctx Gst Winit Hv Hinit Hev) as [Hu | Hg];
    [discriminate Hu | exact Hg].
Qed.

Definition clight_expr_float_x_sub_x (x : positive) : Clight.expr :=
  Ebinop Osub (Etempvar x (Tfloat F64 noattr))
              (Etempvar x (Tfloat F64 noattr))
              (Tfloat F64 noattr).

Definition clight_expr_float_x_mul_one_minus_x (x : positive) : Clight.expr :=
  Ebinop Omul (Etempvar x (Tfloat F64 noattr))
              (Ebinop Osub (Econst_float (Float.of_int Int.one) (Tfloat F64 noattr))
                           (Etempvar x (Tfloat F64 noattr))
                           (Tfloat F64 noattr))
              (Tfloat F64 noattr).

(** Direct Clight theorem for [x - x] on IEEE-754 double [f] (including [-0.0],
    [+0.0], [+inf], [-inf], [NaN]): subdivided evaluation over [x] soundly
    covers [Float.sub f f]. *)
Theorem clight_subdiv_float_x_sub_x_sound :
  forall ge ax site x cv_x subdivnb st e le m (f : float),
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    CvalTypes.wf_cval engine_sc cv_x ->
    le ! x = Some (Vfloat f) ->
    CvalTypes.gamma_cval cv_x (CvalTypes.CCFloat64 (Binary.B2BSN 53 1024 f)) ->
    CvalTypes.gamma_cval
      (clight_subdiv_eval ax site (clight_expr_float_x_sub_x x) st [(x, false)] [cv_x] subdivnb).(sd_val)
      (CvalTypes.CCFloat64 (Binary.B2BSN 53 1024 (Float.sub f f))).
Proof.
  intros ge ax site x cv_x subdivnb st e le m f Wax Wst Hctx Gst Wcv Hle Hgam.
  eapply clight_subdiv_float64_eval_sound; try eassumption.
  - constructor; [exact Wcv | constructor].
  - constructor; [| constructor].
    intros v Hv. simpl in Hv. rewrite Hle in Hv. inversion Hv; subst. reflexivity.
  - constructor; [exact Hgam | constructor].
  - unfold clight_expr_float_x_sub_x.
    eapply eval_Ebinop; [apply eval_Etempvar; exact Hle | apply eval_Etempvar; exact Hle |].
    reflexivity.
Qed.

(** Direct Clight theorem for [x * (1.0 - x)] on IEEE-754 double [f] (including
    [-0.0], [+0.0], [+inf], [-inf], [NaN]): subdivided evaluation over [x]
    soundly covers [Float.mul f (Float.sub Float.one f)]. *)
Theorem clight_subdiv_float_x_mul_one_minus_x_sound :
  forall ge ax site x cv_x subdivnb st e le m (f : float),
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    CvalTypes.wf_cval engine_sc cv_x ->
    le ! x = Some (Vfloat f) ->
    CvalTypes.gamma_cval cv_x (CvalTypes.CCFloat64 (Binary.B2BSN 53 1024 f)) ->
    CvalTypes.gamma_cval
      (clight_subdiv_eval ax site (clight_expr_float_x_mul_one_minus_x x) st [(x, false)] [cv_x] subdivnb).(sd_val)
      (CvalTypes.CCFloat64 (Binary.B2BSN 53 1024 (Float.mul f (Float.sub (Float.of_int Int.one) f)))).
Proof.
  intros ge ax site x cv_x subdivnb st e le m f Wax Wst Hctx Gst Wcv Hle Hgam.
  eapply clight_subdiv_float64_eval_sound; try eassumption.
  - constructor; [exact Wcv | constructor].
  - constructor; [| constructor].
    intros v Hv. simpl in Hv. rewrite Hle in Hv. inversion Hv; subst. reflexivity.
  - constructor; [exact Hgam | constructor].
  - unfold clight_expr_float_x_mul_one_minus_x.
    eapply eval_Ebinop.
    + apply eval_Etempvar; exact Hle.
    + eapply eval_Ebinop; [apply eval_Econst_float | apply eval_Etempvar; exact Hle | reflexivity].
    + reflexivity.
Qed.

(** ========================================================================= *)
(** Section 4: Pointer Differences and Multi-Base Pointers                    *)
(** ========================================================================= *)

(** [split_cval] preserves CompCert pointer concretization across multi-base
    pointers [Vptr b ofs]. *)
Theorem split_cval_cc_ptr_cover : forall sc sg cv cv1 cv2 b ofs,
  CvalTypes.wf_cval sc cv ->
  gcc sg cv (Vptr b ofs) ->
  split_cval cv = Some (cv1, cv2) ->
  gcc sg cv1 (Vptr b ofs) \/ gcc sg cv2 (Vptr b ofs).
Proof.
  intros sc sg cv cv1 cv2 b ofs Hwf Hgam Hsp.
  simpl in *. eapply split_cval_cover; eassumption.
Qed.

(** Pointer difference under subdivision: when [a1] and [a2] evaluate to
    pointers [Vptr b1 o1] and [Vptr b2 o2] and [Cop.sem_sub] succeeds
    (same-block difference), subdivided evaluation soundly covers the result. *)
Theorem clight_subdiv_ptr_diff_sound :
  forall ge ax site a1 a2 ty st vars init_hyps subdivnb e le m cs b1 o1 b2 o2 v,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    Clight.eval_expr ge e le m a1 (Vptr b1 o1) ->
    Clight.eval_expr ge e le m a2 (Vptr b2 o2) ->
    Cop.sem_sub (genv_cenv ge) (Vptr b1 o1) (typeof a1) (Vptr b2 o2) (typeof a2) m = Some v ->
    v = Vundef \/
    gcc (sg_of_type ty)
      (clight_subdiv_eval ax site (Ebinop Osub a1 a2 ty) st vars init_hyps subdivnb).(sd_val) v.
Proof.
  intros ge ax site a1 a2 ty st vars init_hyps subdivnb e le m cs b1 o1 b2 o2 v
    Wax Wst Hctx Gst Winit Hv Hinit Hev1 Hev2 Hsem.
  eapply clight_subdiv_binop_sound; try eassumption.
Qed.

(** Pointer addition under subdivision: when [a1] evaluates to a pointer
    [Vptr b ofs] and [a2] to an integer with [Cop.sem_add] defined, subdivided
    evaluation soundly covers the resulting pointer. *)
Theorem clight_subdiv_ptr_add_sound :
  forall ge ax site a1 a2 ty st vars init_hyps subdivnb e le m cs b ofs v2 v,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    Clight.eval_expr ge e le m a1 (Vptr b ofs) ->
    Clight.eval_expr ge e le m a2 v2 ->
    Cop.sem_add (genv_cenv ge) (Vptr b ofs) (typeof a1) v2 (typeof a2) m = Some v ->
    v = Vundef \/
    gcc (sg_of_type ty)
      (clight_subdiv_eval ax site (Ebinop Oadd a1 a2 ty) st vars init_hyps subdivnb).(sd_val) v.
Proof.
  intros ge ax site a1 a2 ty st vars init_hyps subdivnb e le m cs b ofs v2 v
    Wax Wst Hctx Gst Winit Hv Hinit Hev1 Hev2 Hsem.
  eapply clight_subdiv_binop_sound; try eassumption.
Qed.

(** ========================================================================= *)
(** Section 5: Memory Load Progress under Subdivision                         *)
(** ========================================================================= *)

(** 32-bit memory load progress under subdivision: if every alarm returned by
    subdivided evaluation of [*a1] is [STTrue], then [*a1] evaluates in Clight. *)
Theorem clight_subdiv_no_alarm_progress_read_int32 :
  forall ge ax site a1 ty st vars init_hyps subdivnb e le m cs blk ofs,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    as_mem st <> MTop ->
    Forall (CvalTypes.wf_cval engine_sc) init_hyps ->
    Forall2 (var_conc_ok le) vars cs ->
    Forall2 CvalTypes.gamma_cval init_hyps cs ->
    Clight.eval_expr ge e le m a1 (Vptr blk ofs) ->
    Mem.valid_block m blk ->
    access_mode ty = By_value Mint32 ->
    (align_chunk Mint32 | Ptrofs.unsigned ofs) ->
    Ptrofs.unsigned ofs + size_chunk Mint32 <= Ptrofs.modulus ->
    only_true (clight_subdiv_eval ax site (Ederef a1 ty) st vars init_hyps subdivnb).(sd_alarms) = true ->
    exists v, Clight.eval_expr ge e le m (Ederef a1 ty) v.
Proof.
  intros ge ax site a1 ty st vars init_hyps subdivnb e le m cs blk ofs
    Wax Wst Hctx Gst Hnt Winit Hv Hinit Hev Hvb Hacc Hal Hno Hot.
  destruct (clight_subdiv_only_true_covering ax site (Ederef a1 ty) st vars
              init_hyps subdivnb cs Wax Wst Winit Hinit Hot)
    as [hyps [_ [Whyps [Hhyps Hot_cov]]]].
  eapply (ClightBridge.eval_expr_clight_no_alarm_progress_read_int32
            ge ax site (update_state_hyps st vars hyps) e le m a1 ty blk ofs);
    [ exact Wax
    | apply update_state_hyps_wf; assumption
    | exact Hctx
    | eapply update_state_hyps_sound; eassumption
    | destruct st; simpl in *; exact Hnt
    | exact Hev
    | exact Hvb
    | exact Hacc
    | exact Hal
    | exact Hno
    | exact Hot_cov ].
Qed.

(** ========================================================================= *)
(** Section 6: [reduce_by_enumeration] Soundness Against [Cop.bool_val]       *)
(** ========================================================================= *)

Lemma int_eq_zero_iff : forall (sg : bool) (n : int),
  Int.eq n Int.zero = true <-> (if sg then Int.signed n else Int.unsigned n) = 0.
Proof.
  intros sg n. split.
  - intros Heq. pose proof (Int.eq_spec n Int.zero) as Hs. rewrite Heq in Hs. subst n.
    destruct sg; reflexivity.
  - intros Hz.
    assert (Hn : n = Int.zero).
    { destruct sg.
      - rewrite <- (Int.repr_signed n), Hz. reflexivity.
      - rewrite <- (Int.repr_unsigned n), Hz. reflexivity. }
    subst n. apply Int.eq_true.
Qed.

Lemma int64_eq_zero_iff : forall (sg : bool) (n : int64),
  Int64.eq n Int64.zero = true <-> (if sg then Int64.signed n else Int64.unsigned n) = 0.
Proof.
  intros sg n. split.
  - intros Heq. pose proof (Int64.eq_spec n Int64.zero) as Hs. rewrite Heq in Hs. subst n.
    destruct sg; reflexivity.
  - intros Hz.
    assert (Hn : n = Int64.zero).
    { destruct sg.
      - rewrite <- (Int64.repr_signed n), Hz. reflexivity.
      - rewrite <- (Int64.repr_unsigned n), Hz. reflexivity. }
    subst n. apply Int64.eq_true.
Qed.

Local Transparent Float.zero Float32.zero.

Lemma float_cmp_eq_zero_iff : forall (f : float),
  Float.cmp Ceq f Float.zero = true <->
  (Binary.B2BSN 53 1024 f = FvalFloat.flt_pos_zero 53 1024 \/
   Binary.B2BSN 53 1024 f = FvalFloat.flt_neg_zero 53 1024).
Proof.
  intros f.
  rewrite FvalCompCertBridge.Float_cmp_B2BSN.
  destruct f as [s | s | s pl Hpl | s m e Hme];
    unfold FvalFloat.flt_rel_eval, FvalFloat.flt_ieee_compare, Float.zero; simpl.
  - destruct s; [split; [intros _; right; reflexivity | intros _; reflexivity]
                | split; [intros _; left; reflexivity | intros _; reflexivity]].
  - destruct s; (split; [discriminate | intros [H | H]; discriminate H]).
  - split; [discriminate | intros [H | H]; discriminate H].
  - destruct s; (split; [discriminate | intros [H | H]; discriminate H]).
Qed.

Lemma float32_cmp_eq_zero_iff : forall (f : float32),
  Float32.cmp Ceq f Float32.zero = true <->
  (Binary.B2BSN 24 128 f = FvalFloat.flt_pos_zero 24 128 \/
   Binary.B2BSN 24 128 f = FvalFloat.flt_neg_zero 24 128).
Proof.
  intros f.
  rewrite FvalCompCertBridge.Float32_cmp_B2BSN.
  destruct f as [s | s | s pl Hpl | s m e Hme];
    unfold FvalFloat.flt_rel_eval, FvalFloat.flt_ieee_compare, Float32.zero; simpl.
  - destruct s; [split; [intros _; right; reflexivity | intros _; reflexivity]
                | split; [intros _; left; reflexivity | intros _; reflexivity]].
  - destruct s; (split; [discriminate | intros [H | H]; discriminate H]).
  - split; [discriminate | intros [H | H]; discriminate H].
  - destruct s; (split; [discriminate | intros [H | H]; discriminate H]).
Qed.

(** Soundness of [SubdivEval.cond_may_hold_cval] against CompCert [Cop.bool_val]
    across ALL CompCert types (32-bit/64-bit ints, binary32/binary64 floats
    including [-0.0]/[+0.0]/[+/-inf]/[NaN], and pointers). *)
Theorem cond_may_hold_bool_val_sound : forall sc cv v ty m b,
  CvalTypes.wf_cval sc cv ->
  gcc (sg_of_type ty) cv v ->
  Cop.bool_val v ty m = Some b ->
  cond_may_hold_cval b cv = true.
Proof.
  intros sc cv v ty m b Wcv Hgam Hbv.
  unfold Cop.bool_val in Hbv.
  destruct (Cop.classify_bool ty); [| | | | discriminate Hbv].
  - (* bool_case_i *)
    destruct v as [| i | | | | blk ofs]; try discriminate Hbv.
    inversion Hbv; subst b.
    destruct (Int.eq i Int.zero) eqn:Ez; simpl.
    + apply (proj1 (int_eq_zero_iff (sg_of_type ty) i)) in Ez.
      simpl in Hgam. rewrite Ez in Hgam.
      eapply cv_contains_zero_sound_int; eassumption.
    + assert (Hnz : (if sg_of_type ty then Int.signed i else Int.unsigned i) <> 0).
      { intro H0. apply (proj2 (int_eq_zero_iff (sg_of_type ty) i)) in H0. congruence. }
      eapply cv_contains_non_zero_sound_int; eassumption.
  - (* bool_case_l *)
    destruct v as [| | l | | | blk ofs]; try discriminate Hbv.
    + inversion Hbv; subst b.
      destruct (Int64.eq l Int64.zero) eqn:Ez; simpl.
      * apply (proj1 (int64_eq_zero_iff (sg_of_type ty) l)) in Ez.
        simpl in Hgam. rewrite Ez in Hgam.
        eapply cv_contains_zero_sound_int; eassumption.
      * assert (Hnz : (if sg_of_type ty then Int64.signed l else Int64.unsigned l) <> 0).
        { intro H0. apply (proj2 (int64_eq_zero_iff (sg_of_type ty) l)) in H0. congruence. }
        eapply cv_contains_non_zero_sound_int; eassumption.
    + destruct (Mem.weak_valid_pointer m blk (Ptrofs.unsigned ofs)); [| discriminate Hbv].
      inversion Hbv; subst b. simpl in Hgam.
      eapply cv_contains_non_zero_sound_ptr; eassumption.
  - (* bool_case_f *)
    destruct v as [| | | f | |]; try discriminate Hbv.
    inversion Hbv; subst b.
    destruct (Float.cmp Ceq f Float.zero) eqn:Ez; simpl.
    + apply (proj1 (float_cmp_eq_zero_iff f)) in Ez.
      eapply cv_contains_zero_sound_f64; eassumption.
    + assert (Hnp : Binary.B2BSN 53 1024 f <> FvalFloat.flt_pos_zero 53 1024).
      { intro E. pose proof (proj2 (float_cmp_eq_zero_iff f) (or_introl E)). congruence. }
      assert (Hnn : Binary.B2BSN 53 1024 f <> FvalFloat.flt_neg_zero 53 1024).
      { intro E. pose proof (proj2 (float_cmp_eq_zero_iff f) (or_intror E)). congruence. }
      eapply cv_contains_non_zero_sound_f64; eassumption.
  - (* bool_case_s *)
    destruct v as [| | | | f |]; try discriminate Hbv.
    inversion Hbv; subst b.
    destruct (Float32.cmp Ceq f Float32.zero) eqn:Ez; simpl.
    + apply (proj1 (float32_cmp_eq_zero_iff f)) in Ez.
      eapply cv_contains_zero_sound_f32; eassumption.
    + assert (Hnp : Binary.B2BSN 24 128 f <> FvalFloat.flt_pos_zero 24 128).
      { intro E. pose proof (proj2 (float32_cmp_eq_zero_iff f) (or_introl E)). congruence. }
      assert (Hnn : Binary.B2BSN 24 128 f <> FvalFloat.flt_neg_zero 24 128).
      { intro E. pose proof (proj2 (float32_cmp_eq_zero_iff f) (or_intror E)). congruence. }
      eapply cv_contains_non_zero_sound_f32; eassumption.
Qed.

Lemma bool_val_not_undef : forall v ty m b,
  Cop.bool_val v ty m = Some b -> v <> Vundef.
Proof.
  intros v ty m b H ->.
  unfold Cop.bool_val in H.
  destruct (Cop.classify_bool ty); discriminate H.
Qed.

(** Clight-level [reduce_by_enumeration]: narrows temporary [(id, sg)] with
    initial abstract value [cv_id] by enumerating up to [upto] and filtering
    with [cond_may_hold_cval b] on the Clight evaluation of guard [cond]. *)
Definition clight_reduce_by_enumeration
  (ax : actx) (site : Z) (cond : Clight.expr) (b : bool)
  (st : abs_state) (id : positive) (sg : bool) (upto : nat)
  (cv_id : CvalTypes.cval) : CvalTypes.cval :=
  reduce_by_enumeration engine_sc upto
    (fun sv => cond_may_hold_cval b (fst (ev_expr gops ax site cond (set_temp_state st id sg sv))))
    cv_id.

Theorem clight_reduce_by_enumeration_wf :
  forall ax site cond b st id sg upto cv_id,
    wf_state ax st ->
    CvalTypes.wf_cval engine_sc cv_id ->
    CvalTypes.wf_cval engine_sc
      (clight_reduce_by_enumeration ax site cond b st id sg upto cv_id) /\
    wf_state ax
      (set_temp_state st id sg
         (clight_reduce_by_enumeration ax site cond b st id sg upto cv_id)).
Proof.
  intros ax site cond b st id sg upto cv_id Wst Wcv.
  assert (Wred : CvalTypes.wf_cval engine_sc
                   (clight_reduce_by_enumeration ax site cond b st id sg upto cv_id)).
  { unfold clight_reduce_by_enumeration.
    apply reduce_by_enumeration_wf; [exact engine_sc_ge_1 | exact Wcv]. }
  split; [exact Wred | apply set_temp_state_wf; assumption].
Qed.

(** End-to-end soundness of [reduce_by_enumeration] against [Clight.eval_expr]
    and [Cop.bool_val]: never drops any concrete state satisfying the guard. *)
Theorem clight_reduce_by_enumeration_sound :
  forall ge ax site cond b st id sg upto cv_id e le m v_id v_cond,
    wf_actx ax ->
    wf_state ax st ->
    ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    CvalTypes.wf_cval engine_sc cv_id ->
    le ! id = Some v_id ->
    gcc sg cv_id v_id ->
    Clight.eval_expr ge e le m cond v_cond ->
    Cop.bool_val v_cond (typeof cond) m = Some b ->
    gcc sg (clight_reduce_by_enumeration ax site cond b st id sg upto cv_id) v_id /\
    gamma_state ax
      (set_temp_state st id sg
         (clight_reduce_by_enumeration ax site cond b st id sg upto cv_id))
      (mk_conc e le m).
Proof.
  intros ge ax site cond b st id sg upto cv_id e le m v_id v_cond
    Wax Wst Hctx Gst Wcv Hle Hgid Hev Hbv.
  destruct (proj1 (gamma_cc_val_iff_conc sg cv_id v_id) Hgid) as [c_id [Hcid Hgam_id]].
  assert (Hok : var_conc_ok le (id, sg) c_id).
  { intros v Hv. simpl in Hv. rewrite Hle in Hv. inversion Hv; subst. exact Hcid. }
  assert (Hred : CvalTypes.gamma_cval
                   (clight_reduce_by_enumeration ax site cond b st id sg upto cv_id) c_id).
  { unfold clight_reduce_by_enumeration.
    eapply reduce_by_enumeration_sound;
      [exact engine_sc_ge_1 | exact Wcv | exact Hgam_id |].
    intros sv Wsv Hsv.
    destruct (TransferStmt.ts_guard_ops_sound eops EvalExprs.engine_eval_ops_sound) as [Hes _].
    destruct (Hes ge ax site (set_temp_state st id sg sv) e le m cond v_cond
                Wax (set_temp_state_wf ax st id sg sv Wst Wsv) Hctx
                (set_temp_state_sound ax st id sg sv c_id e le m Wst Gst Hok Hsv)
                Hev) as (Wres & _ & [Hu | Hgres]).
    - exfalso. exact (bool_val_not_undef v_cond (typeof cond) m b Hbv Hu).
    - eapply cond_may_hold_bool_val_sound; eassumption. }
  split.
  - apply (proj2 (gamma_cc_val_of_conc sg _ v_id c_id Hcid)). exact Hred.
  - eapply set_temp_state_sound; eassumption.
Qed.
