(** * EngineTypes: frozen foundation of [Engine_core].

    Shared types, well-formedness predicates and concretizations for the
    capstone stage: Frama-C 34.0~beta's Eva abstract interpreter core
    ([Alarmset], expression and lvalue evaluation with backward reduction,
    [Cvalue_transfer] statement semantics and the widening/narrowing
    fixpoint engine), stated directly against upstream CompCert 3.18
    [Clight] / [ClightBigstep] (zero manual Clight mirrors).

    The layer composes on the verified sibling theories:
    - [CvalueVerified]: abstract values [CvalTypes.cval] for temporaries and
      expression results, and the CompCert value concretization
      [CvalCompCertBridge.gamma_cc_val];
    - [ModelVerified]: the abstract memory [ModelTypes.model], locations
      [ModelTypes.location] and the CompCert memory correspondence
      [ModelCompCertBridge.match_cstate] / [match_env].

    Conventions frozen here (every other file of the theory relies on them):
    - a CompCert block [blk] is the base identifier [Z.pos blk] (the
      convention of [ModelCompCertBridge]); [engine_bm] is the matching
      [CvalCompCertBridge.block_map];
    - an abstract value is read at a C type: [Vint]/[Vlong] are interpreted
      signed exactly when [sg_of_type] of that type is [true];
    - bit offsets are [8 * byte offset]; the memory is little- or big-endian
      as CompCert's [Archi] says ([cc_le]);
    - every type is non-dependent, so extraction produces no [Obj.magic].

    Only [Require] (never [Import]) [CvalTypes]: its [cval] clashes with
    [VOrUninit.cval] imported through [ModelTypes]. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From OffsetmapVerified Require Import OffsetmapCompCertBridge.
From CvalueVerified Require CvalTypes CvalApi CvalCompCertBridge.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require ModelCompCertBridge.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Alarms ([Alarms.t]) and alarm sets ([Alarmset.t])              *)
(** ========================================================================= *)

Inductive alarm_kind : Type :=
| AKDivisionByZero
| AKSignedOverflow
| AKShift
| AKIndexOutOfBound
| AKMemoryAccess
| AKInitialization
| AKDangling
| AKFloatToInt
| AKIsNanOrInfinite
| AKPointerComparison.

Definition alarm_kind_index (k : alarm_kind) : Z :=
  match k with
  | AKDivisionByZero => 0
  | AKSignedOverflow => 1
  | AKShift => 2
  | AKIndexOutOfBound => 3
  | AKMemoryAccess => 4
  | AKInitialization => 5
  | AKDangling => 6
  | AKFloatToInt => 7
  | AKIsNanOrInfinite => 8
  | AKPointerComparison => 9
  end.

(** An alarm is a kind at a site (a non-negative program-point number chosen
    by the analyzer).  Alarm maps are keyed by [alarm_key], so the sorted
    association maps of [ModelTypes] ([am_find], [am_add], [am_merge], ...)
    apply directly. *)
Definition alarm_key (k : alarm_kind) (site : Z) : Z :=
  site * 16 + alarm_kind_index k.

(** [Alarmset.status] = [Abstract_interp.truth]: [STTrue] means the guarded
    assertion always holds (no alarm), [STFalse] that it never holds,
    [STUnknown] that it may fail. *)
Inductive alarm_status : Type :=
| STTrue
| STFalse
| STUnknown.

(** [ASJust m]: the alarms of [m], every other alarm has status [STTrue];
    [ASAllBut m]: every alarm not in [m] has status [STUnknown]. *)
Inductive alarmset : Type :=
| ASJust (m : list (Z * alarm_status))
| ASAllBut (m : list (Z * alarm_status)).

Definition as_get (a : alarmset) : list (Z * alarm_status) :=
  match a with
  | ASJust m | ASAllBut m => m
  end.

Definition as_default (a : alarmset) : alarm_status :=
  match a with
  | ASJust _ => STTrue
  | ASAllBut _ => STUnknown
  end.

Definition as_find (key : Z) (a : alarmset) : alarm_status :=
  match am_find key (as_get a) with
  | Some s => s
  | None => as_default a
  end.

(** Canonical form: sorted keys, and no binding equal to the default. *)
Definition wf_alarmset (a : alarmset) : Prop :=
  sorted_keys (as_get a) /\
  Forall (fun kv => snd kv <> as_default a) (as_get a).

(** Concrete meaning of alarms: an interpretation says, for each alarm key,
    whether the guarded assertion holds in the concrete execution at hand. *)
Definition alarm_interp : Type := Z -> Prop.

Definition status_holds (s : alarm_status) (P : Prop) : Prop :=
  match s with
  | STTrue => P
  | STFalse => ~ P
  | STUnknown => True
  end.

Definition as_holds (I : alarm_interp) (a : alarmset) : Prop :=
  forall key, status_holds (as_find key a) (I key).

(** ========================================================================= *)
(** Section 2: Abstract states                                                *)
(** ========================================================================= *)

(** Abstract value of a temporary: a [cval] and the signedness at which
    [Vint]/[Vlong] contents are read (Clight temporaries are untyped). *)
Record tval : Type := mk_tval {
  tv_signed : bool;
  tv_val : CvalTypes.cval
}.

(** Sorted map from temporaries ([Z.pos id]) to abstract values.  An unbound
    temporary is unconstrained (it may hold [Vundef]). *)
Definition temp_map : Type := list (Z * tval).

Inductive abs_state : Type :=
| ASBottom
| ASState (tm : temp_map) (mem : model) (al : alarmset).

Definition as_temps (st : abs_state) : temp_map :=
  match st with
  | ASBottom => []
  | ASState tm _ _ => tm
  end.

Definition as_mem (st : abs_state) : model :=
  match st with
  | ASBottom => MBottom
  | ASState _ mem _ => mem
  end.

Definition as_alarms (st : abs_state) : alarmset :=
  match st with
  | ASBottom => ASJust []
  | ASState _ _ al => al
  end.

(** The top state: no information on temporaries or memory, every alarm
    possible.  It concretizes to every concrete state (see
    [gamma_state_top]). *)
Definition abs_top : abs_state := ASState [] MTop (ASAllBut []).

(** Abstract outcome of a statement: one state per Clight outcome
    ([Out_normal], [Out_break], [Out_continue], [Out_return]), plus the
    alarms accumulated by the whole statement (kept even when every
    channel is [ASBottom]). *)
Record abs_out : Type := mk_abs_out {
  ao_normal : abs_state;
  ao_break : abs_state;
  ao_continue : abs_state;
  ao_return : abs_state;
  ao_alarms : alarmset
}.

(** Analysis context: base environment of the memory model, static map
    from variable identifiers ([Z.pos id]) to their base, and the
    composite environment for [sizeof] / field offsets. *)
Record actx : Type := mk_actx {
  ax_menv : model_env;
  ax_vars : list (Z * base_id);
  ax_cenv : composite_env
}.

(** ========================================================================= *)
(** Section 3: Concrete Clight states and concretizations                     *)
(** ========================================================================= *)

Record conc_state : Type := mk_conc {
  cc_env : Clight.env;
  cc_temps : Clight.temp_env;
  cc_mem : Mem.mem
}.

Definition engine_bm : CvalCompCertBridge.block_map := fun blk => Z.pos blk.

Definition engine_sc : Z := CvalApi.sc_default.

Definition sg_of_type (ty : type) : bool :=
  match ty with
  | Tint _ Signed _ => true
  | Tlong Signed _ => true
  | _ => false
  end.

(** Abstract value read at signedness [sg].  [Vundef] (the content of an
    uninitialized temporary or memory cell, which Clight can read and copy
    without getting stuck) belongs to the concretization of every abstract
    value; every defined value is constrained by
    [CvalCompCertBridge.gamma_cc_val]. *)
Definition gamma_val (sg : bool) (cv : CvalTypes.cval) (v : val) : Prop :=
  v = Vundef \/ CvalCompCertBridge.gamma_cc_val engine_bm sg cv v.

(** Abstract value read at C type [ty]. *)
Definition gamma_val_ty (ty : type) (cv : CvalTypes.cval) (v : val) : Prop :=
  gamma_val (sg_of_type ty) cv v.

(** A bound temporary holds a defined value: [Sset] binds a temporary only
    when the assigned value is surely not [Vundef] (see
    [ev_expr_defined]), and unbinds it otherwise. *)
Definition gamma_tval (tv : tval) (v : val) : Prop :=
  CvalCompCertBridge.gamma_cc_val engine_bm (tv_signed tv) (tv_val tv) v.

Definition gamma_temps (tm : temp_map) (le : Clight.temp_env) : Prop :=
  forall id tv v,
    am_find (Z.pos id) tm = Some tv -> le ! id = Some v -> gamma_tval tv v.

(** Every valid CompCert block is a live base. *)
Definition live_all (M : Mem.mem) (cs : cstate) : Prop :=
  forall b, 0 < b -> Mem.valid_block M (Z.to_pos b) -> cs_live cs b = true.

(** Abstract memory vs CompCert memory.  [MTop] describes every memory
    (including memories that do not match the base environment, e.g. after
    an external call). *)
Definition gamma_mem (menv : model_env) (st : model) (M : Mem.mem) : Prop :=
  match st with
  | MTop => True
  | _ =>
      exists cs,
        ModelCompCertBridge.match_cstate M cs /\
        ModelCompCertBridge.match_env menv M cs /\
        live_all M cs /\
        gamma_model menv cc_le st cs
  end.

Definition gamma_state (ax : actx) (st : abs_state) (c : conc_state) : Prop :=
  match st with
  | ASBottom => False
  | ASState tm mem _ =>
      gamma_temps tm (cc_temps c) /\ gamma_mem (ax_menv ax) mem (cc_mem c)
  end.

(** The static context agrees with the concrete environments: a variable
    bound in [ax_vars] denotes the block of that base, and composites are
    those of the program. *)
Definition ctx_ok (ge : Clight.genv) (ax : actx) (e : Clight.env) : Prop :=
  ax_cenv ax = genv_cenv ge /\
  forall id b l,
    am_find (Z.pos id) (ax_vars ax) = Some b ->
    ((exists ty, e ! id = Some (l, ty)) \/
     (e ! id = None /\ Genv.find_symbol ge id = Some l)) ->
    b = Z.pos l.

Definition wf_tval (tv : tval) : Prop := CvalTypes.wf_cval engine_sc (tv_val tv).

Definition wf_temps (tm : temp_map) : Prop :=
  sorted_keys tm /\ Forall (fun kv => 0 < fst kv /\ wf_tval (snd kv)) tm.

Definition wf_actx (ax : actx) : Prop :=
  wf_env (ax_menv ax) /\
  sorted_keys (ax_vars ax) /\
  Forall (fun kv => 0 < fst kv /\ 0 < snd kv) (ax_vars ax).

Definition wf_state (ax : actx) (st : abs_state) : Prop :=
  match st with
  | ASBottom => True
  | ASState tm mem al =>
      wf_temps tm /\ wf_model (ax_menv ax) mem /\ wf_alarmset al
  end.

Definition wf_out (ax : actx) (o : abs_out) : Prop :=
  wf_state ax (ao_normal o) /\ wf_state ax (ao_break o) /\
  wf_state ax (ao_continue o) /\ wf_state ax (ao_return o) /\
  wf_alarmset (ao_alarms o).

(** The channel of [o] selected by a [ClightBigstep] outcome. *)
Definition out_channel (o : abs_out) (out : ClightBigstep.outcome) : abs_state :=
  match out with
  | Out_normal => ao_normal o
  | Out_break => ao_break o
  | Out_continue => ao_continue o
  | Out_return _ => ao_return o
  end.

Definition gamma_out (ax : actx) (o : abs_out) (out : ClightBigstep.outcome)
  (c : conc_state) : Prop :=
  gamma_state ax (out_channel o out) c.

(** ========================================================================= *)
(** Section 4: Evaluator interface                                            *)
(** ========================================================================= *)

(** The statement engine ([TransferStmt]) is generic over this record; the
    instance and its soundness are provided by [EvalExprs].  The [Z]
    argument is the alarm site of the enclosing statement. *)
Record eval_ops : Type := mk_eval_ops {
  ev_expr : actx -> Z -> Clight.expr -> abs_state -> CvalTypes.cval * alarmset;
  ev_lvalue : actx -> Z -> Clight.expr -> abs_state -> location * alarmset;
  ev_cast : actx -> Z -> type -> type -> CvalTypes.cval -> CvalTypes.cval * alarmset;
  ev_reduce : actx -> bool -> Clight.expr -> abs_state -> abs_state
}.

(** Soundness of the evaluator against upstream [Clight.eval_expr] /
    [Clight.eval_lvalue] / [Cop.sem_cast] / [Cop.bool_val]. *)
Definition ev_expr_sound (ops : eval_ops) : Prop :=
  forall ge ax site st e le m a v,
    wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Clight.eval_expr ge e le m a v ->
    CvalTypes.wf_cval engine_sc (fst (ev_expr ops ax site a st)) /\
    wf_alarmset (snd (ev_expr ops ax site a st)) /\
    gamma_val_ty (typeof a) (fst (ev_expr ops ax site a st)) v.

Definition ev_lvalue_sound (ops : eval_ops) : Prop :=
  forall ge ax site st e le m a blk ofs bf,
    wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Clight.eval_lvalue ge e le m a blk ofs bf ->
    wf_loc (fst (ev_lvalue ops ax site a st)) /\
    wf_alarmset (snd (ev_lvalue ops ax site a st)) /\
    gamma_loc (fst (ev_lvalue ops ax site a st)) (Z.pos blk) (8 * Ptrofs.unsigned ofs).

Definition ev_cast_sound (ops : eval_ops) : Prop :=
  forall ax site t1 t2 cv v v' m,
    wf_actx ax -> CvalTypes.wf_cval engine_sc cv ->
    gamma_val_ty t1 cv v ->
    Cop.sem_cast v t1 t2 m = Some v' ->
    CvalTypes.wf_cval engine_sc (fst (ev_cast ops ax site t1 t2 cv)) /\
    wf_alarmset (snd (ev_cast ops ax site t1 t2 cv)) /\
    gamma_val_ty t2 (fst (ev_cast ops ax site t1 t2 cv)) v'.

Definition ev_reduce_sound (ops : eval_ops) : Prop :=
  forall ge ax st e le m a v b,
    wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Clight.eval_expr ge e le m a v ->
    Cop.bool_val v (typeof a) m = Some b ->
    wf_state ax (ev_reduce ops ax b a st) /\
    gamma_state ax (ev_reduce ops ax b a st) (mk_conc e le m).

(** Definedness: when the [AKInitialization] alarm of the site is [STTrue]
    in the alarms returned for an expression, its value is not [Vundef]. *)
Definition ev_expr_defined (ops : eval_ops) : Prop :=
  forall ge ax site st e le m a v,
    wf_actx ax -> wf_state ax st -> ctx_ok ge ax e ->
    gamma_state ax st (mk_conc e le m) ->
    Clight.eval_expr ge e le m a v ->
    as_find (alarm_key AKInitialization site) (snd (ev_expr ops ax site a st)) = STTrue ->
    v <> Vundef.

Definition eval_ops_sound (ops : eval_ops) : Prop :=
  ev_expr_sound ops /\ ev_lvalue_sound ops /\ ev_cast_sound ops /\
  ev_reduce_sound ops /\ ev_expr_defined ops.

(** ========================================================================= *)
(** Section 5: Basic facts                                                    *)
(** ========================================================================= *)

Lemma engine_bm_wf : CvalCompCertBridge.wf_block_map engine_bm.
Proof.
  split.
  - intros b. unfold engine_bm. lia.
  - intros b1 b2 H. unfold engine_bm in H. congruence.
Qed.

Lemma engine_bm_to_pos : forall blk, Z.to_pos (engine_bm blk) = blk.
Proof. intros blk. reflexivity. Qed.

Lemma gamma_state_bottom : forall ax c, ~ gamma_state ax ASBottom c.
Proof. intros ax c H. exact H. Qed.

Lemma gamma_state_top : forall ax c, gamma_state ax abs_top c.
Proof.
  intros ax c. split.
  - intros id tv v H. discriminate H.
  - exact I.
Qed.

Lemma wf_alarmset_none : wf_alarmset (ASJust []).
Proof. split; [exact I | constructor]. Qed.

Lemma wf_alarmset_all : wf_alarmset (ASAllBut []).
Proof. split; [exact I | constructor]. Qed.

Lemma wf_state_top : forall ax, wf_state ax abs_top.
Proof.
  intros ax. split; [| split].
  - split; [exact I | constructor].
  - exact I.
  - exact wf_alarmset_all.
Qed.

Lemma as_holds_all : forall I, as_holds I (ASAllBut []).
Proof. intros I key. exact Logic.I. Qed.

Lemma alarm_key_inj : forall k1 s1 k2 s2,
  alarm_key k1 s1 = alarm_key k2 s2 -> k1 = k2 /\ s1 = s2.
Proof.
  intros k1 s1 k2 s2 H. unfold alarm_key in H.
  assert (H1 : 0 <= alarm_kind_index k1 < 16) by (destruct k1; simpl; lia).
  assert (H2 : 0 <= alarm_kind_index k2 < 16) by (destruct k2; simpl; lia).
  assert (Hs : s1 = s2) by lia.
  split; [| exact Hs].
  subst s2. assert (Hk : alarm_kind_index k1 = alarm_kind_index k2) by lia.
  destruct k1, k2; simpl in Hk; try reflexivity; discriminate Hk.
Qed.
