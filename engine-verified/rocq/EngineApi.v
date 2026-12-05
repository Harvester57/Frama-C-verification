(** * EngineApi: non-dependent extraction API of the verified Eva engine core

    This file is the [ENGINE_CORE] extraction surface of [EngineVerified]:

    - a self-contained mini-AST ([mini_type], [mini_expr], [mini_stmt]) with
      total translations to upstream CompCert Clight ([mini_type_to_clight],
      [mini_expr_to_clight], [mini_stmt_to_clight]); [while], [do] and [for]
      are exactly CompCert's [Swhile], [Sdowhile] and [Sfor];
    - the analysis context as plain data ([api_var], [api_config]) and its
      translation to [actx] ([api_actx], well-formed for every input);
    - initial states as plain data ([api_temp], [api_cell]);
    - the [api_*] functions: statement analysis, the fixpoint solver, the
      state lattice, expression evaluation, alarm sets and query helpers;
    - [Theorem]s re-exporting the soundness results of [TransferStmt] and
      [AlarmsetSpec] on that surface.

    The statement and expression functions are generic over the evaluator
    record [eval_ops] of [EngineTypes]; their theorems take the ordinary
    premise [eval_ops_sound ops].  Every statement- and expression-level
    function first sanitizes its input state ([api_sanitize]: a state
    rejected by the boolean well-formedness check is replaced by [abs_top]),
    so those theorems have no well-formedness premise.

    Every type of this file is non-dependent.  The composite environment
    of [api_actx] is empty: struct types translate to [Tstruct], but field
    accesses are then outside the precise fragment of the engine. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers Floats.
From compcert.common Require Import AST Values Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From OffsetmapVerified Require Import BitVal TrOffset VOrUninit OffsetmapCompCertBridge.
From IvalVerified Require IvalSpec.
From CvalueVerified Require CvalTypes CvalApi CvalSpec CvalOffsetmapBridge.
From ModelVerified Require Import ModelTypes LmapModel.
From EngineVerified Require Import EngineTypes TransferStmt.
From EngineVerified Require AlarmsetSpec.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Mini-AST and its translation to Clight                         *)
(** ========================================================================= *)

Inductive mini_type : Type :=
| MI8
| MU8
| MI16
| MU16
| MI32
| MU32
| MI64
| MU64
| MF32
| MF64
| MPtr (elt : mini_type)
| MArray (elt : mini_type) (n : Z)
| MStruct (id : Z).

Fixpoint mini_type_to_clight (t : mini_type) : type :=
  match t with
  | MI8 => Tint I8 Signed noattr
  | MU8 => Tint I8 Unsigned noattr
  | MI16 => Tint I16 Signed noattr
  | MU16 => Tint I16 Unsigned noattr
  | MI32 => Tint I32 Signed noattr
  | MU32 => Tint I32 Unsigned noattr
  | MI64 => Tlong Signed noattr
  | MU64 => Tlong Unsigned noattr
  | MF32 => Tfloat F32 noattr
  | MF64 => Tfloat F64 noattr
  | MPtr elt => Tpointer (mini_type_to_clight elt) noattr
  | MArray elt n => Tarray (mini_type_to_clight elt) n noattr
  | MStruct id => Tstruct (Z.to_pos id) noattr
  end.

Inductive mini_unop : Type :=
| MUnotbool
| MUnotint
| MUneg
| MUabsfloat.

Definition mini_unop_to_clight (op : mini_unop) : Cop.unary_operation :=
  match op with
  | MUnotbool => Cop.Onotbool
  | MUnotint => Cop.Onotint
  | MUneg => Cop.Oneg
  | MUabsfloat => Cop.Oabsfloat
  end.

Inductive mini_binop : Type :=
| MBadd
| MBsub
| MBmul
| MBdiv
| MBmod
| MBand
| MBor
| MBxor
| MBshl
| MBshr
| MBeq
| MBne
| MBlt
| MBgt
| MBle
| MBge.

Definition mini_binop_to_clight (op : mini_binop) : Cop.binary_operation :=
  match op with
  | MBadd => Cop.Oadd
  | MBsub => Cop.Osub
  | MBmul => Cop.Omul
  | MBdiv => Cop.Odiv
  | MBmod => Cop.Omod
  | MBand => Cop.Oand
  | MBor => Cop.Oor
  | MBxor => Cop.Oxor
  | MBshl => Cop.Oshl
  | MBshr => Cop.Oshr
  | MBeq => Cop.Oeq
  | MBne => Cop.One
  | MBlt => Cop.Olt
  | MBgt => Cop.Ogt
  | MBle => Cop.Ole
  | MBge => Cop.Oge
  end.

(** Expressions.  [MEint n ty] is the integer constant [n] at an integer
    type [ty] ([int] when [ty] is not an integer type).  [MEfloat bits ty]
    is the floating-point constant of IEEE-754 bit pattern [bits]: a
    [float] when [ty] is [MF32], a [double] otherwise.  [MEindex a i ty] is
    the array access [a[i]] of element type [ty], translated as pointer
    arithmetic followed by a dereference. *)
Inductive mini_expr : Type :=
| MEint (n : Z) (ty : mini_type)
| MEfloat (bits : Z) (ty : mini_type)
| MEtemp (id : Z) (ty : mini_type)
| MEvar (id : Z) (ty : mini_type)
| MEderef (a : mini_expr) (ty : mini_type)
| MEaddrof (a : mini_expr) (ty : mini_type)
| MEfield (a : mini_expr) (f : Z) (ty : mini_type)
| MEunop (op : mini_unop) (a : mini_expr) (ty : mini_type)
| MEbinop (op : mini_binop) (a1 a2 : mini_expr) (ty : mini_type)
| MEcast (a : mini_expr) (ty : mini_type)
| MEindex (a i : mini_expr) (ty : mini_type).

Definition mini_const_int (n : Z) (ty : mini_type) : expr :=
  match ty with
  | MI64 | MU64 => Econst_long (Int64.repr n) (mini_type_to_clight ty)
  | MI8 | MU8 | MI16 | MU16 | MI32 | MU32 =>
      Econst_int (Int.repr n) (mini_type_to_clight ty)
  | _ => Econst_int (Int.repr n) (Tint I32 Signed noattr)
  end.

Definition mini_const_float (bits : Z) (ty : mini_type) : expr :=
  match ty with
  | MF32 => Econst_single (Float32.of_bits (Int.repr bits)) (Tfloat F32 noattr)
  | _ => Econst_float (Float.of_bits (Int64.repr bits)) (Tfloat F64 noattr)
  end.

Fixpoint mini_expr_to_clight (a : mini_expr) : expr :=
  match a with
  | MEint n ty => mini_const_int n ty
  | MEfloat bits ty => mini_const_float bits ty
  | MEtemp id ty => Etempvar (Z.to_pos id) (mini_type_to_clight ty)
  | MEvar id ty => Evar (Z.to_pos id) (mini_type_to_clight ty)
  | MEderef a1 ty => Ederef (mini_expr_to_clight a1) (mini_type_to_clight ty)
  | MEaddrof a1 ty => Eaddrof (mini_expr_to_clight a1) (mini_type_to_clight ty)
  | MEfield a1 f ty =>
      Efield (mini_expr_to_clight a1) (Z.to_pos f) (mini_type_to_clight ty)
  | MEunop op a1 ty =>
      Eunop (mini_unop_to_clight op) (mini_expr_to_clight a1) (mini_type_to_clight ty)
  | MEbinop op a1 a2 ty =>
      Ebinop (mini_binop_to_clight op) (mini_expr_to_clight a1)
        (mini_expr_to_clight a2) (mini_type_to_clight ty)
  | MEcast a1 ty => Ecast (mini_expr_to_clight a1) (mini_type_to_clight ty)
  | MEindex a1 i ty =>
      Ederef
        (Ebinop Cop.Oadd (mini_expr_to_clight a1) (mini_expr_to_clight i)
           (Tpointer (mini_type_to_clight ty) noattr))
        (mini_type_to_clight ty)
  end.

(** Statements.  [MSfor init cond body incr] is CompCert's
    [Sfor init cond body incr]. *)
Inductive mini_stmt : Type :=
| MSskip
| MSassign (a1 a2 : mini_expr)
| MSset (id : Z) (a : mini_expr)
| MSseq (s1 s2 : mini_stmt)
| MSif (a : mini_expr) (s1 s2 : mini_stmt)
| MSloop (s1 s2 : mini_stmt)
| MSwhile (a : mini_expr) (s : mini_stmt)
| MSdowhile (a : mini_expr) (s : mini_stmt)
| MSfor (init : mini_stmt) (a : mini_expr) (body incr : mini_stmt)
| MSbreak
| MScontinue
| MSreturn (a : option mini_expr).

Fixpoint mini_stmt_to_clight (s : mini_stmt) : statement :=
  match s with
  | MSskip => Sskip
  | MSassign a1 a2 => Sassign (mini_expr_to_clight a1) (mini_expr_to_clight a2)
  | MSset id a => Sset (Z.to_pos id) (mini_expr_to_clight a)
  | MSseq s1 s2 => Ssequence (mini_stmt_to_clight s1) (mini_stmt_to_clight s2)
  | MSif a s1 s2 =>
      Sifthenelse (mini_expr_to_clight a) (mini_stmt_to_clight s1)
        (mini_stmt_to_clight s2)
  | MSloop s1 s2 => Sloop (mini_stmt_to_clight s1) (mini_stmt_to_clight s2)
  | MSwhile a s1 => Swhile (mini_expr_to_clight a) (mini_stmt_to_clight s1)
  | MSdowhile a s1 => Sdowhile (mini_stmt_to_clight s1) (mini_expr_to_clight a)
  | MSfor init a body incr =>
      Sfor (mini_stmt_to_clight init) (mini_expr_to_clight a)
        (mini_stmt_to_clight body) (mini_stmt_to_clight incr)
  | MSbreak => Sbreak
  | MScontinue => Scontinue
  | MSreturn None => Sreturn None
  | MSreturn (Some a) => Sreturn (Some (mini_expr_to_clight a))
  end.

(** ========================================================================= *)
(** Section 2: Analysis context and initial states as plain data              *)
(** ========================================================================= *)

(** A program variable: its identifier, the base that holds it (the base
    of a CompCert block [blk] is [Z.pos blk]), its size in bits, whether it
    is a global, and whether it is read-only. *)
Record api_var : Type := mk_api_var {
  av_id : Z;
  av_base : Z;
  av_size : Z;
  av_global : bool;
  av_read_only : bool
}.

(** Analysis configuration: widening hints, widening and narrowing fuel of
    the loop solver, and the program variables. *)
Record api_config : Type := mk_api_config {
  ac_hints : list Z;
  ac_wfuel : Z;
  ac_nfuel : Z;
  ac_vars : list api_var
}.

(** Initial value of a temporary: the integer interval [[tp_lo, tp_hi]]
    read at signedness [tp_signed]. *)
Record api_temp : Type := mk_api_temp {
  tp_id : Z;
  tp_signed : bool;
  tp_lo : Z;
  tp_hi : Z
}.

(** Initial integer contents of a memory cell: [ce_size] bits at bit
    offset [ce_offset] of base [ce_base], holding an unsigned value of the
    interval [[ce_lo, ce_hi]]. *)
Record api_cell : Type := mk_api_cell {
  ce_base : Z;
  ce_offset : Z;
  ce_size : Z;
  ce_lo : Z;
  ce_hi : Z
}.

Fixpoint eng_base_table (vars : list api_var) : list (Z * api_var) :=
  match vars with
  | [] => []
  | v :: r => am_add (av_base v) v (eng_base_table r)
  end.

Fixpoint eng_var_map (vars : list api_var) : list (Z * base_id) :=
  match vars with
  | [] => []
  | v :: r =>
      if Z.ltb 0 (av_id v) && Z.ltb 0 (av_base v)
      then am_add (av_id v) (av_base v) (eng_var_map r)
      else eng_var_map r
  end.

(** Base environment: base [0] is [NULL] (invalid), the base of a declared
    variable of positive size is valid on its bits, every other base is
    invalid. *)
Definition api_menv (vars : list api_var) : model_env :=
  fun b =>
    if Z.eqb b 0 then mk_base_info BKNull VInvalid false
    else
      match am_find b (eng_base_table vars) with
      | Some v =>
          mk_base_info (if av_global v then BKGlobal else BKLocal)
            (if Z.leb 1 (av_size v) then VKnown 0 (av_size v - 1) else VInvalid)
            (av_read_only v)
      | None => mk_base_info BKLocal VInvalid false
      end.

Definition api_actx (cfg : api_config) : actx :=
  mk_actx (api_menv (ac_vars cfg)) (eng_var_map (ac_vars cfg)) (PTree.empty composite).

Lemma eng_am_add_Forall : forall (A : Type) (P : Z * A -> Prop) k v m,
  P (k, v) -> Forall P m -> Forall P (am_add k v m).
Proof.
  intros A P k v m Hk. induction m as [| [k' v'] r IH]; intros Hm; cbn [am_add].
  - constructor; [exact Hk | constructor].
  - inversion Hm as [| x l Hx Hr]; subst.
    destruct (Z.ltb k k').
    + constructor; [exact Hk | exact Hm].
    + destruct (Z.eqb k k').
      * constructor; [exact Hk | exact Hr].
      * constructor; [exact Hx | apply IH; exact Hr].
Qed.

Lemma eng_var_map_wf : forall vars,
  sorted_keys (eng_var_map vars) /\
  Forall (fun kv => 0 < fst kv /\ 0 < snd kv) (eng_var_map vars).
Proof.
  induction vars as [| v r [IH1 IH2]]; cbn [eng_var_map].
  - split; [exact I | constructor].
  - destruct (Z.ltb 0 (av_id v) && Z.ltb 0 (av_base v)) eqn:E; [| split; assumption].
    apply andb_true_iff in E. destruct E as [E1 E2].
    apply Z.ltb_lt in E1. apply Z.ltb_lt in E2. split.
    + apply am_add_sorted. exact IH1.
    + apply eng_am_add_Forall; [| exact IH2]. cbn [fst snd]. split; assumption.
Qed.

Lemma eng_menv_wf : forall vars, wf_env (api_menv vars).
Proof.
  intros vars b Hb. unfold api_menv, wf_base_info.
  destruct (Z.eqb_spec b 0) as [E | E].
  - subst b. cbn [bi_validity bi_kind]. split; [exact I |]. split.
    + split; intros _; reflexivity.
    + intro H. discriminate H.
  - destruct (am_find b (eng_base_table vars)) as [v |]; cbn [bi_validity bi_kind].
    + split; [| split].
      * destruct (Z.leb_spec 1 (av_size v)); cbn [wf_validity]; [lia | exact I].
      * split; intro H; [exact (False_ind _ (E H)) |].
        destruct (av_global v); discriminate H.
      * destruct (Z.leb 1 (av_size v)); intro H; discriminate H.
    + split; [exact I |]. split.
      * split; intro H; [exact (False_ind _ (E H)) | discriminate H].
      * intro H. discriminate H.
Qed.

Theorem api_actx_wf : forall cfg, wf_actx (api_actx cfg).
Proof.
  intros cfg. split.
  - apply eng_menv_wf.
  - exact (eng_var_map_wf (ac_vars cfg)).
Qed.

(** Sanitizer: a state that fails the boolean well-formedness check is
    replaced by [abs_top]. *)
Definition eng_san (ax : actx) (st : abs_state) : abs_state :=
  if ts_wf_state_b ax st then st else abs_top.

Lemma eng_san_wf : forall ax st, wf_state ax (eng_san ax st).
Proof.
  intros ax st. unfold eng_san. destruct (ts_wf_state_b ax st) eqn:E.
  - apply ts_wf_state_b_sound. exact E.
  - apply wf_state_top.
Qed.

Lemma eng_san_sound : forall ax st c,
  gamma_state ax st c -> gamma_state ax (eng_san ax st) c.
Proof.
  intros ax st c G. unfold eng_san. destruct (ts_wf_state_b ax st); [exact G |].
  apply gamma_state_top.
Qed.

Definition api_sanitize (cfg : api_config) (st : abs_state) : abs_state :=
  eng_san (api_actx cfg) st.

(** The integer interval [[lo, hi]] as an abstract value ([cv_top] when
    the interval is empty). *)
Definition api_cv_range (lo hi : Z) : CvalTypes.cval :=
  ts_guard_cval
    (CvalApi.api_cv_inject_ival (CvalApi.api_iv_inject_range (Some lo) (Some hi))).

Fixpoint eng_init_temps (temps : list api_temp) : temp_map :=
  match temps with
  | [] => []
  | t :: r =>
      if Z.ltb 0 (tp_id t)
      then am_add (tp_id t) (mk_tval (tp_signed t) (api_cv_range (tp_lo t) (tp_hi t)))
             (eng_init_temps r)
      else eng_init_temps r
  end.

Definition api_init_temps (temps : list api_temp) : temp_map := eng_init_temps temps.

Fixpoint eng_init_mem (env : model_env) (cells : list api_cell) : model :=
  match cells with
  | [] => MMap []
  | c :: r =>
      m_add_binding env cc_le true (eng_init_mem env r)
        (ts_guard_loc
           (mk_loc (ABMap [(ce_base c, ival_in_singleton (ce_offset c))])
              (SValue (ce_size c))))
        (CvalOffsetmapBridge.vou_of_cval (api_cv_range (ce_lo c) (ce_hi c)))
  end.

Definition api_init_mem (cfg : api_config) (cells : list api_cell) : model :=
  eng_init_mem (api_menv (ac_vars cfg)) cells.

(** Initial state: the given temporaries and memory cells, no alarm. *)
Definition api_init_state (cfg : api_config) (temps : list api_temp)
  (cells : list api_cell) : abs_state :=
  api_sanitize cfg
    (ASState (api_init_temps temps) (api_init_mem cfg cells) (ASJust [])).

Definition api_state_bottom : abs_state := ASBottom.
Definition api_state_top : abs_state := abs_top.

(** ========================================================================= *)
(** Section 3: Statement analysis                                             *)
(** ========================================================================= *)

Definition api_transfer_stmt (ops : eval_ops) (cfg : api_config) (site : Z)
  (s : mini_stmt) (st : abs_state) : abs_out :=
  transfer_stmt ops (api_actx cfg) (ac_hints cfg)
    (Z.to_nat (ac_wfuel cfg)) (Z.to_nat (ac_nfuel cfg)) site
    (mini_stmt_to_clight s) (api_sanitize cfg st).

(** Whole-statement analysis from the root alarm site [1]. *)
Definition api_analyze (ops : eval_ops) (cfg : api_config) (s : mini_stmt)
  (st : abs_state) : abs_out :=
  api_transfer_stmt ops cfg 1 s st.

Definition api_transfer_set (ops : eval_ops) (cfg : api_config) (site : Z)
  (id : Z) (a : mini_expr) (st : abs_state) : abs_out :=
  api_transfer_stmt ops cfg site (MSset id a) st.

Definition api_transfer_assign (ops : eval_ops) (cfg : api_config) (site : Z)
  (a1 a2 : mini_expr) (st : abs_state) : abs_out :=
  api_transfer_stmt ops cfg site (MSassign a1 a2) st.

Definition api_transfer_if (ops : eval_ops) (cfg : api_config) (site : Z)
  (a : mini_expr) (s1 s2 : mini_stmt) (st : abs_state) : abs_out :=
  api_transfer_stmt ops cfg site (MSif a s1 s2) st.

Definition api_transfer_seq (ops : eval_ops) (cfg : api_config) (site : Z)
  (s1 s2 : mini_stmt) (st : abs_state) : abs_out :=
  api_transfer_stmt ops cfg site (MSseq s1 s2) st.

Definition api_transfer_loop (ops : eval_ops) (cfg : api_config) (site : Z)
  (s1 s2 : mini_stmt) (st : abs_state) : abs_out :=
  api_transfer_stmt ops cfg site (MSloop s1 s2) st.

Definition api_transfer_return (ops : eval_ops) (cfg : api_config) (site : Z)
  (a : option mini_expr) (st : abs_state) : abs_out :=
  api_transfer_stmt ops cfg site (MSreturn a) st.

(** The loop solver on an arbitrary abstract iteration [F]. *)
Definition api_fixpoint_loop (cfg : api_config) (F : abs_state -> abs_state)
  (st : abs_state) : abs_state :=
  fixpoint_loop (api_actx cfg) (ac_hints cfg)
    (Z.to_nat (ac_wfuel cfg)) (Z.to_nat (ac_nfuel cfg)) F st.

(** State lattice. *)
Definition api_st_join (cfg : api_config) (a b : abs_state) : abs_state :=
  st_join (api_actx cfg) a b.
Definition api_st_widen (cfg : api_config) (a b : abs_state) : abs_state :=
  st_widen (api_actx cfg) (ac_hints cfg) a b.
Definition api_st_narrow (cfg : api_config) (a b : abs_state) : abs_state :=
  st_narrow (api_actx cfg) a b.
Definition api_st_is_included (cfg : api_config) (a b : abs_state) : bool :=
  st_is_included (api_actx cfg) a b.

Definition api_out_join (cfg : api_config) (o1 o2 : abs_out) : abs_out :=
  out_join (api_actx cfg) o1 o2.
Definition api_out_bottom : abs_out := out_bottom.
Definition api_out_top : abs_out := out_top.

(** ========================================================================= *)
(** Section 4: Expression evaluation                                          *)
(** ========================================================================= *)

Definition api_eval_expr (ops : eval_ops) (cfg : api_config) (site : Z)
  (a : mini_expr) (st : abs_state) : CvalTypes.cval * alarmset :=
  ev_expr (ts_guard_ops ops) (api_actx cfg) site (mini_expr_to_clight a)
    (api_sanitize cfg st).

Definition api_eval_lvalue (ops : eval_ops) (cfg : api_config) (site : Z)
  (a : mini_expr) (st : abs_state) : location * alarmset :=
  ev_lvalue (ts_guard_ops ops) (api_actx cfg) site (mini_expr_to_clight a)
    (api_sanitize cfg st).

Definition api_eval_cast (ops : eval_ops) (cfg : api_config) (site : Z)
  (t1 t2 : mini_type) (cv : CvalTypes.cval) : CvalTypes.cval * alarmset :=
  ev_cast (ts_guard_ops ops) (api_actx cfg) site (mini_type_to_clight t1)
    (mini_type_to_clight t2) (ts_guard_cval cv).

(** Backward reduction of [st] by the truth value [b] of the condition. *)
Definition api_reduce_by_cond (ops : eval_ops) (cfg : api_config) (b : bool)
  (a : mini_expr) (st : abs_state) : abs_state :=
  ev_reduce (ts_guard_ops ops) (api_actx cfg) b (mini_expr_to_clight a)
    (api_sanitize cfg st).

(** ========================================================================= *)
(** Section 5: Alarm sets                                                     *)
(** ========================================================================= *)

Definition api_as_none : alarmset := AlarmsetSpec.as_none.
Definition api_as_all : alarmset := AlarmsetSpec.as_all.
Definition api_as_is_empty (a : alarmset) : bool := AlarmsetSpec.as_is_empty a.
Definition api_as_only_true (a : alarmset) : bool := AlarmsetSpec.as_only_true a.
Definition api_as_singleton (s : alarm_status) (key : Z) : alarmset :=
  AlarmsetSpec.as_singleton s key.
Definition api_as_set (key : Z) (s : alarm_status) (a : alarmset) : alarmset :=
  AlarmsetSpec.as_set key s a.
Definition api_as_union (a b : alarmset) : alarmset := AlarmsetSpec.as_union a b.
Definition api_as_inter (a b : alarmset) : option alarmset := AlarmsetSpec.as_inter a b.
Definition api_as_combine (a b : alarmset) : alarmset := AlarmsetSpec.as_combine a b.
Definition api_as_is_included (a b : alarmset) : bool := AlarmsetSpec.as_is_included a b.
Definition api_as_status_join (s t : alarm_status) : alarm_status :=
  AlarmsetSpec.as_status_join s t.
Definition api_as_status_narrow (s t : alarm_status) : option alarm_status :=
  AlarmsetSpec.as_status_narrow s t.
Definition api_as_status_narrow_total (s t : alarm_status) : alarm_status :=
  AlarmsetSpec.as_status_narrow_total s t.
Definition api_as_status_is_included (s t : alarm_status) : bool :=
  AlarmsetSpec.as_status_is_included s t.
Definition api_as_find (key : Z) (a : alarmset) : alarm_status := as_find key a.
Definition api_alarm_key (k : alarm_kind) (site : Z) : Z := alarm_key k site.

(** ========================================================================= *)
(** Section 6: Queries                                                        *)
(** ========================================================================= *)

Definition api_out_normal (o : abs_out) : abs_state := ao_normal o.
Definition api_out_break (o : abs_out) : abs_state := ao_break o.
Definition api_out_continue (o : abs_out) : abs_state := ao_continue o.
Definition api_out_return (o : abs_out) : abs_state := ao_return o.
Definition api_out_alarms (o : abs_out) : alarmset := ao_alarms o.

Definition api_state_is_bottom (st : abs_state) : bool :=
  match st with
  | ASBottom => true
  | ASState _ _ _ => false
  end.

(** Abstract value of a temporary ([None]: unconstrained). *)
Definition api_state_temp (st : abs_state) (id : Z) : option tval :=
  am_find id (as_temps st).

Definition api_state_alarms (st : abs_state) : alarmset := as_alarms st.

(** Contents of [size] bits at bit offset [ofs] of base [b]. *)
Definition api_state_mem_find (cfg : api_config) (st : abs_state) (b ofs size : Z)
  : v_or_uninit :=
  m_find (api_menv (ac_vars cfg)) cc_le true (as_mem st)
    (mk_loc (ABMap [(b, ival_in_singleton ofs)]) (SValue size)).

(** Number of [api_*] functions and constants of this file, itself
    excluded. *)
Definition api_exported_ops : Z := 54.

(** ========================================================================= *)
(** Section 7: Soundness on the API surface                                   *)
(** ========================================================================= *)

Theorem api_sanitize_wf : forall cfg st, wf_state (api_actx cfg) (api_sanitize cfg st).
Proof. intros cfg st. apply eng_san_wf. Qed.

Theorem api_sanitize_sound : forall cfg st c,
  gamma_state (api_actx cfg) st c -> gamma_state (api_actx cfg) (api_sanitize cfg st) c.
Proof. intros cfg st c G. apply eng_san_sound. exact G. Qed.

Theorem api_init_state_wf : forall cfg temps cells,
  wf_state (api_actx cfg) (api_init_state cfg temps cells).
Proof. intros cfg temps cells. apply api_sanitize_wf. Qed.

(** The sugared loops are CompCert's own. *)
Theorem mini_stmt_sugar : forall a s init body incr,
  mini_stmt_to_clight (MSwhile a s) =
    Swhile (mini_expr_to_clight a) (mini_stmt_to_clight s) /\
  mini_stmt_to_clight (MSdowhile a s) =
    Sdowhile (mini_stmt_to_clight s) (mini_expr_to_clight a) /\
  mini_stmt_to_clight (MSfor init a body incr) =
    Sfor (mini_stmt_to_clight init) (mini_expr_to_clight a)
      (mini_stmt_to_clight body) (mini_stmt_to_clight incr).
Proof. intros. split; [| split]; reflexivity. Qed.

Theorem api_transfer_stmt_wf : forall ops cfg site s st,
  wf_out (api_actx cfg) (api_transfer_stmt ops cfg site s st).
Proof.
  intros ops cfg site s st. unfold api_transfer_stmt.
  apply transfer_stmt_wf; [apply api_actx_wf | apply api_sanitize_wf].
Qed.

(** Statement soundness against upstream [ClightBigstep.exec_stmt]: every
    terminating execution without undefined behaviour of the translated
    statement, started in a state described by [st], ends in a state
    described by the channel of its outcome. *)
Theorem api_transfer_stmt_sound :
  forall ops cfg site s st fe ge e le m t le' m' out,
    eval_ops_sound ops -> ctx_ok ge (api_actx cfg) e ->
    gamma_state (api_actx cfg) st (mk_conc e le m) ->
    exec_stmt fe ge e le m (mini_stmt_to_clight s) t le' m' out ->
    gamma_out (api_actx cfg) (api_transfer_stmt ops cfg site s st) out
      (mk_conc e le' m').
Proof.
  intros ops cfg site s st fe ge e le m t le' m' out Hs Hctx G Hex.
  unfold api_transfer_stmt.
  eapply transfer_stmt_exec_sound.
  - exact Hs.
  - apply api_actx_wf.
  - exact Hctx.
  - apply api_sanitize_wf.
  - apply api_sanitize_sound. exact G.
  - exact Hex.
Qed.

Theorem api_analyze_wf : forall ops cfg s st,
  wf_out (api_actx cfg) (api_analyze ops cfg s st).
Proof. intros. apply api_transfer_stmt_wf. Qed.

Theorem api_analyze_sound :
  forall ops cfg s st fe ge e le m t le' m' out,
    eval_ops_sound ops -> ctx_ok ge (api_actx cfg) e ->
    gamma_state (api_actx cfg) st (mk_conc e le m) ->
    exec_stmt fe ge e le m (mini_stmt_to_clight s) t le' m' out ->
    gamma_out (api_actx cfg) (api_analyze ops cfg s st) out (mk_conc e le' m').
Proof.
  intros ops cfg s st fe ge e le m t le' m' out Hs Hctx G Hex.
  unfold api_analyze. eapply api_transfer_stmt_sound; eassumption.
Qed.

Theorem api_transfer_set_sound :
  forall ops cfg site id a st ge e le m v,
    eval_ops_sound ops -> ctx_ok ge (api_actx cfg) e ->
    gamma_state (api_actx cfg) st (mk_conc e le m) ->
    Clight.eval_expr ge e le m (mini_expr_to_clight a) v ->
    gamma_out (api_actx cfg) (api_transfer_set ops cfg site id a st) Out_normal
      (mk_conc e (PTree.set (Z.to_pos id) v le) m).
Proof.
  intros ops cfg site id a st ge e le m v Hs Hctx G Hev.
  unfold api_transfer_set, api_transfer_stmt. cbn [mini_stmt_to_clight].
  eapply transfer_Sset_sound.
  - exact Hs.
  - apply api_actx_wf.
  - exact Hctx.
  - apply api_sanitize_wf.
  - apply api_sanitize_sound. exact G.
  - exact Hev.
Qed.

Theorem api_transfer_assign_sound :
  forall ops cfg site a1 a2 st ge e le m blk ofs bf v2 v m',
    eval_ops_sound ops -> ctx_ok ge (api_actx cfg) e ->
    gamma_state (api_actx cfg) st (mk_conc e le m) ->
    Clight.eval_lvalue ge e le m (mini_expr_to_clight a1) blk ofs bf ->
    Clight.eval_expr ge e le m (mini_expr_to_clight a2) v2 ->
    sem_cast v2 (typeof (mini_expr_to_clight a2)) (typeof (mini_expr_to_clight a1)) m
      = Some v ->
    assign_loc ge (typeof (mini_expr_to_clight a1)) m blk ofs bf v m' ->
    gamma_out (api_actx cfg) (api_transfer_assign ops cfg site a1 a2 st) Out_normal
      (mk_conc e le m').
Proof.
  intros ops cfg site a1 a2 st ge e le m blk ofs bf v2 v m' Hs Hctx G Hlv Hev Hc Has.
  unfold api_transfer_assign, api_transfer_stmt. cbn [mini_stmt_to_clight].
  eapply transfer_Sassign_sound.
  - exact Hs.
  - apply api_actx_wf.
  - exact Hctx.
  - apply api_sanitize_wf.
  - apply api_sanitize_sound. exact G.
  - exact Hlv.
  - exact Hev.
  - exact Hc.
  - exact Has.
Qed.

(** Loop solver. *)
Theorem api_fixpoint_loop_wf : forall cfg F st,
  wf_state (api_actx cfg) st ->
  (forall a, wf_state (api_actx cfg) a -> wf_state (api_actx cfg) (F a)) ->
  wf_state (api_actx cfg) (api_fixpoint_loop cfg F st).
Proof. intros cfg F st W HF. apply fixpoint_loop_wf; assumption. Qed.

Theorem api_fixpoint_loop_init : forall cfg F st c,
  wf_state (api_actx cfg) st ->
  (forall a, wf_state (api_actx cfg) a -> wf_state (api_actx cfg) (F a)) ->
  gamma_state (api_actx cfg) st c ->
  gamma_state (api_actx cfg) (api_fixpoint_loop cfg F st) c.
Proof. intros cfg F st c W HF G. apply fixpoint_loop_init; assumption. Qed.

Theorem api_fixpoint_loop_step : forall cfg F st c,
  wf_state (api_actx cfg) st ->
  (forall a, wf_state (api_actx cfg) a -> wf_state (api_actx cfg) (F a)) ->
  gamma_state (api_actx cfg) (F (api_fixpoint_loop cfg F st)) c ->
  gamma_state (api_actx cfg) (api_fixpoint_loop cfg F st) c.
Proof. intros cfg F st c W HF G. apply fixpoint_loop_step; assumption. Qed.

Theorem api_fixpoint_loop_iter_sound :
  forall cfg (F : abs_state -> abs_state) st (R : conc_state -> conc_state -> Prop),
    wf_state (api_actx cfg) st ->
    (forall a, wf_state (api_actx cfg) a -> wf_state (api_actx cfg) (F a)) ->
    (forall a c c', wf_state (api_actx cfg) a -> gamma_state (api_actx cfg) a c ->
                    R c c' -> gamma_state (api_actx cfg) (F a) c') ->
    forall n c c',
      gamma_state (api_actx cfg) st c -> ts_iter R n c c' ->
      gamma_state (api_actx cfg) (api_fixpoint_loop cfg F st) c'.
Proof.
  intros cfg F st R W HF HR n c c' G Hit. unfold api_fixpoint_loop.
  eapply fixpoint_loop_iter_sound; eassumption.
Qed.

(** State lattice. *)
Theorem api_st_join_sound : forall cfg a b c,
  wf_state (api_actx cfg) a -> wf_state (api_actx cfg) b ->
  gamma_state (api_actx cfg) a c \/ gamma_state (api_actx cfg) b c ->
  gamma_state (api_actx cfg) (api_st_join cfg a b) c.
Proof. intros cfg a b c Wa Wb G. apply st_join_sound; assumption. Qed.

Theorem api_st_widen_sound : forall cfg a b c,
  wf_state (api_actx cfg) a -> wf_state (api_actx cfg) b ->
  gamma_state (api_actx cfg) a c \/ gamma_state (api_actx cfg) b c ->
  gamma_state (api_actx cfg) (api_st_widen cfg a b) c.
Proof. intros cfg a b c Wa Wb G. apply st_widen_sound; assumption. Qed.

Theorem api_st_narrow_sound : forall cfg a b c,
  wf_state (api_actx cfg) a -> wf_state (api_actx cfg) b ->
  gamma_state (api_actx cfg) a c -> gamma_state (api_actx cfg) b c ->
  gamma_state (api_actx cfg) (api_st_narrow cfg a b) c.
Proof. intros cfg a b c Wa Wb Ga Gb. apply st_narrow_sound_both; assumption. Qed.

Theorem api_st_is_included_sound : forall cfg a b c,
  wf_state (api_actx cfg) a -> wf_state (api_actx cfg) b ->
  api_st_is_included cfg a b = true ->
  gamma_state (api_actx cfg) a c -> gamma_state (api_actx cfg) b c.
Proof.
  intros cfg a b c Wa Wb H G.
  exact (st_is_included_gamma (api_actx cfg) a b c Wa Wb H G).
Qed.

Theorem api_st_lattice_wf : forall cfg a b,
  wf_state (api_actx cfg) a -> wf_state (api_actx cfg) b ->
  wf_state (api_actx cfg) (api_st_join cfg a b) /\
  wf_state (api_actx cfg) (api_st_widen cfg a b) /\
  wf_state (api_actx cfg) (api_st_narrow cfg a b).
Proof. intros cfg a b Wa Wb. apply st_lattice_wf; assumption. Qed.

Theorem api_out_join_sound : forall cfg o1 o2 out c,
  wf_out (api_actx cfg) o1 -> wf_out (api_actx cfg) o2 ->
  gamma_out (api_actx cfg) o1 out c \/ gamma_out (api_actx cfg) o2 out c ->
  gamma_out (api_actx cfg) (api_out_join cfg o1 o2) out c.
Proof. intros cfg o1 o2 out c W1 W2 G. apply out_join_sound; assumption. Qed.

Theorem api_out_top_sound : forall cfg out c, gamma_out (api_actx cfg) api_out_top out c.
Proof. intros cfg out c. apply out_top_gamma. Qed.

(** Expression evaluation against upstream [Clight.eval_expr],
    [Clight.eval_lvalue], [Cop.sem_cast] and [Cop.bool_val]. *)
Theorem api_eval_expr_sound :
  forall ops cfg site a st ge e le m v,
    eval_ops_sound ops -> ctx_ok ge (api_actx cfg) e ->
    gamma_state (api_actx cfg) st (mk_conc e le m) ->
    Clight.eval_expr ge e le m (mini_expr_to_clight a) v ->
    CvalTypes.wf_cval engine_sc (fst (api_eval_expr ops cfg site a st)) /\
    wf_alarmset (snd (api_eval_expr ops cfg site a st)) /\
    gamma_val_ty (typeof (mini_expr_to_clight a))
      (fst (api_eval_expr ops cfg site a st)) v.
Proof.
  intros ops cfg site a st ge e le m v Hs Hctx G Hev.
  destruct (ts_guard_ops_sound ops Hs) as (He & _).
  unfold api_eval_expr.
  exact (He ge (api_actx cfg) site _ e le m _ v (api_actx_wf cfg)
           (api_sanitize_wf cfg st) Hctx (api_sanitize_sound cfg st _ G) Hev).
Qed.

(** Progress on definedness: when the initialization alarm of the site is
    [STTrue], the value of the expression is not [Vundef]. *)
Theorem api_eval_expr_defined :
  forall ops cfg site a st ge e le m v,
    eval_ops_sound ops -> ctx_ok ge (api_actx cfg) e ->
    gamma_state (api_actx cfg) st (mk_conc e le m) ->
    Clight.eval_expr ge e le m (mini_expr_to_clight a) v ->
    api_as_find (api_alarm_key AKInitialization site)
      (snd (api_eval_expr ops cfg site a st)) = STTrue ->
    v <> Vundef.
Proof.
  intros ops cfg site a st ge e le m v Hs Hctx G Hev Hal.
  destruct (ts_guard_ops_sound ops Hs) as (_ & _ & _ & _ & Hd).
  unfold api_eval_expr, api_as_find, api_alarm_key in Hal.
  exact (Hd ge (api_actx cfg) site _ e le m _ v (api_actx_wf cfg)
           (api_sanitize_wf cfg st) Hctx (api_sanitize_sound cfg st _ G) Hev Hal).
Qed.

Theorem api_eval_lvalue_sound :
  forall ops cfg site a st ge e le m blk ofs bf,
    eval_ops_sound ops -> ctx_ok ge (api_actx cfg) e ->
    gamma_state (api_actx cfg) st (mk_conc e le m) ->
    Clight.eval_lvalue ge e le m (mini_expr_to_clight a) blk ofs bf ->
    wf_loc (fst (api_eval_lvalue ops cfg site a st)) /\
    wf_alarmset (snd (api_eval_lvalue ops cfg site a st)) /\
    gamma_loc (fst (api_eval_lvalue ops cfg site a st)) (Z.pos blk)
      (8 * Ptrofs.unsigned ofs).
Proof.
  intros ops cfg site a st ge e le m blk ofs bf Hs Hctx G Hev.
  destruct (ts_guard_ops_sound ops Hs) as (_ & Hl & _).
  unfold api_eval_lvalue.
  exact (Hl ge (api_actx cfg) site _ e le m _ blk ofs bf (api_actx_wf cfg)
           (api_sanitize_wf cfg st) Hctx (api_sanitize_sound cfg st _ G) Hev).
Qed.

Theorem api_eval_cast_sound :
  forall ops cfg site t1 t2 cv v v' m,
    eval_ops_sound ops ->
    gamma_val_ty (mini_type_to_clight t1) cv v ->
    Cop.sem_cast v (mini_type_to_clight t1) (mini_type_to_clight t2) m = Some v' ->
    CvalTypes.wf_cval engine_sc (fst (api_eval_cast ops cfg site t1 t2 cv)) /\
    wf_alarmset (snd (api_eval_cast ops cfg site t1 t2 cv)) /\
    gamma_val_ty (mini_type_to_clight t2)
      (fst (api_eval_cast ops cfg site t1 t2 cv)) v'.
Proof.
  intros ops cfg site t1 t2 cv v v' m Hs G Hc.
  destruct (ts_guard_ops_sound ops Hs) as (_ & _ & Hcs & _).
  unfold api_eval_cast.
  exact (Hcs (api_actx cfg) site _ _ _ v v' m (api_actx_wf cfg)
           (ts_guard_cval_wf cv) (ts_guard_cval_sound _ cv v G) Hc).
Qed.

Theorem api_reduce_by_cond_sound :
  forall ops cfg a st ge e le m v b,
    eval_ops_sound ops -> ctx_ok ge (api_actx cfg) e ->
    gamma_state (api_actx cfg) st (mk_conc e le m) ->
    Clight.eval_expr ge e le m (mini_expr_to_clight a) v ->
    Cop.bool_val v (typeof (mini_expr_to_clight a)) m = Some b ->
    wf_state (api_actx cfg) (api_reduce_by_cond ops cfg b a st) /\
    gamma_state (api_actx cfg) (api_reduce_by_cond ops cfg b a st) (mk_conc e le m).
Proof.
  intros ops cfg a st ge e le m v b Hs Hctx G Hev Hb.
  destruct (ts_guard_ops_sound ops Hs) as (_ & _ & _ & Hr & _).
  unfold api_reduce_by_cond.
  exact (Hr ge (api_actx cfg) _ e le m _ v b (api_actx_wf cfg)
           (api_sanitize_wf cfg st) Hctx (api_sanitize_sound cfg st _ G) Hev Hb).
Qed.

(** Alarm sets: the API functions are those of [AlarmsetSpec]. *)
Theorem api_as_union_sound : forall I a b,
  wf_alarmset a -> wf_alarmset b ->
  as_holds I a \/ as_holds I b -> as_holds I (api_as_union a b).
Proof. exact AlarmsetSpec.as_union_sound. Qed.

Theorem api_as_is_included_sound : forall I a b,
  wf_alarmset a -> wf_alarmset b ->
  api_as_is_included a b = true -> as_holds I a -> as_holds I b.
Proof. exact AlarmsetSpec.as_is_included_sound. Qed.

Theorem api_as_union_find : forall a b k,
  wf_alarmset a -> wf_alarmset b ->
  api_as_find k (api_as_union a b) =
  api_as_status_join (api_as_find k a) (api_as_find k b).
Proof. exact AlarmsetSpec.as_union_find. Qed.

(** ========================================================================= *)
(** Section 8: Non-vacuity                                                    *)
(** ========================================================================= *)

(** A small test evaluator for the program below (integer constants,
    temporaries, addition, reduction by [temp < constant]).  It is only
    executed here; no soundness claim is made about it, and the real
    evaluator is the one of [EvalExprs]. *)
Fixpoint demo_expr (st : abs_state) (a : expr) : CvalTypes.cval :=
  match a with
  | Econst_int i _ => CvalSpec.cv_inject_int (Int.signed i)
  | Etempvar id _ =>
      match am_find (Z.pos id) (as_temps st) with
      | Some tv => tv_val tv
      | None => CvalSpec.cv_top
      end
  | Ebinop Cop.Oadd a1 a2 _ =>
      CvalApi.api_forward_binop_int CvalTypes.BPlusA (CvalTypes.mk_ikind 32 true)
        (demo_expr st a1) (demo_expr st a2)
  | _ => CvalSpec.cv_top
  end.

Definition demo_clip (b : bool) (n : Z) (v : CvalTypes.cval) : CvalTypes.cval :=
  match v with
  | CvalTypes.CVMap [(0, CvalTypes.ISet s)] =>
      CvalTypes.CVMap
        [(0, CvalTypes.ISet (List.filter (fun z => if b then Z.ltb z n else Z.leb n z) s))]
  | CvalTypes.CVMap [(0, CvalTypes.ITop (IvalSpec.mk_itv mn mx 0 1))] =>
      if b then
        let mx' := match mx with Some m => Z.min m (n - 1) | None => n - 1 end in
        match mn with
        | Some l =>
            if Z.ltb mx' l then CvalTypes.CVMap []
            else CvalTypes.CVMap [(0, CvalTypes.ITop (IvalSpec.mk_itv mn (Some mx') 0 1))]
        | None => CvalTypes.CVMap [(0, CvalTypes.ITop (IvalSpec.mk_itv mn (Some mx') 0 1))]
        end
      else
        let mn' := match mn with Some m => Z.max m n | None => n end in
        match mx with
        | Some h =>
            if Z.ltb h mn' then CvalTypes.CVMap []
            else CvalTypes.CVMap [(0, CvalTypes.ITop (IvalSpec.mk_itv (Some mn') mx 0 1))]
        | None => CvalTypes.CVMap [(0, CvalTypes.ITop (IvalSpec.mk_itv (Some mn') mx 0 1))]
        end
  | _ => v
  end.

Definition demo_reduce (b : bool) (a : expr) (st : abs_state) : abs_state :=
  match a, st with
  | Ebinop Cop.Olt (Etempvar id _) (Econst_int n _) _, ASState tm mem al =>
      match am_find (Z.pos id) tm with
      | Some tv =>
          let v := demo_clip b (Int.signed n) (tv_val tv) in
          if CvalSpec.cv_is_bottom v then ASBottom
          else ASState (am_add (Z.pos id) (mk_tval (tv_signed tv) v) tm) mem al
      | None => st
      end
  | _, _ => st
  end.

Definition demo_ops : eval_ops :=
  mk_eval_ops (fun _ _ a st => (demo_expr st a, ASJust []))
    (fun _ _ _ _ => (ts_loc_top, ASAllBut []))
    (fun _ _ _ _ cv => (cv, ASJust []))
    (fun _ b a st => demo_reduce b a st).

(** [i = 0; while (i < 10) i = i + 1;] on the temporary [i]. *)
Definition demo_prog : mini_stmt :=
  MSseq (MSset 1 (MEint 0 MI32))
    (MSwhile (MEbinop MBlt (MEtemp 1 MI32) (MEint 10 MI32) MI32)
       (MSset 1 (MEbinop MBadd (MEtemp 1 MI32) (MEint 1 MI32) MI32))).

Definition demo_cfg : api_config := mk_api_config [10] 6 0 [].

(** The analysis is not vacuous: with the widening hint [10], the loop
    solver stabilizes without falling back to [abs_top], and the normal
    exit state binds [i] to exactly [{10}]. *)
Lemma api_analyze_demo_exact :
  api_state_temp
    (api_out_normal (api_analyze demo_ops demo_cfg demo_prog (api_init_state demo_cfg [] [])))
    1
  = Some (mk_tval true
            (CvalTypes.CVMap [(0, CvalTypes.ITop (IvalSpec.mk_itv (Some 10) (Some 10) 0 1))])).
Proof. vm_compute. reflexivity. Qed.
