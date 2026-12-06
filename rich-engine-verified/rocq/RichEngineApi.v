(** * RichEngineApi: the non-dependent extraction surface of [RichEngine_core].

    A program is plain data: composite definitions (structs and unions),
    and functions whose bodies are written in a small AST (pointers and
    floats in memory, field accesses, loops, [switch], direct calls).  The
    AST is translated to upstream CompCert Clight; the analysis itself
    runs on the Clight terms ([RichTransfer.rt_fun]).

    [rich_analyze] analyzes one function of the program from the memory
    state that follows the allocation of the global definitions (the
    functions of the program; the AST has no global variable).  Its result
    is observed through [rich_ret_obs] (summary of the returned value),
    [rich_alarms] (alarm statuses), [rich_no_return] and [rich_mem_top].

    Soundness is stated against [ClightBigstep.eval_funcall] and
    [ClightBigstep.bigstep_program_terminates] in [RichClightBridge]. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers Floats.
From compcert.common Require Import AST Values Memdata Memory Globalenvs Events Errors.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From IvalVerified Require IvalSpec.
From ModelVerified Require Import ModelTypes.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalCompCertBridge.
From EngineVerified Require Import EngineTypes AlarmsetSpec EvalExprs.
From EngineVerified Require TransferStmt EngineApi.
From RichEngineVerified Require Import RichMemTypes RichOffsetmap RichModel OctProduct
  RichEval RichTransfer.

Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation acv := CvalTypes.cval.
Local Abbreviation wfc := (CvalTypes.wf_cval engine_sc).
Local Abbreviation gcc := (CvalCompCertBridge.gamma_cc_val engine_bm).

(** ========================================================================= *)
(** Section 1: The program AST and its translation to Clight                  *)
(** ========================================================================= *)

Inductive rtype : Type :=
| RTvoid
| RTi8
| RTu8
| RTi16
| RTu16
| RTi32
| RTu32
| RTi64
| RTu64
| RTf32
| RTf64
| RTptr (elt : rtype)
| RTarray (elt : rtype) (n : Z)
| RTstruct (id : Z)
| RTunion (id : Z).

Fixpoint rtype_to_clight (t : rtype) : type :=
  match t with
  | RTvoid => Tvoid
  | RTi8 => Tint I8 Signed noattr
  | RTu8 => Tint I8 Unsigned noattr
  | RTi16 => Tint I16 Signed noattr
  | RTu16 => Tint I16 Unsigned noattr
  | RTi32 => Tint I32 Signed noattr
  | RTu32 => Tint I32 Unsigned noattr
  | RTi64 => Tlong Signed noattr
  | RTu64 => Tlong Unsigned noattr
  | RTf32 => Tfloat F32 noattr
  | RTf64 => Tfloat F64 noattr
  | RTptr elt => Tpointer (rtype_to_clight elt) noattr
  | RTarray elt n => Tarray (rtype_to_clight elt) n noattr
  | RTstruct id => Tstruct (Z.to_pos id) noattr
  | RTunion id => Tunion (Z.to_pos id) noattr
  end.

(** Expressions.  [REint n ty] is the integer constant [n] at the integer
    type [ty] ([int] when [ty] is not an integer type); [REfloat bits ty]
    is the floating-point constant of IEEE-754 bit pattern [bits];
    [REindex a i ty] is [a[i]] at element type [ty]. *)
Inductive rexpr : Type :=
| REint (n : Z) (ty : rtype)
| REfloat (bits : Z) (ty : rtype)
| REtemp (id : Z) (ty : rtype)
| REvar (id : Z) (ty : rtype)
| REderef (a : rexpr) (ty : rtype)
| REaddrof (a : rexpr) (ty : rtype)
| REfield (a : rexpr) (f : Z) (ty : rtype)
| REunop (op : EngineApi.mini_unop) (a : rexpr) (ty : rtype)
| REbinop (op : EngineApi.mini_binop) (a1 a2 : rexpr) (ty : rtype)
| REcast (a : rexpr) (ty : rtype)
| REindex (a i : rexpr) (ty : rtype).

Definition rconst_int (n : Z) (ty : rtype) : expr :=
  match ty with
  | RTi64 | RTu64 => Econst_long (Int64.repr n) (rtype_to_clight ty)
  | RTi8 | RTu8 | RTi16 | RTu16 | RTi32 | RTu32 =>
      Econst_int (Int.repr n) (rtype_to_clight ty)
  | _ => Econst_int (Int.repr n) (Tint I32 Signed noattr)
  end.

Definition rconst_float (bits : Z) (ty : rtype) : expr :=
  match ty with
  | RTf32 => Econst_single (Float32.of_bits (Int.repr bits)) (Tfloat F32 noattr)
  | _ => Econst_float (Float.of_bits (Int64.repr bits)) (Tfloat F64 noattr)
  end.

Fixpoint rexpr_to_clight (a : rexpr) : expr :=
  match a with
  | REint n ty => rconst_int n ty
  | REfloat bits ty => rconst_float bits ty
  | REtemp id ty => Etempvar (Z.to_pos id) (rtype_to_clight ty)
  | REvar id ty => Evar (Z.to_pos id) (rtype_to_clight ty)
  | REderef a1 ty => Ederef (rexpr_to_clight a1) (rtype_to_clight ty)
  | REaddrof a1 ty => Eaddrof (rexpr_to_clight a1) (rtype_to_clight ty)
  | REfield a1 f ty => Efield (rexpr_to_clight a1) (Z.to_pos f) (rtype_to_clight ty)
  | REunop op a1 ty =>
      Eunop (EngineApi.mini_unop_to_clight op) (rexpr_to_clight a1) (rtype_to_clight ty)
  | REbinop op a1 a2 ty =>
      Ebinop (EngineApi.mini_binop_to_clight op) (rexpr_to_clight a1)
        (rexpr_to_clight a2) (rtype_to_clight ty)
  | REcast a1 ty => Ecast (rexpr_to_clight a1) (rtype_to_clight ty)
  | REindex a1 i ty =>
      Ederef
        (Ebinop Cop.Oadd (rexpr_to_clight a1) (rexpr_to_clight i)
           (Tpointer (rtype_to_clight ty) noattr))
        (rtype_to_clight ty)
  end.

(** Statements.  [RScall ret f args] is the direct call [ret = f(args)];
    [RSswitch a cases] is a C [switch] whose cases fall through. *)
Inductive rstmt : Type :=
| RSskip
| RSassign (a1 a2 : rexpr)
| RSset (id : Z) (a : rexpr)
| RScall (ret : option Z) (f : Z) (args : list rexpr)
| RSseq (s1 s2 : rstmt)
| RSif (a : rexpr) (s1 s2 : rstmt)
| RSloop (s1 s2 : rstmt)
| RSwhile (a : rexpr) (s : rstmt)
| RSdowhile (a : rexpr) (s : rstmt)
| RSfor (init : rstmt) (a : rexpr) (body incr : rstmt)
| RSbreak
| RScontinue
| RSreturn (a : option rexpr)
| RSswitch (a : rexpr) (cases : rcases)
with rcases : Type :=
| RCnil
| RCcons (lbl : option Z) (s : rstmt) (r : rcases).

(** The type of a callee is taken from its own declaration ([sigs]), never
    from the call site. *)
Fixpoint sig_find (id : ident) (sigs : list (ident * type)) : option type :=
  match sigs with
  | [] => None
  | (k, ty) :: r => if Pos.eqb k id then Some ty else sig_find id r
  end.

Definition rcallee (sigs : list (ident * type)) (f : Z) : expr :=
  Evar (Z.to_pos f)
    (match sig_find (Z.to_pos f) sigs with
     | Some ty => ty
     | None => Tfunction [] Tvoid cc_default
     end).

Fixpoint rstmt_to_clight (sigs : list (ident * type)) (s : rstmt) {struct s} : statement :=
  match s with
  | RSskip => Sskip
  | RSassign a1 a2 => Sassign (rexpr_to_clight a1) (rexpr_to_clight a2)
  | RSset id a => Sset (Z.to_pos id) (rexpr_to_clight a)
  | RScall ret f args =>
      Scall (option_map Z.to_pos ret) (rcallee sigs f) (map rexpr_to_clight args)
  | RSseq s1 s2 => Ssequence (rstmt_to_clight sigs s1) (rstmt_to_clight sigs s2)
  | RSif a s1 s2 =>
      Sifthenelse (rexpr_to_clight a) (rstmt_to_clight sigs s1) (rstmt_to_clight sigs s2)
  | RSloop s1 s2 => Sloop (rstmt_to_clight sigs s1) (rstmt_to_clight sigs s2)
  | RSwhile a s1 => Swhile (rexpr_to_clight a) (rstmt_to_clight sigs s1)
  | RSdowhile a s1 => Sdowhile (rstmt_to_clight sigs s1) (rexpr_to_clight a)
  | RSfor init a body incr =>
      Sfor (rstmt_to_clight sigs init) (rexpr_to_clight a) (rstmt_to_clight sigs body)
        (rstmt_to_clight sigs incr)
  | RSbreak => Sbreak
  | RScontinue => Scontinue
  | RSreturn None => Sreturn None
  | RSreturn (Some a) => Sreturn (Some (rexpr_to_clight a))
  | RSswitch a cases => Sswitch (rexpr_to_clight a) (rcases_to_clight sigs cases)
  end
with rcases_to_clight (sigs : list (ident * type)) (c : rcases) {struct c}
    : labeled_statements :=
  match c with
  | RCnil => LSnil
  | RCcons lbl s r => LScons lbl (rstmt_to_clight sigs s) (rcases_to_clight sigs r)
  end.

(** A composite definition: a struct, or a union when [cd_union] holds. *)
Record rich_comp : Type := mk_rich_comp {
  cd_id : Z;
  cd_union : bool;
  cd_members : list (Z * rtype)
}.

(** A function: parameters are temporaries; [rf_vars] are the
    addressable locals (allocated in memory at function entry). *)
Record rich_fun : Type := mk_rich_fun {
  rf_id : Z;
  rf_ret : rtype;
  rf_params : list (Z * rtype);
  rf_vars : list (Z * rtype);
  rf_temps : list (Z * rtype);
  rf_body : rstmt
}.

Record rich_prog : Type := mk_rich_prog {
  rp_comps : list rich_comp;
  rp_funs : list rich_fun;
  rp_main : Z
}.

Definition rdecls (l : list (Z * rtype)) : list (ident * type) :=
  map (fun p => (Z.to_pos (fst p), rtype_to_clight (snd p))) l.

Definition rich_sig (rf : rich_fun) : ident * type :=
  (Z.to_pos (rf_id rf),
   Tfunction (map (fun p => rtype_to_clight (snd p)) (rf_params rf))
     (rtype_to_clight (rf_ret rf)) cc_default).

Definition rich_sigs (rp : rich_prog) : list (ident * type) := map rich_sig (rp_funs rp).

Definition rich_function (sigs : list (ident * type)) (rf : rich_fun) : function :=
  mkfunction (rtype_to_clight (rf_ret rf)) cc_default (rdecls (rf_params rf))
    (rdecls (rf_vars rf)) (rdecls (rf_temps rf)) (rstmt_to_clight sigs (rf_body rf)).

Definition rich_funcs (rp : rich_prog) : func_env :=
  map (fun rf => (Z.to_pos (rf_id rf), rich_function (rich_sigs rp) rf)) (rp_funs rp).

Definition rich_types (rp : rich_prog) : list composite_definition :=
  map (fun c =>
         Composite (Z.to_pos (cd_id c)) (if cd_union c then Union else Struct)
           (map (fun m => Member_plain (Z.to_pos (fst m)) (rtype_to_clight (snd m)))
              (cd_members c))
           noattr)
    (rp_comps rp).

Definition rich_defs (fs : func_env) : list (ident * globdef fundef type) :=
  map (fun kf => (fst kf, Gfun (Internal (snd kf)))) fs.

(** The Clight programs denoted by [rp]: any program with these composite
    definitions, these global definitions and this entry point. *)
Definition rich_program_of (rp : rich_prog) (p : Clight.program) : Prop :=
  prog_types p = rich_types rp /\
  prog_defs p = rich_defs (rich_funcs rp) /\
  prog_main p = Z.to_pos (rp_main rp).

Definition rich_cenv (rp : rich_prog) : option composite_env :=
  match build_composite_env (rich_types rp) with
  | OK ce => Some ce
  | Error _ => None
  end.

(** ========================================================================= *)
(** Section 2: Analysis entry points                                          *)
(** ========================================================================= *)

(** [rq_hints]: widening thresholds; [rq_iter]: iteration budget of a
    loop; [rq_delay]: iterations joined before widening; [rq_depth]: bound
    on the depth of analyzed calls. *)
Record rich_params : Type := mk_rich_params {
  rq_hints : list Z;
  rq_iter : Z;
  rq_delay : Z;
  rq_depth : Z
}.

Definition rich_cfg (rq : rich_params) (ce : composite_env) (fs : func_env) : rcfg :=
  mk_rcfg ce [] fs (rq_hints rq) (Z.to_nat (rq_iter rq)) (Z.to_nat (rq_delay rq)).

Fixpoint norepet_b (l : list ident) : bool :=
  match l with
  | [] => true
  | x :: r => negb (existsb (Pos.eqb x) r) && norepet_b r
  end.

(** First block that is free once every global definition is allocated. *)
Definition rich_next (fs : func_env) : positive :=
  fold_left (fun n _ => Pos.succ n) fs 1%positive.

(** An argument is an integer of the interval [[lo, hi]], read at the
    signedness of the parameter type. *)
Definition rich_args (args : list (Z * Z)) : list (acv * bool) :=
  map (fun a => (EngineApi.api_cv_range (fst a) (snd a), true)) args.

Definition rich_res : Type := ((rich_model * (acv * bool)) * alarmset)%type.

Definition rich_analyze (rq : rich_params) (rp : rich_prog) (fid : Z)
    (args : list (Z * Z)) : rich_res :=
  match rich_cenv rp with
  | Some ce =>
      if norepet_b (map fst (rich_funcs rp)) then
        match fe_find (Z.to_pos fid) (rich_funcs rp) with
        | Some f =>
            rt_fun (rich_cfg rq ce (rich_funcs rp)) (Z.to_nat (rq_depth rq)) f
              (rich_args args) (RMMap (rich_next (rich_funcs rp)) [] [])
        | None => fun_fallback
        end
      else fun_fallback
  | None => fun_fallback
  end.

Definition rich_main (rq : rich_params) (rp : rich_prog) : rich_res :=
  rich_analyze rq rp (rp_main rp) [].

(** ========================================================================= *)
(** Section 3: Observables                                                    *)
(** ========================================================================= *)

Definition rich_ret_cval (r : rich_res) : acv := fst (snd (fst r)).
Definition rich_ret_defined (r : rich_res) : bool := snd (snd (fst r)).

(** No terminating execution reaches the end of the function. *)
Definition rich_no_return (r : rich_res) : bool :=
  match fst (fst r) with
  | RMBottom => true
  | _ => false
  end.

Definition rich_mem_top (r : rich_res) : bool :=
  match fst (fst r) with
  | RMTop => true
  | _ => false
  end.

(** Summary of the returned value read at signedness [sg]; [ob_init]
    tells that the value is surely defined. *)
Definition rich_ret_obs (sg : bool) (r : rich_res) : EngineApi.api_obs :=
  if rich_no_return r then EngineApi.mk_api_obs EngineApi.VKBottom None None sg false
  else
    let s := EngineApi.eng_summary (rich_ret_cval r) in
    EngineApi.mk_api_obs (fst s) (fst (snd s)) (snd (snd s)) sg (rich_ret_defined r).

(** Signedness at which the result of the function [fid] is read. *)
Definition rich_ret_signed (rp : rich_prog) (fid : Z) : bool :=
  match fe_find (Z.to_pos fid) (rich_funcs rp) with
  | Some f => sg_of_type (fn_return f)
  | None => false
  end.

Definition rich_alarms (r : rich_res) : list (Z * alarm_status) :=
  EngineApi.api_alarm_list (snd r).
Definition rich_alarms_all_but (r : rich_res) : bool :=
  EngineApi.api_alarm_is_all_but (snd r).
Definition rich_alarm_key_site (key : Z) : Z := EngineApi.api_alarm_key_site key.
Definition rich_alarm_key_kind (key : Z) : Z := EngineApi.api_alarm_key_kind key.

(** Number of alarm kinds that are not [STTrue] somewhere: every kind when
    the set is open, otherwise the bound kinds. *)
Definition rich_alarm_kinds (r : rich_res) : list Z :=
  if rich_alarms_all_but r then [0; 1; 2; 3; 4; 5; 6; 7; 8; 9]
  else
    nodup Z.eq_dec
      (map (fun ks => rich_alarm_key_kind (fst ks))
         (filter (fun ks => match snd ks with STTrue => false | _ => true end)
            (rich_alarms r))).

Definition rich_exported_ops : Z := 12.

(** ========================================================================= *)
(** Section 4: Well-formedness and the checked static configuration           *)
(** ========================================================================= *)

Lemma norepet_b_sound : forall l, norepet_b l = true -> list_norepet l.
Proof.
  induction l as [| x r IH]; intros H; cbn [norepet_b] in H; [constructor|].
  apply andb_true_iff in H. destruct H as [H1 H2]. constructor; [|apply IH; exact H2].
  intros Hin. apply negb_true_iff in H1.
  assert (E : existsb (Pos.eqb x) r = true).
  { apply existsb_exists. exists x. split; [exact Hin | apply Pos.eqb_refl]. }
  congruence.
Qed.

Lemma fe_find_in : forall id (fs : func_env) f, fe_find id fs = Some f -> In (id, f) fs.
Proof.
  induction fs as [| [k g] r IH]; intros f H; cbn [fe_find] in H; [discriminate H|].
  destruct (Pos.eqb_spec k id) as [E | E].
  - injection H as <-. subst k. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma rich_next_advance : forall (fs : func_env) x,
  Genv.advance_next (rich_defs fs) x = fold_left (fun n _ => Pos.succ n) fs x.
Proof.
  induction fs as [| kf r IH]; intros x; [reflexivity|].
  cbn [rich_defs map]. unfold Genv.advance_next. cbn [fold_left].
  apply (IH (Pos.succ x)).
Qed.

Theorem rich_funcs_ok : forall rp p,
  rich_program_of rp p -> norepet_b (map fst (rich_funcs rp)) = true ->
  funcs_ok (globalenv p) (rich_funcs rp).
Proof.
  intros rp p (_ & Hd & _) Hn id f Hf.
  assert (Hin : In (id, Gfun (Internal f)) (prog_defs p)).
  { rewrite Hd. unfold rich_defs.
    apply (in_map (fun kf : ident * function => (fst kf, Gfun (Internal (snd kf))))
             (rich_funcs rp) (id, f)).
    apply fe_find_in. exact Hf. }
  assert (Hnr : list_norepet (prog_defs_names p)).
  { unfold prog_defs_names. cbn [AST.prog_defs program_of_program]. rewrite Hd.
    unfold rich_defs. rewrite map_map. cbn [fst].
    apply norepet_b_sound. exact Hn. }
  pose proof (prog_defmap_norepet p id (Gfun (Internal f)) Hnr Hin) as Hm.
  apply Genv.find_def_symbol in Hm. destruct Hm as (b & Hs & Hdf).
  exists b. split; [exact Hs|].
  apply Genv.find_funct_ptr_iff. exact Hdf.
Qed.

Theorem rich_cfg_ok : forall rq rp ce p,
  rich_program_of rp p -> rich_cenv rp = Some ce ->
  norepet_b (map fst (rich_funcs rp)) = true ->
  cfg_ok (globalenv p) (rich_cfg rq ce (rich_funcs rp)).
Proof.
  intros rq rp ce p Hp Hc Hn. unfold cfg_ok, rich_cfg. cbn.
  split; [|split; [exact I | split; [|apply rich_funcs_ok; assumption]]].
  - destruct Hp as (Ht & _ & _). unfold rich_cenv in Hc. rewrite <- Ht in Hc.
    rewrite (prog_comp_env_eq p) in Hc. injection Hc as <-. reflexivity.
  - intros id b l H. discriminate H.
Qed.

(** A program denoted by [rp] exists as soon as its composites are
    well-defined: the entry theorems are not vacuous. *)
Theorem rich_program_exists : forall rp ce,
  build_composite_env (rich_types rp) = OK ce -> exists p, rich_program_of rp p.
Proof.
  intros rp ce H.
  exists {| prog_defs := rich_defs (rich_funcs rp);
            prog_public := [];
            prog_main := Z.to_pos (rp_main rp);
            prog_types := rich_types rp;
            prog_comp_env := ce;
            prog_comp_env_eq := H |}.
  split; [reflexivity | split; reflexivity].
Qed.

Theorem rich_analyze_wf : forall rq rp fid args,
  wf_rm (fst (fst (rich_analyze rq rp fid args))) /\
  wfc (rich_ret_cval (rich_analyze rq rp fid args)) /\
  wf_alarmset (snd (rich_analyze rq rp fid args)).
Proof.
  intros rq rp fid args. unfold rich_analyze, rich_ret_cval.
  destruct (rich_cenv rp) as [ce|]; [|exact fun_fallback_wf].
  destruct (norepet_b (map fst (rich_funcs rp))); [|exact fun_fallback_wf].
  destruct (fe_find (Z.to_pos fid) (rich_funcs rp)) as [f|]; [|exact fun_fallback_wf].
  apply rt_fun_wf. cbn. constructor.
Qed.

(** The translation of a call takes the callee type from its declaration. *)
Theorem rcallee_declared : forall rp rf,
  In rf (rp_funs rp) ->
  norepet_b (map fst (rich_sigs rp)) = true ->
  rcallee (rich_sigs rp) (rf_id rf) =
  Evar (Z.to_pos (rf_id rf)) (type_of_function (rich_function (rich_sigs rp) rf)).
Proof.
  intros rp rf Hin Hn. unfold rcallee. f_equal.
  assert (G : forall l, In rf l -> norepet_b (map fst (map rich_sig l)) = true ->
            sig_find (Z.to_pos (rf_id rf)) (map rich_sig l) = Some (snd (rich_sig rf))).
  { induction l as [| x r IH]; intros Hi Hr; [contradiction|].
    cbn [map sig_find]. destruct (rich_sig x) as [k ty] eqn:Ex.
    cbn [map fst norepet_b] in Hr. rewrite Ex in Hr. cbn [fst] in Hr.
    apply andb_true_iff in Hr. destruct Hr as [Hr1 Hr2].
    destruct Hi as [-> | Hi].
    - rewrite Ex. cbn [snd]. unfold rich_sig in Ex. injection Ex as <- _.
      rewrite Pos.eqb_refl. reflexivity.
    - destruct (Pos.eqb_spec k (Z.to_pos (rf_id rf))) as [E | E]; [|apply IH; assumption].
      exfalso. apply negb_true_iff in Hr1.
      assert (X : existsb (Pos.eqb k) (map fst (map rich_sig r)) = true).
      { apply existsb_exists. exists (Z.to_pos (rf_id rf)). split.
        - apply in_map_iff. exists (rich_sig rf). split; [reflexivity|].
          apply in_map. exact Hi.
        - apply Pos.eqb_eq. exact E. }
      congruence. }
  unfold rich_sigs. rewrite (G _ Hin Hn). unfold rich_sig, type_of_function, rich_function.
  cbn [snd fn_params fn_return fn_callconv]. unfold type_of_params, rdecls.
  rewrite map_map. reflexivity.
Qed.

(** Observation of an integer result. *)
Theorem rich_ret_obs_int_sound : forall sg r i,
  rich_no_return r = false ->
  gcc sg (rich_ret_cval r) (Vint i) ->
  EngineApi.ob_kind (rich_ret_obs sg r) <> EngineApi.VKBottom /\
  (EngineApi.ob_kind (rich_ret_obs sg r) = EngineApi.VKInt ->
   IvalSpec.bound_le (EngineApi.ob_lo (rich_ret_obs sg r))
     (if sg then Int.signed i else Int.unsigned i) /\
   IvalSpec.bound_ge (EngineApi.ob_hi (rich_ret_obs sg r))
     (if sg then Int.signed i else Int.unsigned i)).
Proof.
  intros sg r i Hn G. unfold rich_ret_obs. rewrite Hn.
  cbn [EngineApi.ob_kind EngineApi.ob_lo EngineApi.ob_hi].
  exact (EngineApi.api_obs_cval_int_sound sg (rich_ret_cval r) _ G).
Qed.
