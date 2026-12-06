(** * SubdivApi: Non-Dependent Extraction API of [SubdividedEval_core]

    Clean OCaml extraction surface for [SubdividedEvalVerified], composed on
    [IvalVerified], [FvalVerified], [CvalueVerified], [ModelVerified],
    [EngineVerified], [SubdivSplit], and [SubdivEval]:
    - abstract value splitting ([api_split_int_set], [api_split_itv],
      [api_split_fval32], [api_split_fval64], [api_split_ival],
      [api_split_cval], [api_split_env_list]);
    - finite / bounded enumeration ([api_enumerate_ival], [api_enumerate_cval]);
    - safe non-linear & influential variable selection
      ([api_select_nonlinear_vars], [api_select_influential_vars]);
    - generic subdivided evaluation & reduction by enumeration
      ([api_subdiv_evaluate], [api_flatten_disjuncts],
      [api_reduce_by_enumeration]);
    - Clight / [EngineApi.mini_expr] subdivided evaluation and reduction
      ([api_subdiv_eval_mini], [api_reduce_enum_mini]) using
      [EvalExprs.engine_eval_ops];
    - constructors and observers for OCaml / differential test harnesses.

    Every type is non-dependent so extraction produces zero [Obj.magic],
    zero [assert false], zero physical equality, and zero mutable state. *)

From Stdlib Require Import ZArith List Bool Lia.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From OffsetmapVerified Require Import TrOffset.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalApi.
From ModelVerified Require Import ModelTypes.
From EngineVerified Require Import EngineTypes AlarmsetSpec.
From EngineVerified Require EvalExprs TransferStmt EngineApi.
From SubdividedEvalVerified Require Import SubdivSplit SubdivEval.

Import ListNotations.
Open Scope Z_scope.

Definition subdiv_sc : Z := CvalApi.sc_default.

Lemma subdiv_sc_ge1 : 1 <= subdiv_sc.
Proof. cbv. congruence. Qed.

(** ========================================================================= *)
(** Section 1: Splitting and Enumeration API                                  *)
(** ========================================================================= *)

Definition api_split_int_set (s : CvalTypes.int_set)
  : option (CvalTypes.int_set * CvalTypes.int_set) :=
  split_int_set s.

Definition api_split_itv (t : IvalSpec.itv)
  : option (IvalSpec.itv * IvalSpec.itv) :=
  split_itv t.

Definition api_split_fval32 (v : FvalSpec.fval 24 128)
  : option (FvalSpec.fval 24 128 * FvalSpec.fval 24 128) :=
  split_fval 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax v.

Definition api_split_fval64 (v : FvalSpec.fval 53 1024)
  : option (FvalSpec.fval 53 1024 * FvalSpec.fval 53 1024) :=
  split_fval 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax v.

Definition api_split_ival (v : CvalTypes.ival)
  : option (CvalTypes.ival * CvalTypes.ival) :=
  split_ival v.

Definition api_split_cval (v : CvalTypes.cval)
  : option (CvalTypes.cval * CvalTypes.cval) :=
  split_cval v.

Definition api_can_subdivide_cval (v : CvalTypes.cval) : bool :=
  can_subdivide_cval v.

Definition api_split_env_list (vs : list CvalTypes.cval)
  : option (list (list CvalTypes.cval)) :=
  split_env_list vs.

Definition api_enumerate_ival (upto : nat) (iv : CvalTypes.ival)
  : list CvalTypes.ival :=
  enumerate_ival upto iv.

Definition api_enumerate_cval (upto : nat) (v : CvalTypes.cval)
  : list CvalTypes.cval :=
  enumerate_cval upto v.

(** ========================================================================= *)
(** Section 2: Selection, Budget, and Generic Subdivided Evaluation API       *)
(** ========================================================================= *)

Definition api_select_nonlinear_vars
  (occs : list lval_occ)
  (lookup : Z -> option CvalTypes.cval) : list Z :=
  select_nonlinear_vars occs lookup.

Definition api_select_influential_vars
  (occs : list lval_occ)
  (lookup : Z -> option CvalTypes.cval) : list Z :=
  select_influential_vars occs lookup.

Definition api_is_enumerable_cval (v : CvalTypes.cval) : bool :=
  is_enumerable_cval v.

Definition api_scale_budget (subdivnb nb : nat) : nat :=
  scale_budget subdivnb nb.

Definition api_subdiv_evaluate
  (subdivnb : nat)
  (compute : list CvalTypes.cval -> subdiv_disjunct)
  (init_hyps : list CvalTypes.cval) : subdiv_disjunct :=
  subdiv_evaluate subdiv_sc subdivnb compute init_hyps.

Definition api_flatten_disjuncts (n : nat) (ds : list subdiv_disjunct)
  : subdiv_disjunct :=
  flatten_disjuncts subdiv_sc n ds.

Definition api_cv_contains_zero (v : CvalTypes.cval) : bool :=
  cv_contains_zero v.

Definition api_cv_contains_non_zero (v : CvalTypes.cval) : bool :=
  cv_contains_non_zero v.

Definition api_cond_may_hold_cval (positive : bool) (v : CvalTypes.cval) : bool :=
  cond_may_hold_cval positive v.

Definition api_reduce_by_enumeration
  (upto : nat)
  (cond_may_hold : CvalTypes.cval -> bool)
  (v : CvalTypes.cval) : CvalTypes.cval :=
  reduce_by_enumeration subdiv_sc upto cond_may_hold v.

(** ========================================================================= *)
(** Section 3: Clight / [mini_expr] Subdivided Evaluation & Reduction         *)
(** ========================================================================= *)

(** Collect temporary variable occurrences from a [mini_expr].
    Clight temporaries are always non-volatile and singleton locations. *)
Fixpoint mini_temp_occs (e : EngineApi.mini_expr) : list lval_occ :=
  match e with
  | EngineApi.MEint _ _ => []
  | EngineApi.MEfloat _ _ => []
  | EngineApi.MEtemp id _ => [mk_lval_occ id false true]
  | EngineApi.MEvar _ _ => []
  | EngineApi.MEderef a _ => mini_temp_occs a
  | EngineApi.MEaddrof a _ => mini_temp_occs a
  | EngineApi.MEfield a _ _ => mini_temp_occs a
  | EngineApi.MEunop _ a _ => mini_temp_occs a
  | EngineApi.MEbinop _ a1 a2 _ => mini_temp_occs a1 ++ mini_temp_occs a2
  | EngineApi.MEcast a _ => mini_temp_occs a
  | EngineApi.MEindex a i _ => mini_temp_occs a ++ mini_temp_occs i
  end.

Definition api_mini_temp_occs (e : EngineApi.mini_expr) : list lval_occ :=
  mini_temp_occs e.

Definition read_temp_cval (st : abs_state) (id : Z) : option CvalTypes.cval :=
  match st with
  | ASBottom => None
  | ASState tm _ _ =>
      match am_find id tm with
      | Some tv => Some tv.(tv_val)
      | None => None
      end
  end.

Definition write_temp_cval (st : abs_state) (id : Z) (cv : CvalTypes.cval) : abs_state :=
  match st with
  | ASBottom => ASBottom
  | ASState tm mem al =>
      match am_find id tm with
      | Some tv =>
          if CvalSpec.cv_is_bottom cv then ASBottom
          else ASState (am_add id (mk_tval tv.(tv_signed) cv) tm) mem al
      | None => st
      end
  end.

Fixpoint write_temp_list (st : abs_state) (ids : list Z) (hyps : list CvalTypes.cval)
  : abs_state :=
  match ids, hyps with
  | id :: ids', cv :: hyps' =>
      write_temp_list (write_temp_cval st id cv) ids' hyps'
  | _, _ => st
  end.

Fixpoint read_temp_list (st : abs_state) (ids : list Z) : list CvalTypes.cval :=
  match ids with
  | [] => []
  | id :: ids' =>
      match read_temp_cval st id with
      | Some cv => cv :: read_temp_list st ids'
      | None => CvalSpec.cv_top :: read_temp_list st ids'
      end
  end.

(** Evaluate a [mini_expr] on an [abs_state] with subdivision budget [subdivnb]
    over all multi-occurrence temporaries. *)
Definition api_subdiv_eval_mini
  (ax : actx) (site : Z) (subdivnb : nat)
  (e : EngineApi.mini_expr) (st : abs_state)
  : CvalTypes.cval * alarmset :=
  let ce := EngineApi.mini_expr_to_clight e in
  let ops := EvalExprs.engine_eval_ops in
  match st with
  | ASBottom => (CvalSpec.cv_bottom, as_none)
  | ASState _ _ _ =>
      let vars := select_nonlinear_vars (mini_temp_occs e) (read_temp_cval st) in
      match vars with
      | [] => ops.(ev_expr) ax site ce st
      | _ :: _ =>
          let init_hyps := read_temp_list st vars in
          let compute := fun hyps =>
            let st' := write_temp_list st vars hyps in
            let res := ops.(ev_expr) ax site ce st' in
            mk_disjunct hyps (fst res) (snd res) in
          let d := subdiv_evaluate subdiv_sc subdivnb compute init_hyps in
          (d.(sd_val), d.(sd_alarms))
      end
  end.

(** Reduce an [abs_state] under guard [e = positive] by enumerating the first
    influential temporary in [e] up to [upto]. *)
Definition api_reduce_enum_mini
  (ax : actx) (site : Z) (upto : nat) (positive : bool)
  (e : EngineApi.mini_expr) (st : abs_state) : abs_state :=
  let ce := EngineApi.mini_expr_to_clight e in
  let ops := EvalExprs.engine_eval_ops in
  match st with
  | ASBottom => ASBottom
  | ASState _ _ _ =>
      let vars := select_influential_vars (mini_temp_occs e) (read_temp_cval st) in
      match vars with
      | [] => st
      | id :: _ =>
          match read_temp_cval st id with
          | None => st
          | Some v =>
              let cond_may_hold := fun sv =>
                let st' := write_temp_cval st id sv in
                let res := ops.(ev_expr) ax site ce st' in
                cond_may_hold_cval positive (fst res) in
              let v' := reduce_by_enumeration subdiv_sc upto cond_may_hold v in
              write_temp_cval st id v'
          end
      end
  end.

(** ========================================================================= *)
(** Section 4: Constructors and Observers for OCaml Harnesses                 *)
(** ========================================================================= *)

Definition api_cv_range (lo hi : Z) : CvalTypes.cval :=
  if lo <=? hi then
    CvalTypes.CVMap [(CvalTypes.base_null, CvalTypes.ITop (inject_range (Some lo) (Some hi)))]
  else CvalSpec.cv_bottom.

Definition api_cv_f64_range (lo hi : flt 53 1024) (has_nan : bool) : CvalTypes.cval :=
  match FvalSpec.inject 53 1024 has_nan lo hi with
  | FvalSpec.Bottom => CvalSpec.cv_bottom
  | FvalSpec.Value fv => CvalSpec.cv_inject_float64 fv
  end.

Definition api_cv_f32_range (lo hi : flt 24 128) (has_nan : bool) : CvalTypes.cval :=
  match FvalSpec.inject 24 128 has_nan lo hi with
  | FvalSpec.Bottom => CvalSpec.cv_bottom
  | FvalSpec.Value fv => CvalSpec.cv_inject_float32 fv
  end.

Definition api_cv_is_bottom (v : CvalTypes.cval) : bool :=
  CvalSpec.cv_is_bottom v.

Definition api_cv_int_min (v : CvalTypes.cval) : option Z :=
  cv_int_min v.

Definition api_cv_int_max (v : CvalTypes.cval) : option Z :=
  cv_int_max v.

Definition api_disjunct_val (d : subdiv_disjunct) : CvalTypes.cval :=
  d.(sd_val).

Definition api_disjunct_alarms (d : subdiv_disjunct) : alarmset :=
  d.(sd_alarms).

Definition api_disjunct_hyps (d : subdiv_disjunct) : list CvalTypes.cval :=
  d.(sd_hyps).

Definition api_make_state (temps : list (Z * (bool * CvalTypes.cval))) : abs_state :=
  let tm :=
    fold_left (fun acc kv =>
      let id := fst kv in
      let sg := fst (snd kv) in
      let cv := snd (snd kv) in
      if 0 <? id then am_add id (mk_tval sg cv) acc else acc)
      temps [] in
  ASState tm MTop as_none.

Definition api_empty_actx : actx :=
  mk_actx (fun b => if Z.eqb b 0 then mk_base_info BKNull VInvalid false
                    else mk_base_info BKLocal VInvalid false)
          [] (Maps.PTree.empty _).

Definition api_exported_ops : Z := 34.

(** ========================================================================= *)
(** Section 5: API-Surface Theorems (Closed under the global context)         *)
(** ========================================================================= *)

Theorem api_split_cval_sound : forall v v1 v2 c,
  CvalTypes.wf_cval subdiv_sc v ->
  api_split_cval v = Some (v1, v2) ->
  CvalTypes.wf_cval subdiv_sc v1 /\
  CvalTypes.wf_cval subdiv_sc v2 /\
  (CvalTypes.gamma_cval v c <-> CvalTypes.gamma_cval v1 c \/ CvalTypes.gamma_cval v2 c).
Proof.
  intros v v1 v2 c Hwf H.
  destruct (split_cval_wf subdiv_sc v v1 v2 Hwf H) as [W1 W2].
  split; [exact W1 | split; [exact W2 |]].
  exact (split_cval_cover subdiv_sc v v1 v2 c Hwf H).
Qed.

Theorem api_subdiv_evaluate_sound : forall subdivnb compute init_hyps cs c_res I,
  compute_wf subdiv_sc (length init_hyps) compute ->
  Forall (CvalTypes.wf_cval subdiv_sc) init_hyps ->
  Forall2 CvalTypes.gamma_cval init_hyps cs ->
  (forall hyps, length hyps = length init_hyps ->
     Forall (CvalTypes.wf_cval subdiv_sc) hyps ->
     Forall2 CvalTypes.gamma_cval hyps cs ->
     CvalTypes.gamma_cval (compute hyps).(sd_val) c_res /\
     as_holds I (compute hyps).(sd_alarms)) ->
  let d := api_subdiv_evaluate subdivnb compute init_hyps in
  wf_disjunct subdiv_sc (length init_hyps) d /\
  CvalTypes.gamma_cval d.(sd_val) c_res /\
  as_holds I d.(sd_alarms) /\
  Forall2 CvalTypes.gamma_cval d.(sd_hyps) cs.
Proof.
  intros subdivnb compute init_hyps cs c_res I Hcw Hinit Hcs Hsound.
  unfold api_subdiv_evaluate.
  split; [apply subdiv_evaluate_wf; auto using subdiv_sc_ge1 |].
  split; [eapply subdiv_evaluate_value_sound; eauto using subdiv_sc_ge1;
          intros; apply Hsound; auto |].
  split; [eapply subdiv_evaluate_alarms_sound; eauto using subdiv_sc_ge1;
          intros; apply Hsound; auto |].
  eapply subdiv_evaluate_hyps_sound; eauto using subdiv_sc_ge1.
  intros; apply Hsound; auto.
Qed.

Theorem api_reduce_by_enumeration_sound : forall upto cond_may_hold v c,
  CvalTypes.wf_cval subdiv_sc v ->
  CvalTypes.gamma_cval v c ->
  (forall sv, CvalTypes.wf_cval subdiv_sc sv -> CvalTypes.gamma_cval sv c -> cond_may_hold sv = true) ->
  CvalTypes.wf_cval subdiv_sc (api_reduce_by_enumeration upto cond_may_hold v) /\
  CvalTypes.gamma_cval (api_reduce_by_enumeration upto cond_may_hold v) c.
Proof.
  intros upto cond_may_hold v c Hwf Hgam Hcond.
  unfold api_reduce_by_enumeration.
  split.
  - apply reduce_by_enumeration_wf; auto using subdiv_sc_ge1.
  - apply reduce_by_enumeration_sound; auto using subdiv_sc_ge1.
Qed.

Theorem api_cv_range_wf : forall lo hi,
  CvalTypes.wf_cval subdiv_sc (api_cv_range lo hi).
Proof.
  intros lo hi. unfold api_cv_range.
  destruct (Z.leb_spec lo hi) as [Hle | Hgt]; [| apply CvalSpec.cv_bottom_wf].
  split; [exact I | constructor; [| constructor]].
  unfold CvalTypes.wf_cval_entry, CvalTypes.base_null; simpl.
  split; [lia | split; [apply inject_range_wf; exact Hle | split; [exact I | intros; lia]]].
Qed.
