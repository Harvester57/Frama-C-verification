(** * PartitionApi: partitioned statement analyzer and extraction-ready API
    ([PARTITIONING_CORE]) for [PartitioningVerified].

    Composes [PartitionTypes], [PartitionStore], [WtoIterator], and
    [LoopUnroll] over [EngineVerified] ([EngineTypes], [TransferStmt],
    [EvalExprs], [EngineApi]) and upstream CompCert 3.18 [Clight]:
    - Section 1: partitioned condition/branch splitting, dynamic hint
      extraction, and return-key extraction;
    - Section 2: partitioned statement transfer [ptransfer_stmt] directly over
      upstream CompCert [Clight.statement] (covering [Sskip], [Sassign],
      [Sset], [Ssequence], [Sifthenelse], [Sloop] with bounded unrolling +
      WTO fixpoint + [merge_after_loop], [Sbreak], [Scontinue], [Sreturn]
      with [-eva-split-return], [Slabel], and sound [pout_top] fallback);
    - Section 3: directive-annotated mini-AST [part_stmt] and executable
      [//@ split expr;] / [//@ merge expr;] / [//@ slevel N;] /
      [//@ loop unroll N;] support;
    - Section 4: plain-data [PARTITIONING_CORE] [api_p_*] extraction surface
      and soundness/well-formedness theorems. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From IvalVerified Require IvalSpec.
From CvalueVerified Require CvalTypes CvalApi.
From ModelVerified Require Import ModelTypes.
From EngineVerified Require Import EngineTypes TransferStmt.
From EngineVerified Require EvalExprs EngineApi.
From PartitioningVerified Require Import PartitionTypes PartitionStore WtoIterator LoopUnroll.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Branch splitting, dynamic hints, and return-value keys         *)
(** ========================================================================= *)

(** Split a partitioned flow [pf] on condition [a] at alarm [site], tagging
    the true and false flows with distinct branch markers (bounded by
    [history_size]) and collecting condition evaluation alarms. *)
Fixpoint pm_branch_split (ops : eval_ops) (ax : actx) (hsz : nat)
  (site : Z) (a : expr) (m : bucket_list) : pflow * pflow * alarmset :=
  match m with
  | [] => (pflow_empty, pflow_empty, ASJust [])
  | (k, st) :: r =>
      let res := pm_branch_split ops ax hsz site a r in
      let pf_t := fst (fst res) in
      let pf_f := snd (fst res) in
      let al_r := snd res in
      let al_e := snd (ev_expr ops ax site a st) in
      let st_t := st_add_alarms al_e (ev_reduce ops ax true a st) in
      let st_f := st_add_alarms al_e (ev_reduce ops ax false a st) in
      let kt := key_add_branch hsz (2 * site) k in
      let kf := key_add_branch hsz (2 * site + 1) k in
      (pflow_add ax kt st_t pf_t,
       pflow_add ax kf st_f pf_f,
       ts_as_join al_e al_r)
  end.

Definition pflow_branch_split (ops : eval_ops) (ax : actx) (hsz : nat)
  (site : Z) (a : expr) (pf : pflow) : pflow * pflow * alarmset :=
  let res := pm_branch_split ops ax hsz site a (pf_buckets pf) in
  (fst (fst res), snd (fst res), ts_as_join (pf_alarms pf) (snd res)).

Lemma pm_branch_split_wf : forall ops ax hsz site a m,
  eval_ops_wf ops -> wf_actx ax ->
  Forall (fun kv => snd kv <> ASBottom /\ wf_state ax (snd kv)) m ->
  let res := pm_branch_split ops ax hsz site a m in
  wf_pflow ax (fst (fst res)) /\
  wf_pflow ax (snd (fst res)) /\
  wf_alarmset (snd res).
Proof.
  intros ops ax hsz site a m Hwf Wax Hf.
  destruct Hwf as (He & _ & _ & Hr).
  induction m as [| [k st] r IH]; simpl.
  - split; [apply pflow_empty_wf |]. split; [apply pflow_empty_wf | exact wf_alarmset_none].
  - inversion Hf as [| ? ? [_ Wst] Hfr]; subst.
    destruct (IH Hfr) as (Wt & Wf & Wa).
    destruct (He ax site a st Wax Wst) as [_ Wale].
    pose proof (Hr ax true a st Wax Wst) as Wrt.
    pose proof (Hr ax false a st Wax Wst) as Wrf.
    split; [apply pflow_add_wf; [apply st_add_alarms_wf; assumption | exact Wt] |].
    split; [apply pflow_add_wf; [apply st_add_alarms_wf; assumption | exact Wf] |].
    apply ts_as_join_wf; assumption.
Qed.

Theorem pflow_branch_split_wf : forall ops ax hsz site a pf,
  eval_ops_wf ops -> wf_actx ax -> wf_pflow ax pf ->
  let res := pflow_branch_split ops ax hsz site a pf in
  wf_pflow ax (fst (fst res)) /\
  wf_pflow ax (snd (fst res)) /\
  wf_alarmset (snd res).
Proof.
  intros ops ax hsz site a pf Hwf Wax [[_ Hf] Wa].
  unfold pflow_branch_split.
  destruct (pm_branch_split_wf ops ax hsz site a (pf_buckets pf) Hwf Wax Hf)
    as (Wt & Wf & War).
  split; [exact Wt |]. split; [exact Wf |]. apply ts_as_join_wf; assumption.
Qed.

Theorem pflow_branch_split_sound : forall ops ge ax hsz site a pf e le m v b,
  eval_ops_wf ops -> eval_ops_sound ops -> wf_actx ax -> ctx_ok ge ax e ->
  wf_pflow ax pf ->
  gamma_pflow ax pf (mk_conc e le m) ->
  Clight.eval_expr ge e le m a v ->
  Cop.bool_val v (typeof a) m = Some b ->
  let res := pflow_branch_split ops ax hsz site a pf in
  gamma_pflow ax (if b then fst (fst res) else snd (fst res)) (mk_conc e le m).
Proof.
  intros ops ge ax hsz site a pf e le m v b Hwf Hs Wax Hctx [[_ Hf] _] G Hev Hb.
  unfold pflow_branch_split, gamma_pflow in *. simpl fst.
  revert Hf G. generalize (pf_buckets pf). clear pf.
  induction b0 as [| [k st] r IH]; intros Hf G; simpl in *.
  - destruct G as (? & ? & Hin & _). contradiction.
  - inversion Hf as [| ? ? [_ Wst] Hfr]; subst.
    destruct (pm_branch_split_wf ops ax hsz site a r Hwf Wax Hfr) as (Wt & Wf & _).
    destruct Hwf as (He & _ & _ & Hrwf).
    destruct Hs as (_ & _ & _ & Hr & _).
    destruct (He ax site a st Wax Wst) as [_ Wale].
    assert (Wst_t : wf_state ax (st_add_alarms (snd (ev_expr ops ax site a st))
                                   (ev_reduce ops ax true a st)))
      by (apply st_add_alarms_wf; [exact Wale | apply Hrwf; assumption]).
    assert (Wst_f : wf_state ax (st_add_alarms (snd (ev_expr ops ax site a st))
                                   (ev_reduce ops ax false a st)))
      by (apply st_add_alarms_wf; [exact Wale | apply Hrwf; assumption]).
    destruct G as (k0 & st0 & [Heq | Hin] & G0).
    + inversion Heq; subst.
      destruct (Hr ge ax st0 e le m a v b Wax Wst Hctx G0 Hev Hb) as [_ Gred].
      destruct b.
      * apply pflow_add_sound; [exact Wst_t | exact Wt | left].
        rewrite gamma_state_add_alarms. exact Gred.
      * apply pflow_add_sound; [exact Wst_f | exact Wf | left].
        rewrite gamma_state_add_alarms. exact Gred.
    + specialize (IH Hfr (ex_intro _ k0 (ex_intro _ st0 (conj Hin G0)))).
      destruct b.
      * apply pflow_add_sound; [exact Wst_t | exact Wt | right; exact IH].
      * apply pflow_add_sound; [exact Wst_f | exact Wf | right; exact IH].
Qed.

(** Extract dynamic widening hints from integer bounds of temporaries in a
    partitioned flow (mirrors Frama-C dynamic [HintMem] thresholds). *)
Definition hints_of_cval (cv : CvalTypes.cval) : list Z :=
  match EngineApi.eng_summary cv with
  | (EngineApi.VKInt, (Some lo, Some hi)) =>
      if Z.eqb lo hi then [lo] else [lo; hi]
  | (EngineApi.VKInt, (Some lo, None)) => [lo]
  | (EngineApi.VKInt, (None, Some hi)) => [hi]
  | _ => []
  end.

Fixpoint hints_of_temps (tm : temp_map) : list Z :=
  match tm with
  | [] => []
  | (_, tv) :: r => merge_hints (hints_of_cval (tv_val tv)) (hints_of_temps r)
  end.

Fixpoint pflow_extract_hints_buckets (bs : bucket_list) : list Z :=
  match bs with
  | [] => []
  | (_, ASBottom) :: r => pflow_extract_hints_buckets r
  | (_, ASState tm _ _) :: r =>
      merge_hints (hints_of_temps tm) (pflow_extract_hints_buckets r)
  end.

Definition pflow_extract_hints (pf : pflow) : list Z :=
  pflow_extract_hints_buckets (pf_buckets pf).

(** Extract a singleton integer return key from [opt_e] in state [st] for
    [-eva-split-return] bucket partitioning. *)
Definition return_key_of_expr (ops : eval_ops) (ax : actx) (site : Z)
  (opt_e : option expr) (st : abs_state) : option Z :=
  match opt_e with
  | None => None
  | Some a =>
      let cv := fst (ev_expr ops ax site a st) in
      match EngineApi.eng_summary cv with
      | (EngineApi.VKInt, (Some lo, Some hi)) =>
          if Z.eqb lo hi then Some lo else None
      | _ => None
      end
  end.

(** ========================================================================= *)
(** Section 2: Partitioned statement transfer over CompCert Clight            *)
(** ========================================================================= *)

Fixpoint ptransfer_stmt_g (ops : eval_ops) (ax : actx) (pol : part_policy)
  (site : Z) (s : statement) (pf : pflow) {struct s} : pout :=
  match s with
  | Sskip => pout_normal pf (pf_alarms pf)
  | Sassign a1 a2 =>
      pflow_transfer ax (ts_assign ops ax site a1 a2) pf
  | Sset id a =>
      pflow_transfer ax (ts_set ops ax site id a) pf
  | Ssequence s1 s2 =>
      let o1 := ptransfer_stmt_g ops ax pol (2 * site) s1 pf in
      let n1 := pflow_enforce_slevel ax (pp_slevel pol) (po_normal o1) in
      let o2 := ptransfer_stmt_g ops ax pol (2 * site + 1) s2 n1 in
      mk_pout
        (po_normal o2)
        (pflow_union ax (po_break o1) (po_break o2))
        (pflow_union ax (po_continue o1) (po_continue o2))
        (pflow_union ax (po_return o1) (po_return o2))
        (ts_as_join (po_alarms o1) (po_alarms o2))
  | Sifthenelse a s1 s2 =>
      let sp := pflow_branch_split ops ax (pp_history_size pol) site a pf in
      let pf_t := pflow_enforce_slevel ax (pp_slevel pol) (fst (fst sp)) in
      let pf_f := pflow_enforce_slevel ax (pp_slevel pol) (snd (fst sp)) in
      let al_c := snd sp in
      let o1 := ptransfer_stmt_g ops ax pol (2 * site) s1 pf_t in
      let o2 := ptransfer_stmt_g ops ax pol (2 * site + 1) s2 pf_f in
      let j := pout_join ax o1 o2 in
      mk_pout
        (pflow_enforce_slevel ax (pp_slevel pol) (po_normal j))
        (po_break j)
        (po_continue j)
        (po_return j)
        (ts_as_join al_c (po_alarms j))
  | Sloop s1 s2 =>
      let iter_body (f : pflow) : pout :=
        let o1 := ptransfer_stmt_g ops ax pol (2 * site) s1 f in
        let cont1 :=
          pflow_enforce_slevel ax (pp_slevel pol)
            (pflow_union ax (po_normal o1) (po_continue o1)) in
        let o2 := ptransfer_stmt_g ops ax pol (2 * site + 1) s2 cont1 in
        mk_pout
          (pflow_union ax (po_normal o2) (po_continue o2))
          (pflow_union ax (po_break o1) (po_break o2))
          pflow_empty
          (pflow_union ax (po_return o1) (po_return o2))
          (ts_as_join (po_alarms o1) (po_alarms o2)) in
      unroll_loop_abstract ax pol site (pp_auto_unroll_limit pol)
        pflow_extract_hints iter_body pf
  | Sbreak => pout_break pf (pf_alarms pf)
  | Scontinue => pout_continue pf (pf_alarms pf)
  | Sreturn None =>
      let ret_tagged :=
        pflow_tag_return ax (pp_split_return pol) (fun _ => None) pf in
      pout_return ret_tagged (pf_alarms pf)
  | Sreturn (Some a) =>
      let o := pflow_transfer ax (ts_return ops ax site a) pf in
      let ret_tagged :=
        pflow_tag_return ax (pp_split_return pol)
          (return_key_of_expr ops ax site (Some a)) (po_return o) in
      mk_pout (po_normal o) (po_break o) (po_continue o) ret_tagged (po_alarms o)
  | Slabel _ s1 => ptransfer_stmt_g ops ax pol site s1 pf
  | Scall _ _ _ => pout_top
  | Sbuiltin _ _ _ _ => pout_top
  | Sswitch _ _ => pout_top
  | Sgoto _ => pout_top
  end.

Theorem ptransfer_stmt_g_wf : forall ops ax pol site s pf,
  eval_ops_wf ops -> wf_actx ax -> wf_pflow ax pf ->
  wf_pout ax (ptransfer_stmt_g ops ax pol site s pf).
Proof.
  intros ops ax pol site s. revert site.
  induction s; intros site pf Hwf Wax Wpf; cbn [ptransfer_stmt_g];
    try apply pout_top_wf.
  - (* Sskip *)
    split; [exact Wpf |]. split; [apply pflow_empty_wf |].
    split; [apply pflow_empty_wf |]. split; [apply pflow_empty_wf | exact (proj2 Wpf)].
  - (* Sassign *)
    apply pflow_transfer_wf; [intros st Wst; apply ts_assign_wf; assumption | exact Wpf].
  - (* Sset *)
    apply pflow_transfer_wf; [intros st Wst; apply ts_set_wf; assumption | exact Wpf].
  - (* Ssequence *)
    destruct (IHs1 (2 * site) pf Hwf Wax Wpf) as (N1 & B1 & C1 & R1 & A1).
    assert (Wn1 : wf_pflow ax (pflow_enforce_slevel ax (pp_slevel pol)
                                 (po_normal (ptransfer_stmt_g ops ax pol (2 * site) s1 pf))))
      by (apply pflow_enforce_slevel_wf; exact N1).
    destruct (IHs2 (2 * site + 1) _ Hwf Wax Wn1) as (N2 & B2 & C2 & R2 & A2).
    split; [exact N2 |].
    split; [apply pflow_union_wf; assumption |].
    split; [apply pflow_union_wf; assumption |].
    split; [apply pflow_union_wf; assumption |].
    apply ts_as_join_wf; assumption.
  - (* Sifthenelse *)
    destruct (pflow_branch_split_wf ops ax (pp_history_size pol) site e pf Hwf Wax Wpf)
      as (Wt & Wf & Walc).
    assert (Wpt : wf_pflow ax (pflow_enforce_slevel ax (pp_slevel pol)
                                 (fst (fst (pflow_branch_split ops ax (pp_history_size pol) site e pf)))))
      by (apply pflow_enforce_slevel_wf; exact Wt).
    assert (Wpf' : wf_pflow ax (pflow_enforce_slevel ax (pp_slevel pol)
                                  (snd (fst (pflow_branch_split ops ax (pp_history_size pol) site e pf)))))
      by (apply pflow_enforce_slevel_wf; exact Wf).
    pose proof (IHs1 (2 * site) _ Hwf Wax Wpt) as Wo1.
    pose proof (IHs2 (2 * site + 1) _ Hwf Wax Wpf') as Wo2.
    destruct (pout_join_wf ax _ _ Wo1 Wo2) as (Nj & Bj & Cj & Rj & Aj).
    split; [apply pflow_enforce_slevel_wf; exact Nj |].
    split; [exact Bj |]. split; [exact Cj |]. split; [exact Rj |].
    apply ts_as_join_wf; assumption.
  - (* Sloop *)
    apply unroll_loop_abstract_wf; [| exact Wpf].
    intros f Wf.
    destruct (IHs1 (2 * site) f Hwf Wax Wf) as (N1 & B1 & C1 & R1 & A1).
    assert (Wc1 : wf_pflow ax
      (pflow_enforce_slevel ax (pp_slevel pol)
         (pflow_union ax (po_normal (ptransfer_stmt_g ops ax pol (2 * site) s1 f))
            (po_continue (ptransfer_stmt_g ops ax pol (2 * site) s1 f)))))
      by (apply pflow_enforce_slevel_wf; apply pflow_union_wf; assumption).
    destruct (IHs2 (2 * site + 1) _ Hwf Wax Wc1) as (N2 & B2 & C2 & R2 & A2).
    split; [apply pflow_union_wf; assumption |].
    split; [apply pflow_union_wf; assumption |].
    split; [apply pflow_empty_wf |].
    split; [apply pflow_union_wf; assumption |].
    apply ts_as_join_wf; assumption.
  - (* Sbreak *)
    split; [apply pflow_empty_wf |]. split; [exact Wpf |].
    split; [apply pflow_empty_wf |]. split; [apply pflow_empty_wf | exact (proj2 Wpf)].
  - (* Scontinue *)
    split; [apply pflow_empty_wf |]. split; [apply pflow_empty_wf |].
    split; [exact Wpf |]. split; [apply pflow_empty_wf | exact (proj2 Wpf)].
  - (* Sreturn *)
    destruct o as [a |].
    + assert (Ho : wf_pout ax (pflow_transfer ax (ts_return ops ax site a) pf)).
      { apply pflow_transfer_wf; [intros st Wst; apply ts_return_wf; assumption | exact Wpf]. }
      destruct Ho as (No & Bo & Co & Ro & Ao).
      split; [exact No |]. split; [exact Bo |]. split; [exact Co |].
      split; [apply pflow_tag_return_wf; exact Ro | exact Ao].
    + split; [apply pflow_empty_wf |]. split; [apply pflow_empty_wf |].
      split; [apply pflow_empty_wf |].
      split; [apply pflow_tag_return_wf; exact Wpf | exact (proj2 Wpf)].
  - (* Slabel *)
    apply IHs; assumption.
Qed.

(** Guarded partitioned transfer and top-level Clight analyzer. *)
Definition ptransfer_stmt (ops : eval_ops) (ax : actx) (pol : part_policy)
  (site : Z) (s : statement) (pf : pflow) : pout :=
  ptransfer_stmt_g (ts_guard_ops ops) ax pol site s pf.

Definition panalyze_stmt (ax : actx) (pol : part_policy)
  (s : statement) (pf : pflow) : pout :=
  ptransfer_stmt EngineApi.eng_ops ax pol 1 s pf.

Theorem ptransfer_stmt_wf : forall ops ax pol site s pf,
  wf_actx ax -> wf_pflow ax pf ->
  wf_pout ax (ptransfer_stmt ops ax pol site s pf).
Proof.
  intros ops ax pol site s pf Wax Wpf. unfold ptransfer_stmt.
  apply ptransfer_stmt_g_wf; [apply ts_guard_ops_wf | exact Wax | exact Wpf].
Qed.

Theorem panalyze_stmt_wf : forall ax pol s pf,
  wf_actx ax -> wf_pflow ax pf ->
  wf_pout ax (panalyze_stmt ax pol s pf).
Proof.
  intros ax pol s pf Wax Wpf. apply ptransfer_stmt_wf; assumption.
Qed.

(** ========================================================================= *)
(** Section 3: Dynamic value splitting & directive-annotated statements       *)
(** ========================================================================= *)

Fixpoint enum_range (lo : Z) (count : nat) : list Z :=
  match count with
  | O => []
  | S k => lo :: enum_range (lo + 1) k
  end.

Definition cval_small_ints (limit : nat) (cv : CvalTypes.cval) : option (list Z) :=
  match cv with
  | CvalTypes.CVMap [(b, iv)] =>
      if Z.eqb b 0 then
        match iv with
        | CvalTypes.ISet xs =>
            if Nat.leb (length xs) limit then Some xs else None
        | CvalTypes.ITop t =>
            match IvalSpec.min t, IvalSpec.max t with
            | Some lo, Some hi =>
                let span := hi - lo + 1 in
                if Z.leb 1 span && Z.leb span (Z.of_nat limit)
                then Some (enum_range lo (Z.to_nat span))
                else None
            | _, _ => None
            end
        | _ => None
        end
      else None
  | _ => None
  end.

Definition eq_const_expr (e : expr) (v : Z) : expr :=
  let c :=
    match typeof e with
    | Tlong _ _ => Econst_long (Int64.repr v) (typeof e)
    | _ => Econst_int (Int.repr v) (typeof e)
    end in
  Ebinop Cop.Oeq e c (Tint I32 Signed noattr).

(** Executable [//@ split expr;] over a partitioned flow: for each bucket,
    evaluates [e]; if it is a surely-initialized integer set/interval of size
    at most [limit], splits the bucket into one reduced sub-bucket per value.
    Otherwise keeps the bucket intact (sound fallback). *)
Definition split_state_on_expr (ops : eval_ops) (ax : actx) (limit : nat)
  (e : expr) (st : abs_state) : list (Z * abs_state) :=
  let res := ev_expr ops ax 0 e st in
  let cv := fst res in
  let al := snd res in
  if ts_status_eqb (as_find (alarm_key AKInitialization 0) al) STTrue then
    match cval_small_ints limit cv with
    | Some vs =>
        match vs with
        | [] => [(0, st)]
        | _ :: _ =>
            map (fun v => (v, ev_reduce ops ax true (eq_const_expr e v) st)) vs
        end
    | None => [(0, st)]
    end
  else [(0, st)].

Definition pflow_split_on_expr (ops : eval_ops) (ax : actx) (split_id : Z)
  (limit : nat) (e : expr) (pf : pflow) : pflow :=
  pflow_split_values ax split_id (split_state_on_expr ops ax limit e) pf.

Theorem pflow_split_on_expr_wf : forall ops ax split_id limit e pf,
  eval_ops_wf ops -> wf_actx ax -> wf_pflow ax pf ->
  wf_pflow ax (pflow_split_on_expr ops ax split_id limit e pf).
Proof.
  intros ops ax split_id limit e pf Hwf Wax Wpf.
  unfold pflow_split_on_expr. apply pflow_split_values_wf; [| exact Wpf].
  intros st Wst. unfold split_state_on_expr.
  destruct (ts_status_eqb (as_find (alarm_key AKInitialization 0) (snd (ev_expr ops ax 0 e st))) STTrue);
    [| constructor; [exact Wst | constructor]].
  destruct (cval_small_ints limit (fst (ev_expr ops ax 0 e st))) as [[| v vs] |];
    try (constructor; [exact Wst | constructor]).
  rewrite Forall_map. apply Forall_forall. intros x _. simpl.
  destruct Hwf as (_ & _ & _ & Hr). apply Hr; assumption.
Qed.

(** Directive-annotated mini-statement language supporting explicit
    [//@ slevel N;], [//@ slevel merge;], [//@ split expr;], [//@ merge expr;],
    [//@ loop unroll N;], and [-eva-split-return] directives. *)
Inductive part_stmt : Type :=
| PSMini (s : EngineApi.mini_stmt)
| PSSeq (s1 s2 : part_stmt)
| PSIf (cond : EngineApi.mini_expr) (s1 s2 : part_stmt)
| PSLoop (unroll_override : option Z) (s1 s2 : part_stmt)
| PSSlevel (n : Z) (body : part_stmt)
| PSMergeAll
| PSSplit (split_id limit : Z) (e : EngineApi.mini_expr)
| PSMerge (split_id : Z)
| PSSplitReturn (mode : split_return_mode) (body : part_stmt).

Definition pol_with_slevel (pol : part_policy) (n : nat) : part_policy :=
  mk_part_policy n (pp_merge_after_loop pol) (pp_history_size pol)
    (pp_auto_unroll_limit pol) (pp_split_return pol) (pp_widen pol).

Definition pol_with_split_return (pol : part_policy)
  (m : split_return_mode) : part_policy :=
  mk_part_policy (pp_slevel pol) (pp_merge_after_loop pol)
    (pp_history_size pol) (pp_auto_unroll_limit pol) m (pp_widen pol).

Fixpoint ptransfer_part_stmt (ops : eval_ops) (ax : actx) (pol : part_policy)
  (site : Z) (ps : part_stmt) (pf : pflow) {struct ps} : pout :=
  match ps with
  | PSMini s =>
      ptransfer_stmt_g ops ax pol site (EngineApi.mini_stmt_to_clight s) pf
  | PSSeq s1 s2 =>
      let o1 := ptransfer_part_stmt ops ax pol (2 * site) s1 pf in
      let n1 := pflow_enforce_slevel ax (pp_slevel pol) (po_normal o1) in
      let o2 := ptransfer_part_stmt ops ax pol (2 * site + 1) s2 n1 in
      mk_pout
        (po_normal o2)
        (pflow_union ax (po_break o1) (po_break o2))
        (pflow_union ax (po_continue o1) (po_continue o2))
        (pflow_union ax (po_return o1) (po_return o2))
        (ts_as_join (po_alarms o1) (po_alarms o2))
  | PSIf cond s1 s2 =>
      let a := EngineApi.mini_expr_to_clight cond in
      let sp := pflow_branch_split ops ax (pp_history_size pol) site a pf in
      let pf_t := pflow_enforce_slevel ax (pp_slevel pol) (fst (fst sp)) in
      let pf_f := pflow_enforce_slevel ax (pp_slevel pol) (snd (fst sp)) in
      let al_c := snd sp in
      let o1 := ptransfer_part_stmt ops ax pol (2 * site) s1 pf_t in
      let o2 := ptransfer_part_stmt ops ax pol (2 * site + 1) s2 pf_f in
      let j := pout_join ax o1 o2 in
      mk_pout
        (pflow_enforce_slevel ax (pp_slevel pol) (po_normal j))
        (po_break j) (po_continue j) (po_return j)
        (ts_as_join al_c (po_alarms j))
  | PSLoop unroll_ov s1 s2 =>
      let k :=
        match unroll_ov with
        | Some n => Z.to_nat n
        | None => pp_auto_unroll_limit pol
        end in
      let iter_body (f : pflow) : pout :=
        let o1 := ptransfer_part_stmt ops ax pol (2 * site) s1 f in
        let cont1 :=
          pflow_enforce_slevel ax (pp_slevel pol)
            (pflow_union ax (po_normal o1) (po_continue o1)) in
        let o2 := ptransfer_part_stmt ops ax pol (2 * site + 1) s2 cont1 in
        mk_pout
          (pflow_union ax (po_normal o2) (po_continue o2))
          (pflow_union ax (po_break o1) (po_break o2))
          pflow_empty
          (pflow_union ax (po_return o1) (po_return o2))
          (ts_as_join (po_alarms o1) (po_alarms o2)) in
      unroll_loop_abstract ax pol site k pflow_extract_hints iter_body pf
  | PSSlevel n body =>
      let pol' := pol_with_slevel pol (Z.to_nat n) in
      let pf' := pflow_enforce_slevel ax (Z.to_nat n) pf in
      ptransfer_part_stmt ops ax pol' site body pf'
  | PSMergeAll =>
      let merged := pflow_merge_all ax pf in
      pout_normal merged (pf_alarms merged)
  | PSSplit sid lim e =>
      let sp := pflow_split_on_expr ops ax sid (Z.to_nat lim)
                  (EngineApi.mini_expr_to_clight e) pf in
      let bounded := pflow_enforce_slevel ax (pp_slevel pol) sp in
      pout_normal bounded (pf_alarms bounded)
  | PSMerge sid =>
      let merged := pflow_merge_split ax sid pf in
      pout_normal merged (pf_alarms merged)
  | PSSplitReturn m body =>
      ptransfer_part_stmt ops ax (pol_with_split_return pol m) site body pf
  end.

Theorem ptransfer_part_stmt_wf : forall ops ax pol site ps pf,
  eval_ops_wf ops -> wf_actx ax -> wf_pflow ax pf ->
  wf_pout ax (ptransfer_part_stmt ops ax pol site ps pf).
Proof.
  intros ops ax pol site ps. revert pol site.
  induction ps; intros pol site pf Hwf Wax Wpf; cbn [ptransfer_part_stmt].
  - apply ptransfer_stmt_g_wf; assumption.
  - destruct (IHps1 pol (2 * site) pf Hwf Wax Wpf) as (N1 & B1 & C1 & R1 & A1).
    assert (Wn1 : wf_pflow ax (pflow_enforce_slevel ax (pp_slevel pol)
                                 (po_normal (ptransfer_part_stmt ops ax pol (2 * site) ps1 pf))))
      by (apply pflow_enforce_slevel_wf; exact N1).
    destruct (IHps2 pol (2 * site + 1) _ Hwf Wax Wn1) as (N2 & B2 & C2 & R2 & A2).
    split; [exact N2 |]. split; [apply pflow_union_wf; assumption |].
    split; [apply pflow_union_wf; assumption |].
    split; [apply pflow_union_wf; assumption |]. apply ts_as_join_wf; assumption.
  - destruct (pflow_branch_split_wf ops ax (pp_history_size pol) site
                (EngineApi.mini_expr_to_clight cond) pf Hwf Wax Wpf) as (Wt & Wf & Walc).
    pose proof (IHps1 pol (2 * site) _ Hwf Wax (pflow_enforce_slevel_wf ax (pp_slevel pol) _ Wt)) as Wo1.
    pose proof (IHps2 pol (2 * site + 1) _ Hwf Wax (pflow_enforce_slevel_wf ax (pp_slevel pol) _ Wf)) as Wo2.
    destruct (pout_join_wf ax _ _ Wo1 Wo2) as (Nj & Bj & Cj & Rj & Aj).
    split; [apply pflow_enforce_slevel_wf; exact Nj |].
    split; [exact Bj |]. split; [exact Cj |]. split; [exact Rj |].
    apply ts_as_join_wf; assumption.
  - apply unroll_loop_abstract_wf; [| exact Wpf].
    intros f Wf.
    destruct (IHps1 pol (2 * site) f Hwf Wax Wf) as (N1 & B1 & C1 & R1 & A1).
    assert (Wc1 : wf_pflow ax (pflow_enforce_slevel ax (pp_slevel pol)
                                 (pflow_union ax (po_normal (ptransfer_part_stmt ops ax pol (2 * site) ps1 f))
                                    (po_continue (ptransfer_part_stmt ops ax pol (2 * site) ps1 f)))))
      by (apply pflow_enforce_slevel_wf; apply pflow_union_wf; assumption).
    destruct (IHps2 pol (2 * site + 1) _ Hwf Wax Wc1) as (N2 & B2 & C2 & R2 & A2).
    split; [apply pflow_union_wf; assumption |].
    split; [apply pflow_union_wf; assumption |].
    split; [apply pflow_empty_wf |].
    split; [apply pflow_union_wf; assumption |]. apply ts_as_join_wf; assumption.
  - apply IHps; [exact Hwf | exact Wax | apply pflow_enforce_slevel_wf; exact Wpf].
  - pose proof (pflow_remap_wf ax (fun _ => part_key_empty) pf Wpf) as Wm.
    split; [exact Wm |]. split; [apply pflow_empty_wf |].
    split; [apply pflow_empty_wf |]. split; [apply pflow_empty_wf | exact (proj2 Wm)].
  - assert (Wb : wf_pflow ax (pflow_enforce_slevel ax (pp_slevel pol)
                                (pflow_split_on_expr ops ax split_id (Z.to_nat limit)
                                   (EngineApi.mini_expr_to_clight e) pf))).
    { apply pflow_enforce_slevel_wf. apply pflow_split_on_expr_wf; assumption. }
    split; [exact Wb |]. split; [apply pflow_empty_wf |].
    split; [apply pflow_empty_wf |]. split; [apply pflow_empty_wf | exact (proj2 Wb)].
  - pose proof (pflow_remap_wf ax (key_remove_split split_id) pf Wpf) as Wm.
    split; [exact Wm |]. split; [apply pflow_empty_wf |].
    split; [apply pflow_empty_wf |]. split; [apply pflow_empty_wf | exact (proj2 Wm)].
  - apply IHps; assumption.
Qed.

(** ========================================================================= *)
(** Section 4: Plain-data [PARTITIONING_CORE] extraction API                  *)
(** ========================================================================= *)

Record api_part_config : Type := mk_api_part_config {
  apc_engine : EngineApi.api_config;
  apc_slevel : Z;
  apc_merge_after_loop : bool;
  apc_history_size : Z;
  apc_auto_unroll_limit : Z;
  apc_split_return : split_return_mode;
  apc_widen_delay : Z;
  apc_widen_period : Z
}.

Definition api_p_policy (cfg : api_part_config) : part_policy :=
  mk_part_policy
    (Z.to_nat (apc_slevel cfg))
    (apc_merge_after_loop cfg)
    (Z.to_nat (apc_history_size cfg))
    (Z.to_nat (apc_auto_unroll_limit cfg))
    (apc_split_return cfg)
    (mk_widen_config
       (Z.to_nat (apc_widen_delay cfg))
       (Z.to_nat (apc_widen_period cfg))
       (EngineApi.ac_hints (apc_engine cfg))
       (Z.to_nat (EngineApi.ac_wfuel (apc_engine cfg)))
       (Z.to_nat (EngineApi.ac_nfuel (apc_engine cfg)))).

Definition api_p_actx (cfg : api_part_config) : actx :=
  EngineApi.api_actx (apc_engine cfg).

Definition api_p_sanitize_flow (cfg : api_part_config) (pf : pflow) : pflow :=
  pflow_sanitize (api_p_actx cfg) pf.

Definition api_p_sanitize_store (cfg : api_part_config) (ps : pstore) : pstore :=
  pstore_sanitize (api_p_actx cfg) ps.

Definition api_p_init_flow (cfg : api_part_config)
  (temps : list EngineApi.api_temp) (cells : list EngineApi.api_cell) : pflow :=
  pflow_singleton part_key_empty
    (EngineApi.api_init_state (apc_engine cfg) temps cells).

Definition api_p_init_store (cfg : api_part_config)
  (temps : list EngineApi.api_temp) (cells : list EngineApi.api_cell) : pstore :=
  pstore_singleton part_key_empty
    (EngineApi.api_init_state (apc_engine cfg) temps cells).

Definition api_p_flow_empty : pflow := pflow_empty.
Definition api_p_flow_top : pflow := pflow_top.
Definition api_p_store_empty : pstore := pstore_empty.
Definition api_p_store_top : pstore := pstore_top.

(* Store operations *)
Definition api_p_store_add (cfg : api_part_config) (k : part_key)
  (st : abs_state) (ps : pstore) : pstore :=
  pstore_add (api_p_actx cfg) k (EngineApi.api_sanitize (apc_engine cfg) st)
    (api_p_sanitize_store cfg ps).

Definition api_p_store_join (cfg : api_part_config) (p1 p2 : pstore) : pstore :=
  pstore_join (api_p_actx cfg) (api_p_sanitize_store cfg p1)
    (api_p_sanitize_store cfg p2).

Definition api_p_store_widen (cfg : api_part_config) (p1 p2 : pstore) : pstore :=
  pstore_widen (api_p_actx cfg) (EngineApi.ac_hints (apc_engine cfg))
    (api_p_sanitize_store cfg p1) (api_p_sanitize_store cfg p2).

Definition api_p_store_narrow (cfg : api_part_config) (p1 p2 : pstore) : pstore :=
  pstore_narrow (api_p_actx cfg) (api_p_sanitize_store cfg p1)
    (api_p_sanitize_store cfg p2).

Definition api_p_store_is_included (cfg : api_part_config)
  (p1 p2 : pstore) : bool :=
  pstore_is_included (api_p_actx cfg) (api_p_sanitize_store cfg p1)
    (api_p_sanitize_store cfg p2).

Definition api_p_store_collapse (cfg : api_part_config) (ps : pstore) : abs_state :=
  pstore_collapse (api_p_actx cfg) (api_p_sanitize_store cfg ps).

Definition api_p_store_enforce_slevel (cfg : api_part_config) (budget : Z)
  (ps : pstore) : pstore :=
  pstore_enforce_slevel (api_p_actx cfg) (Z.to_nat budget)
    (api_p_sanitize_store cfg ps).

Definition api_p_store_card (ps : pstore) : Z :=
  Z.of_nat (pstore_card ps).

Definition api_p_store_is_empty (ps : pstore) : bool :=
  pstore_is_empty ps.

(* Flow operations *)
Definition api_p_flow_add (cfg : api_part_config) (k : part_key)
  (st : abs_state) (pf : pflow) : pflow :=
  pflow_add (api_p_actx cfg) k (EngineApi.api_sanitize (apc_engine cfg) st)
    (api_p_sanitize_flow cfg pf).

Definition api_p_flow_union (cfg : api_part_config) (f1 f2 : pflow) : pflow :=
  pflow_union (api_p_actx cfg) (api_p_sanitize_flow cfg f1)
    (api_p_sanitize_flow cfg f2).

Definition api_p_flow_widen (cfg : api_part_config) (f1 f2 : pflow) : pflow :=
  pflow_widen (api_p_actx cfg) (EngineApi.ac_hints (apc_engine cfg))
    (api_p_sanitize_flow cfg f1) (api_p_sanitize_flow cfg f2).

Definition api_p_flow_narrow (cfg : api_part_config) (f1 f2 : pflow) : pflow :=
  pflow_narrow (api_p_actx cfg) (api_p_sanitize_flow cfg f1)
    (api_p_sanitize_flow cfg f2).

Definition api_p_flow_is_included (cfg : api_part_config)
  (f1 f2 : pflow) : bool :=
  pflow_is_included (api_p_actx cfg) (api_p_sanitize_flow cfg f1)
    (api_p_sanitize_flow cfg f2).

Definition api_p_flow_collapse (cfg : api_part_config) (pf : pflow) : abs_state :=
  pflow_collapse (api_p_actx cfg) (api_p_sanitize_flow cfg pf).

Definition api_p_flow_enforce_slevel (cfg : api_part_config) (budget : Z)
  (pf : pflow) : pflow :=
  pflow_enforce_slevel (api_p_actx cfg) (Z.to_nat budget)
    (api_p_sanitize_flow cfg pf).

Definition api_p_flow_ration (cfg : api_part_config) (budget : Z)
  (pf : pflow) : pflow :=
  pflow_ration (api_p_actx cfg) (Z.to_nat budget) (api_p_sanitize_flow cfg pf).

Definition api_p_flow_split_branch (cfg : api_part_config) (b : Z)
  (pf : pflow) : pflow :=
  pflow_split_branch (api_p_actx cfg) (Z.to_nat (apc_history_size cfg)) b
    (api_p_sanitize_flow cfg pf).

Definition api_p_flow_split_on_expr (cfg : api_part_config) (split_id limit : Z)
  (e : EngineApi.mini_expr) (pf : pflow) : pflow :=
  pflow_split_on_expr (ts_guard_ops EngineApi.eng_ops) (api_p_actx cfg)
    split_id (Z.to_nat limit) (EngineApi.mini_expr_to_clight e)
    (api_p_sanitize_flow cfg pf).

Definition api_p_flow_merge_split (cfg : api_part_config) (split_id : Z)
  (pf : pflow) : pflow :=
  pflow_merge_split (api_p_actx cfg) split_id (api_p_sanitize_flow cfg pf).

Definition api_p_flow_merge_all (cfg : api_part_config) (pf : pflow) : pflow :=
  pflow_merge_all (api_p_actx cfg) (api_p_sanitize_flow cfg pf).

Definition api_p_flow_merge_after_loop (cfg : api_part_config) (loop_id : Z)
  (pf : pflow) : pflow :=
  pflow_merge_after_loop (api_p_actx cfg) loop_id (api_p_sanitize_flow cfg pf).

Definition api_p_flow_tag_return (cfg : api_part_config)
  (opt_e : option EngineApi.mini_expr) (pf : pflow) : pflow :=
  let oe := option_map EngineApi.mini_expr_to_clight opt_e in
  pflow_tag_return (api_p_actx cfg) (apc_split_return cfg)
    (return_key_of_expr (ts_guard_ops EngineApi.eng_ops) (api_p_actx cfg) 0 oe)
    (api_p_sanitize_flow cfg pf).

Definition api_p_flow_card (pf : pflow) : Z :=
  Z.of_nat (pflow_card pf).

Definition api_p_flow_is_empty (pf : pflow) : bool :=
  pflow_is_empty pf.

Definition api_p_flow_to_store (cfg : api_part_config) (pf : pflow)
  (ps : pstore) : pstore :=
  flow_to_store (api_p_actx cfg) (Z.to_nat (apc_slevel cfg))
    (api_p_sanitize_flow cfg pf) (api_p_sanitize_store cfg ps).

Definition api_p_store_to_flow (ps : pstore) : pflow :=
  store_to_flow ps.

(* Loop unrolling & WTO iterator *)
Definition api_p_auto_loop_unroll (spec : loop_bound_spec) (limit : Z)
  : unroll_decision :=
  auto_loop_unroll spec (Z.to_nat limit).

Definition api_p_compute_trip_count (spec : loop_bound_spec) : option Z :=
  match compute_trip_count spec with
  | Some k => Some (Z.of_nat k)
  | None => None
  end.

Definition api_p_no_wraparound (bits : Z) (signed : bool)
  (init step k : Z) : bool :=
  no_wraparound_b bits signed init step (Z.to_nat k).

Definition api_p_should_widen (delay period iter : Z) : bool :=
  should_widen (mk_widen_config (Z.to_nat delay) (Z.to_nat period) [] 0%nat 0%nat)
    (Z.to_nat iter).

Definition api_p_wto_fixpoint_flow (cfg : api_part_config)
  (F : pflow -> pflow) (entry : pflow) : pflow :=
  wto_fixpoint_flow (api_p_actx cfg) (Z.to_nat (apc_slevel cfg))
    (pp_widen (api_p_policy cfg)) pflow_extract_hints
    (fun f => api_p_sanitize_flow cfg (F f))
    (api_p_sanitize_flow cfg entry).

Definition api_p_wto_eval (cfg : api_part_config)
  (node_tr : Z -> pstore -> list (Z * pflow)) (w : wto Z)
  (env : cfg_env) : cfg_env :=
  wto_eval_list (api_p_actx cfg) (Z.to_nat (apc_slevel cfg))
    (pp_widen (api_p_policy cfg))
    (fun n ps => map (fun ef => (fst ef, api_p_sanitize_flow cfg (snd ef))) (node_tr n ps))
    w env.

(* End-to-end partitioned statement analyzer *)
Definition api_p_transfer_stmt (cfg : api_part_config) (site : Z)
  (s : EngineApi.mini_stmt) (pf : pflow) : pout :=
  ptransfer_stmt EngineApi.eng_ops (api_p_actx cfg) (api_p_policy cfg) site
    (EngineApi.mini_stmt_to_clight s) (api_p_sanitize_flow cfg pf).

Definition api_p_analyze (cfg : api_part_config) (s : EngineApi.mini_stmt)
  (pf : pflow) : pout :=
  api_p_transfer_stmt cfg 1 s pf.

Definition api_p_analyze_part (cfg : api_part_config) (ps : part_stmt)
  (pf : pflow) : pout :=
  ptransfer_part_stmt (ts_guard_ops EngineApi.eng_ops) (api_p_actx cfg)
    (api_p_policy cfg) 1 ps (api_p_sanitize_flow cfg pf).

(* Outcome & observation queries *)
Definition api_p_out_normal (o : pout) : pflow := po_normal o.
Definition api_p_out_break (o : pout) : pflow := po_break o.
Definition api_p_out_continue (o : pout) : pflow := po_continue o.
Definition api_p_out_return (o : pout) : pflow := po_return o.
Definition api_p_out_alarms (o : pout) : alarmset := po_alarms o.

Definition api_p_obs_flow_temp (cfg : api_part_config) (pf : pflow)
  (id : Z) : EngineApi.api_obs :=
  EngineApi.api_obs_temp (api_p_flow_collapse cfg pf) id.

Definition api_p_obs_flow_buckets_temp (pf : pflow)
  (id : Z) : list EngineApi.api_obs :=
  map (fun kv => EngineApi.api_obs_temp (snd kv) id) (pf_buckets pf).

Definition api_p_obs_flow_cell (cfg : api_part_config) (pf : pflow)
  (b ofs sz : Z) (sg : bool) : EngineApi.api_obs :=
  EngineApi.api_obs_cell (apc_engine cfg) (api_p_flow_collapse cfg pf)
    b ofs sz sg.

Definition api_p_key_empty : part_key := part_key_empty.

(* Alarm-set query wrappers (self-contained alarm inspection) *)
Definition api_p_as_is_empty (a : alarmset) : bool :=
  EngineApi.api_as_is_empty a.
Definition api_p_as_only_true (a : alarmset) : bool :=
  EngineApi.api_as_only_true a.
Definition api_p_as_find (key : Z) (a : alarmset) : alarm_status :=
  EngineApi.api_as_find key a.
Definition api_p_alarm_key (k : alarm_kind) (site : Z) : Z :=
  EngineApi.api_alarm_key k site.
Definition api_p_alarm_list (a : alarmset) : list (Z * alarm_status) :=
  EngineApi.api_alarm_list a.

(** Count of exported [api_p_*] operations excluding [api_p_exported_ops]. *)
Definition api_p_exported_ops : Z := 60.

(** API-level well-formedness and soundness theorems. *)

Theorem api_p_actx_wf : forall cfg, wf_actx (api_p_actx cfg).
Proof. intros cfg. apply EngineApi.api_actx_wf. Qed.

Theorem api_p_init_flow_wf : forall cfg temps cells,
  wf_pflow (api_p_actx cfg) (api_p_init_flow cfg temps cells).
Proof.
  intros cfg temps cells. unfold api_p_init_flow.
  apply pflow_singleton_wf. apply EngineApi.api_init_state_wf.
Qed.

Theorem api_p_init_store_wf : forall cfg temps cells,
  wf_pstore (api_p_actx cfg) (api_p_init_store cfg temps cells).
Proof.
  intros cfg temps cells. unfold api_p_init_store.
  apply pstore_singleton_wf. apply EngineApi.api_init_state_wf.
Qed.

Theorem api_p_analyze_wf : forall cfg s pf,
  wf_pout (api_p_actx cfg) (api_p_analyze cfg s pf).
Proof.
  intros cfg s pf. unfold api_p_analyze, api_p_transfer_stmt.
  apply ptransfer_stmt_wf; [apply api_p_actx_wf | apply pflow_sanitize_wf].
Qed.

Theorem api_p_analyze_part_wf : forall cfg ps pf,
  wf_pout (api_p_actx cfg) (api_p_analyze_part cfg ps pf).
Proof.
  intros cfg ps pf. unfold api_p_analyze_part.
  apply ptransfer_part_stmt_wf;
    [apply ts_guard_ops_wf | apply api_p_actx_wf | apply pflow_sanitize_wf].
Qed.

Theorem api_p_flow_enforce_slevel_sound : forall cfg budget pf c,
  gamma_pflow (api_p_actx cfg) pf c ->
  gamma_pflow (api_p_actx cfg) (api_p_flow_enforce_slevel cfg budget pf) c.
Proof.
  intros cfg budget pf c G. unfold api_p_flow_enforce_slevel.
  apply pflow_enforce_slevel_sound;
    [apply pflow_sanitize_wf | apply pflow_sanitize_sound; exact G].
Qed.

Theorem api_p_wto_fixpoint_flow_wf : forall cfg F entry,
  wf_pflow (api_p_actx cfg) (api_p_wto_fixpoint_flow cfg F entry).
Proof.
  intros cfg F entry. unfold api_p_wto_fixpoint_flow.
  apply wto_fixpoint_wf;
    [apply pflow_sanitize_wf | intros f _; apply pflow_sanitize_wf].
Qed.

Theorem api_p_wto_fixpoint_flow_init : forall cfg F entry c,
  gamma_pflow (api_p_actx cfg) entry c ->
  gamma_pflow (api_p_actx cfg) (api_p_wto_fixpoint_flow cfg F entry) c.
Proof.
  intros cfg F entry c G. unfold api_p_wto_fixpoint_flow.
  apply wto_fixpoint_init;
    [apply pflow_sanitize_wf | intros f _; apply pflow_sanitize_wf | apply pflow_sanitize_sound; exact G].
Qed.
