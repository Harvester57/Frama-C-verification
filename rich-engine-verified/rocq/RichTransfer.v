(** * RichTransfer: statement transfer functions of [RichEngine_core].

    The abstract interpreter [rt_stmt] handles assignments to temporaries
    and to memory, conditionals (with the reduced product between values
    and octagons), loops (post-fixpoint search checked by inclusion),
    [Sswitch] (one forward pass with per-label entry states), [Sreturn]
    and direct calls (delegated to a call handler, instantiated by the
    fuel-bounded interprocedural analysis [rt_fun]).

    Soundness is stated against upstream [ClightBigstep.exec_stmt] and
    [ClightBigstep.eval_funcall] with [Clight.function_entry2]. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Globalenvs Events.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From IvalVerified Require IvalSpec.
From OffsetmapVerified Require Import VOrUninit.
From OctagonsVerified Require OctTypes OctLattice OctTransfer.
From ModelVerified Require Import ModelTypes.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalCompCertBridge
  CvalOffsetmapBridge.
From EngineVerified Require Import EngineTypes AlarmsetSpec EvalExprs.
From EngineVerified Require TransferStmt EngineApi.
From RichEngineVerified Require Import RichMemTypes RichOffsetmap RichModel OctProduct
  RichEval.

Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation acv := CvalTypes.cval.
Local Abbreviation wfc := (CvalTypes.wf_cval engine_sc).
Local Abbreviation gcv := CvalTypes.gamma_cval.
Local Abbreviation gcc := (CvalCompCertBridge.gamma_cc_val engine_bm).
Local Abbreviation ctop := CvalSpec.cv_top.
Local Abbreviation cbot := CvalSpec.cv_bottom.
Local Abbreviation cjoin := (CvalLattice.cv_join engine_sc).
Local Abbreviation mk_cvou := CvalOffsetmapBridge.mk_cvou.
Local Abbreviation oct := OctTypes.oct_state.
Local Abbreviation wf_oct := OctTypes.wf_oct.

(** ========================================================================= *)
(** Section 1: Lattice structure of abstract states                           *)
(** ========================================================================= *)

Definition top_st : rstate := RSt [] RMTop OctLattice.oct_top.

Lemma wf_temps_nil : wf_temps [].
Proof. split; [exact I | constructor]. Qed.

Lemma gamma_temps_nil : forall le, gamma_temps [] le.
Proof. intros le id tv v H. discriminate H. Qed.

Lemma top_st_wf : wf_rst top_st.
Proof.
  split; [exact wf_temps_nil | split; [exact I | exact OctLattice.oct_top_wf]].
Qed.

Lemma top_st_g : forall le m, gamma_rst top_st le m.
Proof.
  intros le m. split; [apply gamma_temps_nil | split; [exact I | apply goct_top]].
Qed.

Definition rst_join (a b : rstate) : rstate :=
  match a, b with
  | RBot, _ => b
  | _, RBot => a
  | RSt t1 m1 o1, RSt t2 m2 o2 =>
      RSt (TransferStmt.tm_combine cjoin t1 t2) (rm_join m1 m2) (op_join o1 o2)
  end.

Definition rst_widen (h : list Z) (a b : rstate) : rstate :=
  match a, b with
  | RBot, _ => b
  | _, RBot => a
  | RSt t1 m1 o1, RSt t2 m2 o2 =>
      RSt (TransferStmt.tm_combine (CvalLattice.cv_widen engine_sc h) t1 t2)
        (rm_widen h m1 m2) (op_widen h o1 o2)
  end.

Definition rst_incl (a b : rstate) : bool :=
  match a, b with
  | RBot, _ => true
  | _, RBot => false
  | RSt t1 m1 o1, RSt t2 m2 o2 =>
      TransferStmt.tm_is_included t1 t2 && rm_incl m1 m2 && op_incl o1 o2
  end.

Lemma rst_join_wf : forall a b, wf_rst a -> wf_rst b -> wf_rst (rst_join a b).
Proof.
  intros [| t1 m1 o1] [| t2 m2 o2] Wa Wb; cbn [rst_join]; try assumption.
  destruct Wa as (A1 & A2 & A3), Wb as (B1 & B2 & B3). split; [|split].
  - apply TransferStmt.tm_combine_wf; try assumption. apply CvalLattice.cv_join_wf.
  - apply rm_join_wf; assumption.
  - apply op_join_wf; assumption.
Qed.

Lemma rst_join_l : forall a b le m,
  wf_rst a -> wf_rst b -> gamma_rst a le m -> gamma_rst (rst_join a b) le m.
Proof.
  intros [| t1 m1 o1] [| t2 m2 o2] le m Wa Wb G; cbn [rst_join]; try assumption;
    try contradiction.
  destruct Wa as (A1 & A2 & A3), Wb as (B1 & B2 & B3), G as (G1 & G2 & G3).
  split; [|split].
  - apply TransferStmt.tm_combine_sound_l; try assumption.
    intros v1 v2 cc W1 W2 Hc. apply CvalLattice.cv_join_sound; auto.
  - apply rm_join_sound_l; assumption.
  - apply op_join_sound; auto.
Qed.

Lemma rst_join_r : forall a b le m,
  wf_rst a -> wf_rst b -> gamma_rst b le m -> gamma_rst (rst_join a b) le m.
Proof.
  intros [| t1 m1 o1] [| t2 m2 o2] le m Wa Wb G; cbn [rst_join]; try assumption;
    try contradiction.
  destruct Wa as (A1 & A2 & A3), Wb as (B1 & B2 & B3), G as (G1 & G2 & G3).
  split; [|split].
  - apply TransferStmt.tm_combine_sound_r; try assumption.
    intros v1 v2 cc W1 W2 Hc. apply CvalLattice.cv_join_sound; auto.
  - apply rm_join_sound_r; assumption.
  - apply op_join_sound; auto.
Qed.

Lemma rst_widen_wf : forall h a b, wf_rst a -> wf_rst b -> wf_rst (rst_widen h a b).
Proof.
  intros h [| t1 m1 o1] [| t2 m2 o2] Wa Wb; cbn [rst_widen]; try assumption.
  destruct Wa as (A1 & A2 & A3), Wb as (B1 & B2 & B3). split; [|split].
  - apply TransferStmt.tm_combine_wf; try assumption. apply CvalLattice.cv_widen_wf.
  - apply rm_widen_wf; assumption.
  - apply op_widen_wf; assumption.
Qed.

Lemma rst_incl_sound : forall a b le m,
  wf_rst a -> wf_rst b -> rst_incl a b = true -> gamma_rst a le m -> gamma_rst b le m.
Proof.
  intros [| t1 m1 o1] [| t2 m2 o2] le m Wa Wb H G; cbn [rst_incl] in H;
    try contradiction; try discriminate H.
  destruct Wa as (A1 & A2 & A3), Wb as (B1 & B2 & B3), G as (G1 & G2 & G3).
  apply andb_prop in H. destruct H as [H H3]. apply andb_prop in H. destruct H as [H1 H2].
  split; [|split].
  - eapply TransferStmt.tm_is_included_sound; [exact A1 | exact B1 | exact H1 | exact G1].
  - eapply rm_incl_sound; [exact A2 | exact B2 | exact H2 | exact G2].
  - eapply op_incl_sound; [exact A3 | exact B3 | exact H3 | exact G3].
Qed.

Definition rstate_narrow (a b : rstate) : rstate :=
  match a, b with
  | RBot, _ | _, RBot => RBot
  | RSt t1 m1 o1, RSt t2 m2 o2 =>
      match rm_narrow m1 m2, op_narrow o1 o2 with
      | RMBottom, _ | _, None => RBot
      | m', Some o' => RSt (TransferStmt.tm_narrow t1 t2) m' o'
      end
  end.

Theorem rstate_narrow_wf : forall a b, wf_rst a -> wf_rst b -> wf_rst (rstate_narrow a b).
Proof.
  intros [| t1 m1 o1] [| t2 m2 o2] Wa Wb; cbn [rstate_narrow]; try exact I.
  destruct Wa as (A1 & A2 & A3), Wb as (B1 & B2 & B3).
  pose proof (rm_narrow_wf m1 m2 A2 B2) as Wm.
  destruct (rm_narrow m1 m2) as [| | nb bl dead].
  - exact I.
  - destruct (op_narrow o1 o2) as [o'|] eqn:Eo; [|exact I].
    split; [apply TransferStmt.tm_narrow_wf; assumption
           | split; [exact Wm | exact (op_narrow_wf o1 o2 o' A3 B3 Eo)]].
  - destruct (op_narrow o1 o2) as [o'|] eqn:Eo; [|exact I].
    split; [apply TransferStmt.tm_narrow_wf; assumption
           | split; [exact Wm | exact (op_narrow_wf o1 o2 o' A3 B3 Eo)]].
Qed.

Theorem rstate_narrow_sound : forall a b le m,
  wf_rst a -> wf_rst b ->
  gamma_rst a le m -> gamma_rst b le m ->
  gamma_rst (rstate_narrow a b) le m.
Proof.
  intros [| t1 m1 o1] [| t2 m2 o2] le m Wa Wb Ga Gb; cbn [rstate_narrow]; try contradiction.
  destruct Wa as (A1 & A2 & A3), Wb as (B1 & B2 & B3).
  destruct Ga as (Ga1 & Ga2 & Ga3), Gb as (Gb1 & Gb2 & Gb3).
  pose proof (rm_narrow_sound m1 m2 m A2 B2 Ga2 Gb2) as Gm.
  destruct (op_narrow_sound o1 o2 le A3 B3 Ga3 Gb3) as (o' & Eo & Go).
  rewrite Eo.
  destruct (rm_narrow m1 m2) as [| | nb bl dead].
  - contradiction.
  - split; [apply TransferStmt.tm_narrow_sound; assumption | split; [exact Gm | exact Go]].
  - split; [apply TransferStmt.tm_narrow_sound; assumption | split; [exact Gm | exact Go]].
Qed.

(** ========================================================================= *)
(** Section 2: Abstract outcomes                                              *)
(** ========================================================================= *)

(** [ro_rv] abstracts the returned value (after the cast to the return
    type); [ro_rdef] holds when every reachable [return] carries a defined
    value. *)
Record rout : Type := mk_rout {
  ro_norm : rstate;
  ro_brk : rstate;
  ro_cont : rstate;
  ro_ret : rstate;
  ro_rv : acv;
  ro_rdef : bool;
  ro_al : alarmset
}.

Definition wf_rout (o : rout) : Prop :=
  wf_rst (ro_norm o) /\ wf_rst (ro_brk o) /\ wf_rst (ro_cont o) /\ wf_rst (ro_ret o) /\
  wfc (ro_rv o) /\ wf_alarmset (ro_al o).

Definition rvs (sg : bool) (c : acv) (d : bool) (v : val) : Prop :=
  if d then gcc sg c v else v = Vundef \/ gcc sg c v.

Definition out_ok (ret : type) (o : rout) (le : temp_env) (m : mem) (out : outcome)
    : Prop :=
  match out with
  | Out_normal => gamma_rst (ro_norm o) le m
  | Out_break => gamma_rst (ro_brk o) le m
  | Out_continue => gamma_rst (ro_cont o) le m
  | Out_return None => gamma_rst (ro_ret o) le m /\ ro_rdef o = false
  | Out_return (Some (v, ty)) =>
      gamma_rst (ro_ret o) le m /\
      forall vres, sem_cast v ty ret m = Some vres ->
        rvs (sg_of_type ret) (ro_rv o) (ro_rdef o) vres
  end.

Definition out_norm (st : rstate) (al : alarmset) : rout :=
  mk_rout st RBot RBot RBot cbot true al.

Definition out_top : rout :=
  mk_rout top_st top_st top_st top_st ctop false (ASAllBut []).

Lemma cbot_wf : wfc cbot.
Proof. apply CvalSpec.cv_bottom_wf. Qed.

Lemma out_norm_wf : forall st al, wf_rst st -> wf_alarmset al -> wf_rout (out_norm st al).
Proof.
  intros st al W Wal.
  exact (conj W (conj I (conj I (conj I (conj cbot_wf Wal))))).
Qed.

Lemma out_top_wf : wf_rout out_top.
Proof.
  exact (conj top_st_wf (conj top_st_wf (conj top_st_wf (conj top_st_wf
           (conj ctop_wf wf_alarmset_all))))).
Qed.

Lemma gcc_or_undef_top : forall sg v, v = Vundef \/ gcc sg ctop v.
Proof.
  intros sg v. destruct (Val.eq v Vundef) as [E | E]; [left; exact E|].
  right. apply gcc_ctop. exact E.
Qed.

Lemma out_top_ok : forall ret le m out, out_ok ret out_top le m out.
Proof.
  intros ret le m out. destruct out as [| | | [[v ty]|]]; cbn [out_ok out_top ro_norm
    ro_brk ro_cont ro_ret ro_rdef ro_rv]; try apply top_st_g.
  - split; [apply top_st_g|]. intros vres _. apply gcc_or_undef_top.
  - split; [apply top_st_g | reflexivity].
Qed.

Lemma gcc_mono : forall sg (a b : acv) v,
  (forall c, gcv a c -> gcv b c) -> gcc sg a v -> gcc sg b v.
Proof.
  intros sg a b v H G. unfold CvalCompCertBridge.gamma_cc_val in *.
  destruct v; auto.
Qed.

Lemma rvs_join_l : forall sg c1 c2 d1 d2 v,
  wfc c1 -> wfc c2 -> rvs sg c1 d1 v -> rvs sg (cjoin c1 c2) (d1 && d2) v.
Proof.
  intros sg c1 c2 d1 d2 v W1 W2 H.
  assert (M : gcc sg c1 v -> gcc sg (cjoin c1 c2) v).
  { apply gcc_mono. intros c Hc. apply CvalLattice.cv_join_sound; auto. }
  unfold rvs in *. destruct d1; cbn [andb].
  - destruct d2; [auto | right; auto].
  - destruct H as [H | H]; [left; exact H | right; auto].
Qed.

Lemma rvs_join_r : forall sg c1 c2 d1 d2 v,
  wfc c1 -> wfc c2 -> rvs sg c2 d2 v -> rvs sg (cjoin c1 c2) (d1 && d2) v.
Proof.
  intros sg c1 c2 d1 d2 v W1 W2 H.
  assert (M : gcc sg c2 v -> gcc sg (cjoin c1 c2) v).
  { apply gcc_mono. intros c Hc. apply CvalLattice.cv_join_sound; auto. }
  unfold rvs in *. destruct d2; rewrite ?andb_true_r, ?andb_false_r.
  - destruct d1; [auto | right; auto].
  - destruct H as [H | H]; [left; exact H | right; auto].
Qed.

(** Join of two alternative outcomes. *)
Definition out_join (o1 o2 : rout) : rout :=
  mk_rout (rst_join (ro_norm o1) (ro_norm o2)) (rst_join (ro_brk o1) (ro_brk o2))
    (rst_join (ro_cont o1) (ro_cont o2)) (rst_join (ro_ret o1) (ro_ret o2))
    (cjoin (ro_rv o1) (ro_rv o2)) (ro_rdef o1 && ro_rdef o2)
    (TransferStmt.ts_as_join (ro_al o1) (ro_al o2)).

(** Sequence: [o2] was computed from the normal exit of [o1]. *)
Definition out_seq (o1 o2 : rout) : rout :=
  mk_rout (ro_norm o2) (rst_join (ro_brk o1) (ro_brk o2))
    (rst_join (ro_cont o1) (ro_cont o2)) (rst_join (ro_ret o1) (ro_ret o2))
    (cjoin (ro_rv o1) (ro_rv o2)) (ro_rdef o1 && ro_rdef o2)
    (al_merge (ro_al o1) (ro_al o2)).

Lemma out_join_wf : forall o1 o2, wf_rout o1 -> wf_rout o2 -> wf_rout (out_join o1 o2).
Proof.
  intros o1 o2 (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6).
  exact (conj (rst_join_wf _ _ A1 B1) (conj (rst_join_wf _ _ A2 B2)
           (conj (rst_join_wf _ _ A3 B3) (conj (rst_join_wf _ _ A4 B4)
              (conj (CvalLattice.cv_join_wf _ _ _ A5 B5)
                 (TransferStmt.ts_as_join_wf _ _ A6 B6)))))).
Qed.

Lemma out_seq_wf : forall o1 o2, wf_rout o1 -> wf_rout o2 -> wf_rout (out_seq o1 o2).
Proof.
  intros o1 o2 (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6).
  exact (conj B1 (conj (rst_join_wf _ _ A2 B2)
           (conj (rst_join_wf _ _ A3 B3) (conj (rst_join_wf _ _ A4 B4)
              (conj (CvalLattice.cv_join_wf _ _ _ A5 B5) (al_merge_wf _ _ A6 B6)))))).
Qed.

Lemma out_join_l : forall ret o1 o2 le m out,
  wf_rout o1 -> wf_rout o2 -> out_ok ret o1 le m out -> out_ok ret (out_join o1 o2) le m out.
Proof.
  intros ret o1 o2 le m out (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6) H.
  destruct out as [| | | [[v ty]|]];
    cbn [out_ok out_join ro_norm ro_brk ro_cont ro_ret ro_rv ro_rdef] in *.
  - apply rst_join_l; assumption.
  - apply rst_join_l; assumption.
  - apply rst_join_l; assumption.
  - destruct H as [H1 H2]. split; [apply rst_join_l; assumption|].
    intros vres Hc. apply rvs_join_l; auto.
  - destruct H as [H1 H2]. split; [apply rst_join_l; assumption|].
    rewrite H2. reflexivity.
Qed.

Lemma out_join_r : forall ret o1 o2 le m out,
  wf_rout o1 -> wf_rout o2 -> out_ok ret o2 le m out -> out_ok ret (out_join o1 o2) le m out.
Proof.
  intros ret o1 o2 le m out (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6) H.
  destruct out as [| | | [[v ty]|]];
    cbn [out_ok out_join ro_norm ro_brk ro_cont ro_ret ro_rv ro_rdef] in *.
  - apply rst_join_r; assumption.
  - apply rst_join_r; assumption.
  - apply rst_join_r; assumption.
  - destruct H as [H1 H2]. split; [apply rst_join_r; assumption|].
    intros vres Hc. apply rvs_join_r; auto.
  - destruct H as [H1 H2]. split; [apply rst_join_r; assumption|].
    rewrite H2. apply andb_false_r.
Qed.

Lemma out_seq_l : forall ret o1 o2 le m out,
  wf_rout o1 -> wf_rout o2 -> out <> Out_normal ->
  out_ok ret o1 le m out -> out_ok ret (out_seq o1 o2) le m out.
Proof.
  intros ret o1 o2 le m out (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6) N H.
  destruct out as [| | | [[v ty]|]];
    cbn [out_ok out_seq ro_norm ro_brk ro_cont ro_ret ro_rv ro_rdef] in *.
  - apply rst_join_l; assumption.
  - apply rst_join_l; assumption.
  - exfalso. apply N. reflexivity.
  - destruct H as [H1 H2]. split; [apply rst_join_l; assumption|].
    intros vres Hc. apply rvs_join_l; auto.
  - destruct H as [H1 H2]. split; [apply rst_join_l; assumption|].
    rewrite H2. reflexivity.
Qed.

Lemma out_seq_r : forall ret o1 o2 le m out,
  wf_rout o1 -> wf_rout o2 ->
  out_ok ret o2 le m out -> out_ok ret (out_seq o1 o2) le m out.
Proof.
  intros ret o1 o2 le m out (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6) H.
  destruct out as [| | | [[v ty]|]];
    cbn [out_ok out_seq ro_norm ro_brk ro_cont ro_ret ro_rv ro_rdef] in *.
  - apply rst_join_r; assumption.
  - apply rst_join_r; assumption.
  - exact H.
  - destruct H as [H1 H2]. split; [apply rst_join_r; assumption|].
    intros vres Hc. apply rvs_join_r; auto.
  - destruct H as [H1 H2]. split; [apply rst_join_r; assumption|].
    rewrite H2. apply andb_false_r.
Qed.

(** ========================================================================= *)
(** Section 3: Assignment to a temporary                                      *)
(** ========================================================================= *)

Definition rt_set (ax : actx) (site : Z) (id : ident) (a : expr) (st : rstate)
    : rstate * alarmset :=
  match st with
  | RBot => (RBot, as_none)
  | RSt tm mem oc =>
      (RSt
         (TransferStmt.ts_bind_temp (snd (fst (rev_expr ax site tm mem oc a))) id
            (mk_tval (sg_of_type (typeof a)) (fst (fst (rev_expr ax site tm mem oc a)))) tm)
         mem
         (op_push id
            (TransferStmt.ts_bind_temp (snd (fst (rev_expr ax site tm mem oc a))) id
               (mk_tval (sg_of_type (typeof a)) (fst (fst (rev_expr ax site tm mem oc a))))
               tm)
            (op_assign id a oc)),
       snd (rev_expr ax site tm mem oc a))
  end.

Lemma rt_set_wf : forall ax site id a st,
  wf_rst st ->
  wf_rst (fst (rt_set ax site id a st)) /\ wf_alarmset (snd (rt_set ax site id a st)).
Proof.
  intros ax site id a [| tm mem oc] W; cbn [rt_set fst snd].
  - split; [exact I | apply as_none_wf].
  - destruct W as (W1 & W2 & W3).
    destruct (rev_expr_wf ax site tm mem oc a) as [Wc Wal].
    split; [|exact Wal]. split; [|split].
    + apply TransferStmt.ts_bind_temp_wf; [exact W1 | exact Wc].
    + exact W2.
    + apply op_push_wf. apply op_assign_wf. exact W3.
Qed.

Lemma rt_set_sound : forall ge ax site id a st e le m v,
  wf_actx ax -> wf_rst st -> ctx_ok ge ax e -> gamma_rst st le m ->
  eval_expr ge e le m a v ->
  gamma_rst (fst (rt_set ax site id a st)) (PTree.set id v le) m.
Proof.
  intros ge ax site id a [| tm mem oc] e le m v Wax W Hctx G Ev; [contradiction|].
  destruct W as (W1 & W2 & W3). destruct G as (G1 & G2 & G3). cbn [rt_set fst].
  pose proof (rev_expr_sound ge ax site tm mem oc e le m a v Wax W1 W2 W3 Hctx G1 G2 G3 Ev) as S.
  destruct (rev_expr_wf ax site tm mem oc a) as [Wc _].
  assert (Gt : gamma_temps
            (TransferStmt.ts_bind_temp (snd (fst (rev_expr ax site tm mem oc a))) id
               (mk_tval (sg_of_type (typeof a)) (fst (fst (rev_expr ax site tm mem oc a))))
               tm) (PTree.set id v le)).
  { apply TransferStmt.ts_bind_temp_sound; [exact W1 | exact G1|].
    intros D. rewrite D in S. exact S. }
  split; [exact Gt | split; [exact G2|]].
  eapply op_push_sound; [apply op_assign_wf; exact W3 | exact Gt | | apply PTree.gss].
  eapply op_assign_sound; [exact W3 | exact G3 | exact Ev].
Qed.

(** ========================================================================= *)
(** Section 4: Assignment to memory                                           *)
(** ========================================================================= *)

Definition store_val (ax : actx) (ty1 : type) (full : bool) (p : acv) (d : bool)
    (cv : acv) (mem : rich_model) : rich_model :=
  match access_mode ty1 with
  | By_value chunk =>
      if full
      then rm_store chunk (sg_of_type ty1) p (mk_cvou (mk_v_flags d false) cv) mem
      else rm_havoc mem
  | By_copy =>
      if full then rm_copy_slice cv p (sizeof (ax_cenv ax) ty1) mem else rm_havoc mem
  | _ => rm_havoc mem
  end.

Lemma store_val_wf : forall ax ty1 full p d cv mem,
  wfc cv -> wf_rm mem -> wf_rm (store_val ax ty1 full p d cv mem).
Proof.
  intros ax ty1 full p d cv mem Wc W. unfold store_val.
  destruct (access_mode ty1); try (apply rm_havoc_wf; exact W);
    destruct full; try (apply rm_havoc_wf; exact W).
  - apply rm_store_wf; [exact Wc | exact W].
  - apply rm_copy_slice_wf; exact W.
Qed.

Lemma storev_store : forall chunk m b ofs v m',
  Mem.storev chunk m (Vptr b ofs) v = Some m' ->
  Mem.store chunk m b (Ptrofs.unsigned ofs) v = Some m'.
Proof.
  intros chunk m b ofs v m' H. cbn [Mem.storev] in H.
  destruct (zle _ _); [exact H | discriminate H].
Qed.

Lemma assign_loc_frame : forall ce ty m b ofs bf v m',
  assign_loc ce ty m b ofs bf v m' -> mem_frame m m'.
Proof.
  intros ce ty m b ofs bf v m' H. inversion H; subst.
  - eapply mem_frame_store. eapply storev_store. eassumption.
  - eapply mem_frame_storebytes; eassumption.
  - match goal with S : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inversion S; subst end.
    eapply mem_frame_store. eapply storev_store. eassumption.
Qed.

Lemma store_val_sound : forall ax ty1 full p d cv mem m b ofs bf v m',
  wfc p -> wfc cv -> wf_rm mem -> gamma_rm mem m ->
  gcv p (CvalTypes.CCPtr (Z.pos b) (Ptrofs.unsigned ofs)) ->
  (full = true -> bf = Full) ->
  val_casted v ty1 -> rvs (sg_of_type ty1) cv d v ->
  assign_loc (ax_cenv ax) ty1 m b ofs bf v m' ->
  gamma_rm (store_val ax ty1 full p d cv mem) m'.
Proof.
  intros ax ty1 full p d cv mem m b ofs bf v m' Wp Wc W G Gp Hf Hvc Hv Ha.
  pose proof (assign_loc_frame _ _ _ _ _ _ _ _ Ha) as Fr.
  assert (Hav : gamma_rm (rm_havoc mem) m') by (eapply rm_havoc_sound; eauto).
  unfold store_val. destruct full; [|destruct (access_mode ty1); exact Hav].
  specialize (Hf eq_refl). subst bf.
  inversion Ha as [v0 chunk m0 Am St | b' ofs' bytes m0 Am A1 A2 A3 Lb Sb |]; subst.
  - rewrite Am. apply storev_store in St.
    eapply rm_store_sound; [exact Wp | exact Wc | exact W | exact G | exact Gp | exact St|].
    rewrite (val_casted_load_result _ _ _ Hvc Am).
    unfold gamma_cvou. cbn. unfold rvs in Hv. split; [|split].
    + intros E. destruct d; [|reflexivity]. subst v. contradiction.
    + intros N. destruct d; [exact Hv | destruct Hv; [contradiction | assumption]].
    + intros _ b0 o0 _ Hin. exact Hin.
  - rewrite Am.
    assert (Gsrc : gcv cv (CvalTypes.CCPtr (Z.pos b') (Ptrofs.unsigned ofs'))).
    { unfold rvs in Hv. destruct d; [exact Hv | destruct Hv as [Hd | Hv]; [discriminate Hd | exact Hv]]. }
    eapply rm_copy_slice_sound;
      [exact Wc | exact Wp | exact W | exact G | exact Gsrc | exact Gp
      | pose proof (sizeof_pos (ax_cenv ax) ty1); lia | exact Lb | exact Sb].
Qed.

Definition rt_assign (ax : actx) (site : Z) (a1 a2 : expr) (st : rstate)
    : rstate * alarmset :=
  match st with
  | RBot => (RBot, as_none)
  | RSt tm mem oc =>
      (RSt tm
         (store_val ax (typeof a1) (lv_full ax a1) (fst (rev_lval ax site tm mem oc a1))
            (snd (fst (rev_expr ax site tm mem oc a2)))
            (abs_cast (typeof a2) (typeof a1) (fst (fst (rev_expr ax site tm mem oc a2))))
            mem)
         oc,
       al_merge (snd (rev_lval ax site tm mem oc a1))
         (al_merge (snd (rev_expr ax site tm mem oc a2))
            (al1 AKMemoryAccess (site + 1)
               (match access_mode (typeof a1) with
                | By_value chunk =>
                    if rm_access_ok (size_chunk chunk) (fst (rev_lval ax site tm mem oc a1)) mem
                    then STTrue else STUnknown
                | _ => STUnknown
                end))))
  end.

Lemma rt_assign_wf : forall ax site a1 a2 st,
  wf_rst st ->
  wf_rst (fst (rt_assign ax site a1 a2 st)) /\
  wf_alarmset (snd (rt_assign ax site a1 a2 st)).
Proof.
  intros ax site a1 a2 [| tm mem oc] W; cbn [rt_assign fst snd].
  - split; [exact I | apply as_none_wf].
  - destruct W as (W1 & W2 & W3).
    destruct (rev_expr_wf ax site tm mem oc a2) as [Wc Wal].
    destruct (rev_lval_wf ax site tm mem oc a1) as [Wp Wal1].
    split.
    + split; [exact W1 | split; [|exact W3]].
      apply store_val_wf; [apply abs_cast_wf; exact Wc | exact W2].
    + apply al_merge_wf; [exact Wal1 | apply al_merge_wf; [exact Wal | apply al1_wf]].
Qed.

Lemma rt_assign_sound : forall ge ax site a1 a2 st e le m loc ofs bf v2 v m',
  wf_actx ax -> wf_rst st -> ctx_ok ge ax e -> gamma_rst st le m ->
  eval_lvalue ge e le m a1 loc ofs bf ->
  eval_expr ge e le m a2 v2 ->
  sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
  assign_loc ge (typeof a1) m loc ofs bf v m' ->
  gamma_rst (fst (rt_assign ax site a1 a2 st)) le m'.
Proof.
  intros ge ax site a1 a2 [| tm mem oc] e le m loc ofs bf v2 v m' Wax W Hctx G El Ev Hc Ha;
    [contradiction|].
  destruct W as (W1 & W2 & W3). destruct G as (G1 & G2 & G3). cbn [rt_assign fst].
  pose proof (rev_expr_sound ge ax site tm mem oc e le m a2 v2 Wax W1 W2 W3 Hctx G1 G2 G3 Ev) as S.
  destruct (rev_lval_sound ge ax site tm mem oc e le m a1 loc ofs bf Wax W1 W2 W3 Hctx G1 G2 G3 El)
    as [Gp Hf].
  destruct (rev_expr_wf ax site tm mem oc a2) as [Wc _].
  destruct (rev_lval_wf ax site tm mem oc a1) as [Wp _].
  split; [exact G1 | split; [|exact G3]].
  rewrite <- (proj1 Hctx) in Ha.
  eapply store_val_sound; [exact Wp | apply abs_cast_wf; exact Wc | exact W2 | exact G2
                          | exact Gp | exact Hf | | | exact Ha].
  - eapply cast_val_is_casted. exact Hc.
  - unfold rvs. destruct (snd (fst (rev_expr ax site tm mem oc a2))).
    + eapply abs_cast_sound; [exact Wc | exact S | exact Hc].
    + destruct S as [-> | S].
      * left. eapply sem_cast_undef. exact Hc.
      * right. eapply abs_cast_sound; [exact Wc | exact S | exact Hc].
Qed.

(** ========================================================================= *)
(** Section 5: Guards                                                         *)
(** ========================================================================= *)

Definition cond_dead (b : bool) (ty : type) (cv : acv) : bool :=
  match classify_bool ty, cv_bounds cv with
  | bool_case_i, Some (Some lo, Some hi) =>
      if b then (lo =? 0) && (hi =? 0) else (0 <? lo) || (hi <? 0)
  | _, _ => false
  end.

Lemma rd32_nonzero : forall sg i, i <> Int.zero -> rd32 sg i <> 0.
Proof.
  intros sg i N E. apply N. unfold rd32 in E. destruct sg.
  - rewrite <- (Int.repr_signed i). rewrite E. reflexivity.
  - rewrite <- (Int.repr_unsigned i). rewrite E. reflexivity.
Qed.

Lemma cond_dead_sound : forall b ty cv sg v m,
  gcc sg cv v -> bool_val v ty m = Some b -> cond_dead b ty cv = false.
Proof.
  intros b ty cv sg v m G Hb. unfold cond_dead. unfold bool_val in Hb.
  destruct (classify_bool ty); try reflexivity.
  destruct (cv_bounds cv) as [[[lo|] [hi|]]|] eqn:B; try reflexivity.
  destruct v; try discriminate Hb.
  - injection Hb as <-. rewrite gcc_vint in G.
    destruct (cv_bounds_sound _ _ _ _ B G) as [L H]. cbn in L, H.
    pose proof (Int.eq_spec i Int.zero) as Q. destruct (Int.eq i Int.zero); cbn [negb].
    + subst i. rewrite rd32_zero in L, H.
      destruct (Z.ltb_spec 0 lo); [lia|]. destruct (Z.ltb_spec hi 0); [lia|]. reflexivity.
    + pose proof (rd32_nonzero sg i Q).
      destruct (Z.eqb_spec lo 0); [|reflexivity]. destruct (Z.eqb_spec hi 0); [lia|].
      reflexivity.
Qed.

Definition red_tm (ax : actx) (b : bool) (a : expr) (tm : temp_map) : option temp_map :=
  match ev_red ax b a tm MTop as_none with
  | ASBottom => None
  | ASState tm' _ _ => Some (if TransferStmt.ts_wf_temps_b tm' then tm' else tm)
  end.

Lemma red_tm_wf : forall ax b a tm tm',
  wf_temps tm -> red_tm ax b a tm = Some tm' -> wf_temps tm'.
Proof.
  intros ax b a tm tm' W H. unfold red_tm in H.
  destruct (ev_red ax b a tm MTop as_none) as [| t1 ? ?]; [discriminate H|].
  injection H as <-. destruct (TransferStmt.ts_wf_temps_b t1) eqn:E; [|exact W].
  apply TransferStmt.ts_wf_temps_b_sound. exact E.
Qed.

Lemma red_tm_sound : forall ge ax b a tm e le m v,
  wf_actx ax -> wf_temps tm -> ctx_ok ge ax e -> gamma_temps tm le ->
  eval_expr ge e le m a v -> bool_val v (typeof a) m = Some b ->
  exists tm', red_tm ax b a tm = Some tm' /\ gamma_temps tm' le.
Proof.
  intros ge ax b a tm e le m v Wax W Hctx G Ev Hb.
  destruct (ev_red_sound a ge ax e le m tm MTop as_none v b Wax
              (conj W (conj I as_none_wf)) Hctx (conj G I) Ev Hb) as [_ Gs].
  unfold red_tm. destruct (ev_red ax b a tm MTop as_none) as [| t1 ? ?]; [contradiction|].
  eexists. split; [reflexivity|].
  destruct (TransferStmt.ts_wf_temps_b t1); [exact (proj1 Gs) | exact G].
Qed.

Definition push_e (a : expr) (tm : temp_map) (oc : oct) : oct :=
  match a with
  | Etempvar x _ => op_push x tm oc
  | _ => oc
  end.

(** The intervals of the temporaries compared by a guard (already reduced
    by the value component) are pushed into the octagon. *)
Definition guard_push (a : expr) (tm : temp_map) (oc : oct) : oct :=
  match a with
  | Ebinop _ a1 a2 _ => push_e a2 tm (push_e a1 tm oc)
  | _ => oc
  end.

Lemma push_e_wf : forall a tm oc, wf_oct oc -> wf_oct (push_e a tm oc).
Proof.
  intros a tm oc W. destruct a; try exact W. cbn [push_e]. apply op_push_wf. exact W.
Qed.

Lemma push_e_sound : forall ge e le m a v tm oc,
  wf_oct oc -> gamma_temps tm le -> goct oc le -> eval_expr ge e le m a v ->
  goct (push_e a tm oc) le.
Proof.
  intros ge e le m a v tm oc W Gt G Ev. destruct a; try exact G. cbn [push_e].
  pose proof (eval_tempvar_inv _ _ _ _ _ _ _ Ev) as Hx.
  eapply op_push_sound; [exact W | exact Gt | exact G | exact Hx].
Qed.

Lemma guard_push_wf : forall a tm oc, wf_oct oc -> wf_oct (guard_push a tm oc).
Proof.
  intros a tm oc W. destruct a; try exact W. cbn [guard_push].
  apply push_e_wf. apply push_e_wf. exact W.
Qed.

Lemma guard_push_sound : forall ge e le m a v tm oc,
  wf_oct oc -> gamma_temps tm le -> goct oc le -> eval_expr ge e le m a v ->
  goct (guard_push a tm oc) le.
Proof.
  intros ge e le m a v tm oc W Gt G Ev. destruct a; try exact G. cbn [guard_push].
  destruct (eval_binop_inv _ _ _ _ _ _ _ _ _ Ev) as (v1 & v2 & E1 & E2 & _).
  eapply push_e_sound; [apply push_e_wf; exact W | exact Gt | | exact E2].
  eapply push_e_sound; [exact W | exact Gt | exact G | exact E1].
Qed.

Fixpoint pull_list (l : temp_map) (oc : oct) (tm : temp_map) : temp_map :=
  match l with
  | [] => tm
  | kv :: r =>
      pull_list r oc (if 0 <? fst kv then op_pull (Z.to_pos (fst kv)) oc tm else tm)
  end.

Lemma pull_list_wf : forall l oc tm, wf_temps tm -> wf_temps (pull_list l oc tm).
Proof.
  induction l as [| kv r IH]; intros oc tm W; cbn [pull_list]; [exact W|].
  apply IH. destruct (0 <? fst kv); [apply op_pull_wf; exact W | exact W].
Qed.

Lemma pull_list_sound : forall l oc tm le,
  wf_oct oc -> wf_temps tm -> gamma_temps tm le -> goct oc le ->
  gamma_temps (pull_list l oc tm) le.
Proof.
  induction l as [| kv r IH]; intros oc tm le Wo W G Go; cbn [pull_list]; [exact G|].
  destruct (0 <? fst kv).
  - apply IH; [exact Wo | apply op_pull_wf; exact W | | exact Go].
    apply op_pull_sound; assumption.
  - apply IH; assumption.
Qed.

Lemma op_guard_wf : forall b a oc oc',
  wf_oct oc -> op_guard b a oc = Some oc' -> wf_oct oc'.
Proof.
  intros b a oc oc' W H.
  destruct a; cbn [op_guard] in H; try (injection H as <-; exact W).
  destruct a1; try (injection H as <-; exact W).
  destruct a2; try (injection H as <-; exact W).
  destruct (rel_of b0) as [[r c]|]; [|injection H as <-; exact W].
  destruct (is_si t0 && is_si t1 && int_only_b oc); [|injection H as <-; exact W].
  match type of H with
  | match ?x with _ => _ end = _ => destruct x as [| st'] eqn:E
  end; [discriminate H|].
  injection H as <-. eapply OctTransfer.oct_assume_cmp_wf; [exact W | exact E].
Qed.

Definition rt_guard (ax : actx) (site : Z) (b : bool) (a : expr) (st : rstate) : rstate :=
  match st with
  | RBot => RBot
  | RSt tm mem oc =>
      if cond_dead b (typeof a) (fst (fst (rev_expr ax site tm mem oc a))) then RBot
      else
        match red_tm ax b a tm with
        | None => RBot
        | Some tm1 =>
            match op_guard b a (guard_push a tm1 oc) with
            | None => RBot
            | Some oc2 => RSt (pull_list tm1 oc2 tm1) mem oc2
            end
        end
  end.

Lemma rt_guard_wf : forall ax site b a st, wf_rst st -> wf_rst (rt_guard ax site b a st).
Proof.
  intros ax site b a [| tm mem oc] W; cbn [rt_guard]; [exact I|].
  destruct W as (W1 & W2 & W3).
  destruct (cond_dead _ _ _); [exact I|].
  destruct (red_tm ax b a tm) as [tm1|] eqn:R; [|exact I].
  pose proof (red_tm_wf _ _ _ _ _ W1 R) as Wt1.
  destruct (op_guard b a (guard_push a tm1 oc)) as [oc2|] eqn:E; [|exact I].
  pose proof (op_guard_wf _ _ _ _ (guard_push_wf a tm1 oc W3) E) as Wo2.
  split; [apply pull_list_wf; exact Wt1 | split; [exact W2 | exact Wo2]].
Qed.

Lemma rt_guard_sound : forall ge ax site b a st e le m v,
  wf_actx ax -> wf_rst st -> ctx_ok ge ax e -> gamma_rst st le m ->
  eval_expr ge e le m a v -> bool_val v (typeof a) m = Some b ->
  gamma_rst (rt_guard ax site b a st) le m.
Proof.
  intros ge ax site b a [| tm mem oc] e le m v Wax W Hctx G Ev Hb; [contradiction|].
  destruct W as (W1 & W2 & W3). destruct G as (G1 & G2 & G3). cbn [rt_guard].
  pose proof (rev_expr_sound ge ax site tm mem oc e le m a v Wax W1 W2 W3 Hctx G1 G2 G3 Ev) as S.
  assert (Gv : gcc (sg_of_type (typeof a)) (fst (fst (rev_expr ax site tm mem oc a))) v).
  { destruct (snd (fst (rev_expr ax site tm mem oc a))); [exact S|].
    destruct S as [-> | S]; [|exact S].
    unfold bool_val in Hb. destruct (classify_bool (typeof a)); discriminate Hb. }
  rewrite (cond_dead_sound _ _ _ _ _ _ Gv Hb).
  destruct (red_tm_sound ge ax b a tm e le m v Wax W1 Hctx G1 Ev Hb) as (tm1 & R & Gt1).
  rewrite R. pose proof (red_tm_wf _ _ _ _ _ W1 R) as Wt1.
  pose proof (guard_push_wf a tm1 oc W3) as Wp.
  pose proof (guard_push_sound ge e le m a v tm1 oc W3 Gt1 G3 Ev) as Gp.
  destruct (op_guard_sound ge e le m a v b _ Wp Gp Ev Hb) as (oc2 & E & Wo2 & Go2).
  rewrite E. split; [|split; [exact G2 | exact Go2]].
  apply pull_list_sound; assumption.
Qed.

(** ========================================================================= *)
(** Section 6: Static configuration, contexts and call handlers               *)
(** ========================================================================= *)

(** [cf_gvars]: bases of the global variables; [cf_funcs]: the internal
    functions that may be analyzed at direct call sites; [cf_iter] and
    [cf_delay]: loop iteration budget and widening delay. *)
Record rcfg : Type := mk_rcfg {
  cf_cenv : composite_env;
  cf_gvars : list (Z * base_id);
  cf_funcs : func_env;
  cf_hints : list Z;
  cf_iter : nat;
  cf_delay : nat
}.

Record rctx : Type := mk_rctx {
  rc_cfg : rcfg;
  rc_ax : actx;
  rc_ret : type
}.

Definition chandler : Type :=
  function -> list (acv * bool) -> rich_model ->
  (rich_model * (acv * bool)) * alarmset.

Fixpoint args_ok (tys : list type) (avs : list (acv * bool)) (vs : list val) : Prop :=
  match tys, avs, vs with
  | [], [], [] => True
  | ty :: tys', cd :: avs', v :: vs' =>
      wfc (fst cd) /\ rvs (sg_of_type ty) (fst cd) (snd cd) v /\ args_ok tys' avs' vs'
  | _, _, _ => False
  end.

Definition ch_wf (ch : chandler) : Prop :=
  forall f avs mem, wf_rm mem ->
    wf_rm (fst (fst (ch f avs mem))) /\ wfc (fst (snd (fst (ch f avs mem)))) /\
    wf_alarmset (snd (ch f avs mem)).

Definition ch_sound (ge : genv) (ch : chandler) : Prop :=
  forall f avs mem m vargs t m' vres,
    wf_rm mem -> gamma_rm mem m ->
    args_ok (type_of_params (fn_params f)) avs vargs ->
    eval_funcall function_entry2 ge m (Internal f) vargs t m' vres ->
    gamma_rm (fst (fst (ch f avs mem))) m' /\
    rvs (sg_of_type (fn_return f)) (fst (snd (fst (ch f avs mem))))
      (snd (snd (fst (ch f avs mem)))) vres.

Definition funcs_ok (ge : genv) (fs : func_env) : Prop :=
  forall id f, fe_find id fs = Some f ->
    exists b, Genv.find_symbol ge id = Some b /\
              Genv.find_funct_ptr ge b = Some (Internal f).

Definition noshadow (fs : func_env) (e : env) : Prop :=
  forall id f, fe_find id fs = Some f -> e ! id = None.

(** ========================================================================= *)
(** Section 7: Calls                                                          *)
(** ========================================================================= *)

Definition call_target (fs : func_env) (a : expr) : option function :=
  match a with
  | Evar id (Tfunction _ _ _) => fe_find id fs
  | _ => None
  end.

Fixpoint rev_args (ax : actx) (site : Z) (tm : temp_map) (mem : rich_model) (oc : oct)
    (al : list expr) (tys : list type) : list (acv * bool) :=
  match al, tys with
  | a :: al', ty :: tys' =>
      (abs_cast (typeof a) ty (fst (fst (rev_expr ax site tm mem oc a))),
       snd (fst (rev_expr ax site tm mem oc a))) :: rev_args ax site tm mem oc al' tys'
  | _, _ => []
  end.

Fixpoint args_al (ax : actx) (site : Z) (tm : temp_map) (mem : rich_model) (oc : oct)
    (al : list expr) : alarmset :=
  match al with
  | [] => as_none
  | a :: r => al_merge (snd (rev_expr ax site tm mem oc a)) (args_al ax site tm mem oc r)
  end.

Lemma args_al_wf : forall ax site tm mem oc al, wf_alarmset (args_al ax site tm mem oc al).
Proof.
  intros ax site tm mem oc al. induction al as [| a r IH]; cbn [args_al];
    [apply as_none_wf|].
  apply al_merge_wf; [exact (proj2 (rev_expr_wf ax site tm mem oc a)) | exact IH].
Qed.

Lemma rev_args_ok : forall ge ax site tm mem oc e le m,
  wf_actx ax -> wf_temps tm -> wf_rm mem -> wf_oct oc ->
  ctx_ok ge ax e -> gamma_temps tm le -> gamma_rm mem m -> goct oc le ->
  forall al tys vs, eval_exprlist ge e le m al tys vs ->
  args_ok tys (rev_args ax site tm mem oc al tys) vs.
Proof.
  intros ge ax site tm mem oc e le m Wax Wt Wm Woc Hctx Gt Gm Goc al tys vs Ev.
  induction Ev as [| a bl ty tyl v1 v2 vl Ea Hc Eb IH]; cbn [rev_args args_ok]; [exact I|].
  pose proof (rev_expr_sound ge ax site tm mem oc e le m a v1 Wax Wt Wm Woc Hctx Gt Gm Goc Ea) as S.
  destruct (rev_expr_wf ax site tm mem oc a) as [Wc _]. cbn [fst snd].
  split; [apply abs_cast_wf; exact Wc | split; [|exact IH]].
  unfold rvs. destruct (snd (fst (rev_expr ax site tm mem oc a))).
  - eapply abs_cast_sound; [exact Wc | exact S | exact Hc].
  - destruct S as [-> | S].
    + left. eapply sem_cast_undef. exact Hc.
    + right. eapply abs_cast_sound; [exact Wc | exact S | exact Hc].
Qed.

Definition call_res (fs : func_env) (ch : chandler) (ax : actx) (site : Z)
    (tm : temp_map) (mem : rich_model) (oc : oct) (a : expr) (al : list expr)
    : (rich_model * (acv * bool)) * alarmset :=
  match call_target fs a with
  | Some f => ch f (rev_args ax site tm mem oc al (type_of_params (fn_params f))) mem
  | None => ((RMTop, (ctop, false)), ASAllBut [])
  end.

Definition call_sg (fs : func_env) (a : expr) : bool :=
  match call_target fs a with
  | Some f => sg_of_type (fn_return f)
  | None => false
  end.

Definition call_bind (optid : option ident) (sg : bool)
    (res : rich_model * (acv * bool)) (tm : temp_map) (oc : oct) : rstate :=
  match optid with
  | None => RSt tm (fst res) oc
  | Some id =>
      RSt (TransferStmt.ts_bind_temp (snd (snd res)) id (mk_tval sg (fst (snd res))) tm)
        (fst res) (op_forget id oc)
  end.

Definition call_fin (optid : option ident) (sg : bool) (tm : temp_map) (oc : oct)
    (al : alarmset) (res : (rich_model * (acv * bool)) * alarmset) : rstate * alarmset :=
  (call_bind optid sg (fst res) tm oc, al_merge al (snd res)).

Definition rt_call (cx : rctx) (ch : chandler) (site : Z) (optid : option ident)
    (a : expr) (al : list expr) (st : rstate) : rstate * alarmset :=
  match st with
  | RBot => (RBot, as_none)
  | RSt tm mem oc =>
      call_fin optid (call_sg (cf_funcs (rc_cfg cx)) a) tm oc
        (args_al (rc_ax cx) site tm mem oc al)
        (call_res (cf_funcs (rc_cfg cx)) ch (rc_ax cx) site tm mem oc a al)
  end.

Lemma call_res_wf : forall fs ch ax site tm mem oc a al,
  ch_wf ch -> wf_rm mem ->
  wf_rm (fst (fst (call_res fs ch ax site tm mem oc a al))) /\
  wfc (fst (snd (fst (call_res fs ch ax site tm mem oc a al)))) /\
  wf_alarmset (snd (call_res fs ch ax site tm mem oc a al)).
Proof.
  intros fs ch ax site tm mem oc a al Cw W. unfold call_res.
  destruct (call_target fs a) as [f|]; [apply Cw; exact W|].
  split; [exact I | split; [exact ctop_wf | exact wf_alarmset_all]].
Qed.

Lemma rt_call_wf : forall cx ch site optid a al st,
  ch_wf ch -> wf_rst st ->
  wf_rst (fst (rt_call cx ch site optid a al st)) /\
  wf_alarmset (snd (rt_call cx ch site optid a al st)).
Proof.
  intros cx ch site optid a al [| tm mem oc] Cw W; cbn [rt_call].
  - split; [exact I | apply as_none_wf].
  - destruct W as (W1 & W2 & W3). unfold call_fin. cbn [fst snd].
    destruct (call_res_wf (cf_funcs (rc_cfg cx)) ch (rc_ax cx) site tm mem oc a al Cw W2)
      as (Wm & Wc & Wa).
    split; [|apply al_merge_wf; [apply args_al_wf | exact Wa]].
    unfold call_bind. destruct optid as [id|].
    + split; [|split; [exact Wm | apply op_forget_wf; exact W3]].
      apply TransferStmt.ts_bind_temp_wf; [exact W1 | exact Wc].
    + split; [exact W1 | split; [exact Wm | exact W3]].
Qed.

Lemma call_res_sound : forall ge fs ch ax site tm mem oc e le m a al tyargs tyres cc vf
    vargs fd t m' vres,
  ch_sound ge ch -> funcs_ok ge fs -> noshadow fs e -> wf_rm mem -> gamma_rm mem m ->
  classify_fun (typeof a) = fun_case_f tyargs tyres cc ->
  eval_expr ge e le m a vf ->
  (forall tys, tys = tyargs -> args_ok tys (rev_args ax site tm mem oc al tys) vargs) ->
  Genv.find_funct ge vf = Some fd ->
  type_of_fundef fd = Tfunction tyargs tyres cc ->
  eval_funcall function_entry2 ge m fd vargs t m' vres ->
  gamma_rm (fst (fst (call_res fs ch ax site tm mem oc a al))) m' /\
  rvs (call_sg fs a) (fst (snd (fst (call_res fs ch ax site tm mem oc a al))))
    (snd (snd (fst (call_res fs ch ax site tm mem oc a al)))) vres.
Proof.
  intros ge fs ch ax site tm mem oc e le m a al tyargs tyres cc vf vargs fd t m' vres
    Cs Fo Ns W G Hcl Ev Ha Hff Hty Hfc.
  unfold call_res, call_sg. destruct (call_target fs a) as [f|] eqn:T.
  - destruct a as [| | | | id ty | | | | | | | | |]; try discriminate T.
    destruct ty as [| | | | | | targs tres tcc | |]; try discriminate T.
    cbn [call_target] in T.
    destruct (Fo _ _ T) as (b & Fs & Fp). pose proof (Ns _ _ T) as He.
    assert (Evf : vf = Vptr b Ptrofs.zero).
    { inversion Ev as [| | | | | | | | | | | a0 loc ofs bf v0 Hlv Hd]; subst.
      inversion Hlv; subst; [congruence|].
      assert (loc = b) by congruence. subst loc.
      cbn [typeof] in Hd. inversion Hd; subst;
        try (match goal with
             | X : access_mode (Tfunction _ _ _) = _ |- _ => discriminate X
             end).
      reflexivity. }
    subst vf. rewrite Genv.find_funct_find_funct_ptr in Hff. rewrite Fp in Hff.
    injection Hff as <-. cbn [type_of_fundef] in Hty. unfold type_of_function in Hty.
    injection Hty as E1 E2 E3.
    apply (Cs f _ mem m vargs t m' vres W G); [|exact Hfc].
    apply Ha. exact E1.
  - split; [exact I | apply gcc_or_undef_top].
Qed.

Lemma rt_call_sound : forall ge cx ch site optid a al st e le m tyargs tyres cc vf
    vargs fd t m' vres,
  wf_actx (rc_ax cx) -> ch_wf ch -> ch_sound ge ch ->
  funcs_ok ge (cf_funcs (rc_cfg cx)) -> noshadow (cf_funcs (rc_cfg cx)) e ->
  ctx_ok ge (rc_ax cx) e -> wf_rst st -> gamma_rst st le m ->
  classify_fun (typeof a) = fun_case_f tyargs tyres cc ->
  eval_expr ge e le m a vf ->
  eval_exprlist ge e le m al tyargs vargs ->
  Genv.find_funct ge vf = Some fd ->
  type_of_fundef fd = Tfunction tyargs tyres cc ->
  eval_funcall function_entry2 ge m fd vargs t m' vres ->
  gamma_rst (fst (rt_call cx ch site optid a al st)) (set_opttemp optid vres le) m'.
Proof.
  intros ge cx ch site optid a al [| tm mem oc] e le m tyargs tyres cc vf vargs fd t m'
    vres Wax Cw Cs Fo Ns Hctx W G Hcl Ev Eal Hff Hty Hfc; [contradiction|].
  destruct W as (W1 & W2 & W3). destruct G as (G1 & G2 & G3). cbn [rt_call].
  unfold call_fin. cbn [fst].
  destruct (call_res_wf (cf_funcs (rc_cfg cx)) ch (rc_ax cx) site tm mem oc a al Cw W2)
    as (Wm & Wc & _).
  destruct (call_res_sound ge (cf_funcs (rc_cfg cx)) ch (rc_ax cx) site tm mem oc e le m a al
              tyargs tyres cc vf vargs fd t m' vres Cs Fo Ns W2 G2 Hcl Ev) as [Gm Gv];
    try assumption.
  { intros tys ->. eapply rev_args_ok; eauto. }
  unfold call_bind. destruct optid as [id|]; cbn [set_opttemp].
  - split; [|split; [exact Gm | apply op_forget_sound; assumption]].
    apply TransferStmt.ts_bind_temp_sound; [exact W1 | exact G1|].
    intros D. unfold rvs in Gv. rewrite D in Gv. exact Gv.
  - split; [exact G1 | split; [exact Gm | exact G3]].
Qed.

(** ========================================================================= *)
(** Section 8: Returns, loops and switches                                    *)
(** ========================================================================= *)

Definition out_al (al : alarmset) (o : rout) : rout :=
  mk_rout (ro_norm o) (ro_brk o) (ro_cont o) (ro_ret o) (ro_rv o) (ro_rdef o)
    (al_merge al (ro_al o)).

Lemma out_al_wf : forall al o, wf_alarmset al -> wf_rout o -> wf_rout (out_al al o).
Proof.
  intros al o Wal (A1 & A2 & A3 & A4 & A5 & A6).
  exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (al_merge_wf _ _ Wal A6)))))).
Qed.

Lemma out_al_ok : forall ret al o le m out,
  out_ok ret o le m out -> out_ok ret (out_al al o) le m out.
Proof. intros ret al o le m out H. destruct out as [| | | [[v ty]|]]; exact H. Qed.

Definition st_al (ax : actx) (site : Z) (a : expr) (st : rstate) : alarmset :=
  match st with
  | RBot => as_none
  | RSt tm mem oc => snd (rev_expr ax site tm mem oc a)
  end.

Lemma st_al_wf : forall ax site a st, wf_alarmset (st_al ax site a st).
Proof.
  intros ax site a [| tm mem oc]; [apply as_none_wf|].
  exact (proj2 (rev_expr_wf ax site tm mem oc a)).
Qed.

Definition rt_return (ax : actx) (site : Z) (ret : type) (a : expr) (st : rstate) : rout :=
  match st with
  | RBot => out_norm RBot as_none
  | RSt tm mem oc =>
      mk_rout RBot RBot RBot st
        (abs_cast (typeof a) ret (fst (fst (rev_expr ax site tm mem oc a))))
        (snd (fst (rev_expr ax site tm mem oc a)))
        (snd (rev_expr ax site tm mem oc a))
  end.

Lemma rt_return_wf : forall ax site ret a st,
  wf_rst st -> wf_rout (rt_return ax site ret a st).
Proof.
  intros ax site ret a [| tm mem oc] W; cbn [rt_return].
  - apply out_norm_wf; [exact I | apply as_none_wf].
  - destruct (rev_expr_wf ax site tm mem oc a) as [Wc Wal].
    exact (conj I (conj I (conj I (conj W (conj (abs_cast_wf _ _ _ Wc) Wal))))).
Qed.

Lemma rt_return_sound : forall ge ax site ret a st e le m v,
  wf_actx ax -> wf_rst st -> ctx_ok ge ax e -> gamma_rst st le m ->
  eval_expr ge e le m a v ->
  out_ok ret (rt_return ax site ret a st) le m (Out_return (Some (v, typeof a))).
Proof.
  intros ge ax site ret a [| tm mem oc] e le m v Wax W Hctx G Ev; [contradiction|].
  cbn [rt_return out_ok ro_ret ro_rv ro_rdef]. split; [exact G|].
  destruct W as (W1 & W2 & W3). destruct G as (G1 & G2 & G3).
  pose proof (rev_expr_sound ge ax site tm mem oc e le m a v Wax W1 W2 W3 Hctx G1 G2 G3 Ev) as S.
  destruct (rev_expr_wf ax site tm mem oc a) as [Wc _].
  intros vres Hc. unfold rvs. destruct (snd (fst (rev_expr ax site tm mem oc a))).
  - eapply abs_cast_sound; [exact Wc | exact S | exact Hc].
  - destruct S as [-> | S].
    + left. eapply sem_cast_undef. exact Hc.
    + right. eapply abs_cast_sound; [exact Wc | exact S | exact Hc].
Qed.

Lemma rst_widen_l : forall h a b le m,
  wf_rst a -> wf_rst b -> gamma_rst a le m -> gamma_rst (rst_widen h a b) le m.
Proof.
  intros h [| t1 m1 o1] [| t2 m2 o2] le m Wa Wb G; cbn [rst_widen]; try assumption;
    try contradiction.
  destruct Wa as (A1 & A2 & A3), Wb as (B1 & B2 & B3), G as (G1 & G2 & G3).
  split; [|split].
  - apply TransferStmt.tm_combine_sound_l; try assumption.
    intros v1 v2 cc W1 W2 Hc. apply CvalLattice.cv_widen_sound; auto.
  - apply rm_widen_sound_l; assumption.
  - apply op_widen_sound; auto.
Qed.

(** Search for a loop invariant: joins during [delay] iterations, then
    widenings.  The result is only a candidate; [loop_k] checks it. *)
Fixpoint loop_search (step : rstate -> rstate) (h : list Z) (n delay : nat) (I : rstate)
    {struct n} : rstate :=
  match n with
  | O => I
  | S k =>
      if rst_incl (step I) I then I
      else
        loop_search step h k (Nat.pred delay)
          (match delay with
           | O => rst_widen h I (step I)
           | S _ => rst_join I (step I)
           end)
  end.

Lemma loop_search_wf : forall step h n delay I,
  (forall x, wf_rst x -> wf_rst (step x)) -> wf_rst I ->
  wf_rst (loop_search step h n delay I).
Proof.
  intros step h n. induction n as [| k IH]; intros delay I Hs W; cbn [loop_search];
    [exact W|].
  destruct (rst_incl (step I) I); [exact W|].
  apply IH; [exact Hs|].
  destruct delay; [apply rst_widen_wf | apply rst_join_wf]; auto.
Qed.

Lemma loop_search_ge : forall step h n delay I le m,
  (forall x, wf_rst x -> wf_rst (step x)) -> wf_rst I -> gamma_rst I le m ->
  gamma_rst (loop_search step h n delay I) le m.
Proof.
  intros step h n. induction n as [| k IH]; intros delay I le m Hs W G; cbn [loop_search];
    [exact G|].
  destruct (rst_incl (step I) I); [exact G|].
  apply IH; [exact Hs | |].
  - destruct delay; [apply rst_widen_wf | apply rst_join_wf]; auto.
  - destruct delay; [apply rst_widen_l | apply rst_join_l]; auto.
Qed.

(** When the search does not stabilize, a second search starts from its
    last candidate with the octagon forgotten and widens at once: the
    interval and memory components then decide alone. *)
Definition drop_oct (a : rstate) : rstate :=
  match a with
  | RBot => RBot
  | RSt t m _ => RSt t m OctLattice.oct_top
  end.

Lemma drop_oct_wf : forall a, wf_rst a -> wf_rst (drop_oct a).
Proof.
  intros [| t m o] W; [exact W|]. destruct W as (A1 & A2 & _).
  split; [exact A1 | split; [exact A2 | exact OctLattice.oct_top_wf]].
Qed.

Lemma drop_oct_ge : forall a le m, gamma_rst a le m -> gamma_rst (drop_oct a) le m.
Proof.
  intros [| t mm o] le m G; [exact G|]. destruct G as (G1 & G2 & _).
  split; [exact G1 | split; [exact G2 | apply goct_top]].
Qed.

(** Bounded descending narrowing phase after widening stabilizes:
    each narrowed candidate is accepted only if it still includes [entry]
    and remains a post-fixpoint of [step], so soundness needs no
    monotonicity hypothesis on [step]. *)
Fixpoint loop_narrow (step : rstate -> rstate) (entry : rstate) (fuel : nat) (inv : rstate)
    {struct fuel} : rstate :=
  match fuel with
  | O => inv
  | S k =>
      let cand := rstate_narrow inv (rst_join entry (step inv)) in
      if rst_incl entry cand && rst_incl (step cand) cand then
        if rst_incl inv cand then inv else loop_narrow step entry k cand
      else inv
  end.

Lemma loop_narrow_wf : forall step entry fuel inv,
  (forall x, wf_rst x -> wf_rst (step x)) -> wf_rst entry -> wf_rst inv ->
  wf_rst (loop_narrow step entry fuel inv).
Proof.
  intros step entry fuel. induction fuel as [| k IH]; intros inv Hs We Wi;
    cbn [loop_narrow]; [exact Wi|].
  set (cand := rstate_narrow inv (rst_join entry (step inv))).
  assert (Wc : wf_rst cand)
    by (apply rstate_narrow_wf; [exact Wi | apply rst_join_wf; [exact We | apply Hs; exact Wi]]).
  destruct (rst_incl entry cand && rst_incl (step cand) cand); [|exact Wi].
  destruct (rst_incl inv cand); [exact Wi | apply IH; assumption].
Qed.

Lemma loop_narrow_ge : forall step entry fuel inv le m,
  (forall x, wf_rst x -> wf_rst (step x)) -> wf_rst entry -> wf_rst inv ->
  gamma_rst entry le m -> gamma_rst inv le m ->
  gamma_rst (loop_narrow step entry fuel inv) le m.
Proof.
  intros step entry fuel. induction fuel as [| k IH]; intros inv le m Hs We Wi Ge Gi;
    cbn [loop_narrow]; [exact Gi|].
  set (cand := rstate_narrow inv (rst_join entry (step inv))).
  assert (Wc : wf_rst cand)
    by (apply rstate_narrow_wf; [exact Wi | apply rst_join_wf; [exact We | apply Hs; exact Wi]]).
  destruct (rst_incl entry cand && rst_incl (step cand) cand) eqn:Hok; [|exact Gi].
  apply andb_prop in Hok. destruct Hok as [He _].
  destruct (rst_incl inv cand); [exact Gi|].
  apply IH; [exact Hs | exact We | exact Wc | exact Ge|].
  eapply rst_incl_sound; [exact We | exact Wc | exact He | exact Ge].
Qed.

Definition loop_inv (step : rstate -> rstate) (h : list Z) (n delay : nat) (I : rstate)
    : rstate :=
  let H0 := loop_search step h n delay I in
  let H1 := if rst_incl (step H0) H0 then H0 else loop_search step h n O (drop_oct H0) in
  if rst_incl (step H1) H1 then loop_narrow step I 4%nat H1 else H1.

Lemma loop_inv_wf : forall step h n delay I,
  (forall x, wf_rst x -> wf_rst (step x)) -> wf_rst I ->
  wf_rst (loop_inv step h n delay I).
Proof.
  intros step h n delay I Hs W. unfold loop_inv. cbv zeta.
  assert (W0 : wf_rst (loop_search step h n delay I)) by (apply loop_search_wf; assumption).
  set (H1 := if rst_incl (step (loop_search step h n delay I)) (loop_search step h n delay I)
             then loop_search step h n delay I
             else loop_search step h n O (drop_oct (loop_search step h n delay I))).
  assert (W1 : wf_rst H1).
  { subst H1. destruct (rst_incl _ _); [exact W0|].
    apply loop_search_wf; [exact Hs | apply drop_oct_wf; exact W0]. }
  destruct (rst_incl (step H1) H1); [|exact W1].
  apply loop_narrow_wf; assumption.
Qed.

Lemma loop_inv_ge : forall step h n delay I le m,
  (forall x, wf_rst x -> wf_rst (step x)) -> wf_rst I -> gamma_rst I le m ->
  gamma_rst (loop_inv step h n delay I) le m.
Proof.
  intros step h n delay I le m Hs W G. unfold loop_inv. cbv zeta.
  assert (W0 : wf_rst (loop_search step h n delay I)) by (apply loop_search_wf; assumption).
  assert (G0 : gamma_rst (loop_search step h n delay I) le m)
    by (apply loop_search_ge; assumption).
  set (H1 := if rst_incl (step (loop_search step h n delay I)) (loop_search step h n delay I)
             then loop_search step h n delay I
             else loop_search step h n O (drop_oct (loop_search step h n delay I))).
  assert (W1 : wf_rst H1).
  { subst H1. destruct (rst_incl _ _); [exact W0|].
    apply loop_search_wf; [exact Hs | apply drop_oct_wf; exact W0]. }
  assert (G1 : gamma_rst H1 le m).
  { subst H1. destruct (rst_incl _ _); [exact G0|].
    apply loop_search_ge; [exact Hs | apply drop_oct_wf; exact W0 | apply drop_oct_ge; exact G0]. }
  destruct (rst_incl (step H1) H1); [|exact G1].
  apply loop_narrow_ge; assumption.
Qed.

Definition lc (o : rout) : rstate := rst_join (ro_norm o) (ro_cont o).

Lemma lc_wf : forall o, wf_rout o -> wf_rst (lc o).
Proof. intros o (A1 & A2 & A3 & _). apply rst_join_wf; assumption. Qed.

Lemma lc_ok : forall ret o le m out,
  wf_rout o -> out_normal_or_continue out -> out_ok ret o le m out ->
  gamma_rst (lc o) le m.
Proof.
  intros ret o le m out (A1 & A2 & A3 & _) H G. unfold lc. inversion H; subst.
  - apply rst_join_l; assumption.
  - apply rst_join_r; assumption.
Qed.

Definition loop_out (o1 o2 : rout) : rout :=
  mk_rout (rst_join (ro_brk o1) (ro_brk o2)) RBot RBot
    (rst_join (ro_ret o1) (ro_ret o2)) (cjoin (ro_rv o1) (ro_rv o2))
    (ro_rdef o1 && ro_rdef o2) (al_merge (ro_al o1) (ro_al o2)).

Lemma loop_out_wf : forall o1 o2, wf_rout o1 -> wf_rout o2 -> wf_rout (loop_out o1 o2).
Proof.
  intros o1 o2 (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6).
  exact (conj (rst_join_wf _ _ A2 B2) (conj I (conj I (conj (rst_join_wf _ _ A4 B4)
           (conj (CvalLattice.cv_join_wf _ _ _ A5 B5) (al_merge_wf _ _ A6 B6)))))).
Qed.

Lemma loop_exit_l : forall ret o1 o2 le m out' out,
  wf_rout o1 -> wf_rout o2 -> out_break_or_return out' out ->
  out_ok ret o1 le m out' -> out_ok ret (loop_out o1 o2) le m out.
Proof.
  intros ret o1 o2 le m out' out (A1 & A2 & A3 & A4 & A5 & A6)
    (B1 & B2 & B3 & B4 & B5 & B6) H G.
  inversion H as [| ov]; subst.
  - cbn [out_ok loop_out ro_norm] in *. apply rst_join_l; assumption.
  - destruct ov as [[v ty]|]; cbn [out_ok loop_out ro_ret ro_rv ro_rdef] in *.
    + destruct G as [G1 G2]. split; [apply rst_join_l; assumption|].
      intros vres Hc. apply rvs_join_l; auto.
    + destruct G as [G1 G2]. split; [apply rst_join_l; assumption|].
      rewrite G2. reflexivity.
Qed.

Lemma loop_exit_r : forall ret o1 o2 le m out' out,
  wf_rout o1 -> wf_rout o2 -> out_break_or_return out' out ->
  out_ok ret o2 le m out' -> out_ok ret (loop_out o1 o2) le m out.
Proof.
  intros ret o1 o2 le m out' out (A1 & A2 & A3 & A4 & A5 & A6)
    (B1 & B2 & B3 & B4 & B5 & B6) H G.
  inversion H as [| ov]; subst.
  - cbn [out_ok loop_out ro_norm] in *. apply rst_join_r; assumption.
  - destruct ov as [[v ty]|]; cbn [out_ok loop_out ro_ret ro_rv ro_rdef] in *.
    + destruct G as [G1 G2]. split; [apply rst_join_r; assumption|].
      intros vres Hc. apply rvs_join_r; auto.
    + destruct G as [G1 G2]. split; [apply rst_join_r; assumption|].
      rewrite G2. apply andb_false_r.
Qed.

Lemma loop_sound : forall ge ret s1 s2 H o1 o2 e,
  wf_rst H -> wf_rout o1 -> wf_rout o2 ->
  (forall le m t le' m' out,
     exec_stmt function_entry2 ge e le m s1 t le' m' out ->
     gamma_rst H le m -> out_ok ret o1 le' m' out) ->
  (forall le m t le' m' out,
     exec_stmt function_entry2 ge e le m s2 t le' m' out ->
     gamma_rst (lc o1) le m -> out_ok ret o2 le' m' out) ->
  rst_incl (ro_norm o2) H = true ->
  forall le m t le' m' out,
    exec_stmt function_entry2 ge e le m (Sloop s1 s2) t le' m' out ->
    gamma_rst H le m -> out_ok ret (loop_out o1 o2) le' m' out.
Proof.
  intros ge ret s1 s2 H o1 o2 e WH Wo1 Wo2 Hs1 Hs2 Hi le m t le' m' out Ex.
  remember (Sloop s1 s2) as s eqn:Es. revert Es.
  induction Ex; intros Es G; try discriminate Es; inversion Es; subst.
  - eapply loop_exit_l; [exact Wo1 | exact Wo2 | eassumption|].
    eapply Hs1; eassumption.
  - eapply loop_exit_r; [exact Wo1 | exact Wo2 | eassumption|].
    eapply Hs2; [eassumption|].
    eapply lc_ok; [exact Wo1 | eassumption|]. eapply Hs1; eassumption.
  - match goal with
    | IH : _ -> _ -> Sloop _ _ = Sloop _ _ -> _ |- _ => apply (IH Hs1 Hs2 eq_refl)
    end.
    eapply rst_incl_sound; [exact (proj1 Wo2) | exact WH | exact Hi|].
    assert (Gc : gamma_rst (lc o1) le1 m1).
    { eapply lc_ok; [exact Wo1 | eassumption|]. eapply Hs1; eassumption. }
    match goal with
    | X : exec_stmt _ _ _ le1 m1 _ _ _ _ Out_normal |- _ =>
        exact (Hs2 _ _ _ _ _ _ X Gc)
    end.
Qed.

Definition loop_k (b1 b2 : rstate -> rout) (h : list Z) (n d : nat) (st : rstate) : rout :=
  let H := loop_inv (fun I => ro_norm (b2 (lc (b1 I)))) h n d st in
  let o1 := b1 H in
  let o2 := b2 (lc o1) in
  if rst_incl (ro_norm o2) H then loop_out o1 o2 else out_top.

Definition seq_k (o1 : rout) (k : rstate -> rout) : rout := out_seq o1 (k (ro_norm o1)).

Fixpoint ls_has_default (sl : labeled_statements) : bool :=
  match sl with
  | LSnil => false
  | LScons None _ _ => true
  | LScons (Some _) _ r => ls_has_default r
  end.

Lemma no_default_nil : forall sl,
  ls_has_default sl = false -> select_switch_default sl = LSnil.
Proof.
  induction sl as [| [c|] s r IH]; intros H; cbn in *;
    [reflexivity | exact (IH H) | discriminate H].
Qed.

Definition zrange (lo : Z) (k : nat) : list Z :=
  map (fun i => lo + Z.of_nat i) (seq 0 k).

Definition sw_covered (lo hi : Z) (sl : labeled_statements) : bool :=
  (hi - lo <? 64) &&
  forallb (fun n => match select_switch_case n sl with Some _ => true | None => false end)
    (zrange lo (Z.to_nat (hi - lo + 1))).

Lemma sw_covered_sound : forall lo hi sl n,
  sw_covered lo hi sl = true -> lo <= n <= hi -> select_switch_case n sl <> None.
Proof.
  intros lo hi sl n H B. unfold sw_covered in H. apply andb_prop in H.
  destruct H as [_ H]. rewrite forallb_forall in H.
  assert (Hin : In n (zrange lo (Z.to_nat (hi - lo + 1)))).
  { unfold zrange. apply in_map_iff. exists (Z.to_nat (n - lo)). split; [lia|].
    apply in_seq. lia. }
  specialize (H n Hin). destruct (select_switch_case n sl); [discriminate | discriminate H].
Qed.

Definition sw_range (ax : actx) (site : Z) (a : expr) (st : rstate) : option (Z * Z) :=
  match st with
  | RBot => None
  | RSt tm mem oc =>
      match classify_switch (typeof a) with
      | switch_case_i =>
          match cv_bounds (rr 32 (sg_of_type (typeof a)) false
                             (fst (fst (rev_expr ax site tm mem oc a)))) with
          | Some (Some lo, Some hi) => Some (lo, hi)
          | _ => None
          end
      | _ => None
      end
  end.

Lemma sw_range_sound : forall ge ax site a st e le m v n lo hi,
  wf_actx ax -> wf_rst st -> ctx_ok ge ax e -> gamma_rst st le m ->
  eval_expr ge e le m a v -> sem_switch_arg v (typeof a) = Some n ->
  sw_range ax site a st = Some (lo, hi) -> lo <= n <= hi.
Proof.
  intros ge ax site a [| tm mem oc] e le m v n lo hi Wax W Hctx G Ev Hn Hr;
    [contradiction|].
  destruct W as (W1 & W2 & W3). destruct G as (G1 & G2 & G3).
  pose proof (rev_expr_sound ge ax site tm mem oc e le m a v Wax W1 W2 W3 Hctx G1 G2 G3 Ev) as S.
  destruct (rev_expr_wf ax site tm mem oc a) as [Wc _].
  cbn [sw_range] in Hr. unfold sem_switch_arg in Hn.
  destruct (classify_switch (typeof a)); try discriminate Hr.
  destruct v; try discriminate Hn. injection Hn as <-.
  assert (Gv : gcc (sg_of_type (typeof a)) (fst (fst (rev_expr ax site tm mem oc a))) (Vint i)).
  { destruct (snd (fst (rev_expr ax site tm mem oc a))); [exact S|].
    destruct S as [S | S]; [discriminate S | exact S]. }
  pose proof (rr32 _ false _ _ Wc Gv) as Gu. rewrite gcc_vint in Gu.
  destruct (cv_bounds _) as [[[l|] [h|]]|] eqn:B; try discriminate Hr.
  injection Hr as <- <-. destruct (cv_bounds_sound _ _ _ _ B Gu) as [L H].
  cbn in L, H. unfold rd32 in L, H. lia.
Qed.

Definition sw_entry (st : rstate) (rng : option (Z * Z)) (sl : labeled_statements)
    (lbl : option Z) : rstate :=
  match rng with
  | None => st
  | Some (lo, hi) =>
      match lbl with
      | Some c => if (lo <=? c) && (c <=? hi) then st else RBot
      | None => if sw_covered lo hi sl then RBot else st
      end
  end.

Lemma sw_entry_wf : forall st rng sl lbl, wf_rst st -> wf_rst (sw_entry st rng sl lbl).
Proof.
  intros st [[lo hi]|] sl [c|] W; cbn [sw_entry]; try exact W.
  - destruct (_ && _); [exact W | exact I].
  - destruct (sw_covered lo hi sl); [exact I | exact W].
Qed.

Lemma sw_entry_case : forall st rng sl n le m,
  gamma_rst st le m -> (forall lo hi, rng = Some (lo, hi) -> lo <= n <= hi) ->
  gamma_rst (sw_entry st rng sl (Some n)) le m.
Proof.
  intros st [[lo hi]|] sl n le m G H; cbn [sw_entry]; [|exact G].
  specialize (H lo hi eq_refl).
  destruct (Z.leb_spec lo n); [|lia]. destruct (Z.leb_spec n hi); [|lia]. exact G.
Qed.

Lemma sw_entry_default : forall st rng sl n le m,
  gamma_rst st le m -> (forall lo hi, rng = Some (lo, hi) -> lo <= n <= hi) ->
  select_switch_case n sl = None ->
  gamma_rst (sw_entry st rng sl None) le m.
Proof.
  intros st [[lo hi]|] sl n le m G H Hs; cbn [sw_entry]; [|exact G].
  specialize (H lo hi eq_refl).
  destruct (sw_covered lo hi sl) eqn:C; [|exact G].
  exfalso. exact (sw_covered_sound lo hi sl n C H Hs).
Qed.

Definition sw_out (o : rout) (extra : rstate) : rout :=
  mk_rout (rst_join (rst_join (ro_norm o) (ro_brk o)) extra) RBot (ro_cont o) (ro_ret o)
    (ro_rv o) (ro_rdef o) (ro_al o).

Lemma sw_out_wf : forall o extra, wf_rout o -> wf_rst extra -> wf_rout (sw_out o extra).
Proof.
  intros o extra (A1 & A2 & A3 & A4 & A5 & A6) We.
  exact (conj (rst_join_wf _ _ (rst_join_wf _ _ A1 A2) We)
           (conj I (conj A3 (conj A4 (conj A5 A6))))).
Qed.

Lemma sw_out_ok : forall ret o extra le m out,
  wf_rout o -> wf_rst extra -> out_ok ret o le m out ->
  out_ok ret (sw_out o extra) le m (outcome_switch out).
Proof.
  intros ret o extra le m out (A1 & A2 & A3 & A4 & A5 & A6) We H.
  destruct out as [| | | [[v ty]|]]; cbn [outcome_switch out_ok sw_out ro_norm ro_cont
    ro_ret ro_rv ro_rdef] in *; try exact H.
  - apply rst_join_l; [apply rst_join_wf; assumption | exact We|].
    apply rst_join_r; assumption.
  - apply rst_join_l; [apply rst_join_wf; assumption | exact We|].
    apply rst_join_l; assumption.
Qed.

Lemma sw_out_extra : forall ret o extra le m,
  wf_rout o -> wf_rst extra -> gamma_rst extra le m ->
  out_ok ret (sw_out o extra) le m Out_normal.
Proof.
  intros ret o extra le m (A1 & A2 & _) We G. cbn [out_ok sw_out ro_norm].
  apply rst_join_r; [apply rst_join_wf; assumption | exact We | exact G].
Qed.

(** ========================================================================= *)
(** Section 9: The statement interpreter                                      *)
(** ========================================================================= *)

Fixpoint rt_stmt (cx : rctx) (ch : chandler) (site : Z) (s : statement) (st : rstate)
    {struct s} : rout :=
  match s with
  | Sskip => out_norm st as_none
  | Sassign a1 a2 =>
      out_norm (fst (rt_assign (rc_ax cx) site a1 a2 st))
        (snd (rt_assign (rc_ax cx) site a1 a2 st))
  | Sset id a =>
      out_norm (fst (rt_set (rc_ax cx) site id a st)) (snd (rt_set (rc_ax cx) site id a st))
  | Scall optid a al =>
      out_norm (fst (rt_call cx ch site optid a al st))
        (snd (rt_call cx ch site optid a al st))
  | Sbuiltin _ _ _ _ =>
      out_norm (match st with RBot => RBot | RSt _ _ _ => top_st end) (ASAllBut [])
  | Ssequence s1 s2 =>
      seq_k (rt_stmt cx ch (2 * site) s1 st) (rt_stmt cx ch (2 * site + 1) s2)
  | Sifthenelse a s1 s2 =>
      out_al (st_al (rc_ax cx) site a st)
        (out_join (rt_stmt cx ch (2 * site) s1 (rt_guard (rc_ax cx) site true a st))
           (rt_stmt cx ch (2 * site + 1) s2 (rt_guard (rc_ax cx) site false a st)))
  | Sloop s1 s2 =>
      loop_k (rt_stmt cx ch (2 * site) s1) (rt_stmt cx ch (2 * site + 1) s2)
        (cf_hints (rc_cfg cx)) (cf_iter (rc_cfg cx)) (cf_delay (rc_cfg cx)) st
  | Sbreak => mk_rout RBot st RBot RBot cbot true as_none
  | Scontinue => mk_rout RBot RBot st RBot cbot true as_none
  | Sreturn None =>
      mk_rout RBot RBot RBot st cbot (match st with RBot => true | RSt _ _ _ => false end)
        as_none
  | Sreturn (Some a) => rt_return (rc_ax cx) site (rc_ret cx) a st
  | Sswitch a sl =>
      out_al (st_al (rc_ax cx) site a st)
        (sw_out
           (rt_ls cx ch (2 * site) (sw_entry st (sw_range (rc_ax cx) site a st) sl) sl RBot)
           (if ls_has_default sl then RBot
            else sw_entry st (sw_range (rc_ax cx) site a st) sl None))
  | Slabel _ _ => out_top
  | Sgoto _ => out_top
  end

with rt_ls (cx : rctx) (ch : chandler) (site : Z) (ent : option Z -> rstate)
    (sl : labeled_statements) (fall : rstate) {struct sl} : rout :=
  match sl with
  | LSnil => out_norm fall as_none
  | LScons lbl s rest =>
      seq_k (rt_stmt cx ch (2 * site) s (rst_join fall (ent lbl)))
        (rt_ls cx ch (2 * site + 1) ent rest)
  end.

Definition stmt_ok (ge : genv) (cx : rctx) (ch : chandler) (s : statement) : Prop :=
  forall site st, wf_rst st ->
    wf_rout (rt_stmt cx ch site s st) /\
    (ch_sound ge ch -> funcs_ok ge (cf_funcs (rc_cfg cx)) ->
    forall e le m t le' m' out,
      ctx_ok ge (rc_ax cx) e -> noshadow (cf_funcs (rc_cfg cx)) e ->
      exec_stmt function_entry2 ge e le m s t le' m' out ->
      gamma_rst st le m ->
      out_ok (rc_ret cx) (rt_stmt cx ch site s st) le' m' out).

Definition ls_ok (ge : genv) (cx : rctx) (ch : chandler) (sl : labeled_statements) : Prop :=
  forall site ent fall, wf_rst fall -> (forall l, wf_rst (ent l)) ->
    wf_rout (rt_ls cx ch site ent sl fall) /\
    (ch_sound ge ch -> funcs_ok ge (cf_funcs (rc_cfg cx)) ->
    forall e le m t le' m' out,
      ctx_ok ge (rc_ax cx) e -> noshadow (cf_funcs (rc_cfg cx)) e ->
      (exec_stmt function_entry2 ge e le m (seq_of_labeled_statement sl) t le' m' out ->
       (gamma_rst fall le m \/
        match sl with
        | LScons lbl _ _ => gamma_rst (ent lbl) le m
        | LSnil => False
        end) ->
       out_ok (rc_ret cx) (rt_ls cx ch site ent sl fall) le' m' out) /\
      (forall n sl', select_switch_case n sl = Some sl' ->
         exec_stmt function_entry2 ge e le m (seq_of_labeled_statement sl') t le' m' out ->
         gamma_rst (ent (Some n)) le m ->
         out_ok (rc_ret cx) (rt_ls cx ch site ent sl fall) le' m' out) /\
      (ls_has_default sl = true ->
       exec_stmt function_entry2 ge e le m
         (seq_of_labeled_statement (select_switch_default sl)) t le' m' out ->
       gamma_rst (ent None) le m ->
       out_ok (rc_ret cx) (rt_ls cx ch site ent sl fall) le' m' out)).

Scheme stmt_ind2 := Induction for statement Sort Prop
  with lstmt_ind2 := Induction for labeled_statements Sort Prop.

Theorem rt_stmt_ok : forall ge cx ch,
  wf_actx (rc_ax cx) -> ch_wf ch -> forall s, stmt_ok ge cx ch s.
Proof.
  intros ge cx ch Wax Cw.
  apply (stmt_ind2 (stmt_ok ge cx ch) (ls_ok ge cx ch)).
  - (* Sskip *)
    intros site st W. cbn [rt_stmt].
    split; [apply out_norm_wf; [exact W | apply as_none_wf]|].
    intros Cs Fo e le m t le' m' out Hc Hn Ex G. inversion Ex; subst. exact G.
  - (* Sassign *)
    intros a1 a2 site st W. cbn [rt_stmt].
    destruct (rt_assign_wf (rc_ax cx) site a1 a2 st W) as [W1 W2].
    split; [apply out_norm_wf; assumption|].
    intros Cs Fo e le m t le' m' out Hc Hn Ex G. inversion Ex; subst.
    cbn [out_ok out_norm ro_norm]. eapply rt_assign_sound; eassumption.
  - (* Sset *)
    intros id a site st W. cbn [rt_stmt].
    destruct (rt_set_wf (rc_ax cx) site id a st W) as [W1 W2].
    split; [apply out_norm_wf; assumption|].
    intros Cs Fo e le m t le' m' out Hc Hn Ex G. inversion Ex; subst.
    cbn [out_ok out_norm ro_norm]. eapply rt_set_sound; eassumption.
  - (* Scall *)
    intros optid a al site st W. cbn [rt_stmt].
    destruct (rt_call_wf cx ch site optid a al st Cw W) as [W1 W2].
    split; [apply out_norm_wf; assumption|].
    intros Cs Fo e le m t le' m' out Hc Hn Ex G. inversion Ex; subst.
    cbn [out_ok out_norm ro_norm]. eapply rt_call_sound; eassumption.
  - (* Sbuiltin *)
    intros optid ef tys al site st W. cbn [rt_stmt]. split.
    + apply out_norm_wf; [destruct st; [exact I | exact top_st_wf] | exact wf_alarmset_all].
    + intros Cs Fo e le m t le' m' out Hc Hn Ex G. inversion Ex; subst.
      destruct st; [contradiction|]. apply top_st_g.
  - (* Ssequence *)
    intros s1 IH1 s2 IH2 site st W. cbn [rt_stmt]. unfold seq_k.
    destruct (IH1 (2 * site) st W) as [Wo1 S1].
    destruct (IH2 (2 * site + 1) _ (proj1 Wo1)) as [Wo2 S2].
    split; [apply out_seq_wf; assumption|].
    intros Cs Fo e le m t le' m' out Hc Hn Ex G. inversion Ex; subst.
    + apply out_seq_r; try assumption.
      eapply (S2 Cs Fo); [exact Hc | exact Hn | eassumption|].
      eapply (S1 Cs Fo e le m _ _ _ Out_normal); eassumption.
    + apply out_seq_l; try assumption. eapply S1; eassumption.
  - (* Sifthenelse *)
    intros a s1 IH1 s2 IH2 site st W. cbn [rt_stmt].
    destruct (IH1 (2 * site) _ (rt_guard_wf (rc_ax cx) site true a st W)) as [Wo1 S1].
    destruct (IH2 (2 * site + 1) _ (rt_guard_wf (rc_ax cx) site false a st W)) as [Wo2 S2].
    split; [apply out_al_wf; [apply st_al_wf | apply out_join_wf; assumption]|].
    intros Cs Fo e le m t le' m' out Hc Hn Ex G. inversion Ex; subst. apply out_al_ok.
    destruct b.
    + apply out_join_l; try assumption.
      eapply (S1 Cs Fo); [exact Hc | exact Hn | eassumption|]. eapply rt_guard_sound; eassumption.
    + apply out_join_r; try assumption.
      eapply (S2 Cs Fo); [exact Hc | exact Hn | eassumption|]. eapply rt_guard_sound; eassumption.
  - (* Sloop *)
    intros s1 IH1 s2 IH2 site st W. cbn [rt_stmt]. unfold loop_k.
    assert (Wstep : forall x, wf_rst x ->
              wf_rst (ro_norm (rt_stmt cx ch (2 * site + 1) s2
                                 (lc (rt_stmt cx ch (2 * site) s1 x))))).
    { intros x Wx. destruct (IH1 (2 * site) x Wx) as [Wo1 _].
      destruct (IH2 (2 * site + 1) _ (lc_wf _ Wo1)) as [Wo2 _]. exact (proj1 Wo2). }
    set (H := loop_inv _ _ _ _ st).
    assert (WH : wf_rst H) by (apply loop_inv_wf; assumption).
    destruct (IH1 (2 * site) H WH) as [Wo1 S1].
    destruct (IH2 (2 * site + 1) _ (lc_wf _ Wo1)) as [Wo2 S2].
    destruct (rst_incl _ H) eqn:Hi; [|split; [exact out_top_wf | intros; apply out_top_ok]].
    split; [apply loop_out_wf; assumption|].
    intros Cs Fo e le m t le' m' out Hc Hn Ex G.
    eapply loop_sound; [exact WH | exact Wo1 | exact Wo2 | | | exact Hi | exact Ex|].
    + intros le0 m0 t0 le0' m0' out0 Ex0 G0. eapply S1; eassumption.
    + intros le0 m0 t0 le0' m0' out0 Ex0 G0. eapply S2; eassumption.
    + apply loop_inv_ge; assumption.
  - (* Sbreak *)
    intros site st W. cbn [rt_stmt].
    split; [exact (conj I (conj W (conj I (conj I (conj cbot_wf as_none_wf)))))|].
    intros Cs Fo e le m t le' m' out Hc Hn Ex G. inversion Ex; subst. exact G.
  - (* Scontinue *)
    intros site st W. cbn [rt_stmt].
    split; [exact (conj I (conj I (conj W (conj I (conj cbot_wf as_none_wf)))))|].
    intros Cs Fo e le m t le' m' out Hc Hn Ex G. inversion Ex; subst. exact G.
  - (* Sreturn *)
    intros [a|] site st W; cbn [rt_stmt].
    + split; [apply rt_return_wf; exact W|].
      intros Cs Fo e le m t le' m' out Hc Hn Ex G. inversion Ex; subst.
      eapply rt_return_sound; eassumption.
    + split; [exact (conj I (conj I (conj I (conj W (conj cbot_wf as_none_wf)))))|].
      intros Cs Fo e le m t le' m' out Hc Hn Ex G. inversion Ex; subst.
      split; [exact G|]. destruct st; [contradiction | reflexivity].
  - (* Sswitch *)
    intros a sl IHsl site st W. cbn [rt_stmt].
    set (rng := sw_range (rc_ax cx) site a st). set (ent := sw_entry st rng sl).
    assert (We : forall l, wf_rst (ent l)) by (intros l; apply sw_entry_wf; exact W).
    destruct (IHsl (2 * site) ent RBot I We) as [Wo S].
    assert (Wx : wf_rst (if ls_has_default sl then RBot else ent None))
      by (destruct (ls_has_default sl); [exact I | apply We]).
    split; [apply out_al_wf; [apply st_al_wf | apply sw_out_wf; assumption]|].
    intros Cs Fo e le m t le' m' out Hc Hn Ex G.
    inversion Ex as [| | | | | | | | | | | | | | | e0 le0 m0 a0 t0 v n sl0 le1 m1 out0 Ev Hsa
                       Exs]; subst.
    apply out_al_ok.
    assert (Hr : forall lo hi, rng = Some (lo, hi) -> lo <= n <= hi).
    { intros lo hi Er. unfold rng in Er.
      exact (sw_range_sound ge (rc_ax cx) site a st e le m v n lo hi Wax W Hc G Ev Hsa Er). }
    destruct (S Cs Fo e le m t le' m' out0 Hc Hn) as (SA & SB & SC).
    unfold select_switch in Exs.
    destruct (select_switch_case n sl) as [sl'|] eqn:Sc.
    + apply sw_out_ok; try assumption. apply (SB n sl' Sc Exs).
      apply sw_entry_case; assumption.
    + destruct (ls_has_default sl) eqn:D.
      * apply sw_out_ok; try assumption. apply SC; [reflexivity | exact Exs|].
        eapply sw_entry_default; eassumption.
      * rewrite (no_default_nil sl D) in Exs. cbn [seq_of_labeled_statement] in Exs.
        inversion Exs; subst. cbn [outcome_switch].
        apply sw_out_extra; try assumption.
        eapply sw_entry_default; eassumption.
  - (* Slabel *)
    intros l s IH site st W. cbn [rt_stmt].
    split; [exact out_top_wf | intros; apply out_top_ok].
  - (* Sgoto *)
    intros l site st W. cbn [rt_stmt].
    split; [exact out_top_wf | intros; apply out_top_ok].
  - (* LSnil *)
    intros site ent fall Wf We. cbn [rt_ls].
    split; [apply out_norm_wf; [exact Wf | apply as_none_wf]|].
    intros Cs Fo e le m t le' m' out Hc Hn. split; [|split].
    + intros Ex [G | []]. cbn [seq_of_labeled_statement] in Ex. inversion Ex; subst.
      exact G.
    + intros n sl' Hs. discriminate Hs.
    + intros D. discriminate D.
  - (* LScons *)
    intros lbl s IHs rest IHr site ent fall Wf We. cbn [rt_ls]. unfold seq_k.
    assert (Wj : wf_rst (rst_join fall (ent lbl))) by (apply rst_join_wf; auto).
    destruct (IHs (2 * site) _ Wj) as [Wo1 S1].
    destruct (IHr (2 * site + 1) ent _ (proj1 Wo1) We) as [Wo2 S2].
    split; [apply out_seq_wf; assumption|].
    intros Cs Fo e le m t le' m' out Hc Hn.
    assert (A : exec_stmt function_entry2 ge e le m
                  (seq_of_labeled_statement (LScons lbl s rest)) t le' m' out ->
                gamma_rst fall le m \/ gamma_rst (ent lbl) le m ->
                out_ok (rc_ret cx)
                  (out_seq (rt_stmt cx ch (2 * site) s (rst_join fall (ent lbl)))
                     (rt_ls cx ch (2 * site + 1) ent rest
                        (ro_norm (rt_stmt cx ch (2 * site) s (rst_join fall (ent lbl))))))
                  le' m' out).
    { intros Ex Gd. cbn [seq_of_labeled_statement] in Ex.
      assert (Gj : gamma_rst (rst_join fall (ent lbl)) le m).
      { destruct Gd; [apply rst_join_l | apply rst_join_r]; auto. }
      inversion Ex; subst.
      - apply out_seq_r; try assumption.
        match goal with
        | X : exec_stmt _ _ _ ?l1 ?mm1 (seq_of_labeled_statement rest) ?tt _ _ _ |- _ =>
            destruct (S2 Cs Fo e l1 mm1 tt le' m' out Hc Hn) as (SA & _ & _);
            apply SA; [exact X|]
        end.
        left. eapply (S1 Cs Fo e le m _ _ _ Out_normal); eassumption.
      - apply out_seq_l; try assumption. eapply S1; eassumption. }
    split; [exact A | split].
    + intros n sl' Hs Ex G. cbn [select_switch_case] in Hs.
      destruct (S2 Cs Fo e le m t le' m' out Hc Hn) as (_ & SB & _).
      destruct lbl as [c|].
      * destruct (zeq c n) as [E | E].
        -- injection Hs as <-. subst c. apply A; [exact Ex | right; exact G].
        -- apply out_seq_r; try assumption. eapply SB; eassumption.
      * apply out_seq_r; try assumption. eapply SB; eassumption.
    + intros D Ex G. destruct (S2 Cs Fo e le m t le' m' out Hc Hn) as (_ & _ & SC).
      destruct lbl as [c|]; cbn [ls_has_default select_switch_default] in D, Ex.
      * apply out_seq_r; try assumption. apply SC; assumption.
      * apply A; [exact Ex | right; exact G].
Qed.

(** ========================================================================= *)
(** Section 10: Function entry and exit                                       *)
(** ========================================================================= *)

Definition rich_menv : model_env := EngineApi.api_menv [].

Definition wf_vars_b (vm : list (Z * base_id)) : bool :=
  TransferStmt.ts_sorted_b (map fst vm) &&
  forallb (fun kv => (0 <? fst kv) && (0 <? snd kv)) vm.

Lemma wf_vars_b_sound : forall ce vm,
  wf_vars_b vm = true -> wf_actx (mk_actx rich_menv vm ce).
Proof.
  intros ce vm H. apply andb_prop in H. destruct H as [H1 H2].
  split; [apply EngineApi.eng_menv_wf|]. split; cbn [ax_vars].
  - apply TransferStmt.ts_sorted_b_sound. exact H1.
  - apply Forall_forall. intros kv Hin. rewrite forallb_forall in H2.
    specialize (H2 kv Hin). apply andb_prop in H2. destruct H2 as [A B].
    split; apply Z.ltb_lt; assumption.
Qed.

(** Allocation of the addressable locals of a frame: each variable gets
    the next block of the abstract memory, exactly as [Mem.alloc] does. *)
Fixpoint alloc_vars (ce : composite_env) (vars : list (ident * type)) (mem : rich_model)
    (vm : list (Z * base_id)) (bs : list Z) {struct vars}
    : rich_model * (list (Z * base_id) * list Z) :=
  match vars with
  | [] => (mem, (vm, bs))
  | (id, ty) :: r =>
      match mem with
      | RMMap nb _ _ =>
          alloc_vars ce r (rm_alloc (sizeof ce ty) mem) (am_add (Z.pos id) (Z.pos nb) vm)
            (Z.pos nb :: bs)
      | _ => (mem, (vm, bs))
      end
  end.

Definition is_map (mem : rich_model) : Prop :=
  match mem with
  | RMMap _ _ _ => True
  | _ => False
  end.

Lemma alloc_vars_wf : forall ce vars mem vm bs,
  wf_rm mem -> wf_rm (fst (alloc_vars ce vars mem vm bs)).
Proof.
  intros ce vars. induction vars as [| [id ty] r IH]; intros mem vm bs W;
    cbn [alloc_vars]; [exact W|].
  destruct mem as [| | nb bl dead]; try exact W.
  apply IH. apply rm_alloc_wf. exact W.
Qed.

Definition env_inv (ge : genv) (fs : func_env) (vm : list (Z * base_id)) (bs : list Z)
    (e : env) : Prop :=
  sorted_keys vm /\
  (forall id b l, am_find (Z.pos id) vm = Some b ->
     ((exists ty, e ! id = Some (l, ty)) \/
      (e ! id = None /\ Genv.find_symbol ge id = Some l)) -> b = Z.pos l) /\
  (forall id b ty, e ! id = Some (b, ty) -> In (Z.pos b) bs) /\
  noshadow fs e.

Definition fn_ok (fs : func_env) (f : function) : bool :=
  forallb (fun v => match fe_find (fst v) fs with None => true | Some _ => false end)
    (fn_vars f).

Lemma alloc_vars_sound : forall ge fs vars e0 m e m',
  alloc_variables ge e0 m vars e m' ->
  forall mem vm bs,
  forallb (fun v => match fe_find (fst v) fs with None => true | Some _ => false end) vars
    = true ->
  is_map mem -> gamma_rm mem m -> env_inv ge fs vm bs e0 ->
  gamma_rm (fst (alloc_vars (genv_cenv ge) vars mem vm bs)) m' /\
  env_inv ge fs (fst (snd (alloc_vars (genv_cenv ge) vars mem vm bs)))
    (snd (snd (alloc_vars (genv_cenv ge) vars mem vm bs))) e.
Proof.
  intros ge fs vars e0 m e m' Al.
  induction Al as [e0 m | e0 m id ty vars m1 b1 m2 e2 Ha Al IH]; intros mem vm bs Hf Im G Inv;
    cbn [alloc_vars].
  - split; assumption.
  - cbn [forallb fst] in Hf. apply andb_prop in Hf. destruct Hf as [Hf1 Hf2].
    destruct mem as [| | nb bl dead]; try contradiction.
    assert (Eb : b1 = nb).
    { destruct G as [Gn _]. pose proof (Mem.alloc_result _ _ _ _ _ Ha). congruence. }
    subst b1. destruct Inv as (I1 & I2 & I3 & I4).
    apply IH; [exact Hf2 | exact I | eapply rm_alloc_sound; [exact G | exact Ha]|].
    split; [apply am_add_sorted; exact I1|]. split; [|split].
    + intros id' b l Hfind Hres. rewrite am_find_add in Hfind by exact I1.
      destruct (Z.eqb_spec (Z.pos id) (Z.pos id')) as [E | E].
      * injection E as E. subst id'. injection Hfind as <-.
        destruct Hres as [[ty' Hres] | [Hres _]]; rewrite PTree.gss in Hres;
          [|discriminate Hres].
        injection Hres as <- _. reflexivity.
      * assert (N : id' <> id) by congruence. apply (I2 id' b l Hfind).
        destruct Hres as [[ty' Hres] | [Hres Hs]]; rewrite PTree.gso in Hres by exact N;
          [left; eauto | right; auto].
    + intros id' b ty' He. destruct (peq id' id) as [E | E].
      * subst id'. rewrite PTree.gss in He. injection He as <- _. left. reflexivity.
      * rewrite PTree.gso in He by exact E. right. eapply I3. exact He.
    + intros id' f Hfe. destruct (peq id' id) as [E | E].
      * subst id'. rewrite Hfe in Hf1. discriminate Hf1.
      * rewrite PTree.gso by exact E. eapply I4. exact Hfe.
Qed.

Fixpoint bind_params (ps : list (ident * type)) (avs : list (acv * bool)) (tm : temp_map)
    {struct ps} : temp_map :=
  match ps, avs with
  | (id, ty) :: ps', cd :: avs' =>
      bind_params ps' avs'
        (TransferStmt.ts_bind_temp (snd cd) id
           (mk_tval (sg_of_type ty) (TransferStmt.ts_guard_cval (fst cd))) tm)
  | _, _ => tm
  end.

Lemma bind_params_wf : forall ps avs tm, wf_temps tm -> wf_temps (bind_params ps avs tm).
Proof.
  induction ps as [| [id ty] ps IH]; intros avs tm W; cbn [bind_params]; [exact W|].
  destruct avs as [| cd avs]; [exact W|].
  apply IH. apply TransferStmt.ts_bind_temp_wf; [exact W|].
  apply TransferStmt.ts_guard_cval_wf.
Qed.

Lemma bind_params_sound : forall ps avs vs tm le le',
  wf_temps tm -> gamma_temps tm le ->
  args_ok (type_of_params ps) avs vs ->
  bind_parameter_temps ps vs le = Some le' ->
  gamma_temps (bind_params ps avs tm) le'.
Proof.
  induction ps as [| [id ty] ps IH]; intros avs vs tm le le' W G Ha Hb;
    cbn [bind_params].
  - destruct vs; [|discriminate Hb]. cbn in Hb. injection Hb as <-. exact G.
  - unfold type_of_params in Ha. cbn [map snd args_ok] in Ha.
    destruct avs as [| cd avs]; [contradiction|].
    destruct vs as [| v vs]; [contradiction|].
    destruct Ha as (Wc & Hv & Ha). cbn [bind_parameter_temps] in Hb.
    eapply IH; [| | exact Ha | exact Hb].
    + apply TransferStmt.ts_bind_temp_wf; [exact W|].
      apply TransferStmt.ts_guard_cval_wf.
    + apply TransferStmt.ts_bind_temp_sound; [exact W | exact G|].
      intros D. unfold rvs in Hv. rewrite D in Hv. apply guard_gcc. exact Hv.
Qed.

Definition fun_fallback : (rich_model * (acv * bool)) * alarmset :=
  ((RMTop, (ctop, false)), ASAllBut []).

Lemma fun_fallback_wf :
  wf_rm (fst (fst fun_fallback)) /\ wfc (fst (snd (fst fun_fallback))) /\
  wf_alarmset (snd fun_fallback).
Proof. split; [exact I | split; [exact ctop_wf | exact wf_alarmset_all]]. Qed.

Lemma fun_fallback_ok : forall sg m v,
  gamma_rm (fst (fst fun_fallback)) m /\
  rvs sg (fst (snd (fst fun_fallback))) (snd (snd (fst fun_fallback))) v.
Proof. intros sg m v. split; [exact I | apply gcc_or_undef_top]. Qed.

Definition is_bot (st : rstate) : bool :=
  match st with
  | RBot => true
  | RSt _ _ _ => false
  end.

(** Exit of a frame: the memories of the normal and [return] exits are
    joined and the frame bases are freed. *)
Definition fun_exit (bs : list Z) (o : rout) : (rich_model * (acv * bool)) * alarmset :=
  (match rst_join (ro_norm o) (ro_ret o) with
   | RBot => (RMBottom, (cbot, true))
   | RSt _ mem2 _ => (rm_free bs mem2, (ro_rv o, ro_rdef o && is_bot (ro_norm o)))
   end, ro_al o).

Definition fun_run (cfg : rcfg) (ch : chandler) (f : function) (avs : list (acv * bool))
    (al : rich_model * (list (Z * base_id) * list Z))
    : (rich_model * (acv * bool)) * alarmset :=
  if wf_vars_b (fst (snd al)) then
    fun_exit (snd (snd al))
      (rt_stmt (mk_rctx cfg (mk_actx rich_menv (fst (snd al)) (cf_cenv cfg)) (fn_return f))
         ch 1 (fn_body f)
         (RSt (bind_params (fn_params f) avs []) (fst al) OctLattice.oct_top))
  else fun_fallback.

Definition rt_fun_body (cfg : rcfg) (ch : chandler) : chandler :=
  fun f avs mem =>
    match mem with
    | RMMap _ _ _ =>
        if fn_ok (cf_funcs cfg) f
        then fun_run cfg ch f avs
               (alloc_vars (cf_cenv cfg) (fn_vars f) mem (cf_gvars cfg) [])
        else fun_fallback
    | _ => fun_fallback
    end.

(** The interprocedural analysis: [n] bounds the depth of analyzed calls;
    deeper calls (and recursion beyond the bound) use the sound fallback. *)
Fixpoint rt_fun (cfg : rcfg) (n : nat) {struct n} : chandler :=
  match n with
  | O => fun _ _ _ => fun_fallback
  | S k => rt_fun_body cfg (rt_fun cfg k)
  end.

Definition cfg_ok (ge : genv) (cfg : rcfg) : Prop :=
  cf_cenv cfg = genv_cenv ge /\
  sorted_keys (cf_gvars cfg) /\
  (forall id b l, am_find (Z.pos id) (cf_gvars cfg) = Some b ->
     Genv.find_symbol ge id = Some l -> b = Z.pos l) /\
  funcs_ok ge (cf_funcs cfg).

Definition dummy_ge : genv :=
  Build_genv (Genv.empty_genv fundef type nil) (PTree.empty composite).

Lemma rvs_weak : forall sg c d d' v, rvs sg c d v -> rvs sg c (d && d') v.
Proof.
  intros sg c d d' v H. unfold rvs in *. destruct d; cbn [andb]; [|exact H].
  destruct d'; [exact H | right; exact H].
Qed.

Theorem rt_fun_body_wf : forall cfg ch, ch_wf ch -> ch_wf (rt_fun_body cfg ch).
Proof.
  intros cfg ch Cw f avs mem W. unfold rt_fun_body.
  destruct mem as [| | nb bl dead]; try exact fun_fallback_wf.
  destruct (fn_ok (cf_funcs cfg) f); [|exact fun_fallback_wf].
  unfold fun_run.
  set (al := alloc_vars (cf_cenv cfg) (fn_vars f) (RMMap nb bl dead) (cf_gvars cfg) []).
  destruct (wf_vars_b (fst (snd al))) eqn:Wv; [|exact fun_fallback_wf].
  pose proof (wf_vars_b_sound (cf_cenv cfg) _ Wv) as Wax.
  set (cx := mk_rctx cfg (mk_actx rich_menv (fst (snd al)) (cf_cenv cfg)) (fn_return f)).
  set (st0 := RSt (bind_params (fn_params f) avs []) (fst al) OctLattice.oct_top).
  assert (W0 : wf_rst st0).
  { split; [apply bind_params_wf; exact wf_temps_nil|].
    split; [apply alloc_vars_wf; exact W | exact OctLattice.oct_top_wf]. }
  destruct (rt_stmt_ok dummy_ge cx ch Wax Cw (fn_body f) 1 st0 W0) as [Wo _].
  unfold fun_exit. destruct Wo as (A1 & A2 & A3 & A4 & A5 & A6). cbn [fst snd].
  pose proof (rst_join_wf _ _ A1 A4) as Wj.
  destruct (rst_join _ _) as [| tm2 mem2 oc2]; cbn [fst snd].
  - split; [exact I | split; [exact cbot_wf | exact A6]].
  - split; [apply rm_free_wf; exact (proj1 (proj2 Wj)) | split; [exact A5 | exact A6]].
Qed.

Theorem rt_fun_body_sound : forall ge cfg ch,
  cfg_ok ge cfg -> ch_wf ch -> ch_sound ge ch -> ch_sound ge (rt_fun_body cfg ch).
Proof.
  intros ge cfg ch (Ce & Gs & Gv & Fo) Cw Cs f avs mem m vargs t m3 vres W G Ha Hfc.
  unfold rt_fun_body.
  destruct mem as [| | nb bl dead]; try apply fun_fallback_ok.
  destruct (fn_ok (cf_funcs cfg) f) eqn:Fk; [|apply fun_fallback_ok].
  inversion Hfc as [m0 f0 vargs0 t0 e le1 le2 m1 m2 out vres0 m30 Hent Hex Hres Hfree |];
    subst.
  inversion Hent as [Hn1 Hn2 Hd Hal Hbp].
  assert (Inv0 : env_inv ge (cf_funcs cfg) (cf_gvars cfg) [] empty_env).
  { split; [exact Gs|]. split; [|split].
    - intros id b l Hf [[ty Hx] | [_ Hx]]; [rewrite PTree.gempty in Hx; discriminate Hx|].
      eapply Gv; eassumption.
    - intros id b ty Hx. rewrite PTree.gempty in Hx. discriminate Hx.
    - intros id f0 _. apply PTree.gempty. }
  unfold fun_run. rewrite Ce.
  destruct (alloc_vars_sound ge (cf_funcs cfg) (fn_vars f) empty_env m e m1 Hal
              (RMMap nb bl dead) (cf_gvars cfg) [] Fk I G Inv0) as [G1 Inv].
  set (al := alloc_vars (genv_cenv ge) (fn_vars f) (RMMap nb bl dead) (cf_gvars cfg) [])
    in *.
  destruct (wf_vars_b (fst (snd al))) eqn:Wv; [|apply fun_fallback_ok].
  pose proof (wf_vars_b_sound (genv_cenv ge) _ Wv) as Wax.
  set (cx := mk_rctx cfg (mk_actx rich_menv (fst (snd al)) (genv_cenv ge)) (fn_return f)).
  set (st0 := RSt (bind_params (fn_params f) avs []) (fst al) OctLattice.oct_top).
  assert (W0 : wf_rst st0).
  { split; [apply bind_params_wf; exact wf_temps_nil|].
    split; [apply alloc_vars_wf; exact W | exact OctLattice.oct_top_wf]. }
  assert (G0 : gamma_rst st0 le1 m1).
  { split; [|split; [exact G1 | apply goct_top]].
    eapply bind_params_sound; [exact wf_temps_nil | apply gamma_temps_nil | exact Ha
                              | exact Hbp]. }
  destruct (rt_stmt_ok ge cx ch Wax Cw (fn_body f) 1 st0 W0) as [Wo So].
  destruct Inv as (I1 & I2 & I3 & I4).
  assert (Hctx : ctx_ok ge (rc_ax cx) e) by (split; [reflexivity | exact I2]).
  pose proof (So Cs Fo e le1 m1 t le2 m2 out Hctx I4 Hex G0) as Ok.
  set (o := rt_stmt cx ch 1 (fn_body f) st0) in *.
  unfold fun_exit. cbn [fst snd]. destruct Wo as (A1 & A2 & A3 & A4 & A5 & A6).
  assert (Gx : gamma_rst (rst_join (ro_norm o) (ro_ret o)) le2 m2 /\
               rvs (sg_of_type (fn_return f)) (ro_rv o)
                 (ro_rdef o && is_bot (ro_norm o)) vres).
  { destruct out as [| | | [[v' t']|]]; cbn [out_ok outcome_result_value] in Ok, Hres.
    - destruct (fn_return f); contradiction.
    - destruct (fn_return f); contradiction.
    - destruct (fn_return f); try contradiction.
      split; [apply rst_join_l; assumption|].
      destruct (ro_norm o); [contradiction|]. cbn [is_bot]. rewrite andb_false_r.
      left. exact Hres.
    - destruct Hres as [Nv Hc]. destruct Ok as [Ok1 Ok2].
      split; [apply rst_join_r; assumption|].
      apply rvs_weak. exact (Ok2 _ Hc).
    - destruct (fn_return f); try contradiction. destruct Ok as [Ok1 Ok2].
      split; [apply rst_join_r; assumption|].
      rewrite Ok2. left. exact Hres. }
  destruct Gx as [Gx Gr].
  destruct (rst_join (ro_norm o) (ro_ret o)) as [| tm2 mem2 oc2]; [contradiction|].
  cbn [fst snd]. split; [|exact Gr].
  destruct Gx as (_ & Gm2 & _).
  destruct (free_list_facts _ _ _ Hfree) as (Fn & Fp & Fl).
  eapply rm_free_sound; [exact Gm2 | exact Fn | | exact Fl].
  intros b ofs k p Hnin Hp. apply Fp; [|exact Hp]. intros Hin. apply Hnin.
  apply in_map_iff in Hin. destruct Hin as ([[b' lo] hi] & Eb & Hin). cbn in Eb. subst b'.
  unfold blocks_of_env in Hin. apply in_map_iff in Hin.
  destruct Hin as ([id [b'' ty]] & Eq & Hel). cbn in Eq. injection Eq as -> _ _.
  apply PTree.elements_complete in Hel. eapply I3. exact Hel.
Qed.

Theorem rt_fun_wf : forall cfg n, ch_wf (rt_fun cfg n).
Proof.
  intros cfg n. induction n as [| k IH]; cbn [rt_fun].
  - intros f avs mem W. exact fun_fallback_wf.
  - apply rt_fun_body_wf. exact IH.
Qed.

Theorem rt_fun_sound : forall ge cfg n, cfg_ok ge cfg -> ch_sound ge (rt_fun cfg n).
Proof.
  intros ge cfg n Hc. induction n as [| k IH]; cbn [rt_fun].
  - intros f avs mem m vargs t m' vres W G Ha Hfc. apply fun_fallback_ok.
  - apply rt_fun_body_sound; [exact Hc | apply rt_fun_wf | exact IH].
Qed.
