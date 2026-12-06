(** * InoutRecursion: Verified [Inout_access], [Function_calls], and [Recursion].

    Formalizes:
    1. [Inout_access] ([inout_access.ml]): read/write [Memory_zone.t] join
       semilattice, base filtering ([mk_filter], [keep_globals_only]), and
       accumulated read/write footprint soundness over statements.
    2. [Function_calls] ([function_calls.ml]): [analysis_target] dispatch,
       [use_spec_instead_of_definition] consistency, and [merge_status]
       algebraic properties.
    3. [Recursion] ([recursion.ml] + [transfer_stmt.ml] + [cvalue_domain.ml]):
       [make] / [revert] frame substitution, pointer-aliasing soundness when
       caller passes [&local] into a recursive self-call, bounded unrolling
       with sound specification fallback at depth 0, and reverted
       [modified] zone invalidation for relational domains. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import IntIntervals.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.
From MemExecVerified Require Import MemExecContract MemExecCache.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: [Inout_access] Lattice & Filters ([inout_access.ml])           *)
(** ========================================================================= *)

Record access : Type := mk_access {
  acc_read : zone;
  acc_write : zone
}.

Definition acc_wf (a : access) : Prop :=
  wf_zone (acc_read a) /\ wf_zone (acc_write a).

Definition acc_bottom : access := mk_access z_bottom z_bottom.

Definition acc_is_bottom (a : access) : bool :=
  z_is_bottom (acc_read a) && z_is_bottom (acc_write a).

Definition acc_is_included (a1 a2 : access) : bool :=
  z_is_included (acc_read a1) (acc_read a2) &&
  z_is_included (acc_write a1) (acc_write a2).

Definition acc_join (a1 a2 : access) : access :=
  mk_access (z_join (acc_read a1) (acc_read a2))
            (z_join (acc_write a1) (acc_write a2)).

Definition acc_make (r w : zone) : access := mk_access r w.

Definition acc_add_read (z : zone) (a : access) : access :=
  mk_access (z_join (acc_read a) z) (acc_write a).

Definition acc_add_write (z : zone) (a : access) : access :=
  mk_access (acc_read a) (z_join (acc_write a) z).

Definition acc_mk_filter (filter_base : base_id -> bool) (a : access) : access :=
  mk_access (z_filter_base filter_base (acc_read a))
            (z_filter_base filter_base (acc_write a)).

Definition acc_keep_globals_only (is_global : base_id -> bool) : access -> access :=
  acc_mk_filter is_global.

Definition acc_covers (a : access) (R W : base_id -> Z -> Prop) : Prop :=
  (forall b p, R b p -> gamma_zone (acc_read a) b p) /\
  (forall b p, W b p -> gamma_zone (acc_write a) b p).

Theorem acc_wf_bottom : acc_wf acc_bottom.
Proof.
  split; apply z_bottom_wf.
Qed.

Theorem acc_wf_join : forall a1 a2,
  acc_wf a1 -> acc_wf a2 -> acc_wf (acc_join a1 a2).
Proof.
  intros a1 a2 [R1 W1] [R2 W2].
  split; apply z_join_wf; assumption.
Qed.

Theorem acc_is_bottom_sound : forall a b p,
  acc_is_bottom a = true ->
  ~ gamma_zone (acc_read a) b p /\ ~ gamma_zone (acc_write a) b p.
Proof.
  intros a b p H. unfold acc_is_bottom in H.
  apply andb_true_iff in H. destruct H as [Hr Hw].
  split; apply z_is_bottom_sound; assumption.
Qed.

Theorem acc_is_included_refl : forall a,
  acc_wf a -> acc_is_included a a = true.
Proof.
  intros a [Hr Hw]. unfold acc_is_included.
  apply andb_true_iff. split; apply z_is_included_refl; assumption.
Qed.

Theorem acc_is_included_sound : forall a1 a2,
  acc_wf a1 -> acc_wf a2 ->
  acc_is_included a1 a2 = true ->
  (forall b p, gamma_zone (acc_read a1) b p -> gamma_zone (acc_read a2) b p) /\
  (forall b p, gamma_zone (acc_write a1) b p -> gamma_zone (acc_write a2) b p).
Proof.
  intros a1 a2 [R1 W1] [R2 W2] H. unfold acc_is_included in H.
  apply andb_true_iff in H. destruct H as [Hr Hw].
  split; intros b p Hg.
  - apply (z_is_included_sound (acc_read a1) (acc_read a2)); assumption.
  - apply (z_is_included_sound (acc_write a1) (acc_write a2)); assumption.
Qed.

Theorem acc_join_lub_l : forall a1 a2,
  acc_wf a1 -> acc_wf a2 ->
  acc_is_included a1 (acc_join a1 a2) = true.
Proof.
  intros a1 a2 [R1 W1] [R2 W2]. unfold acc_is_included, acc_join. simpl.
  apply andb_true_iff. split; apply z_join_included_l; assumption.
Qed.

Theorem acc_join_lub_r : forall a1 a2 b p,
  acc_wf a1 -> acc_wf a2 ->
  (gamma_zone (acc_read a2) b p -> gamma_zone (acc_read (acc_join a1 a2)) b p) /\
  (gamma_zone (acc_write a2) b p -> gamma_zone (acc_write (acc_join a1 a2)) b p).
Proof.
  intros a1 a2 b p [R1 W1] [R2 W2]. simpl.
  split; intros H; apply z_join_sound; auto.
Qed.

Theorem acc_mk_filter_wf : forall fb a,
  acc_wf a -> acc_wf (acc_mk_filter fb a).
Proof.
  intros fb a [Hr Hw]. split; apply z_filter_base_wf; assumption.
Qed.

Theorem acc_mk_filter_sound : forall fb a b p,
  acc_wf a -> fb b = true ->
  (gamma_zone (acc_read a) b p -> gamma_zone (acc_read (acc_mk_filter fb a)) b p) /\
  (gamma_zone (acc_write a) b p -> gamma_zone (acc_write (acc_mk_filter fb a)) b p).
Proof.
  intros fb a b p [Hr Hw] Hfb. simpl.
  split; intros H; apply z_filter_base_sound; assumption.
Qed.

Theorem acc_keep_globals_only_sound : forall is_glob a b p,
  acc_wf a -> is_glob b = true ->
  (gamma_zone (acc_read a) b p -> gamma_zone (acc_read (acc_keep_globals_only is_glob a)) b p) /\
  (gamma_zone (acc_write a) b p -> gamma_zone (acc_write (acc_keep_globals_only is_glob a)) b p).
Proof.
  intros is_glob a b p Ha Hg. apply acc_mk_filter_sound; assumption.
Qed.

(** ========================================================================= *)
(** Section 2: Statement Footprint Soundness over [Inout_access]              *)
(** ========================================================================= *)

Inductive imp_stmt : Type :=
| ISkip
| IAssign (dst : base_id) (rhs_reads : list base_id)
| IPtrAssign (ptr_reads : list base_id) (targets : list base_id) (rhs_reads : list base_id)
| ISeq (s1 s2 : imp_stmt)
| IIf (cond_reads : list base_id) (s1 s2 : imp_stmt)
| IWhile (cond_reads : list base_id) (body : imp_stmt)
| ICall (arg_reads : list base_id) (callee_acc : access).

Fixpoint zone_of_base_list (bs : list base_id) : zone :=
  match bs with
  | [] => z_bottom
  | b :: rest => z_join (z_inject b IItvTop) (zone_of_base_list rest)
  end.

Lemma zone_of_base_list_wf : forall bs,
  Forall (fun b => 0 <= b) bs -> wf_zone (zone_of_base_list bs).
Proof.
  induction bs as [| b r IH]; intros Hnn; cbn [zone_of_base_list].
  - apply z_bottom_wf.
  - inversion Hnn; subst. apply z_join_wf.
    + apply z_inject_wf; [assumption | exact I].
    + apply IH; assumption.
Qed.

Lemma zone_of_base_list_sound : forall bs b p,
  Forall (fun x => 0 <= x) bs ->
  In b bs ->
  gamma_zone (zone_of_base_list bs) b p.
Proof.
  induction bs as [| x r IH]; intros b p Hnn Hin; cbn [zone_of_base_list] in *; [contradiction |].
  inversion Hnn; subst.
  apply z_join_sound.
  - apply z_inject_wf; [assumption | exact I].
  - apply zone_of_base_list_wf; assumption.
  - destruct Hin as [E | Hin].
    + left. subst. apply z_inject_iff. split; [reflexivity | exact I].
    + right. apply IH; assumption.
Qed.

Fixpoint stmt_access (s : imp_stmt) : access :=
  match s with
  | ISkip => acc_bottom
  | IAssign dst rhs =>
      acc_make (zone_of_base_list rhs) (zone_of_base_list [dst])
  | IPtrAssign ptr_r tgts rhs =>
      acc_make (zone_of_base_list (ptr_r ++ rhs)) (zone_of_base_list tgts)
  | ISeq s1 s2 =>
      acc_join (stmt_access s1) (stmt_access s2)
  | IIf cond_r s1 s2 =>
      acc_add_read (zone_of_base_list cond_r) (acc_join (stmt_access s1) (stmt_access s2))
  | IWhile cond_r body =>
      acc_add_read (zone_of_base_list cond_r) (stmt_access body)
  | ICall arg_r callee =>
      acc_add_read (zone_of_base_list arg_r) callee
  end.

Fixpoint stmt_nonneg (s : imp_stmt) : Prop :=
  match s with
  | ISkip => True
  | IAssign dst rhs => 0 <= dst /\ Forall (fun b => 0 <= b) rhs
  | IPtrAssign pr tgts rhs =>
      Forall (fun b => 0 <= b) pr /\
      Forall (fun b => 0 <= b) tgts /\
      Forall (fun b => 0 <= b) rhs
  | ISeq s1 s2 => stmt_nonneg s1 /\ stmt_nonneg s2
  | IIf cr s1 s2 => Forall (fun b => 0 <= b) cr /\ stmt_nonneg s1 /\ stmt_nonneg s2
  | IWhile cr body => Forall (fun b => 0 <= b) cr /\ stmt_nonneg body
  | ICall ar callee => Forall (fun b => 0 <= b) ar /\ acc_wf callee
  end.

Lemma stmt_access_wf : forall s,
  stmt_nonneg s -> acc_wf (stmt_access s).
Proof.
  induction s; intros Hnn;
    cbn [stmt_access stmt_nonneg acc_wf acc_make acc_add_read acc_join acc_bottom acc_read acc_write] in *.
  - apply acc_wf_bottom.
  - destruct Hnn as [Hd Hr]. split; apply zone_of_base_list_wf;
      [exact Hr | constructor; [exact Hd | constructor]].
  - destruct Hnn as (Hp & Ht & Hr). split; apply zone_of_base_list_wf;
      [apply Forall_app; split; assumption | exact Ht].
  - destruct Hnn as [H1 H2]. apply acc_wf_join; [apply IHs1 | apply IHs2]; assumption.
  - destruct Hnn as (Hc & H1 & H2).
    destruct (acc_wf_join _ _ (IHs1 H1) (IHs2 H2)) as [Hr Hw].
    split; [apply z_join_wf; [exact Hr | apply zone_of_base_list_wf; exact Hc] | exact Hw].
  - destruct Hnn as [Hc Hb]. destruct (IHs Hb) as [Hr Hw].
    split; [apply z_join_wf; [exact Hr | apply zone_of_base_list_wf; exact Hc] | exact Hw].
  - destruct Hnn as [Ha [Hr Hw]].
    split; [apply z_join_wf; [exact Hr | apply zone_of_base_list_wf; exact Ha] | exact Hw].
Qed.

(** Inductive concrete read/write footprint relation [exec_rw s R W]:
    [R] and [W] record concrete base reads/writes along an execution. *)
Inductive exec_rw : imp_stmt -> (base_id -> Z -> Prop) -> (base_id -> Z -> Prop) -> Prop :=
| ERW_Skip : exec_rw ISkip (fun _ _ => False) (fun _ _ => False)
| ERW_Assign : forall dst rhs,
    exec_rw (IAssign dst rhs)
      (fun b _ => In b rhs)
      (fun b _ => b = dst)
| ERW_PtrAssign : forall pr tgts rhs tgt,
    In tgt tgts ->
    exec_rw (IPtrAssign pr tgts rhs)
      (fun b _ => In b pr \/ In b rhs)
      (fun b _ => b = tgt)
| ERW_Seq : forall s1 s2 R1 W1 R2 W2,
    exec_rw s1 R1 W1 -> exec_rw s2 R2 W2 ->
    exec_rw (ISeq s1 s2)
      (fun b p => R1 b p \/ R2 b p)
      (fun b p => W1 b p \/ W2 b p)
| ERW_IfTrue : forall cr s1 s2 R1 W1,
    exec_rw s1 R1 W1 ->
    exec_rw (IIf cr s1 s2) (fun b p => In b cr \/ R1 b p) W1
| ERW_IfFalse : forall cr s1 s2 R2 W2,
    exec_rw s2 R2 W2 ->
    exec_rw (IIf cr s1 s2) (fun b p => In b cr \/ R2 b p) W2
| ERW_WhileExit : forall cr body,
    exec_rw (IWhile cr body) (fun b _ => In b cr) (fun _ _ => False)
| ERW_WhileStep : forall cr body R1 W1 R2 W2,
    exec_rw body R1 W1 ->
    exec_rw (IWhile cr body) R2 W2 ->
    exec_rw (IWhile cr body)
      (fun b p => In b cr \/ R1 b p \/ R2 b p)
      (fun b p => W1 b p \/ W2 b p)
| ERW_Call : forall ar callee R W,
    (forall b p, R b p -> gamma_zone (acc_read callee) b p) ->
    (forall b p, W b p -> gamma_zone (acc_write callee) b p) ->
    exec_rw (ICall ar callee) (fun b p => In b ar \/ R b p) W.

Theorem stmt_access_overapprox_sound : forall s R W,
  stmt_nonneg s ->
  exec_rw s R W ->
  acc_covers (stmt_access s) R W.
Proof.
  intros s R W Hnn Hexec.
  induction Hexec;
    cbn [stmt_access stmt_nonneg acc_covers acc_make acc_add_read acc_join acc_bottom acc_read acc_write] in *.
  - split; intros b p [].
  - destruct Hnn as [Hd Hr]. split; intros b p Hb.
    + apply zone_of_base_list_sound; assumption.
    + subst. apply zone_of_base_list_sound;
        [constructor; [exact Hd | constructor] | left; reflexivity].
  - destruct Hnn as (Hp & Ht & Hr). split; intros b p Hb.
    + apply zone_of_base_list_sound;
        [apply Forall_app; split; assumption | apply in_or_app; exact Hb].
    + subst. apply zone_of_base_list_sound; assumption.
  - destruct Hnn as [Hnn1 Hnn2].
    destruct (IHHexec1 Hnn1) as [IR1 IW1].
    destruct (IHHexec2 Hnn2) as [IR2 IW2].
    pose proof (stmt_access_wf s1 Hnn1) as [WR1 WW1].
    pose proof (stmt_access_wf s2 Hnn2) as [WR2 WW2].
    split; intros b p [H1 | H2].
    + apply z_join_sound; [exact WR1 | exact WR2 | left; apply IR1; exact H1].
    + apply z_join_sound; [exact WR1 | exact WR2 | right; apply IR2; exact H2].
    + apply z_join_sound; [exact WW1 | exact WW2 | left; apply IW1; exact H1].
    + apply z_join_sound; [exact WW1 | exact WW2 | right; apply IW2; exact H2].
  - destruct Hnn as (Hc & Hnn1 & Hnn2).
    destruct (IHHexec Hnn1) as [IR1 IW1].
    pose proof (stmt_access_wf s1 Hnn1) as [WR1 WW1].
    pose proof (stmt_access_wf s2 Hnn2) as [WR2 WW2].
    split; intros b p Hb.
    + apply z_join_sound; [apply z_join_wf; assumption | apply zone_of_base_list_wf; exact Hc |].
      destruct Hb as [Hb | Hb].
      * right. apply zone_of_base_list_sound; assumption.
      * left. apply z_join_sound; [exact WR1 | exact WR2 | left; apply IR1; exact Hb].
    + apply z_join_sound; [exact WW1 | exact WW2 | left; apply IW1; exact Hb].
  - destruct Hnn as (Hc & Hnn1 & Hnn2).
    destruct (IHHexec Hnn2) as [IR2 IW2].
    pose proof (stmt_access_wf s1 Hnn1) as [WR1 WW1].
    pose proof (stmt_access_wf s2 Hnn2) as [WR2 WW2].
    split; intros b p Hb.
    + apply z_join_sound; [apply z_join_wf; assumption | apply zone_of_base_list_wf; exact Hc |].
      destruct Hb as [Hb | Hb].
      * right. apply zone_of_base_list_sound; assumption.
      * left. apply z_join_sound; [exact WR1 | exact WR2 | right; apply IR2; exact Hb].
    + apply z_join_sound; [exact WW1 | exact WW2 | right; apply IW2; exact Hb].
  - destruct Hnn as [Hc Hnb].
    pose proof (stmt_access_wf body Hnb) as [WR WW].
    split; intros b p Hb; [| contradiction].
    apply z_join_sound; [exact WR | apply zone_of_base_list_wf; exact Hc |].
    right. apply zone_of_base_list_sound; assumption.
  - destruct Hnn as [Hc Hnb].
    destruct (IHHexec1 Hnb) as [IR1 IW1].
    destruct (IHHexec2 (conj Hc Hnb)) as [IR2 IW2].
    pose proof (stmt_access_wf body Hnb) as [WR WW].
    split; intros b p Hb.
    + destruct Hb as [Hb | [Hb | Hb]].
      * apply z_join_sound; [exact WR | apply zone_of_base_list_wf; exact Hc |].
        right. apply zone_of_base_list_sound; assumption.
      * apply z_join_sound; [exact WR | apply zone_of_base_list_wf; exact Hc |].
        left. apply IR1; exact Hb.
      * exact (IR2 b p Hb).
    + destruct Hb as [Hb | Hb]; [exact (IW1 b p Hb) | exact (IW2 b p Hb)].
  - destruct Hnn as [Ha [Hr Hw]].
    split; intros b p Hb.
    + apply z_join_sound; [exact Hr | apply zone_of_base_list_wf; exact Ha |].
      destruct Hb as [Hb | Hb]; [right; apply zone_of_base_list_sound; assumption | left; auto].
    + auto.
Qed.

(** ========================================================================= *)
(** Section 3: [Function_calls] Dispatch & Status Lattice ([function_calls.ml])*)
(** ========================================================================= *)

Inductive analysis_target : Type :=
| ATBuiltin (id : Z)
| ATSpec
| ATBody (save_results : bool).

Inductive result_kind : Type :=
| RKComplete
| RKPartial
| RKNoResults.

Inductive analysis_status : Type :=
| ASUnreachable
| ASSpecUsed
| ASBuiltin (id : Z)
| ASAnalyzed (r : result_kind).

Definition use_spec_instead_of_def
  (is_builtin is_def in_use_spec : bool)
  (rec_depth max_unroll : Z) : bool :=
  is_builtin || (max_unroll <=? rec_depth) || negb is_def || in_use_spec.

Definition analysis_target_dispatch
  (builtin_id : option Z)
  (is_def in_use_spec save_results : bool)
  (rec_depth max_unroll : Z) : analysis_target :=
  match builtin_id with
  | Some bid => ATBuiltin bid
  | None =>
      if max_unroll <=? rec_depth then ATSpec
      else if negb is_def then ATSpec
      else if in_use_spec then ATSpec
      else ATBody save_results
  end.

Definition merge_status (s1 s2 : analysis_status) : analysis_status :=
  match s1, s2 with
  | ASAnalyzed r, ASSpecUsed | ASSpecUsed, ASAnalyzed r =>
      ASAnalyzed (match r with RKComplete => RKPartial | _ => r end)
  | ASAnalyzed RKPartial, ASAnalyzed _
  | ASAnalyzed _, ASAnalyzed RKPartial => ASAnalyzed RKPartial
  | _, _ => s1
  end.

Theorem use_spec_consistent_with_target :
  forall bid is_def in_use_spec save_res rec_depth max_unroll,
    let is_b := match bid with Some _ => true | None => false end in
    use_spec_instead_of_def is_b is_def in_use_spec rec_depth max_unroll = true <->
    match analysis_target_dispatch bid is_def in_use_spec save_res rec_depth max_unroll with
    | ATBody _ => False
    | ATBuiltin _ | ATSpec => True
    end.
Proof.
  intros [bid |] is_def in_use_spec save_res rec_depth max_unroll;
    unfold use_spec_instead_of_def, analysis_target_dispatch; simpl.
  - tauto.
  - destruct (max_unroll <=? rec_depth); destruct is_def; destruct in_use_spec;
      simpl; split; intros; try reflexivity; try discriminate; try contradiction; exact I.
Qed.

Theorem recursion_depth_forces_spec :
  forall is_def in_use_spec save_res rec_depth max_unroll,
    max_unroll <= rec_depth ->
    analysis_target_dispatch None is_def in_use_spec save_res rec_depth max_unroll = ATSpec.
Proof.
  intros is_def in_use_spec save_res rec_depth max_unroll Hle.
  simpl. apply Z.leb_le in Hle. rewrite Hle. reflexivity.
Qed.

Theorem merge_status_partial_absorbs : forall r,
  merge_status (ASAnalyzed RKPartial) (ASAnalyzed r) = ASAnalyzed RKPartial /\
  merge_status (ASAnalyzed r) (ASAnalyzed RKPartial) = ASAnalyzed RKPartial.
Proof.
  intros []; split; reflexivity.
Qed.

(** ========================================================================= *)
(** Section 4: [Recursion] Frame Renaming, Aliasing, and Bounded Unrolling    *)
(** ========================================================================= *)

Record rec_info : Type := mk_rec_info {
  rec_depth : Z;
  rec_subst : list (base_id * base_id);
  rec_withdrawal : list base_id
}.

Definition rec_make
  (depth : Z)
  (formals_locals : list (base_id * base_id * bool)) : option rec_info :=
  if 0 <? depth then
    let sub :=
      flat_map (fun (p : base_id * base_id * bool) =>
                  match p with (v1, v2, used) => if used then [(v1, v2)] else [] end)
               formals_locals
    in
    let wd :=
      flat_map (fun (p : base_id * base_id * bool) =>
                  match p with (v1, _, used) => if used then [] else [v1] end)
               formals_locals
    in
    Some (mk_rec_info depth sub wd)
  else None.

Definition rec_revert (r : rec_info) : rec_info :=
  mk_rec_info (rec_depth r)
              (map (fun '(v1, v2) => (v2, v1)) (rec_subst r))
              (rec_withdrawal r).

Theorem rec_revert_involutive : forall r,
  rec_revert (rec_revert r) = r.
Proof.
  intros [d sub wd]. unfold rec_revert. simpl. f_equal.
  induction sub as [| [a b] rest IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Fixpoint subst_base (sub : list (base_id * base_id)) (b : base_id) : base_id :=
  match sub with
  | [] => b
  | (v1, v2) :: rest => if v1 =? b then v2 else subst_base rest b
  end.

Definition wf_bijection (sub : list (base_id * base_id)) : Prop :=
  NoDup (map fst sub) /\
  NoDup (map snd sub) /\
  (forall v1 v2, In (v1, v2) sub -> ~ In v2 (map fst sub) /\ ~ In v1 (map snd sub)).

Lemma subst_base_in : forall sub v1 v2,
  NoDup (map fst sub) ->
  In (v1, v2) sub ->
  subst_base sub v1 = v2.
Proof.
  induction sub as [| [a b] rest IH]; intros v1 v2 Hnd Hin; simpl in *; [contradiction |].
  inversion Hnd as [| ? ? Hnotin Hnd']; subst.
  destruct Hin as [Heq | Hin'].
  - inversion Heq; subst. rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec a v1) as [E | E].
    + subst a. exfalso. apply Hnotin. apply in_map_iff. exists (v1, v2). split; [reflexivity | exact Hin'].
    + apply IH; assumption.
Qed.

Lemma subst_base_not_in_dom : forall sub x,
  ~ In x (map fst sub) ->
  subst_base sub x = x.
Proof.
  induction sub as [| [a b] rest IH]; intros x Hnot; simpl in *; [reflexivity |].
  destruct (Z.eqb_spec a x) as [E | E].
  - subst a. exfalso. apply Hnot. left. reflexivity.
  - apply IH. intros H. apply Hnot. right. exact H.
Qed.

Lemma map_fst_swap : forall (s : list (base_id * base_id)),
  map fst (map (fun '(v1, v2) => (v2, v1)) s) = map snd s.
Proof.
  induction s as [| [a b] rest IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Theorem rec_subst_revert_id : forall r x,
  wf_bijection (rec_subst r) ->
  ~ In x (map snd (rec_subst r)) ->
  subst_base (rec_subst (rec_revert r)) (subst_base (rec_subst r) x) = x.
Proof.
  intros [d sub wd] x (Hnd1 & Hnd2 & Hdisj) Hfresh. simpl in *.
  destruct (in_dec Z.eq_dec x (map fst sub)) as [Hin | Hnot].
  - apply in_map_iff in Hin. destruct Hin as [[v1 v2] [Ex Hin]]. simpl in Ex. subst v1.
    rewrite (subst_base_in sub x v2 Hnd1 Hin).
    apply subst_base_in.
    + rewrite map_fst_swap. exact Hnd2.
    + apply in_map_iff. exists (x, v2). split; [reflexivity | exact Hin].
  - rewrite (subst_base_not_in_dom sub x Hnot).
    apply subst_base_not_in_dom.
    rewrite map_fst_swap. exact Hfresh.
Qed.

(** Pointer-carrying concrete value for recursive frame renaming. *)
Inductive rval : Type :=
| RVInt (z : Z)
| RVPtr (b : base_id) (ofs : Z).

Definition subst_rval (sub : list (base_id * base_id)) (v : rval) : rval :=
  match v with
  | RVInt z => RVInt z
  | RVPtr b ofs => RVPtr (subst_base sub b) ofs
  end.

Definition inverse_subst_base (sub : list (base_id * base_id)) (b : base_id) : base_id :=
  subst_base (map (fun '(v1, v2) => (v2, v1)) sub) b.

Definition start_recursive_mem (r : rec_info) (m : store rval) : store rval :=
  fun b =>
    if mem_list_b (rec_withdrawal r) b then RVInt 0
    else if mem_list_b (map fst (rec_subst r)) b then RVInt 0
    else subst_rval (rec_subst r) (m (inverse_subst_base (rec_subst r) b)).

Definition finalize_recursive_mem (r : rec_info) (pre post : store rval) : store rval :=
  let rev_sub := rec_subst (rec_revert r) in
  fun b =>
    if mem_list_b (rec_withdrawal r) b then pre b
    else subst_rval rev_sub (post (subst_base (rec_subst r) b)).

(** Core Recursive Pointer-Aliasing Soundness Theorem:
    If caller passes [&x] where [(x, copy_x) in rec_subst r], and the
    recursive callee writes value [v] through that pointer (thus writing [v]
    at [copy_x] in [post]), then [finalize_recursive_mem] restores [x] in the
    caller frame to [subst_rval (rec_subst (rec_revert r)) v], while
    preserving any withdrawn local [w in rec_withdrawal r] from [pre]! *)
Theorem recursion_frame_push_pop_pointer_alias_sound :
  forall r x copy_x w (pre post : store rval) v,
    wf_bijection (rec_subst r) ->
    In (x, copy_x) (rec_subst r) ->
    ~ In x (rec_withdrawal r) ->
    In w (rec_withdrawal r) ->
    post copy_x = v ->
    finalize_recursive_mem r pre post x = subst_rval (rec_subst (rec_revert r)) v /\
    finalize_recursive_mem r pre post w = pre w.
Proof.
  intros r x copy_x w pre post v (Hnd1 & _ & _) Hin Hnwd Hwd Hpost.
  split.
  - unfold finalize_recursive_mem.
    apply mem_list_b_false in Hnwd. rewrite Hnwd.
    rewrite (subst_base_in (rec_subst r) x copy_x Hnd1 Hin).
    rewrite Hpost. reflexivity.
  - unfold finalize_recursive_mem.
    apply mem_list_b_spec in Hwd. rewrite Hwd. reflexivity.
Qed.

(** Bounded recursive unrolling soundness (induction on fuel [k]):
    unrolling up to [k] recursive calls with sound fallback [spec_fallback]
    at [k = 0] over-approximates arbitrary recursion depth. *)
Fixpoint bounded_rec_analyze {S : Type}
  (k : nat) (step_body : (S -> S) -> S -> S) (spec_fallback : S -> S) (s : S) : S :=
  match k with
  | O => spec_fallback s
  | Datatypes.S k' => step_body (bounded_rec_analyze k' step_body spec_fallback) s
  end.

Theorem bounded_rec_unroll_sound :
  forall (S M : Type) (gamma : S -> M -> Prop)
         (step_body : (S -> S) -> S -> S)
         (spec_fallback : S -> S)
         (conc_body : (M -> M -> Prop) -> M -> M -> Prop),
    (forall (f_abs : S -> S) (f_conc : M -> M -> Prop),
      (forall s m1 m2, gamma s m1 -> f_conc m1 m2 -> gamma (f_abs s) m2) ->
      forall s m1 m2, gamma s m1 -> conc_body f_conc m1 m2 -> gamma (step_body f_abs s) m2) ->
    forall k (conc_rec : nat -> M -> M -> Prop),
      (forall d m1 m2, conc_rec d m1 m2 ->
        match d with
        | O => False
        | Datatypes.S d' => conc_body (conc_rec d') m1 m2
        end) ->
      (forall d s m1 m2, gamma s m1 -> conc_rec d m1 m2 -> gamma (spec_fallback s) m2) ->
      forall d s m1 m2,
        gamma s m1 -> conc_rec d m1 m2 ->
        gamma (bounded_rec_analyze k step_body spec_fallback s) m2.
Proof.
  intros S M gamma step_body spec_fallback conc_body Hstep k conc_rec Hrec_unfold Hspec_all.
  induction k as [| k' IH]; intros d s m1 m2 Hg Hcr; simpl.
  - exact (Hspec_all d s m1 m2 Hg Hcr).
  - destruct d as [| d'].
    + exfalso. exact (Hrec_unfold O m1 m2 Hcr).
    + exact (Hstep (bounded_rec_analyze k' step_body spec_fallback) (conc_rec d')
               (fun s' m1' m2' Hg' Hcr' => IH d' s' m1' m2' Hg' Hcr')
               s m1 m2 Hg (Hrec_unfold (Datatypes.S d') m1 m2 Hcr)).
Qed.

(** ========================================================================= *)
(** Section 5: Reverted Modified Zone for Relational Domains (Octagons fix)   *)
(** ========================================================================= *)

Definition subst_base_list (sub : list (base_id * base_id)) (bs : list base_id) : list base_id :=
  map (subst_base sub) bs.

Definition subst_zone (sub : list (base_id * base_id)) (z : zone) : zone :=
  match z with
  | ZTop CvalTypes.BSTop o => ZTop CvalTypes.BSTop o
  | ZTop (CvalTypes.BSFin l) o =>
      ZTop (CvalTypes.BSFin (fold_right ls_add [] (subst_base_list sub l))) o
  | ZMap m =>
      fold_right (fun '(b, itv) acc => z_join (z_inject (subst_base sub b) itv) acc)
                 z_bottom m
  end.

Theorem recursion_modified_zone_revert_sound :
  forall r x copy_x,
    0 <= x ->
    wf_bijection (rec_subst r) ->
    In (x, copy_x) (rec_subst r) ->
    subst_base (rec_subst (rec_revert r)) copy_x = x /\
    gamma_zone (subst_zone (rec_subst (rec_revert r)) (z_inject copy_x IItvTop)) x 0.
Proof.
  intros [d sub wd] x copy_x Hx (Hnd1 & Hnd2 & Hdisj) Hin.
  assert (Hrev_in : subst_base (rec_subst (rec_revert (mk_rec_info d sub wd))) copy_x = x).
  { simpl. apply subst_base_in.
    - rewrite map_fst_swap. exact Hnd2.
    - apply in_map_iff. exists (x, copy_x). split; [reflexivity | exact Hin]. }
  split; [exact Hrev_in |].
  change (z_inject copy_x IItvTop) with (ZMap [(copy_x, IItvTop)]).
  cbn [subst_zone fold_right].
  rewrite Hrev_in.
  apply z_join_sound.
  - apply z_inject_wf; [exact Hx | exact I].
  - apply z_bottom_wf.
  - left. apply z_inject_iff. split; [reflexivity | exact I].
Qed.
