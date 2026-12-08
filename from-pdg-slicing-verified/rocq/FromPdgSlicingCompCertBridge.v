From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memory Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From FromPdgSlicingVerified Require Import
  FpsBase FpsFrom FpsFromProof FpsPdg FpsSlicing FpsImpactScope.
Import ListNotations.
Open Scope Z_scope.

(** * FromPdgSlicingCompCertBridge: Direct Bridge to Upstream CompCert 3.18.

    Links [From], [Slicing], and [Impact] directly to upstream
    [coq-compcert.3.18] ([Integers], [Values], [Memory], [Cop], [Clight],
    [ClightBigstep.exec_stmt]) with ZERO manual CompCert mirrors:
    1. [compcert_from_noninterference]: two-execution relational non-interference
       for [From] directly over [ClightBigstep.exec_stmt].
    2. [compcert_slice_preserves_exec]: semantic preservation of statement/variable
       slicing directly over [ClightBigstep.exec_stmt].
    3. [compcert_impact_sound]: forward [Impact] soundness directly over
       [ClightBigstep.exec_stmt].
    4. [compcert_mem_store_disjoint_load]: memory-level separation preservation
       via upstream [Memory.load_store_other]. *)

Definition t_int32 : type := Tint I32 Signed noattr.
Definition id_to_loc (id : ident) : loc := Z.pos id.

Fixpoint clight_expr_ok (a : Clight.expr) : Prop :=
  match a with
  | Econst_int _ ty => ty = t_int32
  | Etempvar _ ty => ty = t_int32
  | Clight.Ebinop op a1 a2 ty =>
      ty = t_int32 /\
      (op = Oadd \/ op = Osub \/ op = Omul \/ op = Oeq \/ op = Olt) /\
      clight_expr_ok a1 /\ clight_expr_ok a2
  | _ => False
  end.

Definition cop_to_binop (op : binary_operation) : binop :=
  match op with
  | Oadd => BAdd
  | Osub => BSub
  | Omul => BMul
  | Oeq => BEq
  | Olt => BLt
  | _ => BAdd
  end.

Fixpoint clight_expr_to_fps (a : Clight.expr) : FpsBase.expr :=
  match a with
  | Econst_int i _ => EConst (Int.signed i)
  | Etempvar id _ => EVar (id_to_loc id)
  | Clight.Ebinop op a1 a2 _ =>
      FpsBase.EBinop (cop_to_binop op) (clight_expr_to_fps a1) (clight_expr_to_fps a2)
  | _ => EConst 0
  end.

Definition clight_expr_deps (a : Clight.expr) : zone :=
  expr_all_deps (clight_expr_to_fps a).

Definition le_agree_on (z : zone) (le1 le2 : temp_env) : Prop :=
  forall id, z_mem (id_to_loc id) z = true -> le1 ! id = le2 ! id.

Lemma le_agree_on_subset : forall z1 z2 le1 le2,
  z_subset z1 z2 = true -> le_agree_on z2 le1 le2 -> le_agree_on z1 le1 le2.
Proof.
  intros z1 z2 le1 le2 Hsub Hag id Hid. apply Hag.
  rewrite z_subset_spec in Hsub. apply Hsub. exact Hid.
Qed.

Lemma le_agree_on_refl : forall z le, le_agree_on z le le.
Proof. intros z le id _. reflexivity. Qed.

Lemma le_agree_on_sym : forall z le1 le2, le_agree_on z le1 le2 -> le_agree_on z le2 le1.
Proof. intros z le1 le2 H id Hid. symmetry. apply H, Hid. Qed.

Lemma le_agree_on_trans : forall z le1 le2 le3,
  le_agree_on z le1 le2 -> le_agree_on z le2 le3 -> le_agree_on z le1 le3.
Proof. intros z le1 le2 le3 H12 H23 id Hid. etransitivity; [apply H12 | apply H23]; exact Hid. Qed.

Lemma clight_eval_expr_agree :
  forall ge e m a le1 le2 v,
    clight_expr_ok a ->
    le_agree_on (clight_expr_deps a) le1 le2 ->
    Clight.eval_expr ge e le1 m a v ->
    Clight.eval_expr ge e le2 m a v.
Proof.
  intros ge e m a. induction a; intros le1 le2 v Hok Hag Hev; simpl in Hok; try contradiction.
  - inversion Hev; subst; [constructor | inversion H].
  - inversion Hev; subst.
    + constructor. rewrite <- H2. symmetry. apply Hag.
      unfold clight_expr_deps, expr_all_deps. simpl. rewrite Pos.eqb_refl. reflexivity.
    + inversion H.
  - destruct Hok as [_ [_ [Hok1 Hok2]]].
    inversion Hev; subst; [| inversion H].
    econstructor.
    + eapply IHa1; [exact Hok1 | | exact H4].
      eapply le_agree_on_subset; [| exact Hag].
      unfold clight_expr_deps, expr_all_deps. simpl. rewrite z_subset_spec. intros x Hx.
      rewrite z_mem_union, orb_true_iff in *. destruct Hx as [Hx | Hx].
      * left. rewrite z_mem_union, Hx. reflexivity.
      * right. rewrite z_mem_union, Hx. reflexivity.
    + eapply IHa2; [exact Hok2 | | exact H5].
      eapply le_agree_on_subset; [| exact Hag].
      unfold clight_expr_deps, expr_all_deps. simpl. rewrite z_subset_spec. intros x Hx.
      rewrite z_mem_union, orb_true_iff in *. destruct Hx as [Hx | Hx].
      * left. rewrite z_mem_union, Hx, orb_true_r. reflexivity.
      * right. rewrite z_mem_union, Hx, orb_true_r. reflexivity.
    + exact H6.
Qed.

Lemma clight_eval_expr_det :
  forall ge e m a le v1 v2,
    clight_expr_ok a ->
    Clight.eval_expr ge e le m a v1 ->
    Clight.eval_expr ge e le m a v2 ->
    v1 = v2.
Proof.
  intros ge e m a. induction a; intros le v1 v2 Hok H1 H2; simpl in Hok; try contradiction.
  - inversion H1; subst; [| inversion H]; inversion H2; subst; [reflexivity | inversion H].
  - inversion H1; subst; [| inversion H]; inversion H2; subst; [congruence | inversion H].
  - destruct Hok as [_ [_ [Hok1 Hok2]]].
    inversion H1; subst; [| match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end].
    inversion H2; subst; [| match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end].
    match goal with
    | Ha1 : Clight.eval_expr _ _ _ _ a1 ?x1, Ha2 : Clight.eval_expr _ _ _ _ a1 ?x2,
      Hb1 : Clight.eval_expr _ _ _ _ a2 ?y1, Hb2 : Clight.eval_expr _ _ _ _ a2 ?y2 |- _ =>
        pose proof (IHa1 le x1 x2 Hok1 Ha1 Ha2) as ->;
        pose proof (IHa2 le y1 y2 Hok2 Hb1 Hb2) as ->
    end.
    congruence.
Qed.

Inductive clight_stmt_ok : statement -> Prop :=
  | CSO_Skip : clight_stmt_ok Clight.Sskip
  | CSO_Set : forall id a,
      clight_expr_ok a ->
      clight_stmt_ok (Sset id a)
  | CSO_Seq : forall s1 s2,
      clight_stmt_ok s1 -> clight_stmt_ok s2 ->
      clight_stmt_ok (Ssequence s1 s2)
  | CSO_If : forall a s1 s2,
      clight_expr_ok a ->
      clight_stmt_ok s1 -> clight_stmt_ok s2 ->
      clight_stmt_ok (Sifthenelse a s1 s2)
  | CSO_While : forall a body,
      clight_expr_ok a ->
      clight_stmt_ok body ->
      clight_stmt_ok (Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip).

Fixpoint clight_to_fps_stmt (s : statement) : FpsBase.stmt :=
  match s with
  | Clight.Sskip => FpsBase.SSkip
  | Sset id a => FpsBase.SAssign (id_to_loc id) (clight_expr_to_fps a)
  | Ssequence s1 s2 => FpsBase.SSeq (clight_to_fps_stmt s1) (clight_to_fps_stmt s2)
  | Sifthenelse a s1 s2 =>
      FpsBase.SIf (clight_expr_to_fps a) (clight_to_fps_stmt s1) (clight_to_fps_stmt s2)
  | Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip =>
      FpsBase.SWhile (clight_expr_to_fps a) (clight_to_fps_stmt body)
  | _ => FpsBase.SSkip
  end.

Definition clight_from_analyze (afuel : nat) (s : statement) : from_mem :=
  from_stmt_clean afuel (fun _ => false) z_empty (clight_to_fps_stmt s) fm_empty.

Definition clight_stmt_may_write (s : statement) : zone :=
  stmt_may_write (clight_to_fps_stmt s).

Definition clight_needed_vars (s : statement) (crit : zone) : zone :=
  needed_vars (fun _ => false) (clight_to_fps_stmt s) crit.

Fixpoint clight_slice_stmt (s : statement) (crit : zone) : statement :=
  match s with
  | Clight.Sskip => Clight.Sskip
  | Sset id a =>
      if z_mem (id_to_loc id) crit then Sset id a else Clight.Sskip
  | Ssequence s1 s2 =>
      let c2 := clight_needed_vars s2 crit in
      Ssequence (clight_slice_stmt s1 c2) (clight_slice_stmt s2 crit)
  | Sifthenelse a s1 s2 =>
      if z_intersects (clight_stmt_may_write (Sifthenelse a s1 s2)) crit then
        Sifthenelse a (clight_slice_stmt s1 crit) (clight_slice_stmt s2 crit)
      else Clight.Sskip
  | Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip =>
      if z_intersects (clight_stmt_may_write body) crit then
        Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip
      else Clight.Sskip
  | _ => Clight.Sskip
  end.

Definition clight_fm_rel (le1_0 le2_0 : temp_env) (fm : from_mem) (le1 le2 : temp_env) : Prop :=
  match fm with
  | FM_Bottom => False
  | FM_Top => True
  | FM_Map m =>
      forall id,
        (assoc_find m (id_to_loc id) = Unassigned ->
         le1 ! id = le1_0 ! id /\ le2 ! id = le2_0 ! id) /\
        (le_agree_on (dou_zone_for (id_to_loc id) (assoc_find m (id_to_loc id))) le1_0 le2_0 ->
         le1 ! id = le2 ! id)
  end.

Lemma clight_fm_rel_empty : forall le1 le2,
  clight_fm_rel le1 le2 fm_empty le1 le2.
Proof.
  intros le1 le2 id. split; [intros _; split; reflexivity |].
  intro Hag. apply Hag.
  unfold dou_zone_for, dou_deps_for, deps_to_zone, deps_direct. simpl.
  rewrite Pos.eqb_refl. reflexivity.
Qed.

Lemma clight_fm_rel_join_l : forall le1_0 le2_0 fm1 fm2 le1 le2,
  clight_fm_rel le1_0 le2_0 fm1 le1 le2 ->
  clight_fm_rel le1_0 le2_0 (fm_join fm1 fm2) le1 le2.
Proof.
  intros le1_0 le2_0 [| | m1] [| | m2] le1 le2 Hrel;
  try (simpl in *; contradiction); try (simpl; exact I); try (simpl; exact Hrel).
  simpl (fm_join _ _). intro id. destruct (Hrel id) as [Hun Hag]. split.
  - intro Hj. rewrite assoc_find_join in Hj.
    destruct (assoc_find m1 (id_to_loc id)) eqn:H1 in Hj;
    destruct (assoc_find m2 (id_to_loc id)) eqn:H2 in Hj; simpl in Hj; try discriminate.
    apply Hun. exact H1.
  - intro H0. apply Hag. intros k Hk. apply H0.
    rewrite assoc_find_join, dou_zone_for_join, Hk. reflexivity.
Qed.

Lemma clight_fm_rel_join_r : forall le1_0 le2_0 fm1 fm2 le1 le2,
  clight_fm_rel le1_0 le2_0 fm2 le1 le2 ->
  clight_fm_rel le1_0 le2_0 (fm_join fm1 fm2) le1 le2.
Proof.
  intros le1_0 le2_0 [| | m1] [| | m2] le1 le2 Hrel;
  try (simpl in *; contradiction); try (simpl; exact I); try (simpl; exact Hrel).
  simpl (fm_join _ _). intro id. destruct (Hrel id) as [Hun Hag]. split.
  - intro Hj. rewrite assoc_find_join in Hj.
    destruct (assoc_find m1 (id_to_loc id)) eqn:H1 in Hj;
    destruct (assoc_find m2 (id_to_loc id)) eqn:H2 in Hj; simpl in Hj; try discriminate.
    apply Hun. exact H2.
  - intro H0. apply Hag. intros k Hk. apply H0.
    rewrite assoc_find_join, dou_zone_for_join, Hk, orb_true_r. reflexivity.
Qed.

Lemma clight_fm_rel_mono : forall le1_0 le2_0 fm1 fm2 le1 le2,
  fm_le_sound fm1 fm2 = true ->
  clight_fm_rel le1_0 le2_0 fm1 le1 le2 ->
  clight_fm_rel le1_0 le2_0 fm2 le1 le2.
Proof.
  intros le1_0 le2_0 [| | m1] [| | m2] le1 le2 Hle Hrel;
  try (simpl in *; contradiction); try (simpl; exact I); try (simpl in Hle; discriminate).
  intro id. pose proof (fm_le_sound_pointwise m1 m2 (id_to_loc id) Hle) as Hdx.
  destruct (Hrel id) as [Hun Hag]. split.
  - intro H2. rewrite H2 in Hdx.
    destruct (assoc_find m1 (id_to_loc id)) eqn:H1 in Hdx; simpl in Hdx; try discriminate.
    apply Hun. exact H1.
  - intro H0. apply Hag. intros k Hk. apply H0. eapply dou_le_zone; eassumption.
Qed.

Lemma clight_find_zone_agree : forall le1_0 le2_0 m le1 le2 z,
  clight_fm_rel le1_0 le2_0 (FM_Map m) le1 le2 ->
  le_agree_on (deps_to_zone (fm_find_zone_assoc (fun _ => false) m z)) le1_0 le2_0 ->
  le_agree_on z le1 le2.
Proof.
  intros le1_0 le2_0 m le1 le2 z Hrel.
  induction z as [| x tl IH]; intros Hag id Hid; cbn [z_mem] in Hid; cbn [fm_find_zone_assoc] in Hag.
  - discriminate.
  - rewrite orb_true_iff in Hid. destruct Hid as [Heq | Htl].
    + apply Z.eqb_eq in Heq. subst x.
      destruct (Hrel id) as [_ Hid_ag]. apply Hid_ag.
      intros k Hk. apply Hag. unfold dou_zone_for in Hk.
      rewrite z_mem_deps_to_zone_join, Hk. reflexivity.
    + apply IH; [| exact Htl].
      intros k Hk. apply Hag. rewrite z_mem_deps_to_zone_join, Hk, orb_true_r. reflexivity.
Qed.

Lemma clight_eval_expr_fm : forall ge e m le1_0 le2_0 mp le1 le2 a da v1 v2,
  clight_expr_ok a ->
  clight_fm_rel le1_0 le2_0 (FM_Map mp) le1 le2 ->
  fm_eval_expr_deps (fun _ => false) (FM_Map mp) (clight_expr_to_fps a) = Some da ->
  le_agree_on (deps_to_zone da) le1_0 le2_0 ->
  Clight.eval_expr ge e le1 m a v1 ->
  Clight.eval_expr ge e le2 m a v2 ->
  v1 = v2.
Proof.
  intros ge e m le1_0 le2_0 mp le1 le2 a da v1 v2 Hok Hrel Heval Hag Hev1 Hev2.
  assert (Hexpr_ag : le_agree_on (clight_expr_deps a) le1 le2).
  { unfold fm_eval_expr_deps, fm_substitute in Heval.
    destruct (deps_is_bot (mkDeps (expr_direct_deps (clight_expr_to_fps a))
                                  (expr_addr_deps (clight_expr_to_fps a)))) eqn:Hbot.
    - unfold deps_is_bot in Hbot. simpl in Hbot.
      destruct (expr_direct_deps (clight_expr_to_fps a)) eqn:Hd; [| discriminate].
      destruct (expr_addr_deps (clight_expr_to_fps a)) eqn:Ha; [| discriminate].
      intros id Hid. unfold clight_expr_deps, expr_all_deps in Hid. rewrite Hd, Ha in Hid. discriminate.
    - injection Heval as <-.
      assert (Hdir : le_agree_on (expr_direct_deps (clight_expr_to_fps a)) le1 le2).
      { eapply clight_find_zone_agree; [exact Hrel |].
        intros k Hk. apply Hag. unfold deps_to_zone in *. simpl in *.
        rewrite !z_mem_union, !orb_true_iff in *. tauto. }
      assert (Hadr : le_agree_on (expr_addr_deps (clight_expr_to_fps a)) le1 le2).
      { eapply clight_find_zone_agree; [exact Hrel |].
        intros k Hk. apply Hag. unfold deps_to_zone in *. simpl in *.
        rewrite !z_mem_union, !orb_true_iff in *. tauto. }
      intros id Hid. unfold clight_expr_deps, expr_all_deps in Hid.
      rewrite z_mem_union, orb_true_iff in Hid. destruct Hid; [apply Hdir | apply Hadr]; assumption. }
  pose proof (clight_eval_expr_agree ge e m a le1 le2 v1 Hok Hexpr_ag Hev1) as Hev1'.
  eapply clight_eval_expr_det; eassumption.
Qed.

Inductive clight_exec_class : statement -> outcome -> Prop :=
  | CEC_Normal : forall s, clight_stmt_ok s -> clight_exec_class s Out_normal
  | CEC_LoopGuard : forall a body out,
      clight_expr_ok a -> clight_stmt_ok body ->
      (out = Out_normal \/ out = Out_break) ->
      clight_exec_class (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) out
  | CEC_GuardIf : forall a out,
      clight_expr_ok a ->
      (out = Out_normal \/ out = Out_break) ->
      clight_exec_class (Sifthenelse a Clight.Sskip Sbreak) out
  | CEC_Break : clight_exec_class Sbreak Out_break.

Lemma clight_stmt_ok_exec_class :
  forall s out, clight_stmt_ok s -> clight_exec_class s out -> out = Out_normal.
Proof.
  intros s out Hok Hc.
  destruct Hc; [reflexivity | | |].
  - inversion Hok; subst. match goal with H : clight_stmt_ok (Sifthenelse _ _ _) |- _ => inversion H; subst end.
    match goal with H : clight_stmt_ok Sbreak |- _ => inversion H end.
  - inversion Hok; subst. match goal with H : clight_stmt_ok Sbreak |- _ => inversion H end.
  - inversion Hok.
Qed.

Lemma clight_exec_class_inv :
  forall fe ge e le m s t le' m' out,
    (clight_stmt_ok s \/
     (exists a body, s = Ssequence (Sifthenelse a Clight.Sskip Sbreak) body /\ clight_expr_ok a /\ clight_stmt_ok body) \/
     (exists a, s = Sifthenelse a Clight.Sskip Sbreak /\ clight_expr_ok a) \/
     s = Sbreak) ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    t = E0 /\ m' = m /\ clight_exec_class s out.
Proof.
  intros fe ge e le m s t le' m' out Hcls Hexec.
  revert Hcls. induction Hexec; intros [Hok | [[a0 [bd0 [Heq [Ha Hbd]]]] | [[a0 [Heq Ha]] | Heq]]];
  try discriminate; try (inversion Hok; subst);
  try (split; [reflexivity | split; [reflexivity | apply CEC_Normal; assumption]]).
  - (* Sseq_1, Hok *)
    match goal with Hs1 : clight_stmt_ok s1, Hs2 : clight_stmt_ok s2 |- _ =>
      destruct (IHHexec1 (or_introl Hs1)) as [-> [-> _]];
      destruct (IHHexec2 (or_introl Hs2)) as [-> [-> Hc2]];
      pose proof (clight_stmt_ok_exec_class _ _ Hs2 Hc2) as ->;
      split; [reflexivity | split; [reflexivity | apply CEC_Normal; exact Hok]]
    end.
  - (* Sseq_1, LoopGuard *)
    injection Heq as -> ->.
    destruct (IHHexec1 (or_intror (or_intror (or_introl (ex_intro _ a0 (conj eq_refl Ha)))))) as [-> [-> _]].
    destruct (IHHexec2 (or_introl Hbd)) as [-> [-> Hc2]].
    pose proof (clight_stmt_ok_exec_class _ _ Hbd Hc2) as ->.
    split; [reflexivity | split; [reflexivity | apply CEC_LoopGuard; auto]].
  - (* Sseq_2, Hok *)
    match goal with Hs1 : clight_stmt_ok s1 |- _ =>
      destruct (IHHexec (or_introl Hs1)) as [_ [_ Hc1]];
      pose proof (clight_stmt_ok_exec_class _ _ Hs1 Hc1) as ->; contradiction
    end.
  - (* Sseq_2, LoopGuard *)
    injection Heq as -> ->.
    destruct (IHHexec (or_intror (or_intror (or_introl (ex_intro _ a0 (conj eq_refl Ha)))))) as [-> [-> Hc1]].
    assert (Hout : out = Out_normal \/ out = Out_break).
    { inversion Hc1; subst; [left; reflexivity | assumption]. }
    split; [reflexivity | split; [reflexivity | apply CEC_LoopGuard; assumption]].
  - (* Sifthenelse, Hok *)
    destruct b.
    + assert (Hc : t = E0 /\ m' = m /\ clight_exec_class s1 out) by (apply IHHexec; left; assumption).
      destruct Hc as [-> [-> Hc]].
      pose proof (clight_stmt_ok_exec_class s1 out ltac:(assumption) Hc) as ->.
      split; [reflexivity | split; [reflexivity | apply CEC_Normal; exact Hok]].
    + assert (Hc : t = E0 /\ m' = m /\ clight_exec_class s2 out) by (apply IHHexec; left; assumption).
      destruct Hc as [-> [-> Hc]].
      pose proof (clight_stmt_ok_exec_class s2 out ltac:(assumption) Hc) as ->.
      split; [reflexivity | split; [reflexivity | apply CEC_Normal; exact Hok]].
  - (* Sifthenelse, GuardIf *)
    injection Heq as -> -> ->.
    destruct b.
    + destruct (IHHexec (or_introl CSO_Skip)) as [-> [-> Hc]].
      pose proof (clight_stmt_ok_exec_class _ _ CSO_Skip Hc) as ->.
      split; [reflexivity | split; [reflexivity | apply CEC_GuardIf; auto]].
    + destruct (IHHexec (or_intror (or_intror (or_intror eq_refl)))) as [-> [-> Hc]].
      assert (Hout : out = Out_break).
      { inversion Hc; subst; [match goal with H : clight_stmt_ok Sbreak |- _ => inversion H end | reflexivity]. }
      subst out. split; [reflexivity | split; [reflexivity | apply CEC_GuardIf; auto]].
  - (* Sbreak *)
    split; [reflexivity | split; [reflexivity | apply CEC_Break]].
  - (* Sloop_stop1 *)
    edestruct IHHexec as [-> [-> Hc]];
      [right; left; eexists _, _; split; [reflexivity | split; assumption] |].
    match type of Hc with clight_exec_class _ ?o1 =>
      assert (Hout : o1 = Out_normal \/ o1 = Out_break) by (inversion Hc; subst; [left; reflexivity | assumption]);
      destruct Hout as [-> | ->];
      match goal with Hst : out_break_or_return _ _ |- _ => solve [inversion Hst] || (inversion Hst; subst) end
    end.
    split; [reflexivity | split; [reflexivity | apply CEC_Normal; exact Hok]].
  - (* Sloop_stop2 *)
    destruct (IHHexec2 (or_introl CSO_Skip)) as [_ [_ Hc2]].
    pose proof (clight_stmt_ok_exec_class _ _ CSO_Skip Hc2) as ->.
    match goal with Hst : out_break_or_return Out_normal _ |- _ => inversion Hst end.
  - (* Sloop_loop *)
    edestruct IHHexec1 as [-> [-> _]];
      [right; left; eexists _, _; split; [reflexivity | split; assumption] |].
    destruct (IHHexec2 (or_introl CSO_Skip)) as [-> [-> _]].
    destruct (IHHexec3 (or_introl Hok)) as [-> [-> Hc3]].
    split; [reflexivity | split; [reflexivity | exact Hc3]].
Qed.

Lemma clight_ok_normal :
  forall fe ge e le m s t le' m' out,
    clight_stmt_ok s ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    t = E0 /\ m' = m /\ out = Out_normal.
Proof.
  intros fe ge e le m s t le' m' out Hok Hexec.
  destruct (clight_exec_class_inv fe ge e le m s t le' m' out (or_introl Hok) Hexec) as [Ht [Hm Hc]].
  pose proof (clight_stmt_ok_exec_class _ _ Hok Hc) as Hout. auto.
Qed.

Lemma exec_loop_guard_inv :
  forall fe ge e le m a body t le' m' out,
    clight_stmt_ok body ->
    ClightBigstep.exec_stmt fe ge e le m (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) t le' m' out ->
    (out = Out_normal /\
     exists v, Clight.eval_expr ge e le m a v /\
               Cop.bool_val v (typeof a) m = Some true /\
               ClightBigstep.exec_stmt fe ge e le m body t le' m' Out_normal) \/
    (out = Out_break /\ le' = le /\ m' = m /\ t = E0 /\
     exists v, Clight.eval_expr ge e le m a v /\
               Cop.bool_val v (typeof a) m = Some false).
Proof.
  intros fe ge e le m a body t le' m' out Hbd Hexec.
  inversion Hexec; subst.
  - match goal with Hg : ClightBigstep.exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _,
                    Hb : ClightBigstep.exec_stmt _ _ _ _ _ body _ _ _ _ |- _ =>
      inversion Hg; subst;
      match goal with b : bool, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
        destruct b; [inversion Hbr; subst | inversion Hbr; subst; discriminate]
      end;
      destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hbd Hb) as [-> [-> ->]];
      left; split; [reflexivity | eexists; split; [eassumption | split; [eassumption | exact Hb]]]
    end.
  - match goal with Hg : ClightBigstep.exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ =>
      inversion Hg; subst;
      match goal with b : bool, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
        destruct b; [inversion Hbr; subst; contradiction | inversion Hbr; subst]
      end;
      right; repeat split; try reflexivity; eexists; split; eassumption
    end.
Qed.

Lemma clight_from_single_side_aux :
  forall fe ge e m s t le le' m' out,
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    forall afuel ctrl mp mp',
      ((clight_stmt_ok s /\
        from_stmt_clean afuel (fun _ => false) ctrl (clight_to_fps_stmt s) (FM_Map mp) = FM_Map mp') ->
       forall id,
         (le' ! id = le ! id /\ dou_le (assoc_find mp (id_to_loc id)) (assoc_find mp' (id_to_loc id)) = true) \/
         (assoc_find mp' (id_to_loc id) <> Unassigned /\
          forall k, z_mem k ctrl = true -> z_mem k (dou_zone_for (id_to_loc id) (assoc_find mp' (id_to_loc id))) = true)) /\
      (forall a body,
         s = Ssequence (Sifthenelse a Clight.Sskip Sbreak) body ->
         out = Out_normal ->
         clight_expr_ok a -> clight_stmt_ok body ->
         from_stmt_clean afuel (fun _ => false) ctrl (clight_to_fps_stmt body) (FM_Map mp) = FM_Map mp' ->
         forall id,
           (le' ! id = le ! id /\ dou_le (assoc_find mp (id_to_loc id)) (assoc_find mp' (id_to_loc id)) = true) \/
           (assoc_find mp' (id_to_loc id) <> Unassigned /\
            forall k, z_mem k ctrl = true -> z_mem k (dou_zone_for (id_to_loc id) (assoc_find mp' (id_to_loc id))) = true)).
Proof.
  intros fe ge e m s t le le' m' out Hexec.
  induction Hexec; intros afuel ctrl mp mp'; split;
  try (intros [Hok Hfm] id_q; inversion Hok; subst; cbn [clight_to_fps_stmt from_stmt_clean fm_bind assoc_bind_zone] in Hfm);
  try (intros a0 bd0 Heq Hout Ha0 Hbd0 Hfm id_q; discriminate).
  - injection Hfm as <-. left. split; [reflexivity | apply dou_le_refl].
  - match type of Hfm with context [fm_eval_expr_deps ?v ?f ?ex] =>
      destruct (fm_eval_expr_deps v f ex) as [da |]; [| discriminate]
    end.
    injection Hfm as <-.
    destruct (Pos.eq_dec id_q id) as [-> | Hne].
    + right. unfold assoc_bind_one. simpl. rewrite assoc_find_set_eq. split; [discriminate |].
      intros k Hk. unfold dou_zone_for, dou_deps_for.
      rewrite z_mem_deps_to_zone_add_ind, Hk, orb_true_r. reflexivity.
    + rewrite PTree.gso by exact Hne.
      assert (HneZ : id_to_loc id_q <> id_to_loc id). { unfold id_to_loc. intro Hc. injection Hc. contradiction. }
      rewrite assoc_bind_one_unchanged_other by exact HneZ.
      left. split; [reflexivity | apply dou_le_refl].
  - destruct (from_stmt_clean afuel (fun _ => false) ctrl (clight_to_fps_stmt s1) (FM_Map mp)) as [| | mp1] eqn:Hf1;
    [exfalso; eapply from_stmt_clean_not_bottom; exact Hf1 | destruct (clight_to_fps_stmt s2); discriminate | ].
    destruct (IHHexec1 afuel ctrl mp mp1) as [IH1 _].
    destruct (IHHexec2 afuel ctrl mp1 mp') as [IH2 _].
    match goal with Hs1 : clight_stmt_ok s1, Hs2 : clight_stmt_ok s2 |- _ =>
      destruct (IH1 (conj Hs1 Hf1) id_q) as [[Hl1 Hle1] | [Hne1 Hc1]];
      destruct (IH2 (conj Hs2 Hfm) id_q) as [[Hl2 Hle2] | [Hne2 Hc2]]
    end.
    + left. split; [congruence | eapply dou_le_trans; eassumption].
    + right. split; assumption.
    + right. split; [eapply dou_le_non_unassigned; eassumption | intros k Hk; eapply dou_le_zone; [exact Hle2 | apply Hc1, Hk]].
    + right. split; assumption.
  - intros a0 bd0 Heq Hout Ha0 Hbd0 Hfm id_q. injection Heq as -> ->.
    inversion Hexec1; subst.
    match goal with b : bool, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
      destruct b; [inversion Hbr; subst | inversion Hbr; subst; discriminate]
    end.
    destruct (IHHexec2 afuel ctrl mp mp') as [IH2 _].
    apply (IH2 (conj Hbd0 Hfm) id_q).
  - match goal with Hs1 : clight_stmt_ok s1 |- _ =>
      destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hs1 Hexec) as [_ [_ Hn]]; contradiction
    end.
  - intros a0 bd0 Heq Hout Ha0 Hbd0 Hfm id_q. contradiction.
  - destruct (fm_eval_expr_deps (fun _ => false) (FM_Map mp) (clight_expr_to_fps a)) as [dc |]; [| discriminate].
    destruct (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt s1) (FM_Map mp)) as [| | mp1] eqn:Hf1;
    [exfalso; eapply from_stmt_clean_not_bottom; exact Hf1 |
     destruct (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt s2) (FM_Map mp)) eqn:Hf2;
     [exfalso; eapply from_stmt_clean_not_bottom; exact Hf2 | discriminate | discriminate] | ].
    destruct (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt s2) (FM_Map mp)) as [| | mp2] eqn:Hf2;
    [exfalso; eapply from_stmt_clean_not_bottom; exact Hf2 | discriminate | ].
    simpl (fm_join _ _) in Hfm. injection Hfm as <-. rewrite assoc_find_join.
    match goal with Hs1 : clight_stmt_ok s1, Hs2 : clight_stmt_ok s2 |- _ =>
      destruct b;
      [ destruct (IHHexec afuel (z_union ctrl (deps_to_zone dc)) mp mp1) as [IH1 _];
        destruct (IH1 (conj Hs1 Hf1) id_q) as [[Hl Hle] | [Hne Hc]];
        [ left; split; [exact Hl | eapply dou_le_trans; [exact Hle | apply dou_le_join_l]]
        | right; split;
          [ destruct (assoc_find mp1 (id_to_loc id_q)), (assoc_find mp2 (id_to_loc id_q)); simpl; try contradiction; discriminate
          | intros k Hk; rewrite dou_zone_for_join, orb_true_iff; left; apply Hc; rewrite z_mem_union, Hk; reflexivity ] ]
      | destruct (IHHexec afuel (z_union ctrl (deps_to_zone dc)) mp mp2) as [IH2 _];
        destruct (IH2 (conj Hs2 Hf2) id_q) as [[Hl Hle] | [Hne Hc]];
        [ left; split; [exact Hl | eapply dou_le_trans; [exact Hle | apply dou_le_join_r]]
        | right; split;
          [ destruct (assoc_find mp1 (id_to_loc id_q)), (assoc_find mp2 (id_to_loc id_q)); simpl; try contradiction; discriminate
          | intros k Hk; rewrite dou_zone_for_join, orb_true_iff; right; apply Hc; rewrite z_mem_union, Hk; reflexivity ] ] ]
    end.
  - match goal with Ha : clight_expr_ok ?a, Hbd : clight_stmt_ok ?body, Hst : out_break_or_return _ _ |- _ =>
      destruct (wloop_inv afuel (fun _ => false) ctrl (clight_expr_to_fps a) (clight_to_fps_stmt body)
                  (S afuel) (FM_Map mp) mp' Hfm) as [Hle_init _];
      destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd Hexec) as [[-> _] | [-> [-> _]]];
      [ inversion Hst | left; split; [reflexivity | apply fm_le_sound_pointwise; exact Hle_init] ]
    end.
  - match goal with Hst : out_break_or_return _ _ |- _ =>
      inversion Hexec2; subst; inversion Hst
    end.
  - match goal with Ha : clight_expr_ok ?a, Hbd : clight_stmt_ok ?body, Hnorm1 : out_normal_or_continue _ |- _ =>
      destruct (wloop_inv afuel (fun _ => false) ctrl (clight_expr_to_fps a) (clight_to_fps_stmt body)
                  (S afuel) (FM_Map mp) mp' Hfm) as [Hle_init [dc [Hdc Hle_body]]];
      inversion Hexec2; subst;
      destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd Hexec1) as [[Hout1 _] | [Hout1 _]];
      [ | subst; inversion Hnorm1 ];
      destruct (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt body) (FM_Map mp'))
        as [| | m_step] eqn:Hstep;
      [ exfalso; eapply from_stmt_clean_not_bottom; exact Hstep
      | simpl in Hle_body; discriminate | ];
      assert (Hfix_self : from_stmt_clean afuel (fun _ => false) ctrl
                            (clight_to_fps_stmt (Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip))
                            (FM_Map mp') = FM_Map mp') by (
        cbn [clight_to_fps_stmt from_stmt_clean wloop_iter]; rewrite Hdc, Hstep;
        assert (Hjl : fm_le_sound (fm_join (FM_Map mp') (FM_Map m_step)) (FM_Map mp') = true) by (
          simpl (fm_join _ _); simpl (fm_le_sound _ _); rewrite forallb_forall; intros y _;
          rewrite assoc_find_join; apply dou_le_join_lub; apply fm_le_sound_pointwise; exact Hle_body);
        rewrite Hjl; reflexivity);
      destruct (IHHexec1 afuel (z_union ctrl (deps_to_zone dc)) mp' m_step) as [_ IH1];
      destruct (IHHexec3 afuel ctrl mp' mp') as [IH3 _];
      destruct (IH1 a body eq_refl Hout1 Ha Hbd Hstep id_q) as [[Hl1 _] | [Hne1 Hc1']];
      destruct (IH3 (conj Hok Hfix_self) id_q) as [[Hl3 _] | [Hne3 Hc3]];
      [ left; split; [congruence | apply fm_le_sound_pointwise; exact Hle_init]
      | right; split; assumption
      | right; split;
        [ eapply dou_le_non_unassigned; [exact Hne1 | apply fm_le_sound_pointwise; exact Hle_body]
        | intros k Hk; eapply dou_le_zone; [apply fm_le_sound_pointwise; exact Hle_body |];
          apply Hc1'; rewrite z_mem_union, Hk; reflexivity ]
      | right; split; assumption ]
    end.
Qed.

Lemma clight_while_single_dc :
  forall fe ge e m s t le le' m' out,
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    forall afuel ctrl a body mp_fix dc,
      s = Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip ->
      clight_expr_ok a -> clight_stmt_ok body ->
      fm_eval_expr_deps (fun _ => false) (FM_Map mp_fix) (clight_expr_to_fps a) = Some dc ->
      fm_le_sound (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt body) (FM_Map mp_fix))
                  (FM_Map mp_fix) = true ->
      forall id,
        le' ! id = le ! id \/
        (assoc_find mp_fix (id_to_loc id) <> Unassigned /\
         forall k, z_mem k (deps_to_zone dc) = true ->
                   z_mem k (dou_zone_for (id_to_loc id) (assoc_find mp_fix (id_to_loc id))) = true).
Proof.
  intros fe ge e m s t le le' m' out Hexec.
  induction Hexec; intros afuel ctrl a0 bd0 mp_fix dc Heq Ha0 Hbd0 Hdc Hle_body id_q; try discriminate.
  - injection Heq as -> ->.
    match goal with Hst : out_break_or_return _ _ |- _ =>
      destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd0 Hexec) as [[-> _] | [-> [-> _]]];
      [ inversion Hst | left; reflexivity ]
    end.
  - injection Heq as -> ->.
    match goal with Hst : out_break_or_return _ _ |- _ => inversion Hexec2; subst; inversion Hst end.
  - injection Heq as -> ->. inversion Hexec2; subst.
    match goal with Hnorm1 : out_normal_or_continue _ |- _ =>
      destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd0 Hexec1) as [[Hout1 _] | [Hout1 _]];
      [ | subst; inversion Hnorm1 ]
    end.
    destruct (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt bd0) (FM_Map mp_fix))
      as [| | m_step] eqn:Hstep;
    [exfalso; eapply from_stmt_clean_not_bottom; exact Hstep | simpl in Hle_body; discriminate | ].
    destruct (clight_from_single_side_aux _ _ _ _ _ _ _ _ _ _ Hexec1 afuel (z_union ctrl (deps_to_zone dc)) mp_fix m_step) as [_ Hbd_ss].
    destruct (Hbd_ss a0 bd0 eq_refl Hout1 Ha0 Hbd0 Hstep id_q) as [[Hl1 _] | [Hne1 Hc1']].
    + destruct (IHHexec3 afuel ctrl a0 bd0 mp_fix dc eq_refl Ha0 Hbd0 Hdc ltac:(rewrite Hstep; exact Hle_body) id_q) as [Hl3 | Hc3].
      * left. congruence.
      * right. exact Hc3.
    + right. split.
      * eapply dou_le_non_unassigned; [exact Hne1 | apply fm_le_sound_pointwise; exact Hle_body].
      * intros k Hk. eapply dou_le_zone; [apply fm_le_sound_pointwise; exact Hle_body |].
        apply Hc1'. rewrite z_mem_union, Hk, orb_true_r. reflexivity.
Qed.

Lemma compcert_from_noninterference_aux :
  forall fe ge e m s t1 le1 le1' m1' out1,
    ClightBigstep.exec_stmt fe ge e le1 m s t1 le1' m1' out1 ->
    forall afuel ctrl le1_0 le2_0 fm le2 le2' t2 m2' out2,
      (clight_stmt_ok s ->
       clight_fm_rel le1_0 le2_0 fm le1 le2 ->
       ClightBigstep.exec_stmt fe ge e le2 m s t2 le2' m2' out2 ->
       clight_fm_rel le1_0 le2_0 (from_stmt_clean afuel (fun _ => false) ctrl (clight_to_fps_stmt s) fm) le1' le2') /\
      (forall a body,
         s = Ssequence (Sifthenelse a Clight.Sskip Sbreak) body ->
         out1 = Out_normal -> out2 = Out_normal ->
         clight_expr_ok a -> clight_stmt_ok body ->
         clight_fm_rel le1_0 le2_0 fm le1 le2 ->
         ClightBigstep.exec_stmt fe ge e le2 m s t2 le2' m2' out2 ->
         clight_fm_rel le1_0 le2_0 (from_stmt_clean afuel (fun _ => false) ctrl (clight_to_fps_stmt body) fm) le1' le2').
Proof.
  intros fe ge e m s t1 le1 le1' m1' out1 Hexec1.
  induction Hexec1; intros afuel ctrl le1_0 le2_0 fm leB leB' tB mB' outB; split;
  try (intros Hok _ _; inversion Hok; fail);
  try (intros Hok Hrel Hexec2; inversion Hok; subst; destruct fm as [| | mp]; [simpl in Hrel; contradiction | cbn [clight_to_fps_stmt from_stmt_clean clight_fm_rel]; exact I |]; cbn [clight_to_fps_stmt from_stmt_clean fm_bind assoc_bind_zone]);
  try (intros a0 bd0 Heq _ _ _ _ _ _; discriminate).
  - inversion Hexec2; subst. exact Hrel.
  - inversion Hexec2; subst.
    destruct (fm_eval_expr_deps (fun _ => false) (FM_Map mp) (clight_expr_to_fps a)) as [da |] eqn:Hda; [| exact I].
    intro k. destruct (Pos.eq_dec k id) as [-> | Hne].
    + simpl. unfold assoc_bind_one. simpl. rewrite assoc_find_set_eq, !PTree.gss.
      split; [discriminate |].
      intro Hag. f_equal.
      match goal with Ha : clight_expr_ok a, Hev1 : Clight.eval_expr _ _ le _ a _, Hev2 : Clight.eval_expr _ _ leB _ a _ |- _ =>
        eapply clight_eval_expr_fm; [exact Ha | exact Hrel | exact Hda | | exact Hev1 | exact Hev2]
      end.
      intros x Hx. apply Hag. unfold dou_zone_for, dou_deps_for.
      rewrite z_mem_deps_to_zone_add_ind, Hx. reflexivity.
    + simpl. assert (HneZ : id_to_loc k <> id_to_loc id). { unfold id_to_loc. intro Hc. injection Hc. contradiction. }
      rewrite assoc_bind_one_unchanged_other by exact HneZ.
      rewrite !PTree.gso by exact Hne. apply Hrel.
  - match goal with Hs1 : clight_stmt_ok s1, Hs2 : clight_stmt_ok s2 |- _ =>
      inversion Hexec2; subst;
      [ match goal with He21 : ClightBigstep.exec_stmt _ _ _ leB _ s1 _ ?le2m _ Out_normal,
                        He22 : ClightBigstep.exec_stmt _ _ _ ?le2m _ s2 ?t2b _ _ _ |- _ =>
          destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hs1 Hexec1_1) as [-> [-> _]];
          destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hs1 He21) as [-> [-> _]];
          destruct (IHHexec1_1 afuel ctrl le1_0 le2_0 (FM_Map mp) leB le2m E0 m Out_normal) as [IH1 _];
          destruct (IHHexec1_2 afuel ctrl le1_0 le2_0
                      (from_stmt_clean afuel (fun _ => false) ctrl (clight_to_fps_stmt s1) (FM_Map mp))
                      le2m leB' t2b mB' outB) as [IH2 _];
          apply IH2; [exact Hs2 | apply IH1; assumption | exact He22]
        end
      | match goal with He21 : ClightBigstep.exec_stmt _ _ _ leB _ s1 _ _ _ _ |- _ =>
          destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hs1 He21) as [_ [_ Hn]]; contradiction
        end ]
    end.
  - intros a0 bd0 Heq _ Hout2 Ha0 Hbd0 Hrel Hexec2. injection Heq as -> ->.
    inversion Hexec1_1; subst.
    match goal with b : bool, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
      destruct b; [inversion Hbr; subst | inversion Hbr; subst; discriminate]
    end.
    destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd0 Hexec2) as [[_ [_ [_ [_ Hbd2]]]] | [Hc _]];
    [| subst; discriminate].
    destruct (IHHexec1_2 afuel ctrl le1_0 le2_0 fm leB leB' tB mB' Out_normal) as [IH2 _].
    apply IH2; assumption.
  - match goal with Hs1 : clight_stmt_ok s1 |- _ =>
      destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hs1 Hexec1) as [_ [_ Hn]]; contradiction
    end.
  - intros a0 bd0 Heq Hout1 _ _ _ _ _. contradiction.
  - inversion Hexec2; subst.
    destruct (fm_eval_expr_deps (fun _ => false) (FM_Map mp) (clight_expr_to_fps a)) as [dc |] eqn:Hdc; [| exact I].
    match goal with Ha : clight_expr_ok a, Hs1 : clight_stmt_ok s1, Hs2 : clight_stmt_ok s2,
                    Hev1 : Clight.eval_expr _ _ le _ a ?va1, Hb1 : Cop.bool_val ?va1 _ _ = Some b,
                    Hev2 : Clight.eval_expr _ _ leB _ a ?va2, Hb2 : Cop.bool_val ?va2 _ _ = Some ?b2,
                    Hbr2 : ClightBigstep.exec_stmt _ _ _ leB _ (if ?b2 then s1 else s2) _ _ _ _ |- _ =>
      destruct b, b2;
      [ apply clight_fm_rel_join_l;
        destruct (IHHexec1 afuel (z_union ctrl (deps_to_zone dc)) le1_0 le2_0 (FM_Map mp) leB leB' tB mB' outB) as [IH1 _];
        apply IH1; assumption
      | destruct (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt s1) (FM_Map mp)) as [| | mp1] eqn:Hf1;
        [exfalso; eapply from_stmt_clean_not_bottom; exact Hf1 |
         destruct (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt s2) (FM_Map mp)) eqn:Hf2;
         [exfalso; eapply from_stmt_clean_not_bottom; exact Hf2 | exact I | exact I] | ];
        destruct (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt s2) (FM_Map mp)) as [| | mp2] eqn:Hf2;
        [exfalso; eapply from_stmt_clean_not_bottom; exact Hf2 | exact I | ];
        simpl (fm_join _ _); intro id_q;
        destruct (clight_from_single_side_aux _ _ _ _ _ _ _ _ _ _ Hexec1 afuel (z_union ctrl (deps_to_zone dc)) mp mp1) as [Hs1_ss _];
        destruct (clight_from_single_side_aux _ _ _ _ _ _ _ _ _ _ Hbr2 afuel (z_union ctrl (deps_to_zone dc)) mp mp2) as [Hs2_ss _];
        destruct (Hs1_ss (conj Hs1 Hf1) id_q) as [[Hl1 Hle1] | [Hne1 Hc1]];
        destruct (Hs2_ss (conj Hs2 Hf2) id_q) as [[Hl2 Hle2] | [Hne2 Hc2]];
        [ split;
          [ intro Hj; rewrite assoc_find_join in Hj;
            destruct (assoc_find mp1 (id_to_loc id_q)) eqn:Ha1 in Hj;
            destruct (assoc_find mp2 (id_to_loc id_q)) eqn:Ha2 in Hj; simpl in Hj; try discriminate;
            rewrite Ha1 in Hle1; destruct (assoc_find mp (id_to_loc id_q)) eqn:Hmp in Hle1; simpl in Hle1; try discriminate;
            rewrite Hl1, Hl2; apply Hrel; exact Hmp
          | intro Hag; rewrite Hl1, Hl2; destruct (Hrel id_q) as [_ Hid]; apply Hid;
            intros k Hk; apply Hag; rewrite assoc_find_join, dou_zone_for_join, orb_true_iff;
            left; eapply dou_le_zone; eassumption ]
        | split;
          [ intro Hj; rewrite assoc_find_join in Hj;
            destruct (assoc_find mp1 (id_to_loc id_q)) in Hj; destruct (assoc_find mp2 (id_to_loc id_q)) in Hj, Hne2; simpl in Hj; try contradiction; discriminate
          | intro Hag; exfalso;
            assert (Hv : va1 = va2) by (eapply clight_eval_expr_fm; [exact Ha | exact Hrel | exact Hdc | | exact Hev1 | exact Hev2];
              intros k Hk; apply Hag; rewrite assoc_find_join, dou_zone_for_join, orb_true_iff;
              right; apply Hc2; rewrite z_mem_union, Hk, orb_true_r; reflexivity);
            subst va2; congruence ]
        | split;
          [ intro Hj; rewrite assoc_find_join in Hj;
            destruct (assoc_find mp1 (id_to_loc id_q)) in Hj, Hne1; destruct (assoc_find mp2 (id_to_loc id_q)) in Hj; simpl in Hj; try contradiction; discriminate
          | intro Hag; exfalso;
            assert (Hv : va1 = va2) by (eapply clight_eval_expr_fm; [exact Ha | exact Hrel | exact Hdc | | exact Hev1 | exact Hev2];
              intros k Hk; apply Hag; rewrite assoc_find_join, dou_zone_for_join, orb_true_iff;
              left; apply Hc1; rewrite z_mem_union, Hk, orb_true_r; reflexivity);
            subst va2; congruence ]
        | split;
          [ intro Hj; rewrite assoc_find_join in Hj;
            destruct (assoc_find mp1 (id_to_loc id_q)) in Hj, Hne1; destruct (assoc_find mp2 (id_to_loc id_q)) in Hj; simpl in Hj; try contradiction; discriminate
          | intro Hag; exfalso;
            assert (Hv : va1 = va2) by (eapply clight_eval_expr_fm; [exact Ha | exact Hrel | exact Hdc | | exact Hev1 | exact Hev2];
              intros k Hk; apply Hag; rewrite assoc_find_join, dou_zone_for_join, orb_true_iff;
              left; apply Hc1; rewrite z_mem_union, Hk, orb_true_r; reflexivity);
            subst va2; congruence ] ]
      | destruct (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt s1) (FM_Map mp)) as [| | mp1] eqn:Hf1;
        [exfalso; eapply from_stmt_clean_not_bottom; exact Hf1 |
         destruct (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt s2) (FM_Map mp)) eqn:Hf2;
         [exfalso; eapply from_stmt_clean_not_bottom; exact Hf2 | exact I | exact I] | ];
        destruct (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt s2) (FM_Map mp)) as [| | mp2] eqn:Hf2;
        [exfalso; eapply from_stmt_clean_not_bottom; exact Hf2 | exact I | ];
        simpl (fm_join _ _); intro id_q;
        destruct (clight_from_single_side_aux _ _ _ _ _ _ _ _ _ _ Hexec1 afuel (z_union ctrl (deps_to_zone dc)) mp mp2) as [Hs1_ss _];
        destruct (clight_from_single_side_aux _ _ _ _ _ _ _ _ _ _ Hbr2 afuel (z_union ctrl (deps_to_zone dc)) mp mp1) as [Hs2_ss _];
        destruct (Hs1_ss (conj Hs2 Hf2) id_q) as [[Hl1 Hle1] | [Hne1 Hc1]];
        destruct (Hs2_ss (conj Hs1 Hf1) id_q) as [[Hl2 Hle2] | [Hne2 Hc2]];
        [ split;
          [ intro Hj; rewrite assoc_find_join in Hj;
            destruct (assoc_find mp1 (id_to_loc id_q)) eqn:Ha1 in Hj;
            destruct (assoc_find mp2 (id_to_loc id_q)) eqn:Ha2 in Hj; simpl in Hj; try discriminate;
            rewrite Ha2 in Hle1; destruct (assoc_find mp (id_to_loc id_q)) eqn:Hmp in Hle1; simpl in Hle1; try discriminate;
            rewrite Hl1, Hl2; apply Hrel; exact Hmp
          | intro Hag; rewrite Hl1, Hl2; destruct (Hrel id_q) as [_ Hid]; apply Hid;
            intros k Hk; apply Hag; rewrite assoc_find_join, dou_zone_for_join, orb_true_iff;
            right; eapply dou_le_zone; eassumption ]
        | split;
          [ intro Hj; rewrite assoc_find_join in Hj;
            destruct (assoc_find mp1 (id_to_loc id_q)) in Hj, Hne2; destruct (assoc_find mp2 (id_to_loc id_q)) in Hj; simpl in Hj; try contradiction; discriminate
          | intro Hag; exfalso;
            assert (Hv : va1 = va2) by (eapply clight_eval_expr_fm; [exact Ha | exact Hrel | exact Hdc | | exact Hev1 | exact Hev2];
              intros k Hk; apply Hag; rewrite assoc_find_join, dou_zone_for_join, orb_true_iff;
              left; apply Hc2; rewrite z_mem_union, Hk, orb_true_r; reflexivity);
            subst va2; congruence ]
        | split;
          [ intro Hj; rewrite assoc_find_join in Hj;
            destruct (assoc_find mp1 (id_to_loc id_q)) in Hj; destruct (assoc_find mp2 (id_to_loc id_q)) in Hj, Hne1; simpl in Hj; try contradiction; discriminate
          | intro Hag; exfalso;
            assert (Hv : va1 = va2) by (eapply clight_eval_expr_fm; [exact Ha | exact Hrel | exact Hdc | | exact Hev1 | exact Hev2];
              intros k Hk; apply Hag; rewrite assoc_find_join, dou_zone_for_join, orb_true_iff;
              right; apply Hc1; rewrite z_mem_union, Hk, orb_true_r; reflexivity);
            subst va2; congruence ]
        | split;
          [ intro Hj; rewrite assoc_find_join in Hj;
            destruct (assoc_find mp1 (id_to_loc id_q)) in Hj, Hne2; destruct (assoc_find mp2 (id_to_loc id_q)) in Hj; simpl in Hj; try contradiction; discriminate
          | intro Hag; exfalso;
            assert (Hv : va1 = va2) by (eapply clight_eval_expr_fm; [exact Ha | exact Hrel | exact Hdc | | exact Hev1 | exact Hev2];
              intros k Hk; apply Hag; rewrite assoc_find_join, dou_zone_for_join, orb_true_iff;
              left; apply Hc2; rewrite z_mem_union, Hk, orb_true_r; reflexivity);
            subst va2; congruence ] ]
      | apply clight_fm_rel_join_r;
        destruct (IHHexec1 afuel (z_union ctrl (deps_to_zone dc)) le1_0 le2_0 (FM_Map mp) leB leB' tB mB' outB) as [IH2 _];
        apply IH2; assumption ]
    end.
  - remember (wloop_iter (fun _ => false) ctrl (clight_expr_to_fps a)
                (fun c' cur => from_stmt_clean afuel (fun _ => false) c' (clight_to_fps_stmt body) cur)
                (S afuel) (FM_Map mp)) as res eqn:Hres.
    destruct res as [| | m_fix].
    + exfalso. eapply (wloop_iter_not_bottom (fun _ => false) ctrl (clight_expr_to_fps a)
                         (fun c' cur => from_stmt_clean afuel (fun _ => false) c' (clight_to_fps_stmt body) cur)
                         (S afuel) mp).
      * intros c' m0. apply from_stmt_clean_not_bottom.
      * symmetry. exact Hres.
    + exact I.
    + symmetry in Hres.
      destruct (wloop_inv afuel (fun _ => false) ctrl (clight_expr_to_fps a) (clight_to_fps_stmt body)
                  (S afuel) (FM_Map mp) m_fix Hres) as [Hle_init [dc [Hdc Hle_body]]].
      pose proof (clight_fm_rel_mono le1_0 le2_0 (FM_Map mp) (FM_Map m_fix) _ leB Hle_init Hrel) as Hrel_fix.
      match goal with Ha : clight_expr_ok a, Hbd : clight_stmt_ok body, Hst : out_break_or_return _ _ |- _ =>
        destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd Hexec1) as [[-> _] | [-> [-> [_ [_ [va1 [Hev1 Hb1]]]]]]];
        [ inversion Hst | ];
        inversion Hexec2; subst;
        [ match goal with Hg2 : ClightBigstep.exec_stmt _ _ _ leB _ (Ssequence _ _) _ _ _ _,
                          Hst2 : out_break_or_return _ _ |- _ =>
            destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd Hg2) as [[-> _] | [-> [-> _]]];
            [ inversion Hst2 | exact Hrel_fix ]
          end
        | match goal with Hskip2 : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _,
                          Hst2 : out_break_or_return _ _ |- _ =>
            inversion Hskip2; subst; inversion Hst2
          end
        | match goal with Hg2 : ClightBigstep.exec_stmt _ _ _ leB _ (Ssequence _ _) _ _ _ _,
                          Hnorm2 : out_normal_or_continue _ |- _ =>
            destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd Hg2) as [[_ [va2 [Hev2 [Hb2 _]]]] | [-> _]];
            [ | inversion Hnorm2 ];
            intro id_q;
            destruct (clight_while_single_dc _ _ _ _ _ _ _ _ _ _ Hexec2 afuel ctrl a body m_fix dc eq_refl Ha Hbd Hdc Hle_body id_q)
              as [Hl2 | [Hne2 Hc2]];
            [ rewrite Hl2; apply Hrel_fix
            | split; [intro Hc; contradiction | intro Hag; exfalso];
              assert (Hv : va1 = va2) by (eapply clight_eval_expr_fm; [exact Ha | exact Hrel_fix | exact Hdc | | exact Hev1 | exact Hev2];
                intros k Hk; apply Hag; apply Hc2, Hk);
              subst va2; congruence ]
          end ]
      end.
  - match goal with Hst : out_break_or_return _ _ |- _ => inversion Hexec1_2; subst; inversion Hst end.
  - remember (wloop_iter (fun _ => false) ctrl (clight_expr_to_fps a)
                (fun c' cur => from_stmt_clean afuel (fun _ => false) c' (clight_to_fps_stmt body) cur)
                (S afuel) (FM_Map mp)) as res eqn:Hres.
    destruct res as [| | m_fix].
    + exfalso. eapply (wloop_iter_not_bottom (fun _ => false) ctrl (clight_expr_to_fps a)
                         (fun c' cur => from_stmt_clean afuel (fun _ => false) c' (clight_to_fps_stmt body) cur)
                         (S afuel) mp).
      * intros c' m0. apply from_stmt_clean_not_bottom.
      * symmetry. exact Hres.
    + exact I.
    + symmetry in Hres.
      destruct (wloop_inv afuel (fun _ => false) ctrl (clight_expr_to_fps a) (clight_to_fps_stmt body)
                  (S afuel) (FM_Map mp) m_fix Hres) as [Hle_init [dc [Hdc Hle_body]]].
      pose proof (clight_fm_rel_mono le1_0 le2_0 (FM_Map mp) (FM_Map m_fix) _ leB Hle_init Hrel) as Hrel_fix.
      inversion Hexec1_2; subst.
      assert (Ha : clight_expr_ok a) by assumption.
      assert (Hbd : clight_stmt_ok body) by assumption.
      destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd Hexec1_1) as [[Hout1_n [va1 [Hev1 [Hb1 _]]]] | [-> _]].
      2:{ match goal with Hn : out_normal_or_continue Out_break |- _ => inversion Hn end. }
      inversion Hexec2; subst.
      * match goal with Hg2 : ClightBigstep.exec_stmt _ _ _ leB _ (Ssequence _ _) _ _ _ _,
                        Hst2 : out_break_or_return _ _ |- _ =>
          destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd Hg2) as [[-> _] | [-> [-> [_ [_ [va2 [Hev2 Hb2]]]]]]];
          [ inversion Hst2 | ]
        end.
        match type of Hexec1_1 with ClightBigstep.exec_stmt _ _ _ ?le_s _ _ ?t_a _ _ _ =>
          match type of Hexec1_3 with ClightBigstep.exec_stmt _ _ _ _ _ _ ?t_c ?le_f ?m_f ?out_f =>
            assert (He1_full : ClightBigstep.exec_stmt fe ge e le_s m
                                 (Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip)
                                 (t_a ** E0 ** t_c) le_f m_f out_f) by
              (eapply exec_Sloop_loop; [exact Hexec1_1 | assumption | apply exec_Sskip | exact Hexec1_3])
          end
        end.
        intro id_q.
        destruct (clight_while_single_dc _ _ _ _ _ _ _ _ _ _ He1_full afuel ctrl a body m_fix dc eq_refl Ha Hbd Hdc Hle_body id_q)
          as [Hl1 | [Hne1 Hc1']].
        -- rewrite Hl1. apply Hrel_fix.
        -- split; [intro Hc; contradiction | intro Hag; exfalso].
           match goal with Hev2 : Clight.eval_expr _ _ leB _ a ?va2, Hb2 : Cop.bool_val ?va2 _ _ = Some false |- _ =>
             assert (Hv : va1 = va2) by (eapply clight_eval_expr_fm; [exact Ha | exact Hrel_fix | exact Hdc | | exact Hev1 | exact Hev2];
               intros k Hk; apply Hag; apply Hc1', Hk);
             subst va2; congruence
           end.
      * match goal with Hskip2 : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _,
                        Hst2 : out_break_or_return _ _ |- _ =>
          inversion Hskip2; subst; inversion Hst2
        end.
      * match goal with Hskip2 : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _ |- _ => inversion Hskip2; subst end.
        match goal with Hg2 : ClightBigstep.exec_stmt _ _ _ leB _ (Ssequence _ _) _ ?le2m _ ?out2a,
                        Hnorm2 : out_normal_or_continue ?out2a,
                        Hrest2 : ClightBigstep.exec_stmt _ _ _ ?le2m _ (Sloop _ _) ?t2c leB' mB' outB |- _ =>
          rename Hg2 into Hguard2; rename Hnorm2 into Hn2; rename Hrest2 into Hloop2
        end.
        destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd Hguard2) as [[Hout2_n _] | [-> _]];
          [ | inversion Hn2 ].
        destruct (clight_exec_class_inv _ _ _ _ _ _ _ _ _ _ (or_intror (or_introl (ex_intro _ a (ex_intro _ body (conj eq_refl (conj Ha Hbd)))))) Hexec1_1) as [-> [-> _]].
        destruct (clight_exec_class_inv _ _ _ _ _ _ _ _ _ _ (or_intror (or_introl (ex_intro _ a (ex_intro _ body (conj eq_refl (conj Ha Hbd)))))) Hguard2) as [-> [-> _]].
        match type of Hguard2 with ClightBigstep.exec_stmt _ _ _ _ _ _ _ ?le2m _ ?out2a =>
          destruct (IHHexec1_1 afuel (z_union ctrl (deps_to_zone dc)) le1_0 le2_0 (FM_Map m_fix) leB le2m E0 m out2a) as [_ IHbd]
        end.
        match type of Hexec1_1 with ClightBigstep.exec_stmt _ _ _ _ _ _ _ ?le1m _ _ =>
          match type of Hguard2 with ClightBigstep.exec_stmt _ _ _ _ _ _ _ ?le2m _ _ =>
            assert (Hrel_u : clight_fm_rel le1_0 le2_0 (FM_Map m_fix) le1m le2m) by (
              eapply clight_fm_rel_mono; [exact Hle_body |];
              eapply IHbd; [reflexivity | reflexivity | exact Hout2_n | exact Ha | exact Hbd | exact Hrel_fix | exact Hguard2])
          end
        end.
        destruct (from_stmt_clean afuel (fun _ => false) (z_union ctrl (deps_to_zone dc)) (clight_to_fps_stmt body) (FM_Map m_fix))
          as [| | m_step] eqn:Hstep;
          [ exfalso; eapply from_stmt_clean_not_bottom; exact Hstep
          | simpl in Hle_body; discriminate | ].
        assert (Hfix_self : from_stmt_clean afuel (fun _ => false) ctrl
                              (clight_to_fps_stmt (Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip))
                              (FM_Map m_fix) = FM_Map m_fix).
        { cbn [clight_to_fps_stmt from_stmt_clean wloop_iter]. rewrite Hdc, Hstep.
          assert (Hjl : fm_le_sound (fm_join (FM_Map m_fix) (FM_Map m_step)) (FM_Map m_fix) = true).
          { simpl (fm_join _ _). simpl (fm_le_sound _ _). rewrite forallb_forall. intros y _.
            rewrite assoc_find_join. apply dou_le_join_lub. apply fm_le_sound_pointwise. exact Hle_body. }
          rewrite Hjl. reflexivity. }
        match type of Hloop2 with ClightBigstep.exec_stmt _ _ _ ?le2m _ _ ?t2c _ _ _ =>
          destruct (IHHexec1_3 afuel ctrl le1_0 le2_0 (FM_Map m_fix) le2m leB' t2c mB' outB) as [IHrest _]
        end.
        rewrite <- Hfix_self. apply IHrest; assumption.
Qed.

Theorem compcert_from_noninterference :
  forall fe ge e m s afuel mp le1 le2 le1' le2' t1 t2 m1' m2' out1 out2,
    clight_stmt_ok s ->
    clight_from_analyze afuel s = FM_Map mp ->
    ClightBigstep.exec_stmt fe ge e le1 m s t1 le1' m1' out1 ->
    ClightBigstep.exec_stmt fe ge e le2 m s t2 le2' m2' out2 ->
    forall out_id,
      le_agree_on (fm_dep_zone (fun _ => false) mp (id_to_loc out_id)) le1 le2 ->
      le1' ! out_id = le2' ! out_id.
Proof.
  intros fe ge e m s afuel mp le1 le2 le1' le2' t1 t2 m1' m2' out1 out2
    Hok Hfm He1 He2 out_id Hag.
  destruct (compcert_from_noninterference_aux _ _ _ _ _ _ _ _ _ _ He1 afuel z_empty le1 le2 fm_empty le2 le2' t2 m2' out2) as [Hmain _].
  pose proof (Hmain Hok (clight_fm_rel_empty le1 le2) He2) as Hrel.
  unfold clight_from_analyze in Hfm. rewrite Hfm in Hrel.
  destruct (Hrel out_id) as [_ Hout]. apply Hout. exact Hag.
Qed.

Lemma clight_disjoint_writes_aux :
  forall fe ge e m s t le le' m' out,
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    forall crit,
      ((clight_stmt_ok s /\ z_intersects (clight_stmt_may_write s) crit = false) ->
       le_agree_on crit le le') /\
      (forall a body,
         s = Ssequence (Sifthenelse a Clight.Sskip Sbreak) body ->
         clight_expr_ok a -> clight_stmt_ok body ->
         z_intersects (clight_stmt_may_write body) crit = false ->
         le_agree_on crit le le').
Proof.
  intros fe ge e m s t le le' m' out Hexec.
  induction Hexec; intros crit; split;
  try (intros [Hok Hdisj]; inversion Hok; subst; unfold clight_stmt_may_write in *; simpl in Hdisj; try apply le_agree_on_refl);
  try (intros a0 bd0 Heq _ _ _; discriminate).
  - intros k Hk. rewrite orb_false_r in Hdisj.
    destruct (Pos.eq_dec k id) as [-> | Hne]; [rewrite Hk in Hdisj; discriminate | rewrite PTree.gso by exact Hne; reflexivity].
  - apply z_intersects_union_false in Hdisj. destruct Hdisj as [Hd1 Hd2].
    destruct (IHHexec1 crit) as [IH1 _]. destruct (IHHexec2 crit) as [IH2 _].
    eapply le_agree_on_trans; [apply IH1; auto | apply IH2; auto].
  - intros a0 bd0 Heq Ha0 Hbd0 Hdisj. injection Heq as -> ->.
    inversion Hexec1; subst.
    match goal with b : bool, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
      destruct b; [inversion Hbr; subst | inversion Hbr; subst; discriminate]
    end.
    destruct (IHHexec2 crit) as [IH2 _]. apply IH2; auto.
  - match goal with Hs1 : clight_stmt_ok s1 |- _ =>
      destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hs1 Hexec) as [_ [_ Hn]]; contradiction
    end.
  - intros a0 bd0 Heq Ha0 Hbd0 Hdisj. injection Heq as -> ->.
    inversion Hexec; subst.
    match goal with b : bool, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if _ then _ else _) _ _ _ _ |- _ =>
      destruct b; [inversion Hbr; subst; contradiction | inversion Hbr; subst]
    end.
    apply le_agree_on_refl.
  - apply z_intersects_union_false in Hdisj. destruct Hdisj as [Hd1 Hd2].
    destruct (IHHexec crit) as [IH _].
    destruct b; [apply IH; auto | apply IH; auto].
  - match goal with Ha : clight_expr_ok ?a, Hbd : clight_stmt_ok ?body |- _ =>
      destruct (IHHexec crit) as [_ IH]; apply (IH a body eq_refl Ha Hbd Hdisj)
    end.
  - match goal with Hst : out_break_or_return _ _ |- _ => inversion Hexec2; subst; inversion Hst end.
  - inversion Hexec2; subst.
    match goal with Ha : clight_expr_ok ?a, Hbd : clight_stmt_ok ?body |- _ =>
      destruct (IHHexec1 crit) as [_ IH1]; destruct (IHHexec3 crit) as [IH3 _];
      eapply le_agree_on_trans; [apply (IH1 a body eq_refl Ha Hbd Hdisj) | apply IH3; auto]
    end.
Qed.

Lemma clight_exec_agree_reads :
  forall fe ge e m s t1 le1 le1' m1' out1,
    ClightBigstep.exec_stmt fe ge e le1 m s t1 le1' m1' out1 ->
    forall z le2,
      ((clight_stmt_ok s /\
        le_agree_on (z_union z (stmt_all_reads (clight_to_fps_stmt s))) le1 le2) ->
       exists le2', ClightBigstep.exec_stmt fe ge e le2 m s E0 le2' m Out_normal /\
                    le_agree_on (z_union z (stmt_all_reads (clight_to_fps_stmt s))) le1' le2') /\
      (forall a body,
         s = Ssequence (Sifthenelse a Clight.Sskip Sbreak) body ->
         clight_expr_ok a -> clight_stmt_ok body ->
         le_agree_on (z_union z (z_union (clight_expr_deps a) (stmt_all_reads (clight_to_fps_stmt body)))) le1 le2 ->
         exists le2', ClightBigstep.exec_stmt fe ge e le2 m s E0 le2' m out1 /\
                      le_agree_on (z_union z (z_union (clight_expr_deps a) (stmt_all_reads (clight_to_fps_stmt body)))) le1' le2').
Proof.
  intros fe ge e m s t1 le1 le1' m1' out1 Hexec1.
  induction Hexec1; intros z leB; split;
  try (intros [Hok Hag]; inversion Hok; subst; simpl in Hag);
  try (intros a0 bd0 Heq _ _ _; discriminate).
  - exists leB. split; [apply exec_Sskip | exact Hag].
  - assert (Hev2 : Clight.eval_expr ge e leB m a v).
    { match goal with Ha : clight_expr_ok a, Hev : Clight.eval_expr _ _ _ _ a v |- _ =>
        eapply clight_eval_expr_agree; [exact Ha | | exact Hev]
      end.
      eapply le_agree_on_subset; [apply z_subset_union_r | exact Hag]. }
    exists (PTree.set id v leB). split; [constructor; exact Hev2 |].
    intros k Hk. destruct (Pos.eq_dec k id) as [-> | Hne]; [rewrite !PTree.gss; reflexivity | rewrite !PTree.gso by exact Hne; apply Hag, Hk].
  - assert (Hok1 : clight_stmt_ok s1) by assumption.
    assert (Hok2 : clight_stmt_ok s2) by assumption.
    destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hok1 Hexec1_1) as [-> [-> _]].
    destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hok2 Hexec1_2) as [-> [-> _]].
    assert (Hsub1 : z_subset (z_union (z_union z (stmt_all_reads (clight_to_fps_stmt s2))) (stmt_all_reads (clight_to_fps_stmt s1)))
                             (z_union z (z_union (stmt_all_reads (clight_to_fps_stmt s1)) (stmt_all_reads (clight_to_fps_stmt s2)))) = true) by
      (rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, !orb_true_iff in *; tauto).
    destruct (IHHexec1_1 (z_union z (stmt_all_reads (clight_to_fps_stmt s2))) leB) as [IH1 _].
    destruct (IH1 (conj Hok1 (le_agree_on_subset _ _ _ _ Hsub1 Hag))) as [le2_mid [Hm2 Hagm]].
    assert (Hsub2 : z_subset (z_union (z_union z (stmt_all_reads (clight_to_fps_stmt s1))) (stmt_all_reads (clight_to_fps_stmt s2)))
                             (z_union (z_union z (stmt_all_reads (clight_to_fps_stmt s2))) (stmt_all_reads (clight_to_fps_stmt s1))) = true) by
      (rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, !orb_true_iff in *; tauto).
    destruct (IHHexec1_2 (z_union z (stmt_all_reads (clight_to_fps_stmt s1))) le2_mid) as [IH2 _].
    destruct (IH2 (conj Hok2 (le_agree_on_subset _ _ _ _ Hsub2 Hagm))) as [le2' [Hf2 Hagf]].
    exists le2'. split; [change E0 with (E0 ** E0); eapply exec_Sseq_1; [exact Hm2 | exact Hf2] |].
    eapply le_agree_on_subset; [| exact Hagf].
    simpl (clight_to_fps_stmt _). simpl (stmt_all_reads _).
    rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, !orb_true_iff in *; tauto.
  - intros a0 bd0 Heq Ha0 Hbd0 Hag. injection Heq as -> ->.
    inversion Hexec1_1; subst.
    match goal with bv : bool, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if ?bv0 then _ else _) _ _ _ _,
                    Hev1 : Clight.eval_expr _ _ _ _ a0 ?va1, Hb1 : Cop.bool_val ?va1 _ _ = Some ?bv0 |- _ =>
      destruct bv0; [inversion Hbr; subst | inversion Hbr; subst; discriminate];
      rename Hev1 into Hev_g; rename Hb1 into Hb_g
    end.
    destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hbd0 Hexec1_2) as [-> [-> ->]].
    match type of Hev_g with Clight.eval_expr _ _ _ ?m0 _ ?va1 =>
      assert (Hev2 : Clight.eval_expr ge e leB m0 a0 va1) by (
        eapply clight_eval_expr_agree; [exact Ha0 | | exact Hev_g];
        eapply le_agree_on_subset; [| exact Hag];
        rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, Hk, orb_true_r; reflexivity)
    end.
    assert (Hsub : z_subset (z_union (z_union z (clight_expr_deps a0)) (stmt_all_reads (clight_to_fps_stmt bd0)))
                            (z_union z (z_union (clight_expr_deps a0) (stmt_all_reads (clight_to_fps_stmt bd0)))) = true).
    { rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, !orb_true_iff in *; tauto. }
    destruct (IHHexec1_2 (z_union z (clight_expr_deps a0)) leB) as [IH2 _].
    destruct (IH2 (conj Hbd0 (le_agree_on_subset _ _ _ _ Hsub Hag))) as [le2' [Hbd2 Hag']].
    exists le2'. split.
    + change E0 with (E0 ** E0). eapply exec_Sseq_1; [eapply exec_Sifthenelse; [exact Hev2 | exact Hb_g | apply exec_Sskip] | exact Hbd2].
    + eapply le_agree_on_subset; [| exact Hag'].
      rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, !orb_true_iff in *; tauto.
  - match goal with Hs1 : clight_stmt_ok s1 |- _ =>
      destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hs1 Hexec1) as [_ [_ Hn]]; contradiction
    end.
  - intros a0 bd0 Heq Ha0 Hbd0 Hag. injection Heq as -> ->.
    inversion Hexec1; subst.
    match goal with bv : bool, Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if ?bv0 then _ else _) _ _ _ _,
                    Hev1 : Clight.eval_expr _ _ _ _ a0 ?va1, Hb1 : Cop.bool_val ?va1 _ _ = Some ?bv0 |- _ =>
      destruct bv0; [inversion Hbr; subst; contradiction | inversion Hbr; subst];
      rename Hev1 into Hev_g; rename Hb1 into Hb_g
    end.
    match type of Hev_g with Clight.eval_expr _ _ _ ?m0 _ ?va1 =>
      assert (Hev2 : Clight.eval_expr ge e leB m0 a0 va1) by (
        eapply clight_eval_expr_agree; [exact Ha0 | | exact Hev_g];
        eapply le_agree_on_subset; [| exact Hag];
        rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, Hk, orb_true_r; reflexivity)
    end.
    exists leB. split; [| exact Hag].
    eapply exec_Sseq_2; [eapply exec_Sifthenelse; [exact Hev2 | exact Hb_g | apply exec_Sbreak] | discriminate].
  - match goal with Ha : clight_expr_ok a, Hs1 : clight_stmt_ok s1, Hs2 : clight_stmt_ok s2,
                    Hev1 : Clight.eval_expr _ _ _ _ a ?va1, Hb1 : Cop.bool_val ?va1 _ _ = Some b |- _ =>
      assert (Hev2 : Clight.eval_expr ge e leB m a va1) by (
        eapply clight_eval_expr_agree; [exact Ha | | exact Hev1];
        eapply le_agree_on_subset; [| exact Hag];
        unfold clight_expr_deps;
        rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, Hk, orb_true_r; reflexivity);
      destruct b;
      [ assert (Hsub : z_subset (z_union (z_union z (z_union (clight_expr_deps a) (stmt_all_reads (clight_to_fps_stmt s2)))) (stmt_all_reads (clight_to_fps_stmt s1)))
                                (z_union z (z_union (expr_all_deps (clight_expr_to_fps a)) (z_union (stmt_all_reads (clight_to_fps_stmt s1)) (stmt_all_reads (clight_to_fps_stmt s2))))) = true) by
          (unfold clight_expr_deps; rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, !orb_true_iff in *; tauto);
        destruct (IHHexec1 (z_union z (z_union (clight_expr_deps a) (stmt_all_reads (clight_to_fps_stmt s2)))) leB) as [IH1 _];
        destruct (IH1 (conj Hs1 (le_agree_on_subset _ _ _ _ Hsub Hag))) as [le2' [Hs2' Hag']];
        exists le2'; split; [eapply exec_Sifthenelse; [exact Hev2 | exact Hb1 | exact Hs2'] |];
        eapply le_agree_on_subset; [| exact Hag'];
        simpl (clight_to_fps_stmt _); simpl (stmt_all_reads _); unfold clight_expr_deps;
        rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, !orb_true_iff in *; tauto
      | assert (Hsub : z_subset (z_union (z_union z (z_union (clight_expr_deps a) (stmt_all_reads (clight_to_fps_stmt s1)))) (stmt_all_reads (clight_to_fps_stmt s2)))
                                (z_union z (z_union (expr_all_deps (clight_expr_to_fps a)) (z_union (stmt_all_reads (clight_to_fps_stmt s1)) (stmt_all_reads (clight_to_fps_stmt s2))))) = true) by
          (unfold clight_expr_deps; rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, !orb_true_iff in *; tauto);
        destruct (IHHexec1 (z_union z (z_union (clight_expr_deps a) (stmt_all_reads (clight_to_fps_stmt s1)))) leB) as [IH2 _];
        destruct (IH2 (conj Hs2 (le_agree_on_subset _ _ _ _ Hsub Hag))) as [le2' [Hs2' Hag']];
        exists le2'; split; [eapply exec_Sifthenelse; [exact Hev2 | exact Hb1 | exact Hs2'] |];
        eapply le_agree_on_subset; [| exact Hag'];
        simpl (clight_to_fps_stmt _); simpl (stmt_all_reads _); unfold clight_expr_deps;
        rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, !orb_true_iff in *; tauto ]
    end.
  - match goal with Ha : clight_expr_ok ?a, Hbd : clight_stmt_ok ?body, Hst : out_break_or_return _ _ |- _ =>
      destruct (IHHexec1 z leB) as [_ IH];
      destruct (IH a body eq_refl Ha Hbd Hag) as [le2' [Hg2 Hag']];
      destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd Hexec1) as [[-> _] | [-> _]];
      [ inversion Hst | exists le2'; split; [eapply exec_Sloop_stop1; [exact Hg2 | constructor] | exact Hag'] ]
    end.
  - match goal with Hst : out_break_or_return _ _ |- _ => inversion Hexec1_2; subst; inversion Hst end.
  - inversion Hexec1_2; subst.
    assert (Ha : clight_expr_ok a) by assumption.
    assert (Hbd : clight_stmt_ok body) by assumption.
    destruct (exec_loop_guard_inv _ _ _ _ _ _ _ _ _ _ _ Hbd Hexec1_1) as [[Hout1 _] | [Hout1 _]].
    2:{ subst. match goal with Hn : out_normal_or_continue Out_break |- _ => inversion Hn end. }
    subst.
    destruct (clight_exec_class_inv _ _ _ _ _ _ _ _ _ _ (or_intror (or_introl (ex_intro _ a (ex_intro _ body (conj eq_refl (conj Ha Hbd)))))) Hexec1_1) as [-> [-> _]].
    destruct (IHHexec1_1 z leB) as [_ IH1].
    destruct (IH1 a body eq_refl Ha Hbd Hag) as [le2_mid [Hg2 Hagm]].
    destruct (IHHexec1_3 z le2_mid) as [IH3 _].
    destruct (IH3 (conj Hok Hagm)) as [le2' [Hrest2 Hag']].
    exists le2'. split; [| exact Hag'].
    change E0 with (E0 ** E0 ** E0).
    eapply exec_Sloop_loop; [exact Hg2 | constructor | apply exec_Sskip | exact Hrest2].
Qed.

Theorem compcert_slice_preserves_exec :
  forall fe ge e m s t1 le1 le1' m1' out1 crit le2,
    clight_stmt_ok s ->
    le_agree_on (clight_needed_vars s crit) le1 le2 ->
    ClightBigstep.exec_stmt fe ge e le1 m s t1 le1' m1' out1 ->
    exists le2',
      ClightBigstep.exec_stmt fe ge e le2 m (clight_slice_stmt s crit) E0 le2' m Out_normal /\
      le_agree_on crit le1' le2'.
Proof.
  intros fe ge e m s t1 le1 le1' m1' out1 crit le2 Hok Hag Hexec1.
  revert crit le2 Hok Hag.
  induction Hexec1; intros crit leB Hok Hag; inversion Hok; subst;
  unfold clight_needed_vars in Hag; simpl in Hag |- *.
  - exists leB. split; [apply exec_Sskip | exact Hag].
  - destruct (z_mem (id_to_loc id) crit) eqn:Hid.
    + assert (Hev2 : Clight.eval_expr ge e leB m a v).
      { match goal with Ha : clight_expr_ok a, Hev : Clight.eval_expr _ _ _ _ a v |- _ =>
          eapply clight_eval_expr_agree; [exact Ha | | exact Hev]
        end.
        eapply le_agree_on_subset; [apply z_subset_union_r | exact Hag]. }
      exists (PTree.set id v leB). split; [constructor; exact Hev2 |].
      intros k Hk. destruct (Pos.eq_dec k id) as [-> | Hne].
      * rewrite !PTree.gss. reflexivity.
      * rewrite !PTree.gso by exact Hne. apply Hag.
        rewrite z_mem_union, orb_true_iff. left.
        rewrite z_mem_diff, Hk. simpl.
        rewrite (proj2 (Pos.eqb_neq k id) Hne). reflexivity.
    + exists leB. split; [apply exec_Sskip |].
      intros k Hk. destruct (Pos.eq_dec k id) as [-> | Hne].
      * rewrite Hk in Hid. discriminate.
      * rewrite PTree.gso by exact Hne. apply Hag, Hk.
  - match goal with Hs1 : clight_stmt_ok s1, Hs2 : clight_stmt_ok s2 |- _ =>
      destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hs1 Hexec1_1) as [-> [-> _]];
      destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hs2 Hexec1_2) as [-> [-> _]];
      destruct (IHHexec1_1 (clight_needed_vars s2 crit) leB Hs1 Hag) as [le2_mid [Hs1' Hagm]];
      destruct (IHHexec1_2 crit le2_mid Hs2 Hagm) as [le2' [Hs2' Hagf]];
      exists le2'; split; [change E0 with (E0 ** E0); eapply exec_Sseq_1; [exact Hs1' | exact Hs2'] | exact Hagf]
    end.
  - match goal with Hs1 : clight_stmt_ok s1 |- _ =>
      destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hs1 Hexec1) as [_ [_ Hn]]; contradiction
    end.
  - unfold clight_stmt_may_write. simpl.
    destruct (z_intersects (z_union (stmt_may_write (clight_to_fps_stmt s1))
                                    (stmt_may_write (clight_to_fps_stmt s2))) crit) eqn:Hint.
    + match goal with Ha : clight_expr_ok a, Hs1 : clight_stmt_ok s1, Hs2 : clight_stmt_ok s2,
                      Hev1 : Clight.eval_expr _ _ _ _ a ?va1, Hb1 : Cop.bool_val ?va1 _ _ = Some b |- _ =>
        assert (Hev2 : Clight.eval_expr ge e leB m a va1) by (
          eapply clight_eval_expr_agree; [exact Ha | | exact Hev1];
          eapply le_agree_on_subset; [unfold clight_expr_deps; apply z_subset_union_l | exact Hag]);
        destruct b;
        [ destruct (IHHexec1 crit leB Hs1) as [le2' [Hs1' Hag']];
          [ eapply le_agree_on_subset; [| exact Hag];
            unfold clight_needed_vars; rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, Hk, orb_true_r; reflexivity
          | exists le2'; split; [eapply exec_Sifthenelse; [exact Hev2 | exact Hb1 | exact Hs1'] | exact Hag'] ]
        | destruct (IHHexec1 crit leB Hs2) as [le2' [Hs2' Hag']];
          [ eapply le_agree_on_subset; [| exact Hag];
            unfold clight_needed_vars; rewrite z_subset_spec; intros k Hk; rewrite !z_mem_union, Hk, !orb_true_r; reflexivity
          | exists le2'; split; [eapply exec_Sifthenelse; [exact Hev2 | exact Hb1 | exact Hs2'] | exact Hag'] ] ]
      end.
    + exists leB. split; [apply exec_Sskip |].
      assert (Hfull : ClightBigstep.exec_stmt fe ge e le m (Sifthenelse a s1 s2) t le' m' out).
      { eapply exec_Sifthenelse; eassumption. }
      destruct (clight_disjoint_writes_aux _ _ _ _ _ _ _ _ _ _ Hfull crit) as [Hdw _].
      eapply le_agree_on_trans; [apply le_agree_on_sym; apply Hdw; split; [exact Hok | exact Hint] | exact Hag].
  - unfold clight_stmt_may_write.
    destruct (z_intersects (stmt_may_write (clight_to_fps_stmt body)) crit) eqn:Hint.
    + assert (Hfull : ClightBigstep.exec_stmt fe ge e le m
                        (Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip) t le' m' out).
      { eapply exec_Sloop_stop1; eassumption. }
      destruct (clight_exec_agree_reads _ _ _ _ _ _ _ _ _ _ Hfull crit leB) as [Hr _].
      destruct (Hr (conj Hok Hag)) as [le2' [Hsl Hag']].
      exists le2'. split; [exact Hsl | eapply le_agree_on_subset; [apply z_subset_union_l | exact Hag']].
    + exists leB. split; [apply exec_Sskip |].
      assert (Hfull : ClightBigstep.exec_stmt fe ge e le m
                        (Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip) t le' m' out).
      { eapply exec_Sloop_stop1; eassumption. }
      destruct (clight_disjoint_writes_aux _ _ _ _ _ _ _ _ _ _ Hfull crit) as [Hdw _].
      eapply le_agree_on_trans; [apply le_agree_on_sym; apply Hdw; split; [exact Hok | exact Hint] | exact Hag].
  - match goal with Hst : out_break_or_return _ _ |- _ => inversion Hexec1_2; subst; inversion Hst end.
  - unfold clight_stmt_may_write.
    destruct (z_intersects (stmt_may_write (clight_to_fps_stmt body)) crit) eqn:Hint.
    + assert (Hfull : ClightBigstep.exec_stmt fe ge e le m
                        (Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip)
                        (t1 ** t2 ** t3) le3 m3 out).
      { eapply exec_Sloop_loop; eassumption. }
      destruct (clight_exec_agree_reads _ _ _ _ _ _ _ _ _ _ Hfull crit leB) as [Hr _].
      destruct (Hr (conj Hok Hag)) as [le2' [Hsl Hag']].
      exists le2'. split; [exact Hsl | eapply le_agree_on_subset; [apply z_subset_union_l | exact Hag']].
    + exists leB. split; [apply exec_Sskip |].
      assert (Hfull : ClightBigstep.exec_stmt fe ge e le m
                        (Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip)
                        (t1 ** t2 ** t3) le3 m3 out).
      { eapply exec_Sloop_loop; eassumption. }
      destruct (clight_disjoint_writes_aux _ _ _ _ _ _ _ _ _ _ Hfull crit) as [Hdw _].
      eapply le_agree_on_trans; [apply le_agree_on_sym; apply Hdw; split; [exact Hok | exact Hint] | exact Hag].
Qed.

Theorem compcert_impact_sound :
  forall fe ge e m s afuel mp le1 le2 le1' le2' t1 t2 m1' m2' out1 out2 src_mut candidates out_id,
    clight_stmt_ok s ->
    clight_from_analyze afuel s = FM_Map mp ->
    ClightBigstep.exec_stmt fe ge e le1 m s t1 le1' m1' out1 ->
    ClightBigstep.exec_stmt fe ge e le2 m s t2 le2' m2' out2 ->
    (forall id, z_mem (id_to_loc id) src_mut = false -> le1 ! id = le2 ! id) ->
    In (id_to_loc out_id) candidates ->
    le1' ! out_id <> le2' ! out_id ->
    In (id_to_loc out_id) (impact_outputs (fun _ => false) mp src_mut candidates).
Proof.
  intros fe ge e m s afuel mp le1 le2 le1' le2' t1 t2 m1' m2' out1 out2 src_mut candidates out_id
    Hok Hfm He1 He2 Hmut Hin Hdiff.
  unfold impact_outputs. rewrite filter_In. split; [exact Hin |].
  destruct (z_intersects (fm_dep_zone (fun _ => false) mp (id_to_loc out_id)) src_mut) eqn:Hint; [reflexivity |].
  exfalso. apply Hdiff.
  eapply (compcert_from_noninterference fe ge e m s afuel mp le1 le2 le1' le2' t1 t2 m1' m2' out1 out2
            Hok Hfm He1 He2 out_id).
  intros id Hid. apply Hmut.
  destruct (z_mem (id_to_loc id) src_mut) eqn:Hm; [| reflexivity].
  assert (Hc : z_intersects (fm_dep_zone (fun _ => false) mp (id_to_loc out_id)) src_mut = true).
  { rewrite z_intersects_spec. exists (id_to_loc id). split; assumption. }
  rewrite Hc in Hint. discriminate.
Qed.

Theorem compcert_mem_store_disjoint_load :
  forall chunk1 chunk2 m m' b1 ofs1 b2 ofs2 v,
    Mem.store chunk1 m b1 ofs1 v = Some m' ->
    (b1 <> b2 \/ ofs1 + size_chunk chunk1 <= ofs2 \/ ofs2 + size_chunk chunk2 <= ofs1) ->
    Mem.load chunk2 m' b2 ofs2 = Mem.load chunk2 m b2 ofs2.
Proof.
  intros chunk1 chunk2 m m' b1 ofs1 b2 ofs2 v Hstore Hsep.
  eapply Mem.load_store_other; [exact Hstore |].
  destruct Hsep as [Hb | [H1 | H2]]; [left; exact (not_eq_sym Hb) | right; right; exact H1 | right; left; exact H2].
Qed.
