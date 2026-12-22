(** * CilClightNormalize: Verified AST normalizers for CIL and CompCert Clight.

    Replaces all unverified OCaml structural normalizers previously in
    `cil_clight_validator.ml`:
      1. `norm_reassoc_cil` / `norm_reassoc_clight` (right-associating `Seq`,
         eliding redundant `Skip`, and dropping dead statements after `Return`),
      2. `norm_strip_trailing_void_return` (eliding final `return;` in `void`),
      3. `norm_inline_retres_cil` (inlining Frama-C's `__retres = e; return __retres;`),
      4. `norm_flip_neg_break_clight` (`if (!c) break; else {}` -> `if (c) {} else break;`),
      5. `norm_loops_clight` (folding `Sloop b inc` -> `Sloop (Sseq b inc) Sskip`
         guarded by decidable `stmt_has_continue b = false && stmt_has_continue inc = false`).

    Every normalizer is pure, extractable (zero Rdefinitions/Classical in
    extracted OCaml), and proved semantically sound directly against upstream
    CompCert 3.18 `ClightBigstep.exec_stmt` with 0 Admitted and 0 custom axioms. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Maps.
From compcert.common Require Import Values Memory Events AST.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit CilClightPostInc.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Pure, extractable AST normalizers                                      *)
(* ========================================================================= *)

Fixpoint cil_seq_append (s1 s2 : cil_stmt) : cil_stmt :=
  match s1 with
  | CSSkip => s2
  | CSLabel l CSSkip => CSLabel l s2
  | CSSeq a b => cil_seq_append a (cil_seq_append b s2)
  | _ =>
      match s2 with
      | CSSkip => s1
      | _ => CSSeq s1 s2
      end
  end.

Fixpoint norm_reassoc_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSkip => CSSkip
  | CSSeq a b => cil_seq_append (norm_reassoc_cil a) (norm_reassoc_cil b)
  | CSIf c t e => CSIf c (norm_reassoc_cil t) (norm_reassoc_cil e)
  | CSLoop b inc => CSLoop (norm_reassoc_cil b) (norm_reassoc_cil inc)
  | CSSwitch e cs =>
      CSSwitch e
        ((fix norm_cs l :=
            match l with
            | nil => nil
            | (k, b) :: tl => (k, norm_reassoc_cil b) :: norm_cs tl
            end) cs)
  | CSLabel l b => CSLabel l (norm_reassoc_cil b)
  | other => other
  end.

Fixpoint clight_has_label (s : clight_stmt) : bool := match s with | KSLabel _ _ => true | KSSeq a b | KSIf _ a b | KSLoop a b => clight_has_label a || clight_has_label b
  | KSSwitch _ cs => (fix go l := match l with nil => false | (_, b) :: tl => clight_has_label b || go tl end) cs | _ => false end.

Fixpoint clight_seq_append (s1 s2 : clight_stmt) : clight_stmt :=
  match s1 with
  | KSSkip => s2
  | KSReturn r => if clight_has_label s2 then KSSeq (KSReturn r) s2 else KSReturn r
  | KSLabel l KSSkip => KSLabel l s2
  | KSSeq a b => clight_seq_append a (clight_seq_append b s2)
  | _ =>
      match s2 with
      | KSSkip => s1
      | _ => KSSeq s1 s2
      end
  end.

Fixpoint norm_reassoc_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSkip => KSSkip
  | KSSeq a b => clight_seq_append (norm_reassoc_clight a) (norm_reassoc_clight b)
  | KSIf c t e => KSIf c (norm_reassoc_clight t) (norm_reassoc_clight e)
  | KSLoop b inc => KSLoop (norm_reassoc_clight b) (norm_reassoc_clight inc)
  | KSSwitch e cs =>
      KSSwitch e
        ((fix norm_cs l :=
            match l with
            | nil => nil
            | (k, b) :: tl => (k, norm_reassoc_clight b) :: norm_cs tl
            end) cs)
  | KSLabel l b => KSLabel l (norm_reassoc_clight b)
  | other => other
  end.

Fixpoint drop_trailing_void_ret (s : cil_stmt) : cil_stmt :=
  match s with
  | CSReturn None => CSSkip
  | CSSeq a b =>
      match drop_trailing_void_ret b with
      | CSSkip => a
      | b' => CSSeq a b'
      end
  | _ => s
  end.

Definition norm_strip_trailing_void_return (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  match ret_ty with
  | BTvoid => drop_trailing_void_ret s
  | _ => s
  end.

Fixpoint drop_trailing_void_ret_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSReturn None => KSSkip
  | KSSeq a b =>
      match drop_trailing_void_ret_clight b with
      | KSSkip => a
      | b' => KSSeq a b'
      end
  | _ => s
  end.

Definition norm_strip_trailing_void_return_clight (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  match ret_ty with
  | BTvoid => drop_trailing_void_ret_clight s
  | _ => s
  end.

Definition retres_id_match (retres_id : option Z) (tid : Z) : bool :=
  match retres_id with
  | None => true
  | Some rid => Z.eqb tid rid
  end.

Fixpoint norm_inline_retres_cil (retres_id : option Z) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq a b =>
      match a, b with
      | CSSetTemp t1 e, CSReturn (Some (CETemp t2 ty2)) =>
          if retres_id_match retres_id t1 && Z.eqb t1 t2 &&
             btype_eqb (cil_typeof e) ty2 && negb (btype_volatile ty2) then
            CSReturn (Some e)
          else
            CSSeq (CSSetTemp t1 e) (CSReturn (Some (CETemp t2 ty2)))
      | CSSetTemp t1 e, CSSeq (CSReturn (Some (CETemp t2 ty2))) rest =>
          if retres_id_match retres_id t1 && Z.eqb t1 t2 &&
             btype_eqb (cil_typeof e) ty2 && negb (btype_volatile ty2) then
            CSSeq (CSReturn (Some e)) (norm_inline_retres_cil retres_id rest)
          else
            CSSeq (CSSetTemp t1 e) (norm_inline_retres_cil retres_id b)
      | _, _ =>
          CSSeq (norm_inline_retres_cil retres_id a) (norm_inline_retres_cil retres_id b)
      end
  | CSIf c t e =>
      CSIf c (norm_inline_retres_cil retres_id t) (norm_inline_retres_cil retres_id e)
  | CSLoop b inc =>
      CSLoop (norm_inline_retres_cil retres_id b) (norm_inline_retres_cil retres_id inc)
  | CSSwitch e cs =>
      CSSwitch e
        ((fix norm_cs l :=
            match l with
            | nil => nil
            | (k, b) :: tl => (k, norm_inline_retres_cil retres_id b) :: norm_cs tl
            end) cs)
  | CSLabel l b => CSLabel l (norm_inline_retres_cil retres_id b)
  | other => other
  end.

Definition is_i32s_nonvol (ty : btype) : bool :=
  btype_eqb ty (BTint BI32 BSigned false).

Fixpoint norm_flip_neg_break_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSIf (KEUnop BNotbool c ty) KSBreak KSSkip =>
      if is_i32s_nonvol ty then KSIf c KSSkip KSBreak
      else KSIf (KEUnop BNotbool c ty) KSBreak KSSkip
  | KSSeq a b => KSSeq (norm_flip_neg_break_clight a) (norm_flip_neg_break_clight b)
  | KSIf c t e => KSIf c (norm_flip_neg_break_clight t) (norm_flip_neg_break_clight e)
  | KSLoop b inc => KSLoop (norm_flip_neg_break_clight b) (norm_flip_neg_break_clight inc)
  | KSSwitch e cs =>
      KSSwitch e
        ((fix norm_cs l :=
            match l with
            | nil => nil
            | (k, b) :: tl => (k, norm_flip_neg_break_clight b) :: norm_cs tl
            end) cs)
  | KSLabel l b => KSLabel l (norm_flip_neg_break_clight b)
  | other => other
  end.

Fixpoint stmt_has_continue (s : clight_stmt) : bool :=
  match s with
  | KSContinue => true
  | KSSeq a b => stmt_has_continue a || stmt_has_continue b
  | KSIf _ t e => stmt_has_continue t || stmt_has_continue e
  | KSLoop _ _ => false
  | KSSwitch _ cs =>
      (fix any_cs l :=
         match l with
         | nil => false
         | (_, b) :: tl => stmt_has_continue b || any_cs tl
         end) cs
  | KSLabel _ b => stmt_has_continue b
  | _ => false
  end.

Fixpoint norm_loops_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSLoop b inc =>
      let b' := norm_loops_clight b in
      let inc' := norm_loops_clight inc in
      match inc' with
      | KSSkip => KSLoop b' KSSkip
      | _ =>
          if negb (stmt_has_continue b' || stmt_has_continue inc') then
            KSLoop (KSSeq b' inc') KSSkip
          else
            KSLoop b' inc'
      end
  | KSSeq a b => KSSeq (norm_loops_clight a) (norm_loops_clight b)
  | KSIf c t e => KSIf c (norm_loops_clight t) (norm_loops_clight e)
  | KSSwitch e cs =>
      KSSwitch e
        ((fix norm_cs l :=
            match l with
            | nil => nil
            | (k, b) :: tl => (k, norm_loops_clight b) :: norm_cs tl
            end) cs)
  | KSLabel l b => KSLabel l (norm_loops_clight b)
  | other => other
  end.

Definition norm_cil_body (ret_ty : btype) (s : cil_stmt) : cil_stmt :=
  norm_reassoc_cil
    (norm_strip_trailing_void_return ret_ty
      (norm_inline_retres_cil None (norm_reassoc_cil s))).

Definition norm_clight_body (s : clight_stmt) : clight_stmt :=
  norm_postinc_clight
    (norm_reassoc_clight
      (norm_loops_clight
        (norm_reassoc_clight
          (norm_shortcircuit_clight
            (norm_reassoc_clight (norm_flip_neg_break_clight s)))))).

(* ========================================================================= *)
(* 2. Shared ClightBigstep helpers                                           *)
(* ========================================================================= *)

Ltac inv H := inversion H; clear H; subst.

Lemma exec_Sseq_skip_left : forall fe ge e le m s t le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (Clight.Ssequence Clight.Sskip s) t le' m' out <->
  ClightBigstep.exec_stmt fe ge e le m s t le' m' out.
Proof.
  intros fe ge e le m s t le' m' out. split; intro H.
  - inv H.
    + match goal with
      | Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _,
        Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ s _ _ _ _ |- _ =>
        inv Hs1; rewrite E0_left; exact Hs2
      end.
    + match goal with
      | Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _ |- _ =>
        inv Hs1; contradiction
      end.
  - rewrite <- (E0_left t).
    eapply ClightBigstep.exec_Sseq_1; [apply ClightBigstep.exec_Sskip | exact H].
Qed.

Lemma exec_Sseq_skip_right : forall fe ge e le m s t le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (Clight.Ssequence s Clight.Sskip) t le' m' out <->
  ClightBigstep.exec_stmt fe ge e le m s t le' m' out.
Proof.
  intros fe ge e le m s t le' m' out. split; intro H.
  - inv H.
    + match goal with
      | Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ s _ _ _ _,
        Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ Clight.Sskip _ _ _ _ |- _ =>
        inv Hs2; rewrite E0_right; exact Hs1
      end.
    + assumption.
  - destruct out;
    try (apply ClightBigstep.exec_Sseq_2; [exact H | discriminate]).
    rewrite <- (E0_right t).
    eapply ClightBigstep.exec_Sseq_1; [exact H | apply ClightBigstep.exec_Sskip].
Qed.

Lemma exec_Sseq_assoc : forall fe ge e le m s1 s2 s3 t le' m' out,
  ClightBigstep.exec_stmt fe ge e le m
    (Clight.Ssequence (Clight.Ssequence s1 s2) s3) t le' m' out <->
  ClightBigstep.exec_stmt fe ge e le m
    (Clight.Ssequence s1 (Clight.Ssequence s2 s3)) t le' m' out.
Proof.
  intros fe ge e le m s1 s2 s3 t le' m' out. split; intro H.
  - inv H.
    + match goal with
      | H12 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence s1 s2) _ _ _ _,
        H3 : ClightBigstep.exec_stmt _ _ _ _ _ s3 _ _ _ _ |- _ =>
        inv H12;
        [ rewrite Eapp_assoc;
          eapply ClightBigstep.exec_Sseq_1; [eassumption | eapply ClightBigstep.exec_Sseq_1; eassumption]
        | contradiction ]
      end.
    + match goal with
      | H12 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence s1 s2) _ _ _ _,
        Hne : out <> Out_normal |- _ =>
        inv H12;
        [ eapply ClightBigstep.exec_Sseq_1; [eassumption | apply ClightBigstep.exec_Sseq_2; assumption]
        | apply ClightBigstep.exec_Sseq_2; assumption ]
      end.
  - inv H.
    + match goal with
      | H1 : ClightBigstep.exec_stmt _ _ _ _ _ s1 _ _ _ _,
        H23 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence s2 s3) _ _ _ _ |- _ =>
        inv H23;
        [ rewrite <- Eapp_assoc;
          eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sseq_1; eassumption | eassumption]
        | apply ClightBigstep.exec_Sseq_2; [eapply ClightBigstep.exec_Sseq_1; eassumption | assumption] ]
      end.
    + apply ClightBigstep.exec_Sseq_2; [apply ClightBigstep.exec_Sseq_2; assumption | assumption].
Qed.

Lemma exec_Sseq_return_left : forall fe ge e le m oe s2 t le' m' out,
  ClightBigstep.exec_stmt fe ge e le m
    (Clight.Ssequence (Clight.Sreturn oe) s2) t le' m' out <->
  ClightBigstep.exec_stmt fe ge e le m (Clight.Sreturn oe) t le' m' out.
Proof.
  intros fe ge e le m oe s2 t le' m' out. split; intro H.
  - inv H.
    + match goal with
      | Hr : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn oe) _ _ _ _ |- _ => inv Hr
      end.
    + assumption.
  - apply ClightBigstep.exec_Sseq_2; [exact H |].
    inv H; discriminate.
Qed.

(* Generic structural-congruence lift for any statement relation R closed under
   Ssequence / Sifthenelse / Sloop / Sswitch (exact same trace, le', m', out). *)
Definition fe_type : Type :=
  Clight.genv -> Clight.function -> list val -> mem -> Clight.env -> Clight.temp_env -> mem -> Prop.

Definition stmt_exec_equiv (fe : fe_type) (ge : Clight.genv) (e : Clight.env)
  (s1 s2 : Clight.statement) : Prop :=
  forall le m t le' m' out,
    ClightBigstep.exec_stmt fe ge e le m s1 t le' m' out <->
    ClightBigstep.exec_stmt fe ge e le m s2 t le' m' out.

Lemma stmt_exec_equiv_refl : forall fe ge e s,
  stmt_exec_equiv fe ge e s s.
Proof.
  unfold stmt_exec_equiv; intros; tauto.
Qed.

Lemma stmt_exec_equiv_sym : forall fe ge e s1 s2,
  stmt_exec_equiv fe ge e s1 s2 ->
  stmt_exec_equiv fe ge e s2 s1.
Proof.
  unfold stmt_exec_equiv; intros fe ge e s1 s2 H le m t le' m' out.
  symmetry. apply H.
Qed.

Lemma stmt_exec_equiv_trans : forall fe ge e s1 s2 s3,
  stmt_exec_equiv fe ge e s1 s2 ->
  stmt_exec_equiv fe ge e s2 s3 ->
  stmt_exec_equiv fe ge e s1 s3.
Proof.
  unfold stmt_exec_equiv; intros fe ge e s1 s2 s3 H12 H23 le m t le' m' out.
  etransitivity; [apply H12 | apply H23].
Qed.

Lemma stmt_exec_equiv_Sseq : forall fe ge e a1 a2 b1 b2,
  stmt_exec_equiv fe ge e a1 a2 ->
  stmt_exec_equiv fe ge e b1 b2 ->
  stmt_exec_equiv fe ge e (Clight.Ssequence a1 b1) (Clight.Ssequence a2 b2).
Proof.
  intros fe ge e a1 a2 b1 b2 Ha Hb le m t le' m' out. split; intro H; inv H.
  - eapply ClightBigstep.exec_Sseq_1; [apply Ha; eassumption | apply Hb; eassumption].
  - apply ClightBigstep.exec_Sseq_2; [apply Ha; eassumption | assumption].
  - eapply ClightBigstep.exec_Sseq_1; [apply Ha; eassumption | apply Hb; eassumption].
  - apply ClightBigstep.exec_Sseq_2; [apply Ha; eassumption | assumption].
Qed.

Lemma stmt_exec_equiv_Sif : forall fe ge e c t1 t2 f1 f2,
  stmt_exec_equiv fe ge e t1 t2 ->
  stmt_exec_equiv fe ge e f1 f2 ->
  stmt_exec_equiv fe ge e (Clight.Sifthenelse c t1 f1) (Clight.Sifthenelse c t2 f2).
Proof.
  intros fe ge e c t1 t2 f1 f2 Ht Hf le m t le' m' out. split; intro H; inversion H; subst;
    eapply ClightBigstep.exec_Sifthenelse; eauto;
    destruct b; [apply Ht | apply Hf | apply Ht | apply Hf]; assumption.
Qed.

Lemma stmt_exec_equiv_Sloop_dir : forall fe ge e b1 b2 i1 i2,
  stmt_exec_equiv fe ge e b1 b2 ->
  stmt_exec_equiv fe ge e i1 i2 ->
  forall le m t le' m' out,
    ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop b1 i1) t le' m' out ->
    ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop b2 i2) t le' m' out.
Proof.
  intros fe ge e b1 b2 i1 i2 Hb Hi.
  intros le m t le' m' out Hexec.
  remember (Clight.Sloop b1 i1) as sl eqn:Esl.
  revert b1 i1 Esl Hb Hi.
  induction Hexec using ClightBigstep.exec_stmt_ind2 with
    (P0 := fun _ _ _ _ _ _ => True);
    try exact I;
    intros b1 i1 Esl Hb Hi; try discriminate;
    injection Esl as Eb Ei; subst.
  - (* exec_Sloop_stop1 *)
    eapply ClightBigstep.exec_Sloop_stop1.
    + apply Hb. exact Hexec.
    + exact H.
  - (* exec_Sloop_stop2 *)
    eapply ClightBigstep.exec_Sloop_stop2.
    + apply Hb. exact Hexec1.
    + exact H.
    + apply Hi. exact Hexec2.
    + exact H0.
  - (* exec_Sloop_loop *)
    eapply ClightBigstep.exec_Sloop_loop.
    + apply Hb. exact Hexec1.
    + exact H.
    + apply Hi. exact Hexec2.
    + eapply IHHexec3; [reflexivity | exact Hb | exact Hi].
Qed.

Lemma stmt_exec_equiv_Sloop : forall fe ge e b1 b2 i1 i2,
  stmt_exec_equiv fe ge e b1 b2 ->
  stmt_exec_equiv fe ge e i1 i2 ->
  stmt_exec_equiv fe ge e (Clight.Sloop b1 i1) (Clight.Sloop b2 i2).
Proof.
  intros fe ge e b1 b2 i1 i2 Hb Hi le m t le' m' out. split.
  - apply stmt_exec_equiv_Sloop_dir; assumption.
  - apply stmt_exec_equiv_Sloop_dir; apply stmt_exec_equiv_sym; assumption.
Qed.

Fixpoint ls_exec_equiv (fe : fe_type) (ge : Clight.genv) (e : Clight.env)
  (ls1 ls2 : Clight.labeled_statements) : Prop :=
  match ls1, ls2 with
  | Clight.LSnil, Clight.LSnil => True
  | Clight.LScons k1 b1 tl1, Clight.LScons k2 b2 tl2 =>
      k1 = k2 /\ stmt_exec_equiv fe ge e b1 b2 /\ ls_exec_equiv fe ge e tl1 tl2
  | _, _ => False
  end.

Lemma seq_of_ls_equiv : forall fe ge e ls1 ls2,
  ls_exec_equiv fe ge e ls1 ls2 ->
  stmt_exec_equiv fe ge e (Clight.seq_of_labeled_statement ls1)
                          (Clight.seq_of_labeled_statement ls2).
Proof.
  intros fe ge e ls1. induction ls1 as [|k1 b1 tl1 IH]; intros [|k2 b2 tl2] H;
    simpl in *; try contradiction.
  - apply stmt_exec_equiv_refl.
  - destruct H as [_ [Hb Htl]].
    apply stmt_exec_equiv_Sseq; [exact Hb | apply IH; exact Htl].
Qed.

Lemma select_switch_default_equiv : forall fe ge e ls1 ls2,
  ls_exec_equiv fe ge e ls1 ls2 ->
  ls_exec_equiv fe ge e (Clight.select_switch_default ls1)
                        (Clight.select_switch_default ls2).
Proof.
  intros fe ge e ls1. induction ls1 as [|k1 b1 tl1 IH]; intros [|k2 b2 tl2] H;
    simpl in *; try contradiction; try exact I.
  destruct H as [Hk [Hb Htl]]. subst.
  destruct k2; [apply IH; exact Htl | simpl; split; [reflexivity | split; [exact Hb | exact Htl]]].
Qed.

Lemma select_switch_case_equiv : forall fe ge e n ls1 ls2,
  ls_exec_equiv fe ge e ls1 ls2 ->
  match Clight.select_switch_case n ls1, Clight.select_switch_case n ls2 with
  | Some r1, Some r2 => ls_exec_equiv fe ge e r1 r2
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros fe ge e n ls1. induction ls1 as [|k1 b1 tl1 IH]; intros [|k2 b2 tl2] H;
    simpl in *; try contradiction; try exact I.
  destruct H as [Hk [Hb Htl]]. subst.
  destruct k2 as [z|]; [|apply IH; exact Htl].
  destruct (Coqlib.zeq z n); [simpl; split; [reflexivity | split; [exact Hb | exact Htl]] | apply IH; exact Htl].
Qed.

Lemma stmt_exec_equiv_Sswitch : forall fe ge e c ls1 ls2,
  ls_exec_equiv fe ge e ls1 ls2 ->
  stmt_exec_equiv fe ge e (Clight.Sswitch c ls1) (Clight.Sswitch c ls2).
Proof.
  intros fe ge e c ls1 ls2 Hls le m t le' m' out.
  assert (Hsel : forall n,
    stmt_exec_equiv fe ge e
      (Clight.seq_of_labeled_statement (Clight.select_switch n ls1))
      (Clight.seq_of_labeled_statement (Clight.select_switch n ls2))).
  { intro n. apply seq_of_ls_equiv. unfold Clight.select_switch.
    pose proof (select_switch_case_equiv fe ge e n ls1 ls2 Hls) as Hc.
    destruct (Clight.select_switch_case n ls1);
    destruct (Clight.select_switch_case n ls2); try contradiction.
    - exact Hc.
    - apply select_switch_default_equiv; exact Hls. }
  split; intro H; inversion H; subst;
    eapply ClightBigstep.exec_Sswitch; eauto;
    apply Hsel; assumption.
Qed.

(* ========================================================================= *)
(* 2b. Full structural induction principles for cil_stmt and clight_stmt     *)
(* ========================================================================= *)

Fixpoint cil_cases_all (P : cil_stmt -> Prop) (cs : list (option Z * cil_stmt)) : Prop :=
  match cs with
  | nil => True
  | (_, b) :: tl => P b /\ cil_cases_all P tl
  end.

Lemma cil_stmt_ind_full : forall (P : cil_stmt -> Prop),
  P CSSkip ->
  (forall lv r, P (CSAssign lv r)) ->
  (forall t r, P (CSSetTemp t r)) ->
  (forall ret f args, P (CSCall ret f args)) ->
  (forall r a ty, P (CSVolatileLoad r a ty)) ->
  (forall a r ty, P (CSVolatileStore a r ty)) ->
  (forall s1 s2, P s1 -> P s2 -> P (CSSeq s1 s2)) ->
  (forall c t f, P t -> P f -> P (CSIf c t f)) ->
  (forall b i, P b -> P i -> P (CSLoop b i)) ->
  (forall c cases, cil_cases_all P cases -> P (CSSwitch c cases)) ->
  P CSBreak ->
  P CSContinue ->
  (forall oe, P (CSReturn oe)) ->
  (forall n, P (CSAsm n)) ->
  (forall l, P (CSGoto l)) ->
  (forall n, P (CSGnuExt n)) ->
  (forall l b, P b -> P (CSLabel l b)) ->
  forall s, P s.
Proof.
  intros P Hskip Hass Hset Hcall Hvl Hvs Hseq Hif Hloop Hsw Hbrk Hcont Hret Hasm Hgoto Hgnu Hlbl.
  fix IH 1.
  intro s. destruct s.
  - exact Hskip.
  - apply Hass.
  - apply Hset.
  - apply Hcall.
  - apply Hvl.
  - apply Hvs.
  - apply Hseq; apply IH.
  - apply Hif; apply IH.
  - apply Hloop; apply IH.
  - apply Hsw.
    induction cases as [|[k b] tl IHc]; simpl; [exact I | split; [apply IH | exact IHc]].
  - exact Hbrk.
  - exact Hcont.
  - apply Hret.
  - apply Hasm.
  - apply Hgoto.
  - apply Hgnu.
  - apply Hlbl; apply IH.
Qed.

Fixpoint clight_cases_all (P : clight_stmt -> Prop) (cs : list (option Z * clight_stmt)) : Prop :=
  match cs with
  | nil => True
  | (_, b) :: tl => P b /\ clight_cases_all P tl
  end.

Lemma clight_stmt_ind_full : forall (P : clight_stmt -> Prop),
  P KSSkip ->
  (forall l r, P (KSAssign l r)) ->
  (forall t r, P (KSSet t r)) ->
  (forall ret f args, P (KSCall ret f args)) ->
  (forall r a ty, P (KSVolatileLoad r a ty)) ->
  (forall a r ty, P (KSVolatileStore a r ty)) ->
  (forall s1 s2, P s1 -> P s2 -> P (KSSeq s1 s2)) ->
  (forall c t f, P t -> P f -> P (KSIf c t f)) ->
  (forall b i, P b -> P i -> P (KSLoop b i)) ->
  (forall c cases, clight_cases_all P cases -> P (KSSwitch c cases)) ->
  P KSBreak ->
  P KSContinue ->
  (forall oe, P (KSReturn oe)) ->
  (forall n, P (KSAsm n)) ->
  (forall l, P (KSGoto l)) ->
  (forall l b, P b -> P (KSLabel l b)) ->
  forall s, P s.
Proof.
  intros P Hskip Hass Hset Hcall Hvl Hvs Hseq Hif Hloop Hsw Hbrk Hcont Hret Hasm Hgoto Hlbl.
  fix IH 1.
  intro s. destruct s.
  - exact Hskip.
  - apply Hass.
  - apply Hset.
  - apply Hcall.
  - apply Hvl.
  - apply Hvs.
  - apply Hseq; apply IH.
  - apply Hif; apply IH.
  - apply Hloop; apply IH.
  - apply Hsw.
    induction cases as [|[k b] tl IHc]; simpl; [exact I | split; [apply IH | exact IHc]].
  - exact Hbrk.
  - exact Hcont.
  - apply Hret.
  - apply Hasm.
  - apply Hgoto.
  - apply Hlbl; apply IH.
Qed.

(* ========================================================================= *)
(* 3. Soundness of norm_reassoc_cil & norm_reassoc_clight                    *)
(* ========================================================================= *)

Lemma cil_seq_append_equiv : forall fe ge e s s2,
  stmt_exec_equiv fe ge e
    (cil_to_clight_stmt (cil_seq_append s s2))
    (Clight.Ssequence (cil_to_clight_stmt s) (cil_to_clight_stmt s2)).
Proof.
  intros fe ge e s. induction s using cil_stmt_ind_full; intro sr; simpl;
    try (destruct sr; simpl;
         solve [apply stmt_exec_equiv_refl |
                apply stmt_exec_equiv_sym; intro le; intros; apply exec_Sseq_skip_right]).
  - apply stmt_exec_equiv_sym. intro le; intros; apply exec_Sseq_skip_left.
  - match goal with
    | IH1 : forall x, stmt_exec_equiv fe ge e (cil_to_clight_stmt (cil_seq_append ?a x)) _,
      IH2 : forall x, stmt_exec_equiv fe ge e (cil_to_clight_stmt (cil_seq_append ?b x)) _ |- _ =>
      eapply stmt_exec_equiv_trans; [apply IH1 |];
      eapply stmt_exec_equiv_trans;
      [ apply stmt_exec_equiv_Sseq; [apply stmt_exec_equiv_refl | apply IH2]
      | intro le; intros; symmetry; apply exec_Sseq_assoc ]
    end.
  - (* CSLabel *)
    destruct s; try (destruct sr; simpl;
      solve [apply stmt_exec_equiv_refl |
             apply stmt_exec_equiv_sym; intro le; intros; apply exec_Sseq_skip_right]).
    intros le m tr le' m' out; split; intro Hx; [inv Hx | inv Hx; match goal with H0 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Slabel _ _) _ _ _ _ |- _ => inv H0 end].
Qed.

Theorem norm_reassoc_cil_sound : forall fe ge e s,
  stmt_exec_equiv fe ge e
    (cil_to_clight_stmt s)
    (cil_to_clight_stmt (norm_reassoc_cil s)).
Proof.
  intros fe ge e s.
  induction s using cil_stmt_ind_full; simpl;
    try apply stmt_exec_equiv_refl.
  - eapply stmt_exec_equiv_trans;
      [| apply stmt_exec_equiv_sym; apply cil_seq_append_equiv].
    apply stmt_exec_equiv_Sseq; assumption.
  - apply stmt_exec_equiv_Sif; assumption.
  - apply stmt_exec_equiv_Sloop; assumption.
  - apply stmt_exec_equiv_Sswitch.
    induction cases as [|[k b] tl IHc]; simpl in *; [exact I |].
    destruct H as [Hb Htl]. split; [reflexivity | split; [exact Hb | apply IHc; exact Htl]].
  - intros le m tr le' m' out; split; intro Hx; inv Hx.
Qed.

Lemma clight_seq_append_equiv : forall fe ge e s s2,
  stmt_exec_equiv fe ge e
    (to_clight_stmt (clight_seq_append s s2))
    (Clight.Ssequence (to_clight_stmt s) (to_clight_stmt s2)).
Proof.
  intros fe ge e s. induction s using clight_stmt_ind_full; intro sr; simpl;
    try (destruct sr; simpl;
         solve [apply stmt_exec_equiv_refl |
                apply stmt_exec_equiv_sym; intro le; intros; apply exec_Sseq_skip_right]).
  - apply stmt_exec_equiv_sym. intro le; intros; apply exec_Sseq_skip_left.
  - match goal with
    | IH1 : forall x, stmt_exec_equiv fe ge e (to_clight_stmt (clight_seq_append ?a x)) _,
      IH2 : forall x, stmt_exec_equiv fe ge e (to_clight_stmt (clight_seq_append ?b x)) _ |- _ =>
      eapply stmt_exec_equiv_trans; [apply IH1 |];
      eapply stmt_exec_equiv_trans;
      [ apply stmt_exec_equiv_Sseq; [apply stmt_exec_equiv_refl | apply IH2]
      | intro le; intros; symmetry; apply exec_Sseq_assoc ]
    end.
  - destruct (clight_has_label sr); [apply stmt_exec_equiv_refl | intro le; intros; symmetry; apply exec_Sseq_return_left].
  - destruct s; try (destruct sr; simpl;
      solve [apply stmt_exec_equiv_refl |
             apply stmt_exec_equiv_sym; intro le; intros; apply exec_Sseq_skip_right]).
    intros le m tr le' m' out; split; intro Hx; [inv Hx | inv Hx; match goal with H0 : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Slabel _ _) _ _ _ _ |- _ => inv H0 end].
Qed.

Theorem norm_reassoc_clight_sound : forall fe ge e s,
  stmt_exec_equiv fe ge e
    (to_clight_stmt s)
    (to_clight_stmt (norm_reassoc_clight s)).
Proof.
  intros fe ge e s.
  induction s using clight_stmt_ind_full; simpl;
    try apply stmt_exec_equiv_refl.
  - eapply stmt_exec_equiv_trans;
      [| apply stmt_exec_equiv_sym; apply clight_seq_append_equiv].
    apply stmt_exec_equiv_Sseq; assumption.
  - apply stmt_exec_equiv_Sif; assumption.
  - apply stmt_exec_equiv_Sloop; assumption.
  - apply stmt_exec_equiv_Sswitch.
    induction cases as [|[k b] tl IHc]; simpl in *; [exact I |].
    destruct H as [Hb Htl]. split; [reflexivity | split; [exact Hb | apply IHc; exact Htl]].
  - intros le m tr le' m' out; split; intro Hx; inv Hx.
Qed.

(* ========================================================================= *)
(* 4. Soundness of norm_strip_trailing_void_return                           *)
(* ========================================================================= *)

Definition void_outcome_rel (out1 out2 : outcome) : Prop :=
  out1 = out2 \/ (out1 = Out_return None /\ out2 = Out_normal).

Lemma void_outcome_rel_result_value : forall out1 out2 m vres,
  void_outcome_rel out1 out2 ->
  (ClightBigstep.outcome_result_value out1 Ctypes.Tvoid vres m <->
   ClightBigstep.outcome_result_value out2 Ctypes.Tvoid vres m).
Proof.
  intros out1 out2 m vres [Heq | [H1 H2]]; subst.
  - tauto.
  - split; intro H; inv H; constructor.
Qed.

Lemma drop_trailing_void_ret_sound : forall fe ge e s le m t le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) t le' m' out ->
  exists out',
    ClightBigstep.exec_stmt fe ge e le m
      (cil_to_clight_stmt (drop_trailing_void_ret s)) t le' m' out' /\
    void_outcome_rel out out'.
Proof.
  intros fe ge e s.
  induction s as [| | | | | | sa IHa sb IHb | | | | | | oe | | | |];
    intros le m t le' m' out Hexec;
    try (exists out; split; [exact Hexec | left; reflexivity]).
  - (* CSSeq sa sb *)
    simpl in Hexec. simpl. inv Hexec.
    + match goal with
      | H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt sa) _ _ _ _,
        H2 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt sb) _ _ _ _ |- _ =>
        rename H1 into Hs1, H2 into Hs2
      end.
      destruct (IHb _ _ _ _ _ _ Hs2) as [out' [Hb' Hrel]].
      destruct (drop_trailing_void_ret sb);
        try (exists out'; split; [eapply ClightBigstep.exec_Sseq_1; [exact Hs1 | exact Hb'] | exact Hrel]).
      simpl in Hb'. inv Hb'. rewrite E0_right.
      exists Out_normal. split; [exact Hs1 | exact Hrel].
    + destruct (drop_trailing_void_ret sb);
        try (exists out; split; [apply ClightBigstep.exec_Sseq_2; assumption | left; reflexivity]).
      exists out. split; [assumption | left; reflexivity].
  - (* CSReturn oe *)
    destruct oe as [re|].
    + exists out; split; [exact Hexec | left; reflexivity].
    + simpl in Hexec. simpl. inv Hexec.
      exists Out_normal. split.
      * apply ClightBigstep.exec_Sskip.
      * right. split; reflexivity.
Qed.

Theorem norm_strip_trailing_void_return_sound : forall fe ge e ret_ty s le m t le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) t le' m' out ->
  exists out',
    ClightBigstep.exec_stmt fe ge e le m
      (cil_to_clight_stmt (norm_strip_trailing_void_return ret_ty s)) t le' m' out' /\
    (forall vres m0,
       ClightBigstep.outcome_result_value out (to_ctype ret_ty) vres m0 <->
       ClightBigstep.outcome_result_value out' (to_ctype ret_ty) vres m0).
Proof.
  intros fe ge e ret_ty s le m t le' m' out Hexec.
  destruct ret_ty; simpl;
    try (exists out; split; [exact Hexec | intros; tauto]).
  destruct (drop_trailing_void_ret_sound fe ge e s le m t le' m' out Hexec)
    as [out' [Hexec' Hrel]].
  exists out'. split; [exact Hexec' |].
  intros vres m0. apply void_outcome_rel_result_value. exact Hrel.
Qed.

(* ========================================================================= *)
(* 5. Soundness of norm_inline_retres_cil                                    *)
(* ========================================================================= *)

Definition outcome_le_agree (out : outcome) (le1 le2 : Clight.temp_env) : Prop :=
  (forall ov, out <> Out_return ov) -> le1 = le2.

Lemma outcome_le_agree_refl : forall out le,
  outcome_le_agree out le le.
Proof.
  unfold outcome_le_agree; intros; reflexivity.
Qed.

Lemma outcome_le_agree_out_break_or_return : forall out' out le1 le2,
  ClightBigstep.out_break_or_return out' out ->
  outcome_le_agree out' le1 le2 ->
  outcome_le_agree out le1 le2.
Proof.
  intros out' out le1 le2 Hbr H. unfold outcome_le_agree in *.
  inv Hbr; intro Hnot; [apply H; intro ov; discriminate | exfalso; eapply Hnot; reflexivity].
Qed.

Lemma inline_retres_step_sound : forall fe ge e le m tid ex ty2 t le' m' out,
  btype_eqb (cil_typeof ex) ty2 = true ->
  ClightBigstep.exec_stmt fe ge e le m
    (Clight.Ssequence
      (Clight.Sset (pos_of_z tid) (cil_to_clight_expr ex))
      (Clight.Sreturn (Some (Clight.Etempvar (pos_of_z tid) (to_ctype ty2)))))
    t le' m' out ->
  exists le'',
    ClightBigstep.exec_stmt fe ge e le m
      (Clight.Sreturn (Some (cil_to_clight_expr ex))) t le'' m' out /\
    outcome_le_agree out le' le''.
Proof.
  intros fe ge e le m tid ex ty2 t le' m' out Hty Hexec.
  apply btype_eqb_eq in Hty.
  inv Hexec.
  - match goal with
    | Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _,
      Hret : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn _) _ _ _ _ |- _ =>
      inv Hset; inv Hret
    end.
    match goal with
    | Hevt : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) _ |- _ => inv Hevt
    end.
    + match goal with
      | Hget : Maps.PTree.get (pos_of_z tid) (Maps.PTree.set (pos_of_z tid) _ _) = Some _ |- _ =>
        rewrite Maps.PTree.gss in Hget; inv Hget
      end.
      rewrite E0_left.
      exists le. split.
      * rewrite <- (cil_to_clight_expr_typeof ex). simpl.
        eapply ClightBigstep.exec_Sreturn_some; eassumption.
      * unfold outcome_le_agree. intro Hnot. exfalso. eapply Hnot. reflexivity.
    + match goal with
      | Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Etempvar _ _) _ _ _ |- _ => inv Hlv
      end.
  - match goal with
    | Hset : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ =>
      inv Hset; contradiction
    end.
Qed.

Definition stmt_retres_refines (fe : fe_type) (ge : Clight.genv) (e : Clight.env)
  (s1 s2 : Clight.statement) : Prop :=
  forall le m t le' m' out,
    ClightBigstep.exec_stmt fe ge e le m s1 t le' m' out ->
    exists le'',
      ClightBigstep.exec_stmt fe ge e le m s2 t le'' m' out /\
      outcome_le_agree out le' le''.

Lemma stmt_retres_refines_refl : forall fe ge e s,
  stmt_retres_refines fe ge e s s.
Proof.
  intros fe ge e s le m t le' m' out H.
  exists le'. split; [exact H | apply outcome_le_agree_refl].
Qed.

Lemma stmt_retres_refines_Sseq : forall fe ge e a1 a2 b1 b2,
  stmt_retres_refines fe ge e a1 a2 ->
  stmt_retres_refines fe ge e b1 b2 ->
  stmt_retres_refines fe ge e (Clight.Ssequence a1 b1) (Clight.Ssequence a2 b2).
Proof.
  intros fe ge e a1 a2 b1 b2 Ha Hb le m t le' m' out H.
  inv H.
  - match goal with
    | Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ a1 _ _ _ _,
      Hs2 : ClightBigstep.exec_stmt _ _ _ _ _ b1 _ _ _ _ |- _ =>
      destruct (Ha _ _ _ _ _ _ Hs1) as [le1' [Ha' Hag]];
      assert (Heq : _ = le1') by (apply Hag; intro ov; discriminate); subst;
      destruct (Hb _ _ _ _ _ _ Hs2) as [le2' [Hb' Hbg]];
      exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; eauto | exact Hbg]
    end.
  - match goal with
    | Hs1 : ClightBigstep.exec_stmt _ _ _ _ _ a1 _ _ _ _ |- _ =>
      destruct (Ha _ _ _ _ _ _ Hs1) as [le1' [Ha' Hag]];
      exists le1'; split; [apply ClightBigstep.exec_Sseq_2; eauto | exact Hag]
    end.
Qed.

Lemma stmt_retres_refines_Sif : forall fe ge e c t1 t2 f1 f2,
  stmt_retres_refines fe ge e t1 t2 ->
  stmt_retres_refines fe ge e f1 f2 ->
  stmt_retres_refines fe ge e (Clight.Sifthenelse c t1 f1) (Clight.Sifthenelse c t2 f2).
Proof.
  intros fe ge e c t1 t2 f1 f2 Ht Hf le m t le' m' out H.
  inv H.
  destruct b.
  - match goal with
    | Hbr : ClightBigstep.exec_stmt _ _ _ _ _ t1 _ _ _ _ |- _ =>
      destruct (Ht _ _ _ _ _ _ Hbr) as [le'' [H' Hag]];
      exists le''; split; [eapply ClightBigstep.exec_Sifthenelse; eauto | exact Hag]
    end.
  - match goal with
    | Hbr : ClightBigstep.exec_stmt _ _ _ _ _ f1 _ _ _ _ |- _ =>
      destruct (Hf _ _ _ _ _ _ Hbr) as [le'' [H' Hag]];
      exists le''; split; [eapply ClightBigstep.exec_Sifthenelse; eauto | exact Hag]
    end.
Qed.

Lemma stmt_retres_refines_Sloop : forall fe ge e b1 b2 i1 i2,
  stmt_retres_refines fe ge e b1 b2 ->
  stmt_retres_refines fe ge e i1 i2 ->
  stmt_retres_refines fe ge e (Clight.Sloop b1 i1) (Clight.Sloop b2 i2).
Proof.
  intros fe ge e b1 b2 i1 i2 Hb Hi le m t le' m' out Hexec.
  remember (Clight.Sloop b1 i1) as sl eqn:Esl.
  revert b1 i1 Esl Hb Hi.
  induction Hexec using ClightBigstep.exec_stmt_ind2 with
    (P0 := fun _ _ _ _ _ _ => True);
    try exact I;
    intros b1 i1 Esl Hb Hi; try discriminate;
    injection Esl as Eb Ei; subst.
  - (* stop1 *)
    destruct (Hb _ _ _ _ _ _ Hexec) as [le1' [Hb' Hbg]].
    exists le1'. split.
    + eapply ClightBigstep.exec_Sloop_stop1; eauto.
    + eapply outcome_le_agree_out_break_or_return; eauto.
  - (* stop2 *)
    destruct (Hb _ _ _ _ _ _ Hexec1) as [le1' [Hb' Hbg]].
    assert (Hle1 : le1 = le1').
    { apply Hbg. inv H; intro ov; discriminate. }
    subst le1'.
    destruct (Hi _ _ _ _ _ _ Hexec2) as [le2' [Hi' Hig]].
    exists le2'. split.
    + eapply ClightBigstep.exec_Sloop_stop2; eauto.
    + eapply outcome_le_agree_out_break_or_return; eauto.
  - (* loop *)
    destruct (Hb _ _ _ _ _ _ Hexec1) as [le1' [Hb' Hbg]].
    assert (Hle1 : le1 = le1').
    { apply Hbg. inv H; intro ov; discriminate. }
    subst le1'.
    destruct (Hi _ _ _ _ _ _ Hexec2) as [le2' [Hi' Hig]].
    assert (Hle2 : le2 = le2') by (apply Hig; intro ov; discriminate).
    subst le2'.
    destruct (IHHexec3 b1 i1 eq_refl Hb Hi) as [le3' [Hl' Hlg]].
    exists le3'. split; [eapply ClightBigstep.exec_Sloop_loop; eauto | exact Hlg].
Qed.

Fixpoint ls_retres_refines (fe : fe_type) (ge : Clight.genv) (e : Clight.env)
  (ls1 ls2 : Clight.labeled_statements) : Prop :=
  match ls1, ls2 with
  | Clight.LSnil, Clight.LSnil => True
  | Clight.LScons k1 b1 tl1, Clight.LScons k2 b2 tl2 =>
      k1 = k2 /\ stmt_retres_refines fe ge e b1 b2 /\ ls_retres_refines fe ge e tl1 tl2
  | _, _ => False
  end.

Lemma seq_of_ls_retres_refines : forall fe ge e ls1 ls2,
  ls_retres_refines fe ge e ls1 ls2 ->
  stmt_retres_refines fe ge e (Clight.seq_of_labeled_statement ls1)
                              (Clight.seq_of_labeled_statement ls2).
Proof.
  intros fe ge e ls1. induction ls1 as [|k1 b1 tl1 IH]; intros [|k2 b2 tl2] H;
    simpl in *; try contradiction.
  - apply stmt_retres_refines_refl.
  - destruct H as [_ [Hb Htl]].
    apply stmt_retres_refines_Sseq; [exact Hb | apply IH; exact Htl].
Qed.

Lemma select_switch_default_retres : forall fe ge e ls1 ls2,
  ls_retres_refines fe ge e ls1 ls2 ->
  ls_retres_refines fe ge e (Clight.select_switch_default ls1)
                            (Clight.select_switch_default ls2).
Proof.
  intros fe ge e ls1. induction ls1 as [|k1 b1 tl1 IH]; intros [|k2 b2 tl2] H;
    simpl in *; try contradiction; try exact I.
  destruct H as [Hk [Hb Htl]]. subst.
  destruct k2; [apply IH; exact Htl | simpl; split; [reflexivity | split; [exact Hb | exact Htl]]].
Qed.

Lemma select_switch_case_retres : forall fe ge e n ls1 ls2,
  ls_retres_refines fe ge e ls1 ls2 ->
  match Clight.select_switch_case n ls1, Clight.select_switch_case n ls2 with
  | Some r1, Some r2 => ls_retres_refines fe ge e r1 r2
  | None, None => True
  | _, _ => False
  end.
Proof.
  intros fe ge e n ls1. induction ls1 as [|k1 b1 tl1 IH]; intros [|k2 b2 tl2] H;
    simpl in *; try contradiction; try exact I.
  destruct H as [Hk [Hb Htl]]. subst.
  destruct k2 as [z|]; [|apply IH; exact Htl].
  destruct (Coqlib.zeq z n); [simpl; split; [reflexivity | split; [exact Hb | exact Htl]] | apply IH; exact Htl].
Qed.

Lemma outcome_le_agree_switch : forall out le1 le2,
  outcome_le_agree out le1 le2 ->
  outcome_le_agree (ClightBigstep.outcome_switch out) le1 le2.
Proof.
  intros out le1 le2 H. unfold outcome_le_agree in *.
  destruct out; simpl; intro Hnot;
    try (apply H; intro ov; discriminate);
    exfalso; eapply Hnot; reflexivity.
Qed.

Lemma stmt_retres_refines_Sswitch : forall fe ge e c ls1 ls2,
  ls_retres_refines fe ge e ls1 ls2 ->
  stmt_retres_refines fe ge e (Clight.Sswitch c ls1) (Clight.Sswitch c ls2).
Proof.
  intros fe ge e c ls1 ls2 Hls le m t le' m' out H.
  inv H.
  match goal with
  | Hs : ClightBigstep.exec_stmt _ _ _ _ _
           (Clight.seq_of_labeled_statement (Clight.select_switch ?n ls1)) _ _ _ _ |- _ =>
    assert (Hsel : stmt_retres_refines fe ge e
      (Clight.seq_of_labeled_statement (Clight.select_switch n ls1))
      (Clight.seq_of_labeled_statement (Clight.select_switch n ls2)));
    [ apply seq_of_ls_retres_refines; unfold Clight.select_switch;
      pose proof (select_switch_case_retres fe ge e n ls1 ls2 Hls) as Hc;
      destruct (Clight.select_switch_case n ls1);
      destruct (Clight.select_switch_case n ls2); try contradiction;
      [ exact Hc | apply select_switch_default_retres; exact Hls ]
    | destruct (Hsel _ _ _ _ _ _ Hs) as [le'' [H' Hag]];
      exists le''; split;
      [ eapply ClightBigstep.exec_Sswitch; eauto
      | apply outcome_le_agree_switch; exact Hag ] ]
  end.
Qed.

Theorem norm_inline_retres_cil_sound : forall fe ge e retres_id s,
  stmt_retres_refines fe ge e
    (cil_to_clight_stmt s)
    (cil_to_clight_stmt (norm_inline_retres_cil retres_id s)).
Proof.
  intros fe ge e retres_id s.
  induction s using cil_stmt_ind_full; simpl;
    try apply stmt_retres_refines_refl.
  - (* CSSeq s1 s2 *)
    destruct s1 as [| | tid rhs | | | | | | | | | | | | | |];
      try (apply stmt_retres_refines_Sseq; assumption).
    destruct s2 as [| | | | | | s2a s2b | | | | | | oe | | | |];
      try (apply stmt_retres_refines_Sseq; assumption).
    + (* CSSeq (CSSetTemp tid rhs) (CSSeq s2a s2b) *)
      destruct s2a as [| | | | | | | | | | | | oe | | | |];
        try (apply stmt_retres_refines_Sseq; assumption).
      destruct oe as [ce|]; try (apply stmt_retres_refines_Sseq; assumption).
      destruct ce as [| | | | | tid0 ty | | | | | | | | | | |];
        try (apply stmt_retres_refines_Sseq; assumption).
      destruct (retres_id_match retres_id tid && Z.eqb tid tid0 &&
                btype_eqb (cil_typeof rhs) ty && negb (btype_volatile ty)) eqn:Econd.
      * repeat rewrite andb_true_iff in Econd.
        destruct Econd as [[[_ Hid] Hty] _].
        apply Z.eqb_eq in Hid. subst tid0.
        intros le m t le' m' out Hexec.
        apply exec_Sseq_assoc in Hexec.
        inv Hexec.
        -- match goal with
           | H12 : ClightBigstep.exec_stmt _ _ _ _ _
                     (Clight.Ssequence (Clight.Sset _ _) (Clight.Sreturn _)) _ _ _ _ |- _ =>
             inv H12;
             [ match goal with
               | Hr : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sreturn _) _ _ _ _ |- _ => inv Hr
               end
             | contradiction ]
           end.
        -- match goal with
           | H12 : ClightBigstep.exec_stmt _ _ _ _ _
                     (Clight.Ssequence (Clight.Sset _ _) (Clight.Sreturn _)) _ _ _ _ |- _ =>
             destruct (inline_retres_step_sound fe ge e le m tid rhs ty t le' m' out Hty H12)
               as [le'' [Hr Hag]];
             exists le''; split;
             [ apply ClightBigstep.exec_Sseq_2; [exact Hr | assumption]
             | exact Hag ]
           end.
      * apply stmt_retres_refines_Sseq; [apply stmt_retres_refines_refl | assumption].
    + (* CSSeq (CSSetTemp tid rhs) (CSReturn oe) *)
      destruct oe as [ce|]; try (apply stmt_retres_refines_Sseq; assumption).
      destruct ce as [| | | | | tid0 ty | | | | | | | | | | |];
        try (apply stmt_retres_refines_Sseq; assumption).
      destruct (retres_id_match retres_id tid && Z.eqb tid tid0 &&
                btype_eqb (cil_typeof rhs) ty && negb (btype_volatile ty)) eqn:Econd.
      * repeat rewrite andb_true_iff in Econd.
        destruct Econd as [[[_ Hid] Hty] _].
        apply Z.eqb_eq in Hid. subst tid0.
        intros le m t le' m' out Hexec.
        exact (inline_retres_step_sound fe ge e le m tid rhs ty t le' m' out Hty Hexec).
      * apply stmt_retres_refines_refl.
  - apply stmt_retres_refines_Sif; assumption.
  - apply stmt_retres_refines_Sloop; assumption.
  - apply stmt_retres_refines_Sswitch.
    induction cases as [|[k b] tl IHc]; simpl in *; [exact I |].
    destruct H as [Hb Htl]. split; [reflexivity | split; [exact Hb | apply IHc; exact Htl]].
  - intros le m tr le' m' out Hx; inv Hx.
Qed.

(* ========================================================================= *)
(* 6. Soundness of norm_flip_neg_break_clight                                *)
(* ========================================================================= *)

Lemma bool_val_notbool_negb : forall v ty m v1 b,
  Cop.sem_notbool v ty m = Some v1 ->
  Cop.bool_val v1 Ctypes.type_int32s m = Some b ->
  Cop.bool_val v ty m = Some (negb b).
Proof.
  intros v ty m v1 b Hnb Hbv.
  unfold Cop.sem_notbool in Hnb.
  destruct (Cop.bool_val v ty m) as [b0|] eqn:Eb0; [|discriminate].
  simpl in Hnb. injection Hnb as Hv1. subst v1.
  destruct b0; simpl in Hbv;
    unfold Cop.bool_val in Hbv; simpl in Hbv;
    change (Int.eq Int.zero Int.zero) with true in Hbv;
    change (Int.eq Int.one Int.zero) with false in Hbv;
    simpl in Hbv; injection Hbv as Hb; subst; reflexivity.
Qed.

Lemma bool_val_negb_notbool : forall v ty m b,
  Cop.bool_val v ty m = Some b ->
  exists v1,
    Cop.sem_notbool v ty m = Some v1 /\
    Cop.bool_val v1 Ctypes.type_int32s m = Some (negb b).
Proof.
  intros v ty m b Hbv.
  unfold Cop.sem_notbool. rewrite Hbv. simpl.
  exists (Val.of_bool (negb b)). split; [reflexivity |].
  destruct b; simpl;
    unfold Cop.bool_val; simpl;
    change (Int.eq Int.zero Int.zero) with true;
    change (Int.eq Int.one Int.zero) with false;
    reflexivity.
Qed.

Lemma flip_neg_break_step_equiv : forall fe ge e c ty,
  is_i32s_nonvol ty = true ->
  stmt_exec_equiv fe ge e
    (Clight.Sifthenelse
      (Clight.Eunop Cop.Onotbool (to_clight_expr c) (to_ctype ty))
      Clight.Sbreak Clight.Sskip)
    (Clight.Sifthenelse (to_clight_expr c) Clight.Sskip Clight.Sbreak).
Proof.
  intros fe ge e c ty Hty le m t le' m' out.
  unfold is_i32s_nonvol in Hty. apply btype_eqb_eq in Hty. subst ty.
  simpl to_ctype.
  change (Ctypes.Tint Ctypes.I32 Ctypes.Signed Ctypes.noattr) with Ctypes.type_int32s.
  split; intro H.
  - inv H.
    match goal with
    | Hev : Clight.eval_expr _ _ _ _ (Clight.Eunop _ _ _) _ |- _ => inv Hev
    end.
    + match goal with
      | Hnb : Cop.sem_unary_operation Cop.Onotbool _ _ _ = Some _,
        Hbv : Cop.bool_val _ _ _ = Some _ |- _ =>
        simpl in Hnb; simpl in Hbv;
        pose proof (bool_val_notbool_negb _ _ _ _ _ Hnb Hbv) as Hbv';
        eapply ClightBigstep.exec_Sifthenelse; [eassumption | exact Hbv' |];
        destruct b; simpl; assumption
      end.
    + match goal with
      | Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Eunop _ _ _) _ _ _ |- _ => inv Hlv
      end.
  - inv H.
    match goal with
    | Hbv : Cop.bool_val _ _ _ = Some ?b |- _ =>
      destruct (bool_val_negb_notbool _ _ _ b Hbv) as [vnb [Hnb Hbv']];
      eapply ClightBigstep.exec_Sifthenelse;
      [ eapply Clight.eval_Eunop; [eassumption | simpl; exact Hnb]
      | simpl; exact Hbv'
      | destruct b; simpl; assumption ]
    end.
Qed.

Theorem norm_flip_neg_break_clight_sound : forall fe ge e s,
  stmt_exec_equiv fe ge e
    (to_clight_stmt s)
    (to_clight_stmt (norm_flip_neg_break_clight s)).
Proof.
  intros fe ge e s.
  induction s using clight_stmt_ind_full; simpl;
    try apply stmt_exec_equiv_refl.
  - apply stmt_exec_equiv_Sseq; assumption.
  - destruct c as [| | | | | | | | op0 c0 ty0 | | | | |];
      try (apply stmt_exec_equiv_Sif; assumption).
    destruct op0; try (apply stmt_exec_equiv_Sif; assumption).
    match goal with
    | |- stmt_exec_equiv _ _ _
           (Clight.Sifthenelse _ (to_clight_stmt ?tb) (to_clight_stmt ?fb)) _ =>
      destruct tb; try (apply stmt_exec_equiv_Sif; assumption);
      destruct fb; try (apply stmt_exec_equiv_Sif; assumption)
    end.
    destruct (is_i32s_nonvol ty0) eqn:Ety.
    + apply flip_neg_break_step_equiv. exact Ety.
    + apply stmt_exec_equiv_refl.
  - apply stmt_exec_equiv_Sloop; assumption.
  - apply stmt_exec_equiv_Sswitch.
    induction cases as [|[k b] tl IHc]; simpl in *; [exact I |].
    destruct H as [Hb Htl]. split; [reflexivity | split; [exact Hb | apply IHc; exact Htl]].
  - intros le m tr le' m' out; split; intro Hx; inv Hx.
Qed.

(* ========================================================================= *)
(* 7. Soundness of norm_loops_clight (guarded by stmt_has_continue = false)  *)
(* ========================================================================= *)

Lemma exec_Sloop_no_continue : forall fe ge e b i le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (Clight.Sloop b i) tr le' m' out ->
  out <> Out_continue.
Proof.
  intros fe ge e b i le m tr le' m' out Hexec.
  remember (Clight.Sloop b i) as sl eqn:Esl.
  revert b i Esl.
  induction Hexec using ClightBigstep.exec_stmt_ind2 with
    (P0 := fun _ _ _ _ _ _ => True);
    try exact I;
    intros b0 i0 Esl; try discriminate;
    injection Esl as Eb Ei; subst.
  - inv H; discriminate.
  - inv H0; discriminate.
  - eapply IHHexec3; reflexivity.
Qed.

Lemma exec_stmt_no_continue : forall fe ge e s le m t le' m' out,
  stmt_has_continue s = false ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) t le' m' out ->
  out <> Out_continue.
Proof.
  intros fe ge e s.
  induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hnc Hexec; simpl in Hnc, Hexec;
    try (inversion Hexec; subst; discriminate).
  - (* KSSeq *)
    apply orb_false_elim in Hnc. destruct Hnc as [Hnc1 Hnc2].
    inv Hexec; eauto.
  - (* KSIf *)
    apply orb_false_elim in Hnc. destruct Hnc as [Hnc1 Hnc2].
    inv Hexec; destruct b; eauto.
  - (* KSLoop *)
    eapply exec_Sloop_no_continue. exact Hexec.
  - (* KSSwitch *)
    inv Hexec.
    match goal with
    | Hsw : ClightBigstep.exec_stmt _ _ _ _ _
              (Clight.seq_of_labeled_statement (Clight.select_switch ?n _)) _ _ _ ?out0 |- _ =>
      rename Hsw into Hsw_exec;
      assert (Hls_eq :
        (fix to_ls l :=
           match l with
           | nil => Clight.LSnil
           | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl)
           end) cases = to_clight_ls cases) by
        (clear; induction cases as [|[k b] tl IH]; simpl; [reflexivity | rewrite IH; reflexivity]);
      rewrite Hls_eq in Hsw_exec;
      assert (Hall :
        (fix all_nc l :=
           match l with
           | nil => True
           | (_, b) :: tl =>
               (forall le0 m0 t0 le0' m0' out1,
                  ClightBigstep.exec_stmt fe ge e le0 m0 (to_clight_stmt b) t0 le0' m0' out1 ->
                  out1 <> Out_continue) /\ all_nc tl
           end) cases);
      [ clear - H Hnc; induction cases as [|[k b] tl IHc]; simpl in *; [exact I |];
        apply orb_false_elim in Hnc; destruct Hnc as [Hncb Hnctl];
        destruct H as [Hb Htl];
        split; [intros; eapply Hb; eauto | apply IHc; assumption]
      | assert (Hsel_sub : forall ls,
          (fix all_nc l :=
             match l with
             | nil => True
             | (_, b) :: tl =>
                 (forall le0 m0 t0 le0' m0' out1,
                    ClightBigstep.exec_stmt fe ge e le0 m0 (to_clight_stmt b) t0 le0' m0' out1 ->
                    out1 <> Out_continue) /\ all_nc tl
             end) ls ->
          exists ls', Clight.select_switch n (to_clight_ls ls) = to_clight_ls ls' /\
            (fix all_nc l :=
               match l with
               | nil => True
               | (_, b) :: tl =>
                   (forall le0 m0 t0 le0' m0' out1,
                      ClightBigstep.exec_stmt fe ge e le0 m0 (to_clight_stmt b) t0 le0' m0' out1 ->
                      out1 <> Out_continue) /\ all_nc tl
               end) ls');
        [ clear; intros ls Ha; unfold Clight.select_switch;
          assert (Hcase : forall l,
            (fix all_nc l0 :=
               match l0 with
               | nil => True
               | (_, b) :: tl =>
                   (forall le0 m0 t0 le0' m0' out1,
                      ClightBigstep.exec_stmt fe ge e le0 m0 (to_clight_stmt b) t0 le0' m0' out1 ->
                      out1 <> Out_continue) /\ all_nc tl
               end) l ->
            match Clight.select_switch_case n (to_clight_ls l) with
            | None => True
            | Some r => exists l', r = to_clight_ls l' /\
                (fix all_nc l0 :=
                   match l0 with
                   | nil => True
                   | (_, b) :: tl =>
                       (forall le0 m0 t0 le0' m0' out1,
                          ClightBigstep.exec_stmt fe ge e le0 m0 (to_clight_stmt b) t0 le0' m0' out1 ->
                          out1 <> Out_continue) /\ all_nc tl
                   end) l'
            end) by
            (induction l as [|[k b] tl IHl]; intros Ha0; simpl in *; [exact I |];
             destruct Ha0 as [Hb Htl];
             destruct k as [z|]; [|apply IHl; exact Htl];
             destruct (Coqlib.zeq z n);
             [exists ((Some z, b) :: tl); split; [reflexivity | split; assumption]
             | apply IHl; exact Htl]);
          pose proof (Hcase ls Ha) as Hc;
          destruct (Clight.select_switch_case n (to_clight_ls ls)) as [r|]; [exact Hc |];
          clear Hcase Hc;
          induction ls as [|[k b] tl IHl]; simpl in *;
          [ exists nil; split; [reflexivity | exact I]
          | destruct Ha as [Hb Htl]; destruct k as [z|]; [apply IHl; exact Htl |];
            exists ((None, b) :: tl); split; [reflexivity | split; assumption] ]
        | destruct (Hsel_sub cases Hall) as [ls' [Hsel' Hall']];
          rewrite Hsel' in Hsw_exec;
          assert (Hseq_nc : forall ls,
            (fix all_nc l :=
               match l with
               | nil => True
               | (_, b) :: tl =>
                   (forall le0 m0 t0 le0' m0' out1,
                      ClightBigstep.exec_stmt fe ge e le0 m0 (to_clight_stmt b) t0 le0' m0' out1 ->
                      out1 <> Out_continue) /\ all_nc tl
               end) ls ->
            forall le0 m0 t0 le0' m0' out1,
              ClightBigstep.exec_stmt fe ge e le0 m0
                (Clight.seq_of_labeled_statement (to_clight_ls ls)) t0 le0' m0' out1 ->
              out1 <> Out_continue) by
            (clear; intros ls; induction ls as [|[k b] tl IHl]; intros Ha0 le0 m0 t0 le0' m0' out1 Hx; simpl in *;
             [ inv Hx; discriminate
             | destruct Ha0 as [Hb Htl]; inv Hx; [eapply IHl; eauto | eapply Hb; eauto] ]);
          pose proof (Hseq_nc ls' Hall' _ _ _ _ _ _ Hsw_exec) as Hno;
          destruct out0; simpl; try discriminate; contradiction ] ]
    end.
Qed.

Lemma fold_loop_no_continue_fwd : forall fe ge e b inc,
  stmt_has_continue b = false ->
  stmt_has_continue inc = false ->
  forall le m t le' m' out,
    ClightBigstep.exec_stmt fe ge e le m
      (Clight.Sloop (to_clight_stmt b) (to_clight_stmt inc)) t le' m' out ->
    ClightBigstep.exec_stmt fe ge e le m
      (Clight.Sloop (Clight.Ssequence (to_clight_stmt b) (to_clight_stmt inc)) Clight.Sskip)
      t le' m' out.
Proof.
  intros fe ge e b inc Hncb Hnci le m t le' m' out Hexec.
  remember (Clight.Sloop (to_clight_stmt b) (to_clight_stmt inc)) as sl eqn:Esl.
  revert b inc Hncb Hnci Esl.
  induction Hexec using ClightBigstep.exec_stmt_ind2 with
    (P0 := fun _ _ _ _ _ _ => True);
    try exact I;
    intros b0 inc0 Hncb Hnci Esl; try discriminate;
    injection Esl as Eb Ei; subst.
  - (* stop1 *)
    eapply ClightBigstep.exec_Sloop_stop1.
    + apply ClightBigstep.exec_Sseq_2; [exact Hexec |].
      inv H; discriminate.
    + exact H.
  - (* stop2 *)
    assert (Hout1 : out1 = Out_normal).
    { inv H; [reflexivity |].
      exfalso. eapply exec_stmt_no_continue; [exact Hncb | exact Hexec1 | reflexivity]. }
    subst out1.
    eapply ClightBigstep.exec_Sloop_stop1.
    + eapply ClightBigstep.exec_Sseq_1; [exact Hexec1 | exact Hexec2].
    + exact H0.
  - (* loop *)
    assert (Hout1 : out1 = Out_normal).
    { inv H; [reflexivity |].
      exfalso. eapply exec_stmt_no_continue; [exact Hncb | exact Hexec1 | reflexivity]. }
    subst out1.
    replace (t1 ** t2 ** t3) with ((t1 ** t2) ** E0 ** t3).
    + eapply ClightBigstep.exec_Sloop_loop.
      * eapply ClightBigstep.exec_Sseq_1; [exact Hexec1 | exact Hexec2].
      * apply ClightBigstep.Out_normal_or_continue_N.
      * apply ClightBigstep.exec_Sskip.
      * eapply IHHexec3; eauto.
    + rewrite E0_left, Eapp_assoc. reflexivity.
Qed.

Lemma fold_loop_no_continue_bwd : forall fe ge e b inc,
  stmt_has_continue b = false ->
  stmt_has_continue inc = false ->
  forall le m t le' m' out,
    ClightBigstep.exec_stmt fe ge e le m
      (Clight.Sloop (Clight.Ssequence (to_clight_stmt b) (to_clight_stmt inc)) Clight.Sskip)
      t le' m' out ->
    ClightBigstep.exec_stmt fe ge e le m
      (Clight.Sloop (to_clight_stmt b) (to_clight_stmt inc)) t le' m' out.
Proof.
  intros fe ge e b inc Hncb Hnci le m t le' m' out Hexec.
  remember (Clight.Sloop (Clight.Ssequence (to_clight_stmt b) (to_clight_stmt inc)) Clight.Sskip)
    as sl eqn:Esl.
  revert b inc Hncb Hnci Esl.
  induction Hexec using ClightBigstep.exec_stmt_ind2 with
    (P0 := fun _ _ _ _ _ _ => True);
    try exact I;
    intros b0 inc0 Hncb Hnci Esl; try discriminate;
    injection Esl as Eb Ei; subst.
  - (* stop1 *)
    inv Hexec.
    + eapply ClightBigstep.exec_Sloop_stop2.
      * eassumption.
      * apply ClightBigstep.Out_normal_or_continue_N.
      * eassumption.
      * exact H.
    + eapply ClightBigstep.exec_Sloop_stop1; [eassumption | exact H].
  - (* stop2 *)
    inv Hexec2. inv H0.
  - (* loop *)
    inv Hexec2.
    inv Hexec1.
    + assert (Hout1 : out1 = Out_normal).
      { inv H; [reflexivity |].
        exfalso. eapply exec_stmt_no_continue; [exact Hnci | eassumption | reflexivity]. }
      subst out1.
      rewrite E0_left. rewrite Eapp_assoc.
      eapply ClightBigstep.exec_Sloop_loop.
      * eassumption.
      * apply ClightBigstep.Out_normal_or_continue_N.
      * eassumption.
      * eapply IHHexec3; eauto.
    + inv H; [contradiction |].
      exfalso. eapply exec_stmt_no_continue; [exact Hncb | eassumption | reflexivity].
Qed.

Theorem norm_loops_clight_sound : forall fe ge e s,
  stmt_exec_equiv fe ge e
    (to_clight_stmt s)
    (to_clight_stmt (norm_loops_clight s)).
Proof.
  intros fe ge e s.
  induction s using clight_stmt_ind_full; simpl;
    try apply stmt_exec_equiv_refl.
  - apply stmt_exec_equiv_Sseq; assumption.
  - apply stmt_exec_equiv_Sif; assumption.
  - (* KSLoop *)
    match goal with
    | |- stmt_exec_equiv _ _ _ (Clight.Sloop (to_clight_stmt ?lb) (to_clight_stmt ?li)) _ =>
      set (b' := norm_loops_clight lb);
      set (inc' := norm_loops_clight li)
    end.
    apply stmt_exec_equiv_trans with (s2 := Clight.Sloop (to_clight_stmt b') (to_clight_stmt inc')).
    + apply stmt_exec_equiv_Sloop; assumption.
    + destruct inc'; try apply stmt_exec_equiv_refl;
      destruct (stmt_has_continue b' || stmt_has_continue _) eqn:Enc;
      try apply stmt_exec_equiv_refl;
      apply orb_false_elim in Enc; destruct Enc as [Hncb Hnci];
      intro le; intros;
      (split;
       [ apply fold_loop_no_continue_fwd; assumption
       | apply fold_loop_no_continue_bwd; assumption ]).
  - apply stmt_exec_equiv_Sswitch.
    induction cases as [|[k b] tl IHc]; simpl in *; [exact I |].
    destruct H as [Hb Htl]. split; [reflexivity | split; [exact Hb | apply IHc; exact Htl]].
  - intros le m tr le' m' out; split; intro Hx; inv Hx.
Qed.

(* ========================================================================= *)
(* 8. Composed function-body normalization theorems                          *)
(* ========================================================================= *)

Theorem norm_clight_body_sound : forall fe ge e s le m t le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_clight_body s)) t le' m' out ->
  exists le1',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) t le1' m' out.
Proof.
  intros fe ge e s le m t le' m' out Hexec.
  unfold norm_clight_body in Hexec.
  apply norm_postinc_clight_sound in Hexec.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t le' m' out)) in Hexec.
  apply (proj2 (norm_loops_clight_sound fe ge e _ le m t le' m' out)) in Hexec.
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t le' m' out)) in Hexec.
  destruct (norm_shortcircuit_clight_sound fe ge e _ le m t le' m' out Hexec) as [le1 Hsc].
  apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m t le1 m' out)) in Hsc.
  apply (proj2 (norm_flip_neg_break_clight_sound fe ge e _ le m t le1 m' out)) in Hsc.
  exists le1; exact Hsc.
Qed.

Theorem norm_cil_body_sound : forall fe ge e ret_ty s le m t le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) t le' m' out ->
  exists le'' out',
    ClightBigstep.exec_stmt fe ge e le m
      (cil_to_clight_stmt (norm_cil_body ret_ty s)) t le'' m' out' /\
    (forall vres m0,
       ClightBigstep.outcome_result_value out (to_ctype ret_ty) vres m0 <->
       ClightBigstep.outcome_result_value out' (to_ctype ret_ty) vres m0).
Proof.
  intros fe ge e ret_ty s le m t le' m' out Hexec.
  unfold norm_cil_body.
  apply norm_reassoc_cil_sound in Hexec.
  destruct (norm_inline_retres_cil_sound fe ge e None (norm_reassoc_cil s) _ _ _ _ _ _ Hexec)
    as [le1 [H1 _]].
  destruct (norm_strip_trailing_void_return_sound fe ge e ret_ty _ _ _ _ _ _ _ H1)
    as [out' [H2 Hres]].
  apply norm_reassoc_cil_sound in H2.
  exists le1, out'. split; [exact H2 | exact Hres].
Qed.
