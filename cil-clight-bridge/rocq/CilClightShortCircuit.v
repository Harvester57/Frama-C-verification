(** * CilClightShortCircuit: Machine-checked CompCert 3.18 ClightBigstep
      normalizer for short-circuit boolean control flow (`&&` / `||`) and
      negated-condition branches emitted by stock CompCert 3.18 `-dclight`. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Values AST Events Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import CilBridgeTypes MachdepLockstep ClightEmbedding.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Decidable Clight temporary-read predicate (keyed on CompCert ident)    *)
(* ========================================================================= *)

Fixpoint sc_expr_reads_id (id : ident) (e : clight_expr) : bool :=
  match e with
  | KETemp k _ => Pos.eqb (pos_of_z k) id
  | KEDeref a _ | KEAddrof a _ | KEUnop _ a _ | KECast a _ | KEField a _ _ =>
      sc_expr_reads_id id a
  | KEBinop _ a b _ => sc_expr_reads_id id a || sc_expr_reads_id id b
  | KEConstInt _ _ | KEConstLong _ _ | KEConstFloat32 _ _ | KEConstFloat64 _ _
  | KEVar _ _ | KESizeof _ _ | KEAlignof _ _ => false
  end.

Fixpoint sc_expr_list_reads_id (id : ident) (es : list clight_expr) : bool :=
  match es with
  | nil => false
  | e :: tl => sc_expr_reads_id id e || sc_expr_list_reads_id id tl
  end.

Fixpoint sc_stmt_reads_id (id : ident) (s : clight_stmt) : bool :=
  match s with
  | KSSkip | KSBreak | KSContinue | KSAsm _ | KSGoto _ | KSReturn None => false
  | KSLabel _ s1 => sc_stmt_reads_id id s1
  | KSReturn (Some e) | KSSet _ e => sc_expr_reads_id id e
  | KSAssign l r => sc_expr_reads_id id l || sc_expr_reads_id id r
  | KSCall _ f args => sc_expr_reads_id id f || sc_expr_list_reads_id id args
  | KSVolatileLoad _ a _ => sc_expr_reads_id id a
  | KSVolatileStore a v _ => sc_expr_reads_id id a || sc_expr_reads_id id v
  | KSSeq a b | KSLoop a b => sc_stmt_reads_id id a || sc_stmt_reads_id id b
  | KSIf c t f =>
      sc_expr_reads_id id c || sc_stmt_reads_id id t || sc_stmt_reads_id id f
  | KSSwitch e cs =>
      sc_expr_reads_id id e ||
      (fix go l :=
         match l with
         | nil => false
         | (_, b) :: tl => sc_stmt_reads_id id b || go tl
         end) cs
  end.

Fixpoint sc_cases_reads_id (id : ident) (cs : list (option Z * clight_stmt)) : bool :=
  match cs with
  | nil => false
  | (_, b) :: tl => sc_stmt_reads_id id b || sc_cases_reads_id id tl
  end.

Lemma sc_stmt_reads_id_switch : forall id e cs,
  sc_stmt_reads_id id (KSSwitch e cs) = sc_expr_reads_id id e || sc_cases_reads_id id cs.
Proof.
  intros id e cs; simpl; f_equal.
  induction cs as [|[k b] tl IH]; [reflexivity | simpl; rewrite IH; reflexivity].
Qed.

Definition is_bool_btype (t : btype) : bool :=
  match t with
  | BTint BIBool BUnsigned false => true
  | _ => false
  end.

Definition is_i32s_btype (t : btype) : bool :=
  match t with
  | BTint BI32 BSigned false => true
  | _ => false
  end.

(* ========================================================================= *)
(* 2. Extractable Clight short-circuit and negated-if normalizer             *)
(* ========================================================================= *)

Definition rewrite_sc_pair_bool (s1 s2 : clight_stmt) : option (ident * clight_stmt) :=
  match s1, s2 with
  (* Pattern A1: if (a) { t = (_Bool)b; } else { t = 0; }; if (t) st else sf *)
  | KSIf a (KSSet t1 (KECast b tb)) (KSSet t2 (KEConstInt z0 tz0)),
    KSIf (KETemp t3 tt3) st sf =>
      let tid := pos_of_z t1 in
      if Z.gtb t1 0 && Z.eqb t1 t2 && Z.eqb t1 t3 &&
         is_bool_btype tb && Z.eqb z0 0 && is_i32s_btype tz0 && is_i32s_btype tt3 &&
         negb (sc_expr_reads_id tid a) && negb (sc_expr_reads_id tid b) &&
         negb (sc_stmt_reads_id tid st) && negb (sc_stmt_reads_id tid sf) then
        Some (tid, KSIf a (KSIf b st sf) sf)
      else None
  (* Pattern A2: if (a) { t = (_Bool)b; } else { t = 0; }; if (!t) sf else st *)
  | KSIf a (KSSet t1 (KECast b tb)) (KSSet t2 (KEConstInt z0 tz0)),
    KSIf (KEUnop BNotbool (KETemp t3 tt3) tun) sf st =>
      let tid := pos_of_z t1 in
      if Z.gtb t1 0 && Z.eqb t1 t2 && Z.eqb t1 t3 &&
         is_bool_btype tb && Z.eqb z0 0 && is_i32s_btype tz0 &&
         is_i32s_btype tt3 && is_i32s_btype tun &&
         negb (sc_expr_reads_id tid a) && negb (sc_expr_reads_id tid b) &&
         negb (sc_stmt_reads_id tid st) && negb (sc_stmt_reads_id tid sf) then
        Some (tid, KSIf a (KSIf b st sf) sf)
      else None
  (* Pattern B1: if (a) { t = 1; } else { t = (_Bool)b; }; if (t) st else sf *)
  | KSIf a (KSSet t1 (KEConstInt z1 tz1)) (KSSet t2 (KECast b tb)),
    KSIf (KETemp t3 tt3) st sf =>
      let tid := pos_of_z t1 in
      if Z.gtb t1 0 && Z.eqb t1 t2 && Z.eqb t1 t3 &&
         Z.eqb z1 1 && is_i32s_btype tz1 && is_bool_btype tb && is_i32s_btype tt3 &&
         negb (sc_expr_reads_id tid a) && negb (sc_expr_reads_id tid b) &&
         negb (sc_stmt_reads_id tid st) && negb (sc_stmt_reads_id tid sf) then
        Some (tid, KSIf a st (KSIf b st sf))
      else None
  (* Pattern B2: if (a) { t = 1; } else { t = (_Bool)b; }; if (!t) sf else st *)
  | KSIf a (KSSet t1 (KEConstInt z1 tz1)) (KSSet t2 (KECast b tb)),
    KSIf (KEUnop BNotbool (KETemp t3 tt3) tun) sf st =>
      let tid := pos_of_z t1 in
      if Z.gtb t1 0 && Z.eqb t1 t2 && Z.eqb t1 t3 &&
         Z.eqb z1 1 && is_i32s_btype tz1 && is_bool_btype tb &&
         is_i32s_btype tt3 && is_i32s_btype tun &&
         negb (sc_expr_reads_id tid a) && negb (sc_expr_reads_id tid b) &&
         negb (sc_stmt_reads_id tid st) && negb (sc_stmt_reads_id tid sf) then
        Some (tid, KSIf a st (KSIf b st sf))
      else None
  | _, _ => None
  end.

Fixpoint subst_set_to_assign (t lv : Z) (tlv : btype) (s : clight_stmt)
  : option clight_stmt :=
  match s with
  | KSSet t1 e1 =>
      if Z.eqb t1 t && btype_eqb (clight_typeof e1) tlv &&
         negb (sc_expr_reads_id (pos_of_z t) e1) then
        Some (KSAssign (KEVar lv tlv) e1)
      else None
  | KSIf c st sf =>
      if negb (sc_expr_reads_id (pos_of_z t) c) then
        match subst_set_to_assign t lv tlv st, subst_set_to_assign t lv tlv sf with
        | Some st', Some sf' => Some (KSIf c st' sf')
        | _, _ => None
        end
      else None
  | _ => None
  end.

Definition rewrite_assign_if (s1 s2 : clight_stmt) : option (ident * clight_stmt) :=
  match s1, s2 with
  | KSIf _ _ _, KSAssign (KEVar lv tlv) (KETemp t3 tt3) =>
      if Z.gtb t3 0 && Z.gtb lv 0 && negb (btype_volatile tlv) && btype_eqb tt3 tlv then
        match subst_set_to_assign t3 lv tlv s1 with
        | Some merged => Some (pos_of_z t3, merged)
        | None => None
        end
      else None
  | _, _ => None
  end.

Definition rewrite_sc_pair (s1 s2 : clight_stmt) : option (ident * clight_stmt) :=
  match rewrite_sc_pair_bool s1 s2 with
  | Some r => Some r
  | None => rewrite_assign_if s1 s2
  end.

Definition ids_disjoint_stmt (ids : list ident) (s : clight_stmt) : bool :=
  forallb (fun id => negb (sc_stmt_reads_id id s)) ids.

Definition ids_disjoint_expr (ids : list ident) (e : clight_expr) : bool :=
  forallb (fun id => negb (sc_expr_reads_id id e)) ids.

(* Single pass: tries direct short-circuit collapse at each `KSSeq` node; if none
   applies directly, recurses structurally into children and preserves disjointness
   of eliminated temp IDs across siblings and loop backedges. *)
Fixpoint norm_sc_aux (s : clight_stmt) : clight_stmt * list ident :=
  match s with
  | KSSeq a b =>
      let '(a1, ea) := norm_sc_aux a in
      let '(b1, eb) := norm_sc_aux b in
      let direct :=
        match ea, eb with
        | nil, nil =>
            match b with
            | KSSeq bh bt =>
                match rewrite_sc_pair a bh with
                | Some (t, merged) =>
                    if negb (sc_stmt_reads_id t bt) then Some (KSSeq merged bt, [t])
                    else None
                | None => None
                end
            | _ =>
                match rewrite_sc_pair a b with
                | Some (t, merged) => Some (merged, [t])
                | None => None
                end
            end
        | _, _ => None
        end in
      match direct with
      | Some res => res
      | None =>
          if ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1 then
            (KSSeq a1 b1, ea ++ eb)
          else if ids_disjoint_stmt ea b then
            (KSSeq a1 b, ea)
          else if ids_disjoint_stmt eb a then
            (KSSeq a b1, eb)
          else (KSSeq a b, nil)
      end
  | KSIf c t f =>
      let '(t1, et) := norm_sc_aux t in
      let '(f1, ef) := norm_sc_aux f in
      if ids_disjoint_expr et c && ids_disjoint_stmt et f1 &&
         ids_disjoint_expr ef c && ids_disjoint_stmt ef t1 then
        (KSIf c t1 f1, et ++ ef)
      else if ids_disjoint_expr et c && ids_disjoint_stmt et f then
        (KSIf c t1 f, et)
      else if ids_disjoint_expr ef c && ids_disjoint_stmt ef t then
        (KSIf c t f1, ef)
      else (KSIf c t f, nil)
  | KSLoop b inc =>
      let '(b1, eb) := norm_sc_aux b in
      let '(inc1, einc) := norm_sc_aux inc in
      if ids_disjoint_stmt eb inc1 && ids_disjoint_stmt einc b1 then
        (KSLoop b1 inc1, eb ++ einc)
      else if ids_disjoint_stmt eb inc then
        (KSLoop b1 inc, eb)
      else if ids_disjoint_stmt einc b then
        (KSLoop b inc1, einc)
      else (KSLoop b inc, nil)
  | other => (other, nil)
  end.

Definition norm_sc_pass (s : clight_stmt) : clight_stmt :=
  fst (norm_sc_aux s).

(* Normalize negated temp-condition single-arm `if (!$t) s else skip` -> `if ($t) skip else s`. *)
Fixpoint norm_flip_neg_if_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSIf (KEUnop BNotbool (KETemp tid tyt) (BTint BI32 BSigned false)) s1 KSSkip =>
      KSIf (KETemp tid tyt) KSSkip (norm_flip_neg_if_clight s1)
  | KSIf c t f => KSIf c (norm_flip_neg_if_clight t) (norm_flip_neg_if_clight f)
  | KSSeq a b => KSSeq (norm_flip_neg_if_clight a) (norm_flip_neg_if_clight b)
  | KSLabel l s1 => KSLabel l (norm_flip_neg_if_clight s1)
  | KSLoop b inc => KSLoop (norm_flip_neg_if_clight b) (norm_flip_neg_if_clight inc)
  | KSSwitch e cs =>
      KSSwitch e
        ((fix go l :=
            match l with
            | nil => nil
            | (k, b) :: tl => (k, norm_flip_neg_if_clight b) :: go tl
            end) cs)
  | other => other
  end.

Fixpoint norm_flip_neg_if_cases (cs : list (option Z * clight_stmt))
  : list (option Z * clight_stmt) :=
  match cs with
  | nil => nil
  | (k, b) :: tl => (k, norm_flip_neg_if_clight b) :: norm_flip_neg_if_cases tl
  end.

Lemma norm_flip_neg_if_switch_eq : forall e cs,
  norm_flip_neg_if_clight (KSSwitch e cs) = KSSwitch e (norm_flip_neg_if_cases cs).
Proof. intros e cs; simpl; f_equal. Qed.

Definition norm_shortcircuit_clight (s : clight_stmt) : clight_stmt :=
  norm_flip_neg_if_clight
    (norm_sc_pass (norm_sc_pass (norm_sc_pass (norm_sc_pass s)))).

(* ========================================================================= *)
(* 3. Temp-env agreement & CompCert eval_expr invariance lemmas              *)
(* ========================================================================= *)

Definition te_agree_on (P : ident -> Prop) (le1 le2 : Clight.temp_env) : Prop :=
  forall id, P id -> Maps.PTree.get id le1 = Maps.PTree.get id le2.

Lemma te_agree_on_refl : forall P le, te_agree_on P le le.
Proof. intros P le id _. reflexivity. Qed.

Lemma te_agree_on_sym : forall P le1 le2, te_agree_on P le1 le2 -> te_agree_on P le2 le1.
Proof. intros P le1 le2 H id Hid. symmetry. apply H, Hid. Qed.

Lemma te_agree_on_set_same : forall P le1 le2 id v,
  te_agree_on P le1 le2 ->
  te_agree_on P (Maps.PTree.set id v le1) (Maps.PTree.set id v le2).
Proof.
  intros P le1 le2 id v H k Hk.
  destruct (Pos.eq_dec k id) as [->|Hne].
  - rewrite !Maps.PTree.gss; reflexivity.
  - rewrite !Maps.PTree.gso by exact Hne; apply H, Hk.
Qed.

Lemma eval_expr_te_agree :
  forall ge e m le1 le2,
    (forall a v,
      Clight.eval_expr ge e le1 m a v ->
      forall ke, a = to_clight_expr ke ->
      (forall id, sc_expr_reads_id id ke = true ->
                  Maps.PTree.get id le1 = Maps.PTree.get id le2) ->
      Clight.eval_expr ge e le2 m a v) /\
    (forall a loc ofs bf,
      Clight.eval_lvalue ge e le1 m a loc ofs bf ->
      forall ke, a = to_clight_expr ke ->
      (forall id, sc_expr_reads_id id ke = true ->
                  Maps.PTree.get id le1 = Maps.PTree.get id le2) ->
      Clight.eval_lvalue ge e le2 m a loc ofs bf).
Proof.
  intros ge e m le1 le2.
  apply Clight.eval_expr_lvalue_ind; intros.
  - constructor.
  - constructor.
  - constructor.
  - constructor.
  - destruct ke; simpl in H0; try discriminate; inversion H0; subst.
    constructor; rewrite <- H1; [exact H | simpl; apply Pos.eqb_refl].
  - destruct ke; simpl in H1; try discriminate; inversion H1; subst.
    constructor; eapply H0; [reflexivity | exact H2].
  - destruct ke; simpl in H2; try discriminate; inversion H2; subst.
    econstructor; [eapply H0; [reflexivity | exact H3] | exact H1].
  - destruct ke; simpl in H4; try discriminate; inversion H4; subst.
    econstructor.
    + eapply H0; [reflexivity | intros id Hid; apply H5; simpl; rewrite Hid; reflexivity].
    + eapply H2; [reflexivity | intros id Hid; apply H5; simpl; rewrite Hid, orb_true_r; reflexivity].
    + exact H3.
  - destruct ke; simpl in H2; try discriminate; inversion H2; subst.
    econstructor; [eapply H0; [reflexivity | exact H3] | exact H1].
  - constructor.
  - constructor.
  - econstructor; [eapply H0; eassumption | exact H1].
  - constructor; exact H.
  - eapply Clight.eval_Evar_global; eassumption.
  - destruct ke; simpl in H1; try discriminate; inversion H1; subst.
    constructor; eapply H0; [reflexivity | exact H2].
  - destruct ke; simpl in H4; try discriminate; inversion H4; subst.
    eapply Clight.eval_Efield_struct; [eapply H0; [reflexivity | exact H5] | exact H1 | exact H2 | exact H3].
  - destruct ke; simpl in H4; try discriminate; inversion H4; subst.
    eapply Clight.eval_Efield_union; [eapply H0; [reflexivity | exact H5] | exact H1 | exact H2 | exact H3].
Qed.

Lemma eval_exprlist_te_agree : forall ge e m le1 le2 es tys vs,
  Clight.eval_exprlist ge e le1 m (map to_clight_expr es) tys vs ->
  (forall id, sc_expr_list_reads_id id es = true ->
              Maps.PTree.get id le1 = Maps.PTree.get id le2) ->
  Clight.eval_exprlist ge e le2 m (map to_clight_expr es) tys vs.
Proof.
  intros ge e m le1 le2 es.
  induction es as [|eh et IH]; intros tys vs Hev Hag; simpl in *.
  - inversion Hev; subst; constructor.
  - inversion Hev; subst; econstructor.
    + eapply (proj1 (eval_expr_te_agree ge e m le1 le2));
        [eassumption | reflexivity | intros id Hid; apply Hag; rewrite Hid; reflexivity].
    + eassumption.
    + apply IH; [eassumption | intros id Hid; apply Hag; rewrite Hid, orb_true_r; reflexivity].
Qed.

Fixpoint to_labeled_statements (cs : list (option Z * clight_stmt)) : Clight.labeled_statements :=
  match cs with
  | nil => Clight.LSnil
  | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_labeled_statements tl)
  end.

Lemma to_clight_switch_eq : forall e cs,
  to_clight_stmt (KSSwitch e cs) = Clight.Sswitch (to_clight_expr e) (to_labeled_statements cs).
Proof. intros e cs; simpl; f_equal. Qed.

Fixpoint seq_of_kcases (cs : list (option Z * clight_stmt)) : clight_stmt :=
  match cs with
  | nil => KSSkip
  | (_, b) :: tl => KSSeq b (seq_of_kcases tl)
  end.

Lemma to_clight_seq_of_kcases : forall cs,
  Clight.seq_of_labeled_statement (to_labeled_statements cs) =
  to_clight_stmt (seq_of_kcases cs).
Proof.
  induction cs as [|[k b] tl IH]; simpl; [reflexivity|].
  destruct k; simpl; rewrite IH; reflexivity.
Qed.

Lemma sc_stmt_reads_id_seq_kcases : forall id cs,
  sc_stmt_reads_id id (seq_of_kcases cs) = sc_cases_reads_id id cs.
Proof.
  intros id; induction cs as [|[k b] tl IH]; simpl; [reflexivity|].
  rewrite IH; reflexivity.
Qed.

Lemma select_switch_default_kcases : forall cs,
  exists cs',
    Clight.select_switch_default (to_labeled_statements cs) = to_labeled_statements cs' /\
    (forall id, sc_cases_reads_id id cs' = true -> sc_cases_reads_id id cs = true).
Proof.
  induction cs as [|[k b] tl IH]; simpl.
  - exists nil; split; [reflexivity | intros; discriminate].
  - destruct k; simpl.
    + destruct IH as [cs' [Heq Hsub]].
      exists cs'; split; [exact Heq | intros id Hid; rewrite (Hsub id Hid), orb_true_r; reflexivity].
    + exists ((None, b) :: tl); split; [reflexivity | intros id Hid; exact Hid].
Qed.

Lemma select_switch_case_kcases : forall n cs,
  match Clight.select_switch_case n (to_labeled_statements cs) with
  | None => True
  | Some sl =>
      exists cs',
        sl = to_labeled_statements cs' /\
        (forall id, sc_cases_reads_id id cs' = true -> sc_cases_reads_id id cs = true)
  end.
Proof.
  intros n; induction cs as [|[k b] tl IH]; simpl; [exact I|].
  destruct k as [kv|]; simpl.
  - destruct (zeq kv n).
    + exists ((Some kv, b) :: tl); split; [reflexivity | intros id Hid; exact Hid].
    + destruct (Clight.select_switch_case n (to_labeled_statements tl)); [|exact I].
      destruct IH as [cs' [Heq Hsub]].
      exists cs'; split; [exact Heq | intros id Hid; rewrite (Hsub id Hid), orb_true_r; reflexivity].
  - destruct (Clight.select_switch_case n (to_labeled_statements tl)); [|exact I].
    destruct IH as [cs' [Heq Hsub]].
    exists cs'; split; [exact Heq | intros id Hid; rewrite (Hsub id Hid), orb_true_r; reflexivity].
Qed.

Lemma select_switch_kcases : forall n cs,
  exists cs',
    Clight.select_switch n (to_labeled_statements cs) = to_labeled_statements cs' /\
    (forall id, sc_cases_reads_id id cs' = true -> sc_cases_reads_id id cs = true).
Proof.
  intros n cs. unfold Clight.select_switch.
  pose proof (select_switch_case_kcases n cs) as Hc.
  destruct (Clight.select_switch_case n (to_labeled_statements cs));
    [exact Hc | apply select_switch_default_kcases].
Qed.

Lemma exec_stmt_te_agree : forall fe ge e ks le1 le_tgt m tr le1' m' out,
  ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt ks) tr le1' m' out ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id ks = true -> P id) ->
    te_agree_on P le1 le_tgt ->
    exists le_tgt',
      ClightBigstep.exec_stmt fe ge e le_tgt m (to_clight_stmt ks) tr le_tgt' m' out /\
      te_agree_on P le1' le_tgt'.
Proof.
  intros fe ge e ks le1 le_tgt m tr le1' m' out Hexec.
  remember (to_clight_stmt ks) as s eqn:Hs.
  revert ks Hs le_tgt.
  induction Hexec; intros ks Hs le_tgt P Hread Hag;
    destruct ks as [|kl kr|kt kr|kret kf kargs|kvr kva kvt|kva kvr kvt|ks1 ks2|kc kt kf|kb ki|ke kcs| | |koe| | |klbl ks1];
    try (destruct koe as [kre|]);
    simpl in Hs; try discriminate; inversion Hs; subst;
    try (exists le_tgt; split; [constructor | exact Hag]; fail).
  - exists le_tgt; split; [|exact Hag].
    econstructor.
    + eapply (proj2 (eval_expr_te_agree ge e m _ le_tgt));
        [exact H | reflexivity | intros id Hid; apply Hag, Hread; simpl; rewrite Hid; reflexivity].
    + eapply (proj1 (eval_expr_te_agree ge e m _ le_tgt));
        [exact H0 | reflexivity | intros id Hid; apply Hag, Hread; simpl; rewrite Hid, orb_true_r; reflexivity].
    + exact H1.
    + exact H2.
  - exists (Maps.PTree.set (pos_of_z kt) v le_tgt); split.
    + constructor; eapply (proj1 (eval_expr_te_agree ge e m _ le_tgt));
        [exact H | reflexivity | intros id Hid; apply Hag, Hread; simpl; exact Hid].
    + apply te_agree_on_set_same; exact Hag.
  - exists (Clight.set_opttemp (option_map pos_of_z kret) vres le_tgt); split.
    + econstructor.
      * exact H.
      * eapply (proj1 (eval_expr_te_agree ge e m _ le_tgt));
          [exact H0 | reflexivity | intros id Hid; apply Hag, Hread; simpl; rewrite Hid; reflexivity].
      * eapply eval_exprlist_te_agree;
          [exact H1 | intros id Hid; apply Hag, Hread; simpl; rewrite Hid, orb_true_r; reflexivity].
      * exact H2.
      * exact H3.
      * exact H4.
    + destruct kret; simpl; [apply te_agree_on_set_same; exact Hag | exact Hag].
  - exists (Clight.set_opttemp (Some (pos_of_z kvr)) vres le_tgt); split.
    + eapply exec_Sbuiltin.
      * eapply eval_exprlist_te_agree with (es := [kva]);
          [exact H | intros id Hid; apply Hag, Hread; simpl in *; rewrite orb_false_r in Hid; exact Hid].
      * exact H0.
    + simpl; apply te_agree_on_set_same; exact Hag.
  - exists le_tgt; split; [|exact Hag].
    change le_tgt with (Clight.set_opttemp None vres le_tgt).
    eapply exec_Sbuiltin.
    + eapply eval_exprlist_te_agree with (es := [kva; kvr]);
        [exact H | intros id Hid; apply Hag, Hread; simpl in *; rewrite orb_false_r in Hid; exact Hid].
    + exact H0.
  - destruct (IHHexec1 ks1 eq_refl le_tgt P) as [le2m [H1 Hag1]].
    { intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity. }
    { exact Hag. }
    destruct (IHHexec2 ks2 eq_refl le2m P) as [le2' [H2 Hag2]].
    { intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity. }
    { exact Hag1. }
    exists le2'; split; [eapply exec_Sseq_1; eassumption | exact Hag2].
  - destruct (IHHexec ks1 eq_refl le_tgt P) as [le2' [H1 Hag1]].
    { intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity. }
    { exact Hag. }
    exists le2'; split; [eapply exec_Sseq_2; eassumption | exact Hag1].
  - destruct b.
    + destruct (IHHexec kt eq_refl le_tgt P) as [le2' [H1 Hag1]].
      { intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity. }
      { exact Hag. }
      exists le2'; split; [|exact Hag1].
      eapply exec_Sifthenelse with (b := true); [|exact H0 | exact H1].
      eapply (proj1 (eval_expr_te_agree ge e m _ le_tgt));
        [exact H | reflexivity | intros id Hid; apply Hag, Hread; simpl; rewrite Hid; reflexivity].
    + destruct (IHHexec kf eq_refl le_tgt P) as [le2' [H1 Hag1]].
      { intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity. }
      { exact Hag. }
      exists le2'; split; [|exact Hag1].
      eapply exec_Sifthenelse with (b := false); [|exact H0 | exact H1].
      eapply (proj1 (eval_expr_te_agree ge e m _ le_tgt));
        [exact H | reflexivity | intros id Hid; apply Hag, Hread; simpl; rewrite Hid; reflexivity].
  - exists le_tgt; split; [|exact Hag].
    econstructor; eapply (proj1 (eval_expr_te_agree ge e m _ le_tgt));
      [exact H | reflexivity | intros id Hid; apply Hag, Hread; simpl; exact Hid].
  - destruct (IHHexec kb eq_refl le_tgt P) as [le2' [H1 Hag1]].
    { intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity. }
    { exact Hag. }
    exists le2'; split; [eapply exec_Sloop_stop1; eassumption | exact Hag1].
  - destruct (IHHexec1 kb eq_refl le_tgt P) as [le2m [H1 Hag1]].
    { intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity. }
    { exact Hag. }
    destruct (IHHexec2 ki eq_refl le2m P) as [le2' [H2 Hag2]].
    { intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity. }
    { exact Hag1. }
    exists le2'; split; [eapply exec_Sloop_stop2; eassumption | exact Hag2].
  - destruct (IHHexec1 kb eq_refl le_tgt P) as [le2m [H1 Hag1]].
    { intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity. }
    { exact Hag. }
    destruct (IHHexec2 ki eq_refl le2m P) as [le2m2 [H2 Hag2]].
    { intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity. }
    { exact Hag1. }
    destruct (IHHexec3 (KSLoop kb ki) eq_refl le2m2 P) as [le2' [H3 Hag3]].
    { exact Hread. }
    { exact Hag2. }
    exists le2'; split; [eapply exec_Sloop_loop; eassumption | exact Hag3].
  - assert (Hls : (fix to_ls (l : list (option Z * clight_stmt)) : Clight.labeled_statements :=
        match l with
        | nil => Clight.LSnil
        | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl)
        end) kcs = to_labeled_statements kcs).
    { clear; induction kcs as [|[k b] tl IH]; [reflexivity | simpl; rewrite IH; reflexivity]. }
    rewrite Hls in *.
    destruct (select_switch_kcases n kcs) as [cs' [Hsel Hsub]].
    destruct (IHHexec (seq_of_kcases cs') (eq_trans (f_equal Clight.seq_of_labeled_statement Hsel) (to_clight_seq_of_kcases cs')) le_tgt P) as [le2' [H1 Hag1]].
    + intros id Hid; apply Hread; rewrite sc_stmt_reads_id_switch.
      rewrite sc_stmt_reads_id_seq_kcases in Hid.
      rewrite (Hsub id Hid), orb_true_r; reflexivity.
    + exact Hag.
    + exists le2'; split; [|exact Hag1].
      econstructor.
      * eapply (proj1 (eval_expr_te_agree ge e m _ le_tgt));
          [exact H | reflexivity | intros id Hid; apply Hag, Hread; rewrite sc_stmt_reads_id_switch; rewrite Hid; reflexivity].
      * exact H0.
      * exact H1.
Qed.

(* ========================================================================= *)
(* 4. Direct CompCert 3.18 ClightBigstep soundness proofs                    *)
(* ========================================================================= *)

Lemma sem_cast_bool_of_bool_val : forall v ty m b,
  Cop.bool_val v ty m = Some b ->
  Cop.sem_cast v ty (Tint IBool Unsigned noattr) m = Some (Val.of_bool b).
Proof.
  intros v ty m b Hbv.
  unfold Cop.sem_cast, Cop.classify_cast, Cop.bool_val, Cop.classify_bool in *.
  change Archi.ptr64 with true in *.
  destruct ty; try destruct i; try destruct f; simpl in *;
    destruct v; simpl in *; try discriminate;
    try (destruct (Mem.weak_valid_pointer m _ _); [|discriminate]);
    inversion Hbv; subst; unfold Val.of_bool, Vtrue, Vfalse;
    try (destruct (Int.eq _ _); reflexivity);
    try (destruct (Int64.eq _ _); reflexivity);
    try (destruct (Float.cmp _ _ _); reflexivity);
    try (destruct (Float32.cmp _ _ _); reflexivity);
    reflexivity.
Qed.

Lemma is_bool_btype_eq : forall t,
  is_bool_btype t = true -> t = BTint BIBool BUnsigned false.
Proof.
  destruct t as [|sz sg vol| | | | | | |]; simpl; try discriminate.
  destruct sz, sg, vol; simpl; try discriminate; reflexivity.
Qed.

Lemma is_i32s_btype_eq : forall t,
  is_i32s_btype t = true -> t = BTint BI32 BSigned false.
Proof.
  destruct t as [|sz sg vol| | | | | | |]; simpl; try discriminate.
  destruct sz, sg, vol; simpl; try discriminate; reflexivity.
Qed.

Lemma bool_val_of_bool_i32 : forall b m,
  Cop.bool_val (Val.of_bool b) (Tint I32 Signed noattr) m = Some b.
Proof.
  intros [] m; unfold Cop.bool_val, Cop.classify_bool, Val.of_bool, Vtrue, Vfalse; simpl;
    [rewrite Int.eq_false by discriminate | rewrite Int.eq_true]; reflexivity.
Qed.

Lemma sem_notbool_of_bool_val : forall v ty m b,
  Cop.bool_val v ty m = Some b ->
  Cop.sem_unary_operation Cop.Onotbool v ty m = Some (Val.of_bool (negb b)).
Proof.
  intros v ty m b Hbv.
  unfold Cop.sem_unary_operation, Cop.sem_notbool; rewrite Hbv; reflexivity.
Qed.

Lemma sem_notbool_of_bool_i32 : forall b m,
  Cop.sem_notbool (Val.of_bool b) (Tint I32 Signed noattr) m = Some (Val.of_bool (negb b)).
Proof.
  intros b m; unfold Cop.sem_notbool; rewrite bool_val_of_bool_i32; reflexivity.
Qed.

Lemma ids_disjoint_stmt_in : forall ids s id,
  ids_disjoint_stmt ids s = true ->
  In id ids ->
  sc_stmt_reads_id id s = false.
Proof.
  intros ids s id Hd Hin.
  unfold ids_disjoint_stmt in Hd; rewrite forallb_forall in Hd.
  specialize (Hd id Hin); apply negb_true_iff in Hd; exact Hd.
Qed.

Lemma ids_disjoint_expr_in : forall ids e id,
  ids_disjoint_expr ids e = true ->
  In id ids ->
  sc_expr_reads_id id e = false.
Proof.
  intros ids e id Hd Hin.
  unfold ids_disjoint_expr in Hd; rewrite forallb_forall in Hd.
  specialize (Hd id Hin); apply negb_true_iff in Hd; exact Hd.
Qed.

Lemma rewrite_sc_pair_bool_disjoint : forall s1 s2 t merged,
  rewrite_sc_pair_bool s1 s2 = Some (t, merged) ->
  sc_stmt_reads_id t merged = false.
Proof.
  intros s1 s2 t merged Hrw.
  unfold rewrite_sc_pair_bool in Hrw.
  destruct s1 as [| | | | | | |ea s1t s1f| | | | | | | |];
    [..];
    try (destruct s2; cbv beta iota zeta in Hrw; discriminate);
    destruct s1t as [| |t1 e1| | | | | | | | | | | | |];
    try (destruct s2; cbv beta iota zeta in Hrw; discriminate);
    destruct s1f as [| |t2 e2| | | | | | | | | | | | |];
    try (destruct s2; cbv beta iota zeta in Hrw; discriminate);
    destruct s2 as [| | | | | | |ec s2t s2f| | | | | | | |];
    cbv beta iota zeta in Hrw; try discriminate;
    destruct e1 as [z1 tz1| | | | | | | | | |eb tb| | |]; cbv beta iota zeta in Hrw; try discriminate;
    destruct e2 as [z0 tz0| | | | | | | | | |eb2 tb2| | |]; cbv beta iota zeta in Hrw; try discriminate;
    destruct ec as [| | | | |t3 tt3| | |u ec1 tun| | | | |]; cbv beta iota zeta in Hrw; try discriminate;
    try (destruct u; cbv beta iota zeta in Hrw; try discriminate;
         destruct ec1 as [| | | | |t3 tt3| | | | | | | |]; cbv beta iota zeta in Hrw; try discriminate);
    match type of Hrw with
    | (if ?cond then Some _ else None) = Some _ =>
        destruct cond eqn:Hg; [|discriminate];
        inversion Hrw; subst;
        repeat rewrite andb_true_iff in Hg;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        | H : negb _ = true |- _ => apply negb_true_iff in H
        end;
        simpl; repeat match goal with H : sc_expr_reads_id _ _ = false |- _ => rewrite H | H : sc_stmt_reads_id _ _ = false |- _ => rewrite H end;
        reflexivity
    end.
Qed.

Lemma subst_set_to_assign_disjoint : forall t lv tlv s merged,
  subst_set_to_assign t lv tlv s = Some merged ->
  sc_stmt_reads_id (pos_of_z t) merged = false.
Proof.
  intros t lv tlv; induction s; intros merged H; simpl in H; try discriminate.
  - destruct (Z.eqb tid t && btype_eqb (clight_typeof rhs) tlv && negb (sc_expr_reads_id (pos_of_z t) rhs)) eqn:Hg; [|discriminate].
    inversion H; subst; repeat rewrite andb_true_iff in Hg; destruct Hg as [[_ _] Hnr].
    apply negb_true_iff in Hnr; simpl; exact Hnr.
  - destruct (negb (sc_expr_reads_id (pos_of_z t) cond)) eqn:Hc; [|discriminate].
    destruct (subst_set_to_assign t lv tlv s1) as [st'|] eqn:Ht; [|discriminate].
    destruct (subst_set_to_assign t lv tlv s2) as [sf'|] eqn:Hf; [|discriminate].
    inversion H; subst; apply negb_true_iff in Hc; simpl.
    rewrite Hc, (IHs1 _ eq_refl), (IHs2 _ eq_refl); reflexivity.
Qed.

Lemma rewrite_sc_pair_disjoint : forall s1 s2 t merged,
  rewrite_sc_pair s1 s2 = Some (t, merged) ->
  sc_stmt_reads_id t merged = false.
Proof.
  intros s1 s2 t merged Hrw; unfold rewrite_sc_pair in Hrw.
  destruct (rewrite_sc_pair_bool s1 s2) as [[t' mb]|] eqn:Hb.
  - inversion Hrw; subst; eapply rewrite_sc_pair_bool_disjoint; exact Hb.
  - unfold rewrite_assign_if in Hrw.
    destruct s1; try discriminate; destruct s2; try discriminate.
    destruct lhs; try discriminate; destruct rhs; try discriminate.
    destruct (Z.gtb tid 0 && Z.gtb id 0 && negb (btype_volatile ty) && btype_eqb ty0 ty); [|discriminate].
    destruct (subst_set_to_assign tid id ty (KSIf cond s1_1 s1_2)) as [m0|] eqn:Hs; [|discriminate].
    inversion Hrw; subst; eapply subst_set_to_assign_disjoint; exact Hs.
Qed.

Lemma norm_sc_aux_disjoint : forall s s' elims id,
  norm_sc_aux s = (s', elims) ->
  In id elims ->
  sc_stmt_reads_id id s' = false.
Proof.
  induction s as [| | | | | |s1 IHs1 s2 IHs2|c s1 IHs1 s2 IHs2|s1 IHs1 s2 IHs2| | | | | | |];
    intros s' elims id Haux Hin; simpl in Haux;
    try (inversion Haux; subst; contradiction).
  - (* KSSeq *)
    destruct (norm_sc_aux s1) as [a1 ea] eqn:Ha.
    destruct (norm_sc_aux s2) as [b1 eb] eqn:Hb.
    remember (match ea, eb with
              | nil, nil =>
                  match s2 with
                  | KSSeq bh bt =>
                      match rewrite_sc_pair s1 bh with
                      | Some (t, merged) =>
                          if negb (sc_stmt_reads_id t bt) then Some (KSSeq merged bt, [t]) else None
                      | None => None
                      end
                  | _ =>
                      match rewrite_sc_pair s1 s2 with
                      | Some (t, merged) => Some (merged, [t])
                      | None => None
                      end
                  end
              | _, _ => None
              end) as dir eqn:Hdir.
    destruct dir as [[d_s d_e]|].
    + inversion Haux; subst; clear Haux.
      destruct ea, eb; try discriminate.
      destruct s2; try (
        destruct (rewrite_sc_pair s1 _) as [[t merged]|] eqn:Hrw; [|discriminate];
        inversion Hdir; subst; destruct Hin as [->|[]];
        eapply rewrite_sc_pair_disjoint; exact Hrw).
      destruct (rewrite_sc_pair s1 s2_1) as [[t merged]|] eqn:Hrw; [|discriminate].
      destruct (negb (sc_stmt_reads_id t s2_2)) eqn:Hnt; [|discriminate].
      inversion Hdir; subst; destruct Hin as [->|[]].
      apply negb_true_iff in Hnt; simpl.
      rewrite (rewrite_sc_pair_disjoint _ _ _ _ Hrw), Hnt; reflexivity.
    + destruct (ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1) eqn:E1.
      * inversion Haux; subst. apply andb_true_iff in E1 as [E1a E1b].
        simpl; apply in_app_iff in Hin as [Hin|Hin].
        -- rewrite (IHs1 _ _ _ eq_refl Hin), (ids_disjoint_stmt_in _ _ _ E1a Hin); reflexivity.
        -- rewrite (ids_disjoint_stmt_in _ _ _ E1b Hin), (IHs2 _ _ _ eq_refl Hin); reflexivity.
      * destruct (ids_disjoint_stmt ea s2) eqn:E2.
        -- inversion Haux; subst; simpl.
           rewrite (IHs1 _ _ _ eq_refl Hin), (ids_disjoint_stmt_in _ _ _ E2 Hin); reflexivity.
        -- destruct (ids_disjoint_stmt eb s1) eqn:E3.
           ++ inversion Haux; subst; simpl.
              rewrite (ids_disjoint_stmt_in _ _ _ E3 Hin), (IHs2 _ _ _ eq_refl Hin); reflexivity.
           ++ inversion Haux; subst; contradiction.
  - (* KSIf *)
    destruct (norm_sc_aux s1) as [t1 et] eqn:Ht.
    destruct (norm_sc_aux s2) as [f1 ef] eqn:Hf.
    destruct (ids_disjoint_expr et c && ids_disjoint_stmt et f1 &&
              ids_disjoint_expr ef c && ids_disjoint_stmt ef t1) eqn:H1.
    + inversion Haux; subst.
      repeat rewrite andb_true_iff in H1; destruct H1 as [[[Hec Hef1] Hfc] Hft1].
      simpl; apply in_app_iff in Hin as [Hin|Hin].
      * rewrite (ids_disjoint_expr_in _ _ _ Hec Hin), (IHs1 _ _ _ eq_refl Hin),
                (ids_disjoint_stmt_in _ _ _ Hef1 Hin); reflexivity.
      * rewrite (ids_disjoint_expr_in _ _ _ Hfc Hin), (ids_disjoint_stmt_in _ _ _ Hft1 Hin),
                (IHs2 _ _ _ eq_refl Hin); reflexivity.
    + destruct (ids_disjoint_expr et c && ids_disjoint_stmt et s2) eqn:H2.
      * inversion Haux; subst. apply andb_true_iff in H2 as [Hec Hfs].
        simpl; rewrite (ids_disjoint_expr_in _ _ _ Hec Hin), (IHs1 _ _ _ eq_refl Hin),
                       (ids_disjoint_stmt_in _ _ _ Hfs Hin); reflexivity.
      * destruct (ids_disjoint_expr ef c && ids_disjoint_stmt ef s1) eqn:H3.
        -- inversion Haux; subst. apply andb_true_iff in H3 as [Hfc Hts].
           simpl; rewrite (ids_disjoint_expr_in _ _ _ Hfc Hin), (ids_disjoint_stmt_in _ _ _ Hts Hin),
                          (IHs2 _ _ _ eq_refl Hin); reflexivity.
        -- inversion Haux; subst; contradiction.
  - (* KSLoop *)
    destruct (norm_sc_aux s1) as [b1 eb] eqn:Hb.
    destruct (norm_sc_aux s2) as [inc1 einc] eqn:Hinc.
    destruct (ids_disjoint_stmt eb inc1 && ids_disjoint_stmt einc b1) eqn:H1.
    + inversion Haux; subst. apply andb_true_iff in H1 as [Hbi Hib].
      simpl; apply in_app_iff in Hin as [Hin|Hin].
      * rewrite (IHs1 _ _ _ eq_refl Hin), (ids_disjoint_stmt_in _ _ _ Hbi Hin); reflexivity.
      * rewrite (ids_disjoint_stmt_in _ _ _ Hib Hin), (IHs2 _ _ _ eq_refl Hin); reflexivity.
    + destruct (ids_disjoint_stmt eb s2) eqn:H2.
      * inversion Haux; subst.
        simpl; rewrite (IHs1 _ _ _ eq_refl Hin), (ids_disjoint_stmt_in _ _ _ H2 Hin); reflexivity.
      * destruct (ids_disjoint_stmt einc s1) eqn:H3.
        -- inversion Haux; subst.
           simpl; rewrite (ids_disjoint_stmt_in _ _ _ H3 Hin), (IHs2 _ _ _ eq_refl Hin); reflexivity.
        -- inversion Haux; subst; contradiction.
Qed.

Lemma rewrite_sc_pair_bool_sound : forall fe ge e s1 s2 t merged le1 le2 m tr le2' m' out,
  rewrite_sc_pair_bool s1 s2 = Some (t, merged) ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id merged = true -> P id) ->
    ~ P t ->
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt merged) tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge e s1 s2 t merged le1 le2 m tr le2' m' out Hrw P Hread HnotP Hag Hexec.
  assert (Hagree_expr : forall ke v,
    (forall id, sc_expr_reads_id id ke = true -> P id) ->
    Clight.eval_expr ge e le2 m (to_clight_expr ke) v ->
    Clight.eval_expr ge e le1 m (to_clight_expr ke) v).
  { intros ke v Hk Hev.
    eapply (proj1 (eval_expr_te_agree ge e m le2 le1)); [exact Hev | reflexivity|].
    intros id Hid; symmetry; apply Hag, Hk, Hid. }
  assert (Hrun_branch : forall ks v_t le1m,
    le1m = Maps.PTree.set t v_t le1 ->
    (forall id, sc_stmt_reads_id id ks = true -> P id) ->
    ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt ks) tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge e le1m m (to_clight_stmt ks) tr le1' m' out /\
      te_agree_on P le1' le2').
  { intros ks v_t le1m Hle1m Hk Hx.
    destruct (exec_stmt_te_agree fe ge e ks le2 le1m m tr le2' m' out Hx P Hk) as [le1' [Hx1 Hag1]].
    - intros id Hid; rewrite Hle1m, Maps.PTree.gso; [symmetry; apply Hag, Hid | intro Heq; subst; contradiction].
    - exists le1'; split; [exact Hx1 | apply te_agree_on_sym; exact Hag1]. }
  unfold rewrite_sc_pair_bool in Hrw.
  destruct s1 as [| | | | | | |ea s1t s1f| | | | | | | |];
    try (destruct s2; cbv beta iota zeta in Hrw; discriminate);
    destruct s1t as [| |t1 e1| | | | | | | | | | | | |];
    try (destruct s2; cbv beta iota zeta in Hrw; discriminate);
    destruct s1f as [| |t2 e2| | | | | | | | | | | | |];
    try (destruct s2; cbv beta iota zeta in Hrw; discriminate);
    destruct s2 as [| | | | | | |ec s2t s2f| | | | | | | |];
    cbv beta iota zeta in Hrw; try discriminate;
    destruct e1 as [z1 tz1| | | | | | | | | |eb tb| | |]; cbv beta iota zeta in Hrw; try discriminate;
    destruct e2 as [z0 tz0| | | | | | | | | |eb2 tb2| | |]; cbv beta iota zeta in Hrw; try discriminate;
    destruct ec as [| | | | |t3 tt3| | |u ec1 tun| | | | |]; cbv beta iota zeta in Hrw; try discriminate;
    try (destruct u; cbv beta iota zeta in Hrw; try discriminate;
         destruct ec1 as [| | | | |t3 tt3| | | | | | | |]; cbv beta iota zeta in Hrw; try discriminate).
  - (* Pattern B1: t = 1 | t = (_Bool)eb2 ; if (t) s2t else s2f *)
    cbv beta zeta in Hrw;
    match type of Hrw with (if ?cond then Some _ else None) = Some _ => destruct cond eqn:Hg; [|discriminate] end.
    inversion Hrw; subst t merged; clear Hrw.
    repeat rewrite andb_true_iff in Hg;
      repeat match goal with H : _ /\ _ |- _ => destruct H | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H; subst | H : is_bool_btype _ = true |- _ => apply is_bool_btype_eq in H; subst | H : is_i32s_btype _ = true |- _ => apply is_i32s_btype_eq in H; subst end.
    inversion Hexec; subst.
    assert (Heva1 : Clight.eval_expr ge e le1 m (to_clight_expr ea) v1)
      by (apply Hagree_expr; [intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | assumption]).
    destruct b as [|].
    + destruct (Hrun_branch s2t (Vint (Int.repr 1)) _ eq_refl) as [le1' [Hst Hag']].
      { intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity. } { assumption. }
      exists le1'; split; [|exact Hag'].
      eapply exec_Sseq_1 with (t1 := E0) (t2 := tr).
      * eapply exec_Sifthenelse with (b := true); [exact Heva1 | assumption | eapply exec_Sset; apply Clight.eval_Econst_int].
      * eapply exec_Sifthenelse with (b := true); [apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | apply (bool_val_of_bool_i32 true) | exact Hst].
    + match goal with Hbr : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inversion Hbr; subst end.
      assert (Hevb1 : Clight.eval_expr ge e le1 m (to_clight_expr eb2) v0)
        by (apply Hagree_expr; [intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | assumption]).
      destruct b as [|].
      * destruct (Hrun_branch s2t (Val.of_bool true) _ eq_refl) as [le1' [Hst Hag']].
        { intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity. } { assumption. }
        exists le1'; split; [|exact Hag'].
        eapply exec_Sseq_1 with (t1 := E0) (t2 := tr).
        -- eapply exec_Sifthenelse with (b := false); [exact Heva1 | assumption | eapply exec_Sset; eapply Clight.eval_Ecast; [exact Hevb1 | eapply sem_cast_bool_of_bool_val; eassumption]].
        -- eapply exec_Sifthenelse with (b := true); [apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | apply (bool_val_of_bool_i32 true) | exact Hst].
      * destruct (Hrun_branch s2f (Val.of_bool false) _ eq_refl) as [le1' [Hsf Hag']].
        { intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity. } { assumption. }
        exists le1'; split; [|exact Hag'].
        eapply exec_Sseq_1 with (t1 := E0) (t2 := tr).
        -- eapply exec_Sifthenelse with (b := false); [exact Heva1 | assumption | eapply exec_Sset; eapply Clight.eval_Ecast; [exact Hevb1 | eapply sem_cast_bool_of_bool_val; eassumption]].
        -- eapply exec_Sifthenelse with (b := false); [apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | apply (bool_val_of_bool_i32 false) | exact Hsf].
  - (* Pattern B2: t = 1 | t = (_Bool)eb2 ; if (!t) s2t else s2f *)
    cbv beta zeta in Hrw;
    match type of Hrw with (if ?cond then Some _ else None) = Some _ => destruct cond eqn:Hg; [|discriminate] end.
    inversion Hrw; subst t merged; clear Hrw.
    repeat rewrite andb_true_iff in Hg;
      repeat match goal with H : _ /\ _ |- _ => destruct H | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H; subst | H : is_bool_btype _ = true |- _ => apply is_bool_btype_eq in H; subst | H : is_i32s_btype _ = true |- _ => apply is_i32s_btype_eq in H; subst end.
    inversion Hexec; subst.
    assert (Heva1 : Clight.eval_expr ge e le1 m (to_clight_expr ea) v1)
      by (apply Hagree_expr; [intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | assumption]).
    destruct b as [|].
    + destruct (Hrun_branch s2f (Vint (Int.repr 1)) _ eq_refl) as [le1' [Hst Hag']].
      { intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity. } { assumption. }
      exists le1'; split; [|exact Hag'].
      eapply exec_Sseq_1 with (t1 := E0) (t2 := tr).
      * eapply exec_Sifthenelse with (b := true); [exact Heva1 | assumption | eapply exec_Sset; apply Clight.eval_Econst_int].
      * eapply exec_Sifthenelse with (b := false);
          [eapply Clight.eval_Eunop; [apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | apply (sem_notbool_of_bool_i32 true)]
          | apply (bool_val_of_bool_i32 false) | exact Hst].
    + match goal with Hbr : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inversion Hbr; subst end.
      assert (Hevb1 : Clight.eval_expr ge e le1 m (to_clight_expr eb2) v0)
        by (apply Hagree_expr; [intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | assumption]).
      destruct b as [|].
      * destruct (Hrun_branch s2f (Val.of_bool true) _ eq_refl) as [le1' [Hst Hag']].
        { intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity. } { assumption. }
        exists le1'; split; [|exact Hag'].
        eapply exec_Sseq_1 with (t1 := E0) (t2 := tr).
        -- eapply exec_Sifthenelse with (b := false); [exact Heva1 | assumption | eapply exec_Sset; eapply Clight.eval_Ecast; [exact Hevb1 | eapply sem_cast_bool_of_bool_val; eassumption]].
        -- eapply exec_Sifthenelse with (b := false);
             [eapply Clight.eval_Eunop; [apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | apply (sem_notbool_of_bool_i32 true)]
             | apply (bool_val_of_bool_i32 false) | exact Hst].
      * destruct (Hrun_branch s2t (Val.of_bool false) _ eq_refl) as [le1' [Hsf Hag']].
        { intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity. } { assumption. }
        exists le1'; split; [|exact Hag'].
        eapply exec_Sseq_1 with (t1 := E0) (t2 := tr).
        -- eapply exec_Sifthenelse with (b := false); [exact Heva1 | assumption | eapply exec_Sset; eapply Clight.eval_Ecast; [exact Hevb1 | eapply sem_cast_bool_of_bool_val; eassumption]].
        -- eapply exec_Sifthenelse with (b := true);
             [eapply Clight.eval_Eunop; [apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | apply (sem_notbool_of_bool_i32 false)]
             | apply (bool_val_of_bool_i32 true) | exact Hsf].
  - (* Pattern A1: t = (_Bool)eb | t = 0 ; if (t) s2t else s2f *)
    cbv beta zeta in Hrw;
    match type of Hrw with (if ?cond then Some _ else None) = Some _ => destruct cond eqn:Hg; [|discriminate] end.
    inversion Hrw; subst t merged; clear Hrw.
    repeat rewrite andb_true_iff in Hg;
      repeat match goal with H : _ /\ _ |- _ => destruct H | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H; subst | H : is_bool_btype _ = true |- _ => apply is_bool_btype_eq in H; subst | H : is_i32s_btype _ = true |- _ => apply is_i32s_btype_eq in H; subst end.
    inversion Hexec; subst.
    assert (Heva1 : Clight.eval_expr ge e le1 m (to_clight_expr ea) v1)
      by (apply Hagree_expr; [intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | assumption]).
    destruct b as [|].
    + match goal with Hbr : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inversion Hbr; subst end.
      assert (Hevb1 : Clight.eval_expr ge e le1 m (to_clight_expr eb) v0)
        by (apply Hagree_expr; [intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | assumption]).
      destruct b as [|].
      * destruct (Hrun_branch s2t (Val.of_bool true) _ eq_refl) as [le1' [Hst Hag']].
        { intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity. } { assumption. }
        exists le1'; split; [|exact Hag'].
        eapply exec_Sseq_1 with (t1 := E0) (t2 := tr).
        -- eapply exec_Sifthenelse with (b := true); [exact Heva1 | assumption | eapply exec_Sset; eapply Clight.eval_Ecast; [exact Hevb1 | eapply sem_cast_bool_of_bool_val; eassumption]].
        -- eapply exec_Sifthenelse with (b := true); [apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | apply (bool_val_of_bool_i32 true) | exact Hst].
      * destruct (Hrun_branch s2f (Val.of_bool false) _ eq_refl) as [le1' [Hsf Hag']].
        { intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity. } { assumption. }
        exists le1'; split; [|exact Hag'].
        eapply exec_Sseq_1 with (t1 := E0) (t2 := tr).
        -- eapply exec_Sifthenelse with (b := true); [exact Heva1 | assumption | eapply exec_Sset; eapply Clight.eval_Ecast; [exact Hevb1 | eapply sem_cast_bool_of_bool_val; eassumption]].
        -- eapply exec_Sifthenelse with (b := false); [apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | apply (bool_val_of_bool_i32 false) | exact Hsf].
    + destruct (Hrun_branch s2f (Vint (Int.repr 0)) _ eq_refl) as [le1' [Hsf Hag']].
      { intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity. } { assumption. }
      exists le1'; split; [|exact Hag'].
      eapply exec_Sseq_1 with (t1 := E0) (t2 := tr).
      * eapply exec_Sifthenelse with (b := false); [exact Heva1 | assumption | eapply exec_Sset; apply Clight.eval_Econst_int].
      * eapply exec_Sifthenelse with (b := false); [apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | apply (bool_val_of_bool_i32 false) | exact Hsf].
  - (* Pattern A2: t = (_Bool)eb | t = 0 ; if (!t) s2t else s2f *)
    cbv beta zeta in Hrw;
    match type of Hrw with (if ?cond then Some _ else None) = Some _ => destruct cond eqn:Hg; [|discriminate] end.
    inversion Hrw; subst t merged; clear Hrw.
    repeat rewrite andb_true_iff in Hg;
      repeat match goal with H : _ /\ _ |- _ => destruct H | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H; subst | H : is_bool_btype _ = true |- _ => apply is_bool_btype_eq in H; subst | H : is_i32s_btype _ = true |- _ => apply is_i32s_btype_eq in H; subst end.
    inversion Hexec; subst.
    assert (Heva1 : Clight.eval_expr ge e le1 m (to_clight_expr ea) v1)
      by (apply Hagree_expr; [intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | assumption]).
    destruct b as [|].
    + match goal with Hbr : exec_stmt _ _ _ _ _ (Sifthenelse _ _ _) _ _ _ _ |- _ => inversion Hbr; subst end.
      assert (Hevb1 : Clight.eval_expr ge e le1 m (to_clight_expr eb) v0)
        by (apply Hagree_expr; [intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | assumption]).
      destruct b as [|].
      * destruct (Hrun_branch s2f (Val.of_bool true) _ eq_refl) as [le1' [Hst Hag']].
        { intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity. } { assumption. }
        exists le1'; split; [|exact Hag'].
        eapply exec_Sseq_1 with (t1 := E0) (t2 := tr).
        -- eapply exec_Sifthenelse with (b := true); [exact Heva1 | assumption | eapply exec_Sset; eapply Clight.eval_Ecast; [exact Hevb1 | eapply sem_cast_bool_of_bool_val; eassumption]].
        -- eapply exec_Sifthenelse with (b := false);
             [eapply Clight.eval_Eunop; [apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | apply (sem_notbool_of_bool_i32 true)]
             | apply (bool_val_of_bool_i32 false) | exact Hst].
      * destruct (Hrun_branch s2t (Val.of_bool false) _ eq_refl) as [le1' [Hsf Hag']].
        { intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity. } { assumption. }
        exists le1'; split; [|exact Hag'].
        eapply exec_Sseq_1 with (t1 := E0) (t2 := tr).
        -- eapply exec_Sifthenelse with (b := true); [exact Heva1 | assumption | eapply exec_Sset; eapply Clight.eval_Ecast; [exact Hevb1 | eapply sem_cast_bool_of_bool_val; eassumption]].
        -- eapply exec_Sifthenelse with (b := true);
             [eapply Clight.eval_Eunop; [apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | apply (sem_notbool_of_bool_i32 false)]
             | apply (bool_val_of_bool_i32 true) | exact Hsf].
    + destruct (Hrun_branch s2t (Vint (Int.repr 0)) _ eq_refl) as [le1' [Hsf Hag']].
      { intros id Hid; apply Hread; simpl; rewrite Hid, !orb_true_r; reflexivity. } { assumption. }
      exists le1'; split; [|exact Hag'].
      eapply exec_Sseq_1 with (t1 := E0) (t2 := tr).
      * eapply exec_Sifthenelse with (b := false); [exact Heva1 | assumption | eapply exec_Sset; apply Clight.eval_Econst_int].
      * eapply exec_Sifthenelse with (b := true);
          [eapply Clight.eval_Eunop; [apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | apply (sem_notbool_of_bool_i32 false)]
          | apply (bool_val_of_bool_i32 true) | exact Hsf].
Qed.

Lemma subst_set_to_assign_sound : forall fe ge e t lv tlv s merged le1 le2 m tr le2' m' out,
  subst_set_to_assign t lv tlv s = Some merged ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id merged = true -> P id) ->
    ~ P (pos_of_z t) ->
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt merged) tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge e le1 m
        (to_clight_stmt (KSSeq s (KSAssign (KEVar lv tlv) (KETemp t tlv)))) tr le1' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge e t lv tlv; induction s; intros merged le1 le2 m tr le2' m' out Hs P Hread HnotP Hag Hexec;
    simpl in Hs; try discriminate.
  - destruct (Z.eqb tid t && btype_eqb (clight_typeof rhs) tlv && negb (sc_expr_reads_id (pos_of_z t) rhs)) eqn:Hg; [|discriminate].
    inversion Hs; subst merged; repeat rewrite andb_true_iff in Hg; destruct Hg as [[Htid Hty] _].
    apply Z.eqb_eq in Htid; apply btype_eqb_eq in Hty; subst tid.
    inversion Hexec; subst.
    assert (Hev1 : Clight.eval_expr ge e le1 m (to_clight_expr rhs) v2).
    { eapply (proj1 (eval_expr_te_agree ge e m _ le1));
        [eassumption | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; exact Hid]. }
    assert (Hlv1 : Clight.eval_lvalue ge e (Maps.PTree.set (pos_of_z t) v2 le1) m (to_clight_expr (KEVar lv (clight_typeof rhs))) loc ofs bf).
    { eapply (proj2 (eval_expr_te_agree ge e m _ _)); [eassumption | reflexivity | intros id Hid; simpl in Hid; discriminate]. }
    exists (Maps.PTree.set (pos_of_z t) v2 le1); split.
    + eapply exec_Sseq_1 with (t1 := E0) (t2 := E0); [eapply exec_Sset; exact Hev1 |].
      eapply exec_Sassign; [exact Hlv1 | apply Clight.eval_Etempvar; rewrite Maps.PTree.gss; reflexivity | | eassumption].
      simpl; rewrite to_clight_expr_typeof in *; eassumption.
    + intros id Hid; rewrite Maps.PTree.gso; [apply Hag, Hid | intro Heq; subst; contradiction].
  - destruct (negb (sc_expr_reads_id (pos_of_z t) cond)) eqn:Hc; [|discriminate].
    destruct (subst_set_to_assign t lv tlv s1) as [st'|] eqn:Ht; [|discriminate].
    destruct (subst_set_to_assign t lv tlv s2) as [sf'|] eqn:Hf; [|discriminate].
    inversion Hs; subst merged.
    inversion Hexec; subst.
    assert (Hevc : Clight.eval_expr ge e le1 m (to_clight_expr cond) v1).
    { eapply (proj1 (eval_expr_te_agree ge e m le2 le1));
        [eassumption | reflexivity | intros id Hid; symmetry; apply Hag, Hread; simpl; rewrite Hid; reflexivity]. }
    destruct b.
    + destruct (IHs1 st' le1 le2 m tr le2' m' out eq_refl P
                  (fun id Hid => Hread id (orb_true_intro _ _ (or_introl (orb_true_intro _ _ (or_intror Hid)))))
                  HnotP Hag) as [le1' [Hx1 Hag1]]; [assumption|].
      inversion Hx1; subst; [| match goal with H2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s1) _ _ _ _ |- _ =>
          exists le1'; split; [eapply exec_Sseq_2; [eapply exec_Sifthenelse with (b := true); eassumption | assumption] | exact Hag1] end].
      exists le1'; split; [|exact Hag1].
      eapply exec_Sseq_1; [eapply exec_Sifthenelse with (b := true); eassumption | eassumption].
    + destruct (IHs2 sf' le1 le2 m tr le2' m' out eq_refl P
                  (fun id Hid => Hread id (orb_true_intro _ _ (or_intror Hid)))
                  HnotP Hag) as [le1' [Hx2 Hag2]]; [assumption|].
      inversion Hx2; subst; [| match goal with H2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt s2) _ _ _ _ |- _ =>
          exists le1'; split; [eapply exec_Sseq_2; [eapply exec_Sifthenelse with (b := false); eassumption | assumption] | exact Hag2] end].
      exists le1'; split; [|exact Hag2].
      eapply exec_Sseq_1; [eapply exec_Sifthenelse with (b := false); eassumption | eassumption].
Qed.

Lemma rewrite_sc_pair_sound : forall fe ge e s1 s2 t merged le1 le2 m tr le2' m' out,
  rewrite_sc_pair s1 s2 = Some (t, merged) ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id merged = true -> P id) ->
    ~ P t ->
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt merged) tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge e s1 s2 t merged le1 le2 m tr le2' m' out Hrw P Hread HnotP Hag Hexec.
  unfold rewrite_sc_pair in Hrw.
  destruct (rewrite_sc_pair_bool s1 s2) as [[t' mb]|] eqn:Hb.
  - inversion Hrw; subst; eapply rewrite_sc_pair_bool_sound; eassumption.
  - unfold rewrite_assign_if in Hrw.
    destruct s1; try discriminate; destruct s2; try discriminate.
    destruct lhs; try discriminate; destruct rhs; try discriminate.
    destruct (Z.gtb tid 0 && Z.gtb id 0 && negb (btype_volatile ty) && btype_eqb ty0 ty) eqn:Hg; [|discriminate].
    repeat rewrite andb_true_iff in Hg; destruct Hg as [[[_ _] _] Hty]; apply btype_eqb_eq in Hty; subst ty0.
    destruct (subst_set_to_assign tid id ty (KSIf cond s1_1 s1_2)) as [m0|] eqn:Hs; [|discriminate].
    inversion Hrw; subst; eapply subst_set_to_assign_sound; eassumption.
Qed.

Lemma exec_stmt_seq_assoc_l2r : forall fe ge e s1 s2 s3 le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (Ssequence (Ssequence s1 s2) s3) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (Ssequence s1 (Ssequence s2 s3)) tr le' m' out.
Proof.
  intros fe ge e s1 s2 s3 le m tr le' m' out H.
  inversion H; subst.
  - match goal with
    | H12 : ClightBigstep.exec_stmt _ _ _ _ _ (Ssequence s1 s2) _ _ _ Out_normal,
      H3 : ClightBigstep.exec_stmt _ _ _ _ _ s3 _ _ _ _ |- _ =>
        inversion H12; subst;
        [ rewrite Eapp_assoc; eapply exec_Sseq_1; [eassumption | eapply exec_Sseq_1; eassumption]
        | exfalso; eauto ]
    end.
  - match goal with
    | H12 : ClightBigstep.exec_stmt _ _ _ _ _ (Ssequence s1 s2) _ _ _ _ |- _ =>
        inversion H12; subst;
        [ eapply exec_Sseq_1; [eassumption | eapply exec_Sseq_2; eassumption]
        | eapply exec_Sseq_2; eassumption ]
    end.
Qed.

Lemma exec_loop_sim : forall fe ge e b1 b2 inc1 inc2 P,
  (forall l1 l2 m0 t0 l2' m0' o0,
    te_agree_on P l1 l2 ->
    ClightBigstep.exec_stmt fe ge e l2 m0 (to_clight_stmt b2) t0 l2' m0' o0 ->
    exists l1', ClightBigstep.exec_stmt fe ge e l1 m0 (to_clight_stmt b1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
  (forall l1 l2 m0 t0 l2' m0' o0,
    te_agree_on P l1 l2 ->
    ClightBigstep.exec_stmt fe ge e l2 m0 (to_clight_stmt inc2) t0 l2' m0' o0 ->
    exists l1', ClightBigstep.exec_stmt fe ge e l1 m0 (to_clight_stmt inc1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
  forall le1 le2 m tr le2' m' out,
    te_agree_on P le1 le2 ->
    ClightBigstep.exec_stmt fe ge e le2 m (Sloop (to_clight_stmt b2) (to_clight_stmt inc2)) tr le2' m' out ->
    exists le1',
      ClightBigstep.exec_stmt fe ge e le1 m (Sloop (to_clight_stmt b1) (to_clight_stmt inc1)) tr le1' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge e b1 b2 inc1 inc2 P Hb Hinc le1 le2 m tr le2' m' out Hag Hexec.
  remember (Sloop (to_clight_stmt b2) (to_clight_stmt inc2)) as sl eqn:Hsl.
  revert le1 Hag.
  induction Hexec; intros l_orig Hag; try discriminate; inversion Hsl; subst.
  - destruct (Hb _ _ _ _ _ _ _ Hag Hexec) as [le1' [H1 Hag1]].
    exists le1'; split; [eapply exec_Sloop_stop1; eassumption | exact Hag1].
  - destruct (Hb _ _ _ _ _ _ _ Hag Hexec1) as [le1m [H1 Hag1]].
    destruct (Hinc _ _ _ _ _ _ _ Hag1 Hexec2) as [le1' [H2 Hag2]].
    exists le1'; split; [eapply exec_Sloop_stop2; eassumption | exact Hag2].
  - destruct (Hb _ _ _ _ _ _ _ Hag Hexec1) as [le1m [H1 Hag1]].
    destruct (Hinc _ _ _ _ _ _ _ Hag1 Hexec2) as [le1m2 [H2 Hag2]].
    destruct (IHHexec3 Hb Hinc eq_refl le1m2 Hag2) as [le1' [H3 Hag3]].
    exists le1'; split; [eapply exec_Sloop_loop; eassumption | exact Hag3].
Qed.

Lemma norm_sc_aux_sound : forall fe ge e s s' elims,
  norm_sc_aux s = (s', elims) ->
  forall P : ident -> Prop,
    (forall id, sc_stmt_reads_id id s' = true -> P id) ->
    (forall id, In id elims -> ~ P id) ->
    forall le1 le2 m tr le2' m' out,
      te_agree_on P le1 le2 ->
      ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt s') tr le2' m' out ->
      exists le1',
        ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt s) tr le1' m' out /\
        te_agree_on P le1' le2'.
Proof.
  intros fe ge e s.
  induction s as [| | | | | |s1 IHs1 s2 IHs2|c s1 IHs1 s2 IHs2|s1 IHs1 s2 IHs2| | | | | | |];
    intros s' elims Haux P Hread HnotP le1 le2 m tr le2' m' out Hag Hexec;
    simpl in Haux;
    try (inversion Haux; subst;
         destruct (exec_stmt_te_agree fe ge e _ le2 le1 m tr le2' m' out Hexec P Hread (te_agree_on_sym _ _ _ Hag))
           as [le1' [Hx1 Hag1]];
         exists le1'; split; [exact Hx1 | apply te_agree_on_sym; exact Hag1]).
  - (* KSSeq *)
    destruct (norm_sc_aux s1) as [a1 ea] eqn:Ha.
    destruct (norm_sc_aux s2) as [b1 eb] eqn:Hb.
    remember (match ea, eb with
              | nil, nil =>
                  match s2 with
                  | KSSeq bh bt =>
                      match rewrite_sc_pair s1 bh with
                      | Some (t, merged) =>
                          if negb (sc_stmt_reads_id t bt) then Some (KSSeq merged bt, [t]) else None
                      | None => None
                      end
                  | _ =>
                      match rewrite_sc_pair s1 s2 with
                      | Some (t, merged) => Some (merged, [t])
                      | None => None
                      end
                  end
              | _, _ => None
              end) as dir eqn:Hdir.
    destruct dir as [[d_s d_e]|].
    + inversion Haux; subst; clear Haux.
      destruct ea, eb; try discriminate.
      destruct s2; try (
        destruct (rewrite_sc_pair s1 _) as [[t merged]|] eqn:Hrw; [|discriminate];
        inversion Hdir; subst;
        eapply rewrite_sc_pair_sound;
          [exact Hrw | exact Hread | apply HnotP; left; reflexivity | exact Hag | exact Hexec]).
      (* s2 = KSSeq s2_1 s2_2 *)
      destruct (rewrite_sc_pair s1 s2_1) as [[t merged]|] eqn:Hrw; [|discriminate].
      destruct (negb (sc_stmt_reads_id t s2_2)) eqn:Hnt; [|discriminate].
      inversion Hdir; subst.
      inversion Hexec; subst.
      * lazymatch goal with
        | Hm : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt merged) ?t1 ?le0 ?m1 Out_normal,
          Hs2 : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1 (to_clight_stmt s2_2) ?t2 _ _ _ |- _ =>
            destruct (rewrite_sc_pair_sound fe ge e s1 s2_1 t merged le1 le2 m t1 le0 m1 Out_normal
                        Hrw P (fun id Hid => Hread id (orb_true_intro _ _ (or_introl Hid)))
                        (HnotP t (or_introl eq_refl)) Hag Hm) as [le1m [H1m Hag1m]];
            destruct (exec_stmt_te_agree fe ge e s2_2 le0 le1m m1 t2 le2' m' out Hs2 P
                        (fun id Hid => Hread id (orb_true_intro _ _ (or_intror Hid)))
                        (te_agree_on_sym _ _ _ Hag1m)) as [le1' [H2' Hag2']];
            exists le1'; split; [|apply te_agree_on_sym; exact Hag2'];
            apply exec_stmt_seq_assoc_l2r; eapply exec_Sseq_1; eassumption
        end.
      * lazymatch goal with
        | Hm : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt merged) tr _ _ out |- _ =>
            destruct (rewrite_sc_pair_sound fe ge e s1 s2_1 t merged le1 le2 m tr le2' m' out
                        Hrw P (fun id Hid => Hread id (orb_true_intro _ _ (or_introl Hid)))
                        (HnotP t (or_introl eq_refl)) Hag Hm) as [le1' [H1' Hag1']];
            exists le1'; split; [|exact Hag1'];
            apply exec_stmt_seq_assoc_l2r; eapply exec_Sseq_2; eassumption
        end.
    + assert (Hseq_run : forall a2 b2,
        (forall l1 l2 m0 t0 l2' m0' o0,
          te_agree_on P l1 l2 ->
          ClightBigstep.exec_stmt fe ge e l2 m0 (to_clight_stmt a2) t0 l2' m0' o0 ->
          exists l1', ClightBigstep.exec_stmt fe ge e l1 m0 (to_clight_stmt s1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
        (forall l1 l2 m0 t0 l2' m0' o0,
          te_agree_on P l1 l2 ->
          ClightBigstep.exec_stmt fe ge e l2 m0 (to_clight_stmt b2) t0 l2' m0' o0 ->
          exists l1', ClightBigstep.exec_stmt fe ge e l1 m0 (to_clight_stmt s2) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
        ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSSeq a2 b2)) tr le2' m' out ->
        exists le1', ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (KSSeq s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2').
      { intros a2 b2 Hsa Hsb Hxs. inversion Hxs; subst.
        - lazymatch goal with
          | Ha2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt a2) _ _ _ Out_normal,
            Hb2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt b2) _ _ _ _ |- _ =>
              destruct (Hsa _ _ _ _ _ _ _ Hag Ha2) as [l1m [H1m Hag1m]];
              destruct (Hsb _ _ _ _ _ _ _ Hag1m Hb2) as [l1' [H2' Hag2']];
              exists l1'; split; [eapply exec_Sseq_1; eassumption | exact Hag2']
          end.
        - lazymatch goal with
          | Ha2 : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt a2) _ _ _ _ |- _ =>
              destruct (Hsa _ _ _ _ _ _ _ Hag Ha2) as [l1' [H1' Hag1']];
              exists l1'; split; [eapply exec_Sseq_2; eassumption | exact Hag1']
          end. }
      destruct (ids_disjoint_stmt ea b1 && ids_disjoint_stmt eb a1) eqn:E1.
      * inversion Haux; subst.
        eapply Hseq_run; [| |exact Hexec].
        -- intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity
                                | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption].
        -- intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity
                                | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption].
      * destruct (ids_disjoint_stmt ea s2) eqn:E2.
        -- inversion Haux; subst. eapply Hseq_run; [| |exact Hexec].
           ++ intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | exact HnotP | eassumption | eassumption].
           ++ intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0.
              destruct (exec_stmt_te_agree fe ge e s2 l2 l1 m0 t0 l2' m0' o0 Hx0 P
                          (fun id Hid => Hread id (orb_true_intro _ _ (or_intror Hid))) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]].
              exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
        -- destruct (ids_disjoint_stmt eb s1) eqn:E3.
           ++ inversion Haux; subst. eapply Hseq_run; [| |exact Hexec].
              ** intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0.
                 destruct (exec_stmt_te_agree fe ge e s1 l2 l1 m0 t0 l2' m0' o0 Hx0 P
                             (fun id Hid => Hread id (orb_true_intro _ _ (or_introl Hid))) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]].
                 exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
              ** intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption].
           ++ inversion Haux; subst.
              destruct (exec_stmt_te_agree fe ge e (KSSeq s1 s2) le2 le1 m tr le2' m' out Hexec P Hread (te_agree_on_sym _ _ _ Hag)) as [l1' [H1 H2]].
              exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
  - (* KSIf *)
    destruct (norm_sc_aux s1) as [t1 et] eqn:Ht.
    destruct (norm_sc_aux s2) as [f1 ef] eqn:Hf.
    assert (Hif_run : forall t2 f2,
      (forall id, sc_expr_reads_id id c = true -> P id) ->
      (forall l1 l2 m0 t0 l2' m0' o0,
        te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge e l2 m0 (to_clight_stmt t2) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge e l1 m0 (to_clight_stmt s1) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      (forall l1 l2 m0 t0 l2' m0' o0,
        te_agree_on P l1 l2 ->
        ClightBigstep.exec_stmt fe ge e l2 m0 (to_clight_stmt f2) t0 l2' m0' o0 ->
        exists l1', ClightBigstep.exec_stmt fe ge e l1 m0 (to_clight_stmt s2) t0 l1' m0' o0 /\ te_agree_on P l1' l2') ->
      ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSIf c t2 f2)) tr le2' m' out ->
      exists le1', ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (KSIf c s1 s2)) tr le1' m' out /\ te_agree_on P le1' le2').
    { intros t2 f2 Hc Hst Hsf Hxi. inversion Hxi; subst.
      lazymatch goal with
      | Hev : Clight.eval_expr _ _ _ _ (to_clight_expr c) ?v1,
        Hbv : Cop.bool_val ?v1 _ _ = Some ?bv,
        Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ =>
          assert (Hevc : Clight.eval_expr ge e le1 m (to_clight_expr c) v1)
            by (eapply (proj1 (eval_expr_te_agree ge e m le2 le1));
                [exact Hev | reflexivity | intros id Hid; symmetry; apply Hag, Hc, Hid]);
          destruct bv;
          [ destruct (Hst _ _ _ _ _ _ _ Hag Hbr) as [l1' [H1 H2]];
            exists l1'; split; [eapply exec_Sifthenelse with (b := true); eassumption | exact H2]
          | destruct (Hsf _ _ _ _ _ _ _ Hag Hbr) as [l1' [H1 H2]];
            exists l1'; split; [eapply exec_Sifthenelse with (b := false); eassumption | exact H2] ]
      end. }
    destruct (ids_disjoint_expr et c && ids_disjoint_stmt et f1 &&
              ids_disjoint_expr ef c && ids_disjoint_stmt ef t1) eqn:E1.
    + inversion Haux; subst. eapply Hif_run; [| | |exact Hexec].
      * intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity.
      * intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity
                              | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption].
      * intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity
                              | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption].
    + destruct (ids_disjoint_expr et c && ids_disjoint_stmt et s2) eqn:E2.
      * inversion Haux; subst. eapply Hif_run; [| | |exact Hexec].
        -- intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity.
        -- intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption].
        -- intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0.
           destruct (exec_stmt_te_agree fe ge e s2 l2 l1 m0 t0 l2' m0' o0 Hx0 P
                       (fun id Hid => Hread id (orb_true_intro _ _ (or_intror Hid))) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]].
           exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
      * destruct (ids_disjoint_expr ef c && ids_disjoint_stmt ef s1) eqn:E3.
        -- inversion Haux; subst. eapply Hif_run; [| | |exact Hexec].
           ++ intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity.
           ++ intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0.
              destruct (exec_stmt_te_agree fe ge e s1 l2 l1 m0 t0 l2' m0' o0 Hx0 P
                          (fun id Hid => Hread id (orb_true_intro _ _ (or_introl (orb_true_intro _ _ (or_intror Hid))))) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]].
              exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
           ++ intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption].
        -- inversion Haux; subst.
           destruct (exec_stmt_te_agree fe ge e (KSIf c s1 s2) le2 le1 m tr le2' m' out Hexec P Hread (te_agree_on_sym _ _ _ Hag)) as [l1' [H1 H2]].
           exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
  - (* KSLoop *)
    destruct (norm_sc_aux s1) as [b1 eb] eqn:Hb.
    destruct (norm_sc_aux s2) as [inc1 einc] eqn:Hinc.
    destruct (ids_disjoint_stmt eb inc1 && ids_disjoint_stmt einc b1) eqn:E1.
    + inversion Haux; subst. eapply exec_loop_sim; [| |exact Hag | exact Hexec].
      * intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity
                              | intros id Hin; apply HnotP, in_app_iff; left; exact Hin | eassumption | eassumption].
      * intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity
                              | intros id Hin; apply HnotP, in_app_iff; right; exact Hin | eassumption | eassumption].
    + destruct (ids_disjoint_stmt eb s2) eqn:E2.
      * inversion Haux; subst. eapply exec_loop_sim; [| |exact Hag | exact Hexec].
        -- intros; eapply IHs1; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid; reflexivity | exact HnotP | eassumption | eassumption].
        -- intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0.
           destruct (exec_stmt_te_agree fe ge e s2 l2 l1 m0 t0 l2' m0' o0 Hx0 P
                       (fun id Hid => Hread id (orb_true_intro _ _ (or_intror Hid))) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]].
           exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
      * destruct (ids_disjoint_stmt einc s1) eqn:E3.
        -- inversion Haux; subst. eapply exec_loop_sim; [| |exact Hag | exact Hexec].
           ++ intros l1 l2 m0 t0 l2' m0' o0 H0 Hx0.
              destruct (exec_stmt_te_agree fe ge e s1 l2 l1 m0 t0 l2' m0' o0 Hx0 P
                          (fun id Hid => Hread id (orb_true_intro _ _ (or_introl Hid))) (te_agree_on_sym _ _ _ H0)) as [l1' [H1 H2]].
              exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
           ++ intros; eapply IHs2; [exact eq_refl | intros id Hid; apply Hread; simpl; rewrite Hid, orb_true_r; reflexivity | exact HnotP | eassumption | eassumption].
        -- inversion Haux; subst.
           destruct (exec_stmt_te_agree fe ge e (KSLoop s1 s2) le2 le1 m tr le2' m' out Hexec P Hread (te_agree_on_sym _ _ _ Hag)) as [l1' [H1 H2]].
           exists l1'; split; [exact H1 | apply te_agree_on_sym; exact H2].
Qed.

Theorem norm_sc_pass_sound : forall fe ge e ks le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_sc_pass ks)) tr le' m' out ->
  exists le1',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt ks) tr le1' m' out.
Proof.
  intros fe ge e ks le m tr le' m' out Hexec.
  unfold norm_sc_pass in Hexec.
  destruct (norm_sc_aux ks) as [ks' elims] eqn:Haux.
  simpl in Hexec.
  destruct (norm_sc_aux_sound fe ge e ks ks' elims Haux
              (fun id => ~ In id elims)
              (fun id Hid Hin =>
                 Bool.diff_false_true (eq_trans (eq_sym (norm_sc_aux_disjoint ks ks' elims id Haux Hin)) Hid))
              (fun id Hin Hnot => Hnot Hin)
              le le m tr le' m' out (te_agree_on_refl _ le) Hexec) as [le1' [Hx _]].
  exists le1'; exact Hx.
Qed.

Lemma norm_flip_neg_if_spec : forall c s1 s2,
  (exists tid tyt, c = KEUnop BNotbool (KETemp tid tyt) (BTint BI32 BSigned false) /\ s2 = KSSkip /\
    norm_flip_neg_if_clight (KSIf c s1 s2) = KSIf (KETemp tid tyt) KSSkip (norm_flip_neg_if_clight s1)) \/
  norm_flip_neg_if_clight (KSIf c s1 s2) =
    KSIf c (norm_flip_neg_if_clight s1) (norm_flip_neg_if_clight s2).
Proof.
  intros c s1 s2; simpl.
  destruct c as [| | | | | | | |u c1 ty| | | | |]; try (right; reflexivity).
  destruct u; try (right; reflexivity).
  destruct c1 as [| | | | |tid tyt| | | | | | | |]; try (right; reflexivity).
  destruct ty as [|sz sg vol| | | | | | |]; try (right; reflexivity).
  destruct sz, sg, vol; try (right; reflexivity).
  destruct s2; [left; exists tid, tyt; repeat split; reflexivity | right; reflexivity..].
Qed.

Lemma to_clight_norm_flip_switch : forall ke kcs,
  to_clight_stmt (norm_flip_neg_if_clight (KSSwitch ke kcs)) =
  Clight.Sswitch (to_clight_expr ke) (to_labeled_statements (norm_flip_neg_if_cases kcs)).
Proof.
  intros ke kcs; rewrite norm_flip_neg_if_switch_eq; simpl; f_equal.
Qed.

Lemma norm_flip_neg_if_clight_sound : forall fe ge e ks le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_flip_neg_if_clight ks)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt ks) tr le' m' out.
Proof.
  intros fe ge e ks le m tr le' m' out Hexec.
  remember (to_clight_stmt (norm_flip_neg_if_clight ks)) as s eqn:Hs.
  revert ks Hs.
  induction Hexec; intros ks Hs;
    destruct ks as [| | | | | |ks1 ks2|cond ks1 ks2|kl1 kl2|ke kcs| | |koe| | |klbl ks1];
    try (match type of Hs with
         | _ = to_clight_stmt (norm_flip_neg_if_clight (KSIf ?c ?a ?b)) =>
             destruct (norm_flip_neg_if_spec c a b) as [[? [? [_ [_ Hif]]]] | Hif];
             rewrite Hif in Hs; simpl in Hs; discriminate
         end);
    simpl in Hs; try discriminate;
    try (inversion Hs; subst; econstructor; eauto; fail);
    try (inversion Hs; subst; eapply exec_Sloop_stop1; [apply IHHexec; reflexivity | assumption]; fail);
    try (inversion Hs; subst; eapply exec_Sloop_stop2; [apply IHHexec1; reflexivity | assumption | apply IHHexec2; reflexivity | assumption]; fail);
    try (inversion Hs; subst; eapply exec_Sloop_loop; [apply IHHexec1; reflexivity | assumption | apply IHHexec2; reflexivity | apply (IHHexec3 (KSLoop kl1 kl2)); reflexivity]; fail);
    try (destruct koe; simpl in Hs; [discriminate | econstructor; eauto]; fail);
    try (destruct koe; simpl in Hs; [inversion Hs; subst; econstructor; eauto | discriminate]; fail).
  - (* KSIf *)
    destruct (norm_flip_neg_if_spec cond ks1 ks2) as [[tid [tyt [Hc [Hs2 Hif]]]] | Hif].
    + subst cond ks2.
      change (Sifthenelse a s1 s2 = to_clight_stmt (norm_flip_neg_if_clight (KSIf (KEUnop BNotbool (KETemp tid tyt) (BTint BI32 BSigned false)) ks1 KSSkip))) in Hs.
      rewrite Hif in Hs; simpl in Hs; inversion Hs; subst; clear Hs.
      destruct b.
      * eapply exec_Sifthenelse with (b := false).
        -- eapply Clight.eval_Eunop; [exact H | apply (sem_notbool_of_bool_val _ _ _ true H0)].
        -- apply (bool_val_of_bool_i32 false).
        -- exact Hexec.
      * eapply exec_Sifthenelse with (b := true).
        -- eapply Clight.eval_Eunop; [exact H | apply (sem_notbool_of_bool_val _ _ _ false H0)].
        -- apply (bool_val_of_bool_i32 true).
        -- apply IHHexec; reflexivity.
    + change (Sifthenelse a s1 s2 = to_clight_stmt (norm_flip_neg_if_clight (KSIf cond ks1 ks2))) in Hs.
      rewrite Hif in Hs; simpl in Hs; inversion Hs; subst; clear Hs.
      destruct b;
        [ eapply exec_Sifthenelse with (b := true); [exact H | exact H0 | apply IHHexec; reflexivity]
        | eapply exec_Sifthenelse with (b := false); [exact H | exact H0 | apply IHHexec; reflexivity] ].
  - (* KSSwitch *)
    lazymatch type of Hs with
    | Clight.Sswitch ?ea ?esl = _ =>
        change (Clight.Sswitch ea esl = to_clight_stmt (norm_flip_neg_if_clight (KSSwitch ke kcs))) in Hs
    end.
    rewrite to_clight_norm_flip_switch in Hs.
    inversion Hs; subst; clear Hs.
    assert (Hsw : forall cs, exists cs_orig,
      Clight.select_switch n (to_labeled_statements cs) = to_labeled_statements cs_orig /\
      Clight.select_switch n (to_labeled_statements (norm_flip_neg_if_cases cs)) =
      to_labeled_statements (norm_flip_neg_if_cases cs_orig)).
    { clear. intro cs. unfold Clight.select_switch.
      assert (Hsc : forall l,
        (Clight.select_switch_case n (to_labeled_statements l) = None /\
         Clight.select_switch_case n (to_labeled_statements (norm_flip_neg_if_cases l)) = None) \/
        exists l',
          Clight.select_switch_case n (to_labeled_statements l) = Some (to_labeled_statements l') /\
          Clight.select_switch_case n (to_labeled_statements (norm_flip_neg_if_cases l)) =
          Some (to_labeled_statements (norm_flip_neg_if_cases l'))).
      { induction l as [|[k b] tl IH]; simpl; [left; split; reflexivity|].
        destruct k as [kv|]; simpl.
        - destruct (zeq kv n); [right; exists ((Some kv, b) :: tl); split; reflexivity | exact IH].
        - exact IH. }
      destruct (Hsc cs) as [[Hn1 Hn2] | [l' [Hs1 Hs2]]].
      - rewrite Hn1, Hn2.
        assert (Hsd : forall l, exists l',
          Clight.select_switch_default (to_labeled_statements l) = to_labeled_statements l' /\
          Clight.select_switch_default (to_labeled_statements (norm_flip_neg_if_cases l)) =
          to_labeled_statements (norm_flip_neg_if_cases l')).
        { induction l as [|[k b] tl IH]; simpl; [exists nil; split; reflexivity|].
          destruct k; simpl; [exact IH | exists ((None, b) :: tl); split; reflexivity]. }
        apply Hsd.
      - rewrite Hs1, Hs2. exists l'; split; reflexivity. }
    destruct (Hsw kcs) as [cs_orig [Ho1 Ho2]].
    assert (Hseq_eq : forall cs,
      to_clight_stmt (norm_flip_neg_if_clight (seq_of_kcases cs)) =
      Clight.seq_of_labeled_statement (to_labeled_statements (norm_flip_neg_if_cases cs))).
    { clear; induction cs as [|[k b] tl IH]; simpl; [reflexivity|].
      destruct k; simpl; rewrite IH; reflexivity. }
    rewrite to_clight_switch_eq.
    econstructor; [exact H | exact H0|].
    rewrite Ho1, to_clight_seq_of_kcases.
    apply IHHexec.
    rewrite Ho2, <- Hseq_eq; reflexivity.
Qed.

Theorem norm_shortcircuit_clight_sound : forall fe ge e ks le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_shortcircuit_clight ks)) tr le' m' out ->
  exists le1',
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt ks) tr le1' m' out.
Proof.
  intros fe ge e ks le m tr le' m' out Hexec.
  unfold norm_shortcircuit_clight in Hexec.
  apply norm_flip_neg_if_clight_sound in Hexec.
  destruct (norm_sc_pass_sound _ _ _ _ _ _ _ _ _ _ Hexec) as [l1 H1].
  destruct (norm_sc_pass_sound _ _ _ _ _ _ _ _ _ _ H1) as [l2 H2].
  destruct (norm_sc_pass_sound _ _ _ _ _ _ _ _ _ _ H2) as [l3 H3].
  destruct (norm_sc_pass_sound _ _ _ _ _ _ _ _ _ _ H3) as [l4 H4].
  exists l4; exact H4.
Qed.
