From Stdlib Require Import ZArith List Bool Lia PeanoNat.
From compcert.lib Require Import Coqlib Maps Integers Floats.
From compcert.common Require Import AST Values Memory Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From SpecializedPluginsVerified Require Import
  SpBase SpAorai SpAoraiProof SpInstantiate SpAcslImporter
  SpInoutCallgraph SpLoopAnalysis SpNontermMisc.
Import ListNotations.
Open Scope Z_scope.

(** * SpecializedPluginsCompCertBridge: Direct Bridge to Upstream CompCert 3.18.

    Links Stage 46 (SpecializedPlugins_core) verified plugin models directly to
    upstream [coq-compcert.3.18] ([Integers], [Floats], [Values], [Memory],
    [Cop], [Clight], [ClightBigstep.exec_stmt]) with ZERO manual CompCert mirrors:
    1. [compcert_aorai_cond_simplify_preserves_eval] &
       [compcert_aorai_trace_preservation]: Aorai guard simplification and
       automaton sync/trace preservation over [Clight.eval_expr] and
       [ClightBigstep.exec_stmt].
    2. [compcert_mem_store_disjoint_load],
       [compcert_instantiate_memmove_refinement],
       [compcert_instantiate_memset_refinement], &
       [compcert_instantiate_memcmp_float_witness]: Instantiate memory
       separation, overlapping [memmove] / [memset] refinement over
       [Mem.loadbytes]/[Mem.storebytes], and IEEE-754 [+0.0]/[-0.0]
       foundation over [Floats.Float] for SP-12 and SP-35.
    3. [compcert_inout_noninterference]: two-execution relational
       non-interference for [SpInoutCallgraph.inout_eval] over
       [ClightBigstep.exec_stmt].
    4. [compcert_cp_preserves_exec] & [compcert_cp_verified_set_preserves_exec]:
       semantic preservation of verified constant folding
       ([SpNontermMisc.cp_fold_verified]) over [ClightBigstep.exec_stmt].
    5. [compcert_nonterm_terminating_no_fp]: terminating Clight executions
       induce CFG return paths, preventing false-positive [nonterm] cycle and
       unreachable-return warnings.
    6. [compcert_loop_int_wraparound] & [compcert_int64_and_byte_wraparound]:
       exact modular wraparound equivalence between CompCert [Integers.Int]
       and [SpLoopAnalysis.wrap_int] validating SP-25 bounded-width checks. *)

(** ======================================================================== *)
(** ** Section 1: Shared Clight Expression, Statement, and Environment Bridge *)
(** ======================================================================== *)

Definition t_int32 : type := Tint I32 Signed noattr.
Definition t_uint32 : type := Tint I32 Unsigned noattr.
Definition id_to_loc (id : ident) : loc := Z.pos id.
Definition loc_to_id (x : loc) : ident := Z.to_pos x.

Lemma id_to_loc_to_id : forall x, 0 < x -> id_to_loc (loc_to_id x) = x.
Proof. intros x Hx. unfold id_to_loc, loc_to_id. apply Z2Pos.id. exact Hx. Qed.

Lemma id_ne_loc_to_id : forall id x,
  0 < x -> Z.eqb (id_to_loc id) x = false -> id <> loc_to_id x.
Proof.
  intros id x Hx Hne Hc. subst id.
  rewrite id_to_loc_to_id, Z.eqb_refl in Hne by exact Hx. discriminate.
Qed.

Definition clight_binop_ok (op : binary_operation) : Prop :=
  op = Oadd \/ op = Osub \/ op = Omul \/ op = Oand \/ op = Oor \/
  op = Oeq \/ op = One \/ op = Olt \/ op = Ole \/ op = Ogt \/ op = Oge.

Fixpoint clight_expr_ok (a : Clight.expr) : Prop :=
  match a with
  | Econst_int _ ty | Etempvar _ ty => ty = t_int32
  | Eunop Onotbool a1 ty => ty = t_int32 /\ clight_expr_ok a1
  | Clight.Ebinop op a1 a2 ty =>
      ty = t_int32 /\ clight_binop_ok op /\ clight_expr_ok a1 /\ clight_expr_ok a2
  | _ => False
  end.

Fixpoint clight_expr_deps (a : Clight.expr) : zone :=
  match a with
  | Etempvar id _ => z_singleton (id_to_loc id)
  | Eunop _ a1 _ => clight_expr_deps a1
  | Clight.Ebinop _ a1 a2 _ => z_union (clight_expr_deps a1) (clight_expr_deps a2)
  | _ => z_empty
  end.

Definition le_agree_on (z : zone) (le1 le2 : temp_env) : Prop :=
  forall id, z_mem (id_to_loc id) z = true -> le1 ! id = le2 ! id.

Lemma le_agree_on_subset : forall z1 z2 le1 le2,
  z_subset z1 z2 = true -> le_agree_on z2 le1 le2 -> le_agree_on z1 le1 le2.
Proof.
  intros z1 z2 le1 le2 Hsub Hag id Hid.
  apply Hag. rewrite z_subset_spec in Hsub. exact (Hsub _ Hid).
Qed.

Lemma clight_eval_expr_agree : forall ge e m a le1 le2 v,
  clight_expr_ok a -> le_agree_on (clight_expr_deps a) le1 le2 ->
  Clight.eval_expr ge e le1 m a v -> Clight.eval_expr ge e le2 m a v.
Proof.
  intros ge e m a. induction a; intros le1 le2 v Hok Hag Hev; simpl in Hok; try contradiction.
  - inversion Hev; subst; [constructor | inversion H].
  - inversion Hev; subst; [| inversion H].
    constructor. rewrite <- H2. symmetry. apply Hag. simpl. rewrite Pos.eqb_refl. reflexivity.
  - destruct u; try contradiction. destruct Hok as [_ Hok1].
    inversion Hev; subst; [| inversion H].
    eapply eval_Eunop; [eapply IHa; [exact Hok1 | exact Hag | eassumption] | eassumption].
  - destruct Hok as [_ [_ [Hok1 Hok2]]]. inversion Hev; subst; [| inversion H].
    eapply eval_Ebinop;
      [ eapply IHa1; [exact Hok1 | eapply le_agree_on_subset; [apply z_subset_union_l | exact Hag] | eassumption]
      | eapply IHa2; [exact Hok2 | eapply le_agree_on_subset; [apply z_subset_union_r | exact Hag] | eassumption]
      | eassumption ].
Qed.

Lemma clight_eval_expr_det : forall ge e m a le v1 v2,
  clight_expr_ok a ->
  Clight.eval_expr ge e le m a v1 -> Clight.eval_expr ge e le m a v2 -> v1 = v2.
Proof.
  intros ge e m a. induction a; intros le v1 v2 Hok H1 H2; simpl in Hok; try contradiction.
  - inversion H1; subst; [| inversion H]; inversion H2; subst; [reflexivity | inversion H].
  - inversion H1; subst; [| inversion H]; inversion H2; subst; [congruence | inversion H].
  - destruct u; try contradiction. destruct Hok as [_ Hok1].
    inversion H1; subst; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end].
    inversion H2; subst; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end].
    match goal with Ha1 : Clight.eval_expr _ _ _ _ a ?x1, Ha2 : Clight.eval_expr _ _ _ _ a ?x2 |- _ =>
      pose proof (IHa le x1 x2 Hok1 Ha1 Ha2) as -> end. congruence.
  - destruct Hok as [_ [_ [Hok1 Hok2]]].
    inversion H1; subst; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end].
    inversion H2; subst; [| match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end].
    match goal with
    | Ha1 : Clight.eval_expr _ _ _ _ a1 ?x1, Ha2 : Clight.eval_expr _ _ _ _ a1 ?x2,
      Hb1 : Clight.eval_expr _ _ _ _ a2 ?y1, Hb2 : Clight.eval_expr _ _ _ _ a2 ?y2 |- _ =>
        pose proof (IHa1 le x1 x2 Hok1 Ha1 Ha2) as ->; pose proof (IHa2 le y1 y2 Hok2 Hb1 Hb2) as ->
    end. congruence.
Qed.

Inductive clight_stmt_ok : statement -> Prop :=
  | CSO_Skip : clight_stmt_ok Clight.Sskip
  | CSO_Set : forall id a, clight_expr_ok a -> clight_stmt_ok (Sset id a)
  | CSO_Seq : forall s1 s2, clight_stmt_ok s1 -> clight_stmt_ok s2 -> clight_stmt_ok (Ssequence s1 s2)
  | CSO_If : forall a s1 s2,
      clight_expr_ok a -> clight_stmt_ok s1 -> clight_stmt_ok s2 -> clight_stmt_ok (Sifthenelse a s1 s2)
  | CSO_While : forall a body,
      clight_expr_ok a -> clight_stmt_ok body ->
      clight_stmt_ok (Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip).

Inductive clight_exec_class : statement -> outcome -> Prop :=
  | CEC_Normal : forall s, clight_stmt_ok s -> clight_exec_class s Out_normal
  | CEC_LoopGuard : forall a body out,
      clight_expr_ok a -> clight_stmt_ok body -> (out = Out_normal \/ out = Out_break) ->
      clight_exec_class (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) out
  | CEC_GuardIf : forall a out,
      clight_expr_ok a -> (out = Out_normal \/ out = Out_break) ->
      clight_exec_class (Sifthenelse a Clight.Sskip Sbreak) out
  | CEC_Break : clight_exec_class Sbreak Out_break.

Lemma clight_stmt_ok_exec_class : forall s out,
  clight_stmt_ok s -> clight_exec_class s out -> out = Out_normal.
Proof.
  intros s out Hok Hc. destruct Hc; [reflexivity | | | inversion Hok].
  - inversion Hok; subst. match goal with H : clight_stmt_ok (Sifthenelse _ _ _) |- _ => inversion H; subst end.
    match goal with H : clight_stmt_ok Sbreak |- _ => inversion H end.
  - inversion Hok; subst. match goal with H : clight_stmt_ok Sbreak |- _ => inversion H end.
Qed.

Lemma clight_exec_class_inv :
  forall fe ge e le m s t le' m' out,
    (clight_stmt_ok s \/
     (exists a body, s = Ssequence (Sifthenelse a Clight.Sskip Sbreak) body /\
                     clight_expr_ok a /\ clight_stmt_ok body) \/
     (exists a, s = Sifthenelse a Clight.Sskip Sbreak /\ clight_expr_ok a) \/
     s = Sbreak) ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    t = E0 /\ m' = m /\ clight_exec_class s out.
Proof.
  intros fe ge e le m s t le' m' out Hcls Hexec. revert Hcls.
  induction Hexec;
    intros [Hok | [[a0 [bd0 [Heq [Ha Hbd]]]] | [[a0 [Heq Ha]] | Heq]]];
    try discriminate; try (inversion Hok; subst);
    try (split; [reflexivity | split; [reflexivity | apply CEC_Normal; assumption]]).
  - match goal with Hs1 : clight_stmt_ok s1, Hs2 : clight_stmt_ok s2 |- _ =>
      destruct (IHHexec1 (or_introl Hs1)) as [-> [-> _]];
      destruct (IHHexec2 (or_introl Hs2)) as [-> [-> Hc2]];
      pose proof (clight_stmt_ok_exec_class _ _ Hs2 Hc2) as ->;
      split; [reflexivity | split; [reflexivity | apply CEC_Normal; exact Hok]]
    end.
  - injection Heq as -> ->.
    destruct (IHHexec1 (or_intror (or_intror (or_introl (ex_intro _ a0 (conj eq_refl Ha)))))) as [-> [-> _]].
    destruct (IHHexec2 (or_introl Hbd)) as [-> [-> Hc2]].
    pose proof (clight_stmt_ok_exec_class _ _ Hbd Hc2) as ->.
    split; [reflexivity | split; [reflexivity | apply CEC_LoopGuard; auto]].
  - match goal with Hs1 : clight_stmt_ok s1 |- _ =>
      destruct (IHHexec (or_introl Hs1)) as [_ [_ Hc1]];
      pose proof (clight_stmt_ok_exec_class _ _ Hs1 Hc1) as ->; contradiction
    end.
  - injection Heq as -> ->.
    destruct (IHHexec (or_intror (or_intror (or_introl (ex_intro _ a0 (conj eq_refl Ha)))))) as [-> [-> Hc1]].
    assert (Hout : out = Out_normal \/ out = Out_break) by (inversion Hc1; subst; auto).
    split; [reflexivity | split; [reflexivity | apply CEC_LoopGuard; assumption]].
  - destruct b;
      [ assert (Hc : t = E0 /\ m' = m /\ clight_exec_class s1 out) by (apply IHHexec; left; assumption);
        destruct Hc as [-> [-> Hc]]; pose proof (clight_stmt_ok_exec_class s1 out ltac:(assumption) Hc) as ->
      | assert (Hc : t = E0 /\ m' = m /\ clight_exec_class s2 out) by (apply IHHexec; left; assumption);
        destruct Hc as [-> [-> Hc]]; pose proof (clight_stmt_ok_exec_class s2 out ltac:(assumption) Hc) as -> ];
      (split; [reflexivity | split; [reflexivity | apply CEC_Normal; exact Hok]]).
  - injection Heq as -> -> ->. destruct b.
    + destruct (IHHexec (or_introl CSO_Skip)) as [-> [-> Hc]].
      pose proof (clight_stmt_ok_exec_class _ _ CSO_Skip Hc) as ->.
      split; [reflexivity | split; [reflexivity | apply CEC_GuardIf; auto]].
    + destruct (IHHexec (or_intror (or_intror (or_intror eq_refl)))) as [-> [-> Hc]].
      assert (Hout : out = Out_break)
        by (inversion Hc; subst; [match goal with H : clight_stmt_ok Sbreak |- _ => inversion H end | reflexivity]).
      subst out. split; [reflexivity | split; [reflexivity | apply CEC_GuardIf; auto]].
  - split; [reflexivity | split; [reflexivity | apply CEC_Break]].
  - edestruct IHHexec as [-> [-> Hc]];
      [right; left; eexists _, _; split; [reflexivity | split; assumption] |].
    match type of Hc with clight_exec_class _ ?o1 =>
      assert (Hout : o1 = Out_normal \/ o1 = Out_break) by (inversion Hc; subst; auto);
      destruct Hout as [-> | ->];
      match goal with Hst : out_break_or_return _ _ |- _ => solve [inversion Hst] || (inversion Hst; subst) end
    end. split; [reflexivity | split; [reflexivity | apply CEC_Normal; exact Hok]].
  - destruct (IHHexec2 (or_introl CSO_Skip)) as [_ [_ Hc2]].
    pose proof (clight_stmt_ok_exec_class _ _ CSO_Skip Hc2) as ->.
    match goal with Hst : out_break_or_return Out_normal _ |- _ => inversion Hst end.
  - edestruct IHHexec1 as [-> [-> _]];
      [right; left; eexists _, _; split; [reflexivity | split; assumption] |].
    destruct (IHHexec2 (or_introl CSO_Skip)) as [-> [-> _]].
    destruct (IHHexec3 (or_introl Hok)) as [-> [-> Hc3]].
    split; [reflexivity | split; [reflexivity | exact Hc3]].
Qed.

Lemma clight_ok_normal : forall fe ge e le m s t le' m' out,
  clight_stmt_ok s -> ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
  t = E0 /\ m' = m /\ out = Out_normal.
Proof.
  intros fe ge e le m s t le' m' out Hok Hexec.
  destruct (clight_exec_class_inv fe ge e le m s t le' m' out (or_introl Hok) Hexec) as [Ht [Hm Hc]].
  pose proof (clight_stmt_ok_exec_class _ _ Hok Hc) as Hout. auto.
Qed.

Definition le_models_store_on (z : zone) (le : temp_env) (s : store) : Prop :=
  forall x, z_mem x z = true ->
    0 < x /\ Int.min_signed <= s x <= Int.max_signed /\
    le ! (loc_to_id x) = Some (Vint (Int.repr (s x))).

Lemma le_models_store_on_subset : forall z1 z2 le s,
  z_subset z1 z2 = true -> le_models_store_on z2 le s -> le_models_store_on z1 le s.
Proof.
  intros z1 z2 le s Hsub Hm x Hx. apply Hm. rewrite z_subset_spec in Hsub. exact (Hsub _ Hx).
Qed.

Lemma le_models_store_on_upd : forall z le s x v,
  0 < x -> Int.min_signed <= v <= Int.max_signed -> le_models_store_on z le s ->
  le_models_store_on (z_add x z) (PTree.set (loc_to_id x) (Vint (Int.repr v)) le) (store_upd s x v).
Proof.
  intros z le s x v Hpos Hrng Hm y Hy. rewrite z_mem_add, orb_true_iff in Hy.
  destruct (Z.eq_dec y x) as [-> | Hne]; [rewrite store_upd_eq, PTree.gss; auto |].
  destruct Hy as [Heq | Hyz]; [apply Z.eqb_eq in Heq; contradiction |].
  destruct (Hm y Hyz) as [Hypos [Hyrng Hyle]]. rewrite store_upd_neq by exact Hne.
  assert (Hid_ne : loc_to_id y <> loc_to_id x)
    by (intro Hc; apply Hne; rewrite <- (id_to_loc_to_id y Hypos), <- (id_to_loc_to_id x Hpos), Hc; reflexivity).
  rewrite PTree.gso by exact Hid_ne. auto.
Qed.

(** ======================================================================== *)
(** ** Section 2: Aorai Guard Simplification & Trace Preservation            *)
(** ======================================================================== *)

Fixpoint aorai_term_wf (s : store) (t : aorai_term) : Prop :=
  match t with
  | ATConst n => Int.min_signed <= n <= Int.max_signed
  | ATVar x => 0 < x /\ Int.min_signed <= s x <= Int.max_signed
  | ATAdd t1 t2 =>
      aorai_term_wf s t1 /\ aorai_term_wf s t2 /\
      Int.min_signed <= eval_aorai_term s t1 + eval_aorai_term s t2 <= Int.max_signed
  | ATSub t1 t2 =>
      aorai_term_wf s t1 /\ aorai_term_wf s t2 /\
      Int.min_signed <= eval_aorai_term s t1 - eval_aorai_term s t2 <= Int.max_signed
  end.

Lemma aorai_term_wf_range : forall s t,
  aorai_term_wf s t -> Int.min_signed <= eval_aorai_term s t <= Int.max_signed.
Proof. intros s t. induction t; simpl; intros H; tauto. Qed.

Fixpoint compile_aorai_term (t : aorai_term) : Clight.expr :=
  match t with
  | ATConst n => Econst_int (Int.repr n) t_int32
  | ATVar x => Etempvar (loc_to_id x) t_int32
  | ATAdd t1 t2 => Clight.Ebinop Oadd (compile_aorai_term t1) (compile_aorai_term t2) t_int32
  | ATSub t1 t2 => Clight.Ebinop Osub (compile_aorai_term t1) (compile_aorai_term t2) t_int32
  end.

Lemma compile_aorai_term_typeof : forall t, typeof (compile_aorai_term t) = t_int32.
Proof. destruct t; reflexivity. Qed.

Lemma int_add_repr : forall a b, Int.add (Int.repr a) (Int.repr b) = Int.repr (a + b).
Proof.
  intros a b. rewrite Int.add_unsigned. apply Int.eqm_samerepr, Int.eqm_add;
    apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Lemma int_sub_repr : forall a b, Int.sub (Int.repr a) (Int.repr b) = Int.repr (a - b).
Proof.
  intros a b. unfold Int.sub. apply Int.eqm_samerepr, Int.eqm_sub;
    apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Lemma compile_aorai_term_eval : forall ge e le m s t,
  aorai_term_wf s t -> le_models_store_on (aorai_term_vars t) le s ->
  Clight.eval_expr ge e le m (compile_aorai_term t) (Vint (Int.repr (eval_aorai_term s t))).
Proof.
  intros ge e le m s t. induction t; intros Hwf Hmod; simpl in *.
  - constructor.
  - destruct (Hmod x ltac:(simpl; rewrite Z.eqb_refl; reflexivity)) as [_ [_ Hle]]. constructor. exact Hle.
  - destruct Hwf as [Hw1 [Hw2 _]]. eapply eval_Ebinop;
      [ apply IHt1; [exact Hw1 | eapply le_models_store_on_subset; [apply z_subset_union_l | exact Hmod]]
      | apply IHt2; [exact Hw2 | eapply le_models_store_on_subset; [apply z_subset_union_r | exact Hmod]]
      | rewrite !compile_aorai_term_typeof, <- int_add_repr; reflexivity ].
  - destruct Hwf as [Hw1 [Hw2 _]]. eapply eval_Ebinop;
      [ apply IHt1; [exact Hw1 | eapply le_models_store_on_subset; [apply z_subset_union_l | exact Hmod]]
      | apply IHt2; [exact Hw2 | eapply le_models_store_on_subset; [apply z_subset_union_r | exact Hmod]]
      | rewrite !compile_aorai_term_typeof, <- int_sub_repr; reflexivity ].
Qed.

Definition rel_op_to_cop (r : rel_op) : binary_operation :=
  match r with RLt => Olt | RLe => Ole | RGt => Ogt | RGe => Oge | REq => Oeq | RNe => One end.

Definition bool_to_clight (b : bool) : Clight.expr :=
  Econst_int (if b then Int.one else Int.zero) t_int32.

Fixpoint compile_aorai_cond (ev : aorai_event) (c : aorai_cond) : Clight.expr :=
  match c with
  | ACTrue => bool_to_clight true
  | ACFalse => bool_to_clight false
  | ACCall kf None =>
      bool_to_clight (match ev with EvCall kf' _ => Z.eqb kf kf' | EvRet _ => false end)
  | ACCall kf (Some b) =>
      bool_to_clight (match ev with EvCall kf' bs => Z.eqb kf kf' && z_mem b bs | EvRet _ => false end)
  | ACRet kf =>
      bool_to_clight (match ev with EvRet kf' => Z.eqb kf kf' | EvCall _ _ => false end)
  | ACRel r t1 t2 => Clight.Ebinop (rel_op_to_cop r) (compile_aorai_term t1) (compile_aorai_term t2) t_int32
  | ACNot c1 => Eunop Onotbool (compile_aorai_cond ev c1) t_int32
  | ACAnd c1 c2 => Clight.Ebinop Oand (compile_aorai_cond ev c1) (compile_aorai_cond ev c2) t_int32
  | ACOr c1 c2 => Clight.Ebinop Oor (compile_aorai_cond ev c1) (compile_aorai_cond ev c2) t_int32
  end.

Lemma compile_aorai_cond_typeof : forall ev c, typeof (compile_aorai_cond ev c) = t_int32.
Proof. intros ev []; try reflexivity. destruct bhv; reflexivity. Qed.

Fixpoint aorai_cond_wf (s : store) (c : aorai_cond) : Prop :=
  match c with
  | ACTrue | ACFalse | ACCall _ _ | ACRet _ => True
  | ACRel _ t1 t2 => aorai_term_wf s t1 /\ aorai_term_wf s t2
  | ACNot c1 => aorai_cond_wf s c1
  | ACAnd c1 c2 | ACOr c1 c2 => aorai_cond_wf s c1 /\ aorai_cond_wf s c2
  end.

Lemma cop_sem_rel_any_cenv : forall cenv r v1 v2 m,
  Int.min_signed <= v1 <= Int.max_signed -> Int.min_signed <= v2 <= Int.max_signed ->
  Cop.sem_binary_operation cenv (rel_op_to_cop r)
    (Vint (Int.repr v1)) t_int32 (Vint (Int.repr v2)) t_int32 m =
  Some (Val.of_bool (eval_rel r v1 v2)).
Proof.
  intros cenv r v1 v2 m H1 H2.
  assert (Hrepr_eq : Int.repr v1 = Int.repr v2 <-> v1 = v2).
  { split; [intro H; pose proof (f_equal Int.signed H) as Hs; rewrite !Int.signed_repr in Hs by assumption; exact Hs
          | intro H; subst; reflexivity]. }
  destruct r; simpl (rel_op_to_cop _);
    (change (Cop.sem_binary_operation cenv Olt (Vint (Int.repr v1)) t_int32 (Vint (Int.repr v2)) t_int32 m)
       with (Some (Val.of_bool (Int.cmp Clt (Int.repr v1) (Int.repr v2)))) ||
     change (Cop.sem_binary_operation cenv Ole (Vint (Int.repr v1)) t_int32 (Vint (Int.repr v2)) t_int32 m)
       with (Some (Val.of_bool (Int.cmp Cle (Int.repr v1) (Int.repr v2)))) ||
     change (Cop.sem_binary_operation cenv Ogt (Vint (Int.repr v1)) t_int32 (Vint (Int.repr v2)) t_int32 m)
       with (Some (Val.of_bool (Int.cmp Cgt (Int.repr v1) (Int.repr v2)))) ||
     change (Cop.sem_binary_operation cenv Oge (Vint (Int.repr v1)) t_int32 (Vint (Int.repr v2)) t_int32 m)
       with (Some (Val.of_bool (Int.cmp Cge (Int.repr v1) (Int.repr v2)))) ||
     change (Cop.sem_binary_operation cenv Oeq (Vint (Int.repr v1)) t_int32 (Vint (Int.repr v2)) t_int32 m)
       with (Some (Val.of_bool (Int.cmp Ceq (Int.repr v1) (Int.repr v2)))) ||
     change (Cop.sem_binary_operation cenv One (Vint (Int.repr v1)) t_int32 (Vint (Int.repr v2)) t_int32 m)
       with (Some (Val.of_bool (Int.cmp Cne (Int.repr v1) (Int.repr v2)))));
    unfold Int.cmp, Int.lt, eval_rel; rewrite ?Int.signed_repr by assumption;
    repeat match goal with
    | |- context [Int.eq ?a ?b] => let H := fresh "Heq" in pose proof (Int.eq_spec a b) as H; destruct (Int.eq a b)
    | |- context [zlt ?a ?b] => destruct (zlt a b)
    | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
    | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b)
    | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
    end; simpl; try lia; try reflexivity; exfalso; tauto.
Qed.

Lemma compile_aorai_cond_eval : forall ge e le m s bhv_tbl ev c,
  aorai_cond_wf s c -> le_models_store_on (aorai_cond_read_locs bhv_tbl c) le s ->
  Clight.eval_expr ge e le m (compile_aorai_cond ev c) (Val.of_bool (eval_aorai_cond ev s c)).
Proof.
  intros ge e le m s bhv_tbl ev c. induction c; intros Hwf Hmod; simpl in *.
  - constructor.
  - constructor.
  - destruct bhv; unfold bool_to_clight; destruct ev; simpl;
      try (destruct (kf =? kf0); constructor);
      try (destruct ((kf =? kf0) && z_mem b active_bhvs); constructor); constructor.
  - unfold bool_to_clight. destruct ev; [constructor | destruct (kf =? kf0); constructor].
  - destruct Hwf as [Hw1 Hw2]. eapply eval_Ebinop;
      [ eapply compile_aorai_term_eval; [exact Hw1 | eapply le_models_store_on_subset; [apply z_subset_union_l | exact Hmod]]
      | eapply compile_aorai_term_eval; [exact Hw2 | eapply le_models_store_on_subset; [apply z_subset_union_r | exact Hmod]]
      | rewrite !compile_aorai_term_typeof; apply cop_sem_rel_any_cenv; apply aorai_term_wf_range; assumption ].
  - eapply eval_Eunop; [apply IHc; assumption | rewrite compile_aorai_cond_typeof; destruct (eval_aorai_cond ev s c); reflexivity].
  - destruct Hwf as [Hw1 Hw2]. eapply eval_Ebinop;
      [ apply IHc1; [exact Hw1 | eapply le_models_store_on_subset; [apply z_subset_union_l | exact Hmod]]
      | apply IHc2; [exact Hw2 | eapply le_models_store_on_subset; [apply z_subset_union_r | exact Hmod]]
      | rewrite !compile_aorai_cond_typeof; destruct (eval_aorai_cond ev s c1), (eval_aorai_cond ev s c2);
        unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_binarith, t_int32; simpl;
        rewrite ?Int.and_idem, ?Int.and_zero, ?Int.and_zero_l; reflexivity ].
  - destruct Hwf as [Hw1 Hw2]. eapply eval_Ebinop;
      [ apply IHc1; [exact Hw1 | eapply le_models_store_on_subset; [apply z_subset_union_l | exact Hmod]]
      | apply IHc2; [exact Hw2 | eapply le_models_store_on_subset; [apply z_subset_union_r | exact Hmod]]
      | rewrite !compile_aorai_cond_typeof; destruct (eval_aorai_cond ev s c1), (eval_aorai_cond ev s c2);
        unfold Cop.sem_binary_operation, Cop.sem_or, Cop.sem_binarith, t_int32; simpl;
        rewrite ?Int.or_idem, ?Int.or_zero, ?Int.or_zero_l; reflexivity ].
Qed.

Definition aorai_lit_wf (s : store) (z : zone) (l : aorai_lit) : Prop :=
  match l with
  | LitRel _ t1 t2 =>
      aorai_term_wf s t1 /\ aorai_term_wf s t2 /\
      z_subset (aorai_term_vars t1) z = true /\ z_subset (aorai_term_vars t2) z = true
  | _ => True
  end.

Definition aorai_clause_wf (s : store) (z : zone) (cl : aorai_clause) : Prop := Forall (aorai_lit_wf s z) cl.
Definition aorai_dnf_wf (s : store) (z : zone) (d : aorai_dnf) : Prop := Forall (aorai_clause_wf s z) d.

Lemma dnf_and_wf : forall s z d1 d2,
  aorai_dnf_wf s z d1 -> aorai_dnf_wf s z d2 -> aorai_dnf_wf s z (dnf_and d1 d2).
Proof.
  intros s z d1 d2 H1 H2. unfold dnf_and, dnf_and_clause, aorai_dnf_wf, aorai_clause_wf in *.
  induction H1 as [| cl tl Hcl Htl IH]; simpl; [constructor |].
  rewrite Forall_app; split; [rewrite Forall_map; eapply Forall_impl; [| exact H2]; intros cl2 Hc2; rewrite Forall_app; split; assumption | exact IH].
Qed.

Lemma aorai_to_dnf_pol_wf : forall s bhv_tbl z c pol,
  aorai_cond_wf s c -> z_subset (aorai_cond_read_locs bhv_tbl c) z = true ->
  aorai_dnf_wf s z (aorai_to_dnf_pol pol c).
Proof.
  intros s bhv_tbl z c. induction c; intros pol Hwf Hsub; simpl in *;
    try solve [destruct pol; repeat constructor].
  - destruct Hwf as [Hw1 Hw2].
    assert (Hs1 : z_subset (aorai_term_vars t1) z = true) by (eapply z_subset_trans; [apply z_subset_union_l | exact Hsub]).
    assert (Hs2 : z_subset (aorai_term_vars t2) z = true) by (eapply z_subset_trans; [apply z_subset_union_r | exact Hsub]).
    destruct pol; repeat constructor; assumption.
  - apply IHc; assumption.
  - destruct Hwf as [Hw1 Hw2].
    assert (Hs1 : z_subset (aorai_cond_read_locs bhv_tbl c1) z = true) by (eapply z_subset_trans; [apply z_subset_union_l | exact Hsub]).
    assert (Hs2 : z_subset (aorai_cond_read_locs bhv_tbl c2) z = true) by (eapply z_subset_trans; [apply z_subset_union_r | exact Hsub]).
    destruct pol; [apply dnf_and_wf; [apply IHc1 | apply IHc2]
                  | unfold aorai_dnf_wf; rewrite Forall_app; split; [apply IHc1 | apply IHc2]]; assumption.
  - destruct Hwf as [Hw1 Hw2].
    assert (Hs1 : z_subset (aorai_cond_read_locs bhv_tbl c1) z = true) by (eapply z_subset_trans; [apply z_subset_union_l | exact Hsub]).
    assert (Hs2 : z_subset (aorai_cond_read_locs bhv_tbl c2) z = true) by (eapply z_subset_trans; [apply z_subset_union_r | exact Hsub]).
    destruct pol; [unfold aorai_dnf_wf; rewrite Forall_app; split; [apply IHc1 | apply IHc2]
                  | apply dnf_and_wf; [apply IHc1 | apply IHc2]]; assumption.
Qed.

Lemma filter_non_pos_lits_wf : forall s z p cl rest,
  aorai_clause_wf s z cl -> filter_non_pos_lits p cl = Some rest -> aorai_clause_wf s z rest.
Proof.
  intros s z p cl. induction cl as [| l tl IH]; intros rest Hcl Hfil; simpl in Hfil;
    [inversion Hfil; subst; constructor |].
  inversion Hcl as [| ? ? Hl Htl]; subst.
  destruct l as [kf b | kf [b |] | kf | kf | r t1 t2]; simpl in Hfil;
    try (eapply IH; eassumption);
    try (destruct p as [| kf' bs | kf']; simpl in Hfil;
         try (destruct (kf =? kf'); try discriminate; try (destruct (z_mem b bs); try discriminate));
         try (eapply IH; eassumption));
    destruct (filter_non_pos_lits _ tl) as [r0 |] eqn:Hr; simpl in Hfil; try discriminate;
    inversion Hfil; subst; (constructor; [exact Hl | eapply IH; [exact Htl | reflexivity]]).
Qed.

Lemma aorai_simplify_clauses_acc_wf : forall s z d acc,
  aorai_dnf_wf s z acc -> aorai_dnf_wf s z d -> aorai_dnf_wf s z (aorai_simplify_clauses_acc acc d).
Proof.
  intros s z d. induction d as [| cl tl IH]; intros acc Hacc Hd; simpl; [exact Hacc |].
  inversion Hd as [| ? ? Hcl Htl]; subst. unfold aorai_simplify_clause.
  destruct (aorai_positive_call_ret cl) as [cl1 |] eqn:Hp; [| apply IH; assumption].
  assert (Hcl1 : aorai_clause_wf s z cl1).
  { unfold aorai_positive_call_ret in Hp.
    destruct (collect_pos_ev PEvNone cl) as [p |]; [| discriminate].
    destruct (filter_non_pos_lits p cl) as [rest |] eqn:Hf; [| discriminate].
    inversion Hp; subst. unfold aorai_clause_wf. rewrite Forall_app. split;
      [ destruct p as [| kf [| b bs] | kf]; simpl; repeat constructor; rewrite Forall_map; apply Forall_forall; intros x _; exact I
      | eapply filter_non_pos_lits_wf; eassumption ]. }
  destruct (aorai_clause_has_rel_contra cl1); [apply IH; assumption |].
  destruct cl1 as [| l1 [| l2 rest]]; try (repeat constructor).
  - destruct (existsb _ acc); [repeat constructor | apply IH; [constructor; assumption | exact Htl]].
  - apply IH; [constructor; assumption | exact Htl].
Qed.

Lemma aorai_cond_of_dnf_wf : forall s z d,
  aorai_dnf_wf s z d ->
  aorai_cond_wf s (aorai_cond_of_dnf d) /\ z_subset (aorai_cond_read_locs [] (aorai_cond_of_dnf d)) z = true.
Proof.
  assert (Hcl : forall s z cl, aorai_clause_wf s z cl ->
    aorai_cond_wf s (aorai_cond_of_clause cl) /\ z_subset (aorai_cond_read_locs [] (aorai_cond_of_clause cl)) z = true).
  { intros s z cl. induction cl as [| l tl IH]; intro Hw; simpl; [split; [exact I | reflexivity] |].
    inversion Hw as [| ? ? Hl Htl]; subst.
    assert (Hl_ok : aorai_cond_wf s (aorai_cond_of_lit l) /\ z_subset (aorai_cond_read_locs [] (aorai_cond_of_lit l)) z = true).
    { destruct l as [kf [b |] | kf [b |] | kf | kf | r t1 t2]; simpl in *; try (split; [exact I | reflexivity]).
      destruct Hl as [Hw1 [Hw2 [Hs1 Hs2]]]. split; [split; assumption | apply z_subset_union_lub; assumption]. }
    destruct tl as [| l2 tl2]; [exact Hl_ok |].
    destruct (IH Htl), Hl_ok. split; [split; assumption | apply z_subset_union_lub; assumption]. }
  intros s z d. induction d as [| cl tl IH]; intro Hd; simpl; [split; [exact I | reflexivity] |].
  inversion Hd as [| ? ? Hc Htl]; subst. destruct (Hcl s z cl Hc) as [Hcw Hcs].
  destruct tl as [| cl2 tl2]; [split; assumption |].
  destruct (IH Htl). split; [split; assumption | apply z_subset_union_lub; assumption].
Qed.

Theorem compcert_aorai_cond_simplify_preserves_eval :
  forall ge e le m s bhv_tbl ev c,
    aorai_cond_wf s c -> le_models_store_on (aorai_cond_read_locs bhv_tbl c) le s ->
    Clight.eval_expr ge e le m (compile_aorai_cond ev c) (Val.of_bool (eval_aorai_cond ev s c)) /\
    Clight.eval_expr ge e le m (compile_aorai_cond ev (aorai_simplify_cond c)) (Val.of_bool (eval_aorai_cond ev s c)).
Proof.
  intros ge e le m s bhv_tbl ev c Hwf Hmod. split; [eapply compile_aorai_cond_eval; eassumption |].
  rewrite <- (aorai_simplify_cond_equiv ev s c).
  unfold aorai_simplify_cond, aorai_to_dnf, aorai_simplify_clauses.
  pose proof (aorai_to_dnf_pol_wf s bhv_tbl (aorai_cond_read_locs bhv_tbl c) c true Hwf (z_subset_refl _)) as Hdnf.
  pose proof (aorai_simplify_clauses_acc_wf s (aorai_cond_read_locs bhv_tbl c) _ [] ltac:(constructor) Hdnf) as Hsimp.
  destruct (aorai_cond_of_dnf_wf s (aorai_cond_read_locs bhv_tbl c) _ Hsimp) as [Hwf' Hsub'].
  eapply compile_aorai_cond_eval with (bhv_tbl := []); [exact Hwf' | eapply le_models_store_on_subset; eassumption].
Qed.

Fixpoint compile_aorai_actions (acts : list aorai_action) : statement :=
  match acts with
  | [] => Clight.Sskip
  | a :: tl => Ssequence (Sset (loc_to_id (act_var a)) (compile_aorai_term (act_rhs a))) (compile_aorai_actions tl)
  end.

Fixpoint aorai_actions_wf (s : store) (acts : list aorai_action) : Prop :=
  match acts with
  | [] => True
  | a :: tl => 0 < act_var a /\ aorai_term_wf s (act_rhs a) /\ aorai_actions_wf (exec_aorai_action s a) tl
  end.

Lemma compile_aorai_actions_exec : forall fe ge e m acts z le s,
  aorai_actions_wf s acts -> z_subset (action_read_locs acts) z = true -> le_models_store_on z le s ->
  exists le',
    ClightBigstep.exec_stmt fe ge e le m (compile_aorai_actions acts) E0 le' m Out_normal /\
    le_models_store_on (z_union z (action_written_locs acts)) le' (exec_aorai_actions s acts) /\
    (forall id, z_mem (id_to_loc id) (action_written_locs acts) = false -> le' ! id = le ! id).
Proof.
  intros fe ge e m acts. induction acts as [| a tl IH]; intros z le s Hwf Hsub Hmod; simpl in *.
  - exists le. split; [apply exec_Sskip | split; [| intros; reflexivity]].
    eapply le_models_store_on_subset; [| exact Hmod].
    rewrite z_subset_spec. intros x Hx. rewrite z_mem_union, orb_false_r in Hx. exact Hx.
  - destruct Hwf as [Hpos [Htwf Htl_wf]].
    assert (Hrhs_sub : z_subset (aorai_term_vars (act_rhs a)) z = true)
      by (eapply z_subset_trans; [apply z_subset_union_l | exact Hsub]).
    pose proof (compile_aorai_term_eval ge e le m s (act_rhs a) Htwf
                  (le_models_store_on_subset _ _ _ _ Hrhs_sub Hmod)) as Hev.
    pose proof (le_models_store_on_upd z le s (act_var a) (eval_aorai_term s (act_rhs a))
                  Hpos (aorai_term_wf_range s (act_rhs a) Htwf) Hmod) as Hmod1.
    assert (Hsub_tl : z_subset (action_read_locs tl) (z_add (act_var a) z) = true).
    { rewrite z_subset_spec in *. intros x Hx. rewrite z_mem_add.
      rewrite Hsub; [rewrite orb_true_r; reflexivity | rewrite z_mem_union, Hx, orb_true_r; reflexivity]. }
    destruct (IH (z_add (act_var a) z) _ (exec_aorai_action s a) Htl_wf Hsub_tl Hmod1)
      as [le' [Hexec_tl [Hmod' Hframe']]].
    exists le'. split; [change E0 with (E0 ** E0); eapply exec_Sseq_1; [constructor; exact Hev | exact Hexec_tl] | split].
    + eapply le_models_store_on_subset; [| exact Hmod'].
      rewrite z_subset_spec. intros x Hx. rewrite z_mem_union, z_mem_add in Hx |- *.
      destruct (z_mem x z), (x =? act_var a), (z_mem x (action_written_locs tl)); simpl in *; reflexivity || discriminate.
    + intros id Hid. rewrite z_mem_add, orb_false_iff in Hid. destruct Hid as [Hne Hntl].
      rewrite (Hframe' id Hntl), PTree.gso by (apply id_ne_loc_to_id; assumption). reflexivity.
Qed.

Fixpoint compile_shift_history_aux (prev_id : ident) (hlocs : list loc) : statement :=
  match hlocs with
  | [] => Clight.Sskip
  | h :: tl => Ssequence (compile_shift_history_aux (loc_to_id h) tl) (Sset (loc_to_id h) (Etempvar prev_id t_int32))
  end.

Lemma compile_shift_history_exec : forall fe ge e m hlocs prev_id incoming z le s,
  NoDup (id_to_loc prev_id :: hlocs) -> (forall h, In h hlocs -> 0 < h) ->
  z_subset hlocs z = true -> Int.min_signed <= incoming <= Int.max_signed ->
  le ! prev_id = Some (Vint (Int.repr incoming)) -> le_models_store_on z le s ->
  exists le',
    ClightBigstep.exec_stmt fe ge e le m (compile_shift_history_aux prev_id hlocs) E0 le' m Out_normal /\
    le_models_store_on z le' (shift_history hlocs incoming s) /\
    (forall id, z_mem (id_to_loc id) hlocs = false -> le' ! id = le ! id).
Proof.
  intros fe ge e m hlocs. induction hlocs as [| h tl IH]; intros prev_id incoming z le s Hnd Hpos Hsub Hinc Hprev Hmod; simpl in *.
  - exists le. split; [apply exec_Sskip | split; [exact Hmod | intros; reflexivity]].
  - inversion Hnd as [| ? ? Hnot_in_tl Hnd_tl]; subst. inversion Hnd_tl as [| ? ? Hh_not_in _]; subst.
    rewrite andb_true_iff in Hsub. destruct Hsub as [Hh_z Htl_z].
    assert (Hh_pos : 0 < h) by (apply Hpos; left; reflexivity).
    destruct (Hmod h Hh_z) as [_ [Hsh_rng Hsh_le]].
    assert (Hnd' : NoDup (id_to_loc (loc_to_id h) :: tl)) by (rewrite id_to_loc_to_id by exact Hh_pos; exact Hnd_tl).
    destruct (IH (loc_to_id h) (s h) z le s Hnd' (fun x Hx => Hpos x (or_intror Hx)) Htl_z Hsh_rng Hsh_le Hmod)
      as [le1 [Hexec_tl [Hmod1 Hframe1]]].
    assert (Hprev1 : le1 ! prev_id = Some (Vint (Int.repr incoming))).
    { rewrite Hframe1; [exact Hprev | rewrite z_mem_false_iff; intro Hin; apply Hnot_in_tl; right; exact Hin]. }
    assert (Hshift_comm : forall y,
      store_upd (shift_history tl (s h) s) h incoming y = shift_history tl (s h) (store_upd s h incoming) y).
    { intro y. destruct (Z.eq_dec y h) as [-> | Hne].
      - rewrite store_upd_eq, shift_history_frame, store_upd_eq; [reflexivity | rewrite z_mem_false_iff; exact Hh_not_in].
      - rewrite store_upd_neq by exact Hne. destruct (z_mem y tl) eqn:Hytl.
        + apply (shift_history_agree tl (s h) s (store_upd s h incoming) tl (z_subset_refl _));
            [intros k Hk; rewrite store_upd_neq; [reflexivity | intro Heq; subst; apply z_mem_iff in Hk; contradiction] | exact Hytl].
        + rewrite !shift_history_frame by exact Hytl. rewrite store_upd_neq by exact Hne. reflexivity. }
    exists (PTree.set (loc_to_id h) (Vint (Int.repr incoming)) le1).
    split; [change E0 with (E0 ** E0); eapply exec_Sseq_1; [exact Hexec_tl | constructor; constructor; exact Hprev1] | split].
    + intros y Hy. rewrite <- Hshift_comm.
      apply (le_models_store_on_upd z le1 (shift_history tl (s h) s) h incoming Hh_pos Hinc Hmod1 y).
      rewrite z_mem_add, Hy, orb_true_r. reflexivity.
    + intros id Hid. rewrite orb_false_iff in Hid. destruct Hid as [Hne Hntl].
      rewrite PTree.gso; [apply Hframe1; exact Hntl |].
      intro Hc. subst id. destruct h; [lia | simpl in Hne; rewrite Pos.eqb_refl in Hne; discriminate | lia].
Qed.

Lemma aorai_shift_and_set_exec : forall fe ge e m A st st' le s,
  0 < aa_cur_state_loc A -> NoDup (aa_cur_state_loc A :: aa_history_locs A) ->
  (forall h, In h (aa_history_locs A) -> 0 < h) ->
  Int.min_signed <= st <= Int.max_signed -> Int.min_signed <= st' <= Int.max_signed ->
  le ! (loc_to_id (aa_cur_state_loc A)) = Some (Vint (Int.repr st)) ->
  le_models_store_on (aorai_sync_from A) le s ->
  exists le',
    ClightBigstep.exec_stmt fe ge e le m
      (Ssequence (compile_shift_history_aux (loc_to_id (aa_cur_state_loc A)) (aa_history_locs A))
                 (Sset (loc_to_id (aa_cur_state_loc A)) (Econst_int (Int.repr st') t_int32)))
      E0 le' m Out_normal /\
    le' ! (loc_to_id (aa_cur_state_loc A)) = Some (Vint (Int.repr st')) /\
    le_models_store_on (aorai_sync_from A) le'
      (store_upd (shift_history (aa_history_locs A) st s) (aa_cur_state_loc A) st') /\
    (forall id, id_to_loc id <> aa_cur_state_loc A ->
       z_mem (id_to_loc id) (aa_history_locs A) = false -> le' ! id = le ! id).
Proof.
  intros fe ge e m A st st' le s Hcur_pos Hnd Hhpos Hst Hst' Hcur Hmod.
  assert (Hhist_sub : z_subset (aa_history_locs A) (aorai_sync_from A) = true).
  { rewrite z_subset_spec. intros x Hx. unfold aorai_sync_from, aorai_sync_assigns.
    rewrite z_mem_union, z_mem_add, z_mem_union, Hx, !orb_true_r. reflexivity. }
  assert (Hnd' : NoDup (id_to_loc (loc_to_id (aa_cur_state_loc A)) :: aa_history_locs A))
    by (rewrite id_to_loc_to_id by exact Hcur_pos; exact Hnd).
  destruct (compile_shift_history_exec fe ge e m (aa_history_locs A) (loc_to_id (aa_cur_state_loc A))
              st (aorai_sync_from A) le s Hnd' Hhpos Hhist_sub Hst Hcur Hmod)
    as [le_h [Hexec_h [Hmod_h Hframe_h]]].
  exists (PTree.set (loc_to_id (aa_cur_state_loc A)) (Vint (Int.repr st')) le_h).
  split; [change E0 with (E0 ** E0); eapply exec_Sseq_1; [exact Hexec_h | constructor; constructor] |
          split; [apply PTree.gss | split]].
  - apply le_models_store_on_subset with (z2 := z_add (aa_cur_state_loc A) (aorai_sync_from A));
      [rewrite z_subset_spec; intros x Hx; rewrite z_mem_add, Hx, orb_true_r; reflexivity
      | exact (le_models_store_on_upd _ _ _ _ _ Hcur_pos Hst' Hmod_h)].
  - intros id Hne Hnh.
    rewrite PTree.gso; [apply Hframe_h; exact Hnh |].
    intro Hc. subst id. apply Hne, id_to_loc_to_id, Hcur_pos.
Qed.

Fixpoint compile_aorai_dispatch
  (use_simp : bool) (cur_id : ident) (hlocs : list loc) (reject_st : state_id)
  (ev : aorai_event) (trs : list aorai_trans) : statement :=
  match trs with
  | [] => Ssequence (compile_shift_history_aux cur_id hlocs) (Sset cur_id (Econst_int (Int.repr reject_st) t_int32))
  | tr :: tl =>
      let g := if use_simp then aorai_simplify_cond (tr_guard tr) else tr_guard tr in
      let cond := Clight.Ebinop Oand
                    (Clight.Ebinop Oeq (Etempvar cur_id t_int32) (Econst_int (Int.repr (tr_src tr)) t_int32) t_int32)
                    (compile_aorai_cond ev g) t_int32 in
      Sifthenelse cond
        (Ssequence (compile_aorai_actions (tr_actions tr))
                   (Ssequence (compile_shift_history_aux cur_id hlocs) (Sset cur_id (Econst_int (Int.repr (tr_dst tr)) t_int32))))
        (compile_aorai_dispatch use_simp cur_id hlocs reject_st ev tl)
  end.

Definition compile_aorai_sync_stmt
  (A : aorai_automaton) (spec_off : bool) (reach : list state_id) (use_simp : bool) (ev : aorai_event) : statement :=
  compile_aorai_dispatch use_simp (loc_to_id (aa_cur_state_loc A)) (aa_history_locs A) (aa_reject A) ev
    (filter_reach_trans (effective_reach A spec_off reach) (aa_trans A)).

Definition aorai_clight_step_wf (A : aorai_automaton) (st : state_id) (s : store) : Prop :=
  0 < aa_cur_state_loc A /\ NoDup (aa_cur_state_loc A :: aa_history_locs A) /\
  (forall h, In h (aa_history_locs A) -> 0 < h) /\
  z_mem (aa_cur_state_loc A) (aorai_all_action_writes A) = false /\
  Int.min_signed <= st <= Int.max_signed /\ Int.min_signed <= aa_reject A <= Int.max_signed /\
  (forall tr, In tr (aa_trans A) ->
    Int.min_signed <= tr_src tr <= Int.max_signed /\ Int.min_signed <= tr_dst tr <= Int.max_signed /\
    aorai_cond_wf s (tr_guard tr) /\ aorai_actions_wf s (tr_actions tr)).

Lemma cop_bool_val_of_bool : forall b m, Cop.bool_val (Val.of_bool b) t_int32 m = Some b.
Proof. intros [] m; reflexivity. Qed.

Lemma compile_aorai_dispatch_exec :
  forall fe ge e m A trs use_simp st ev le s,
    (forall tr, In tr trs -> In tr (aa_trans A)) ->
    aorai_clight_step_wf A st s ->
    le ! (loc_to_id (aa_cur_state_loc A)) = Some (Vint (Int.repr st)) ->
    le_models_store_on (aorai_sync_from A) le s ->
    let '(st', s_act) :=
      match find_enabled_trans trs st ev s with
      | Some tr => (tr_dst tr, exec_aorai_actions s (tr_actions tr))
      | None => (aa_reject A, s)
      end in
    let s_out := store_upd (shift_history (aa_history_locs A) st s_act) (aa_cur_state_loc A) st' in
    exists le',
      ClightBigstep.exec_stmt fe ge e le m
        (compile_aorai_dispatch use_simp (loc_to_id (aa_cur_state_loc A)) (aa_history_locs A) (aa_reject A) ev trs)
        E0 le' m Out_normal /\
      le' ! (loc_to_id (aa_cur_state_loc A)) = Some (Vint (Int.repr st')) /\
      le_models_store_on (aorai_sync_from A) le' s_out /\
      (forall id, z_mem (id_to_loc id) (aorai_sync_assigns A) = false -> le' ! id = le ! id).
Proof.
  intros fe ge e m A trs. induction trs as [| tr tl IH]; intros use_simp st ev le s Htrs Hwf Hcur Hmod; simpl.
  - destruct Hwf as [Hcur_pos [Hnd [Hhpos [_ [Hst_rng [Hrej_rng _]]]]]].
    destruct (aorai_shift_and_set_exec fe ge e m A st (aa_reject A) le s Hcur_pos Hnd Hhpos Hst_rng Hrej_rng Hcur Hmod)
      as [le' [Hexec [Hcur' [Hmod' Hfr]]]].
    exists le'. split; [exact Hexec | split; [exact Hcur' | split; [exact Hmod' |]]].
    intros id Hid. unfold aorai_sync_assigns in Hid.
    rewrite z_mem_add, orb_false_iff, z_mem_union, orb_false_iff in Hid.
    destruct Hid as [Hne [Hnh _]]. apply Hfr; [rewrite Z.eqb_neq in Hne; exact Hne | exact Hnh].
  - assert (Htr_in : In tr (aa_trans A)) by (apply Htrs; left; reflexivity).
    pose proof Hwf as Hwf_full.
    destruct Hwf as [Hcur_pos [Hnd [Hhpos [Hcur_nw [Hst_rng [Hrej_rng Hall_tr]]]]]].
    destruct (Hall_tr tr Htr_in) as [Hsrc_rng [Hdst_rng [Hg_wf Hact_wf]]].
    destruct (in_trans_reads_subset (aa_bhv_reads A) (aa_trans A) tr Htr_in) as [Hg_sub Hact_sub].
    pose proof (compcert_aorai_cond_simplify_preserves_eval ge e le m s (aa_bhv_reads A) ev (tr_guard tr) Hg_wf
                  (le_models_store_on_subset _ _ _ _ (z_subset_trans _ _ _ Hg_sub (z_subset_union_r _ _)) Hmod))
      as [Hev_orig Hev_simp].
    set (g_eff := if use_simp then aorai_simplify_cond (tr_guard tr) else tr_guard tr).
    assert (Hev_g : Clight.eval_expr ge e le m (compile_aorai_cond ev g_eff) (Val.of_bool (eval_aorai_cond ev s (tr_guard tr))))
      by (unfold g_eff; destruct use_simp; [exact Hev_simp | exact Hev_orig]).
    assert (Hev_eq : Clight.eval_expr ge e le m
                       (Clight.Ebinop Oeq (Etempvar (loc_to_id (aa_cur_state_loc A)) t_int32)
                                          (Econst_int (Int.repr (tr_src tr)) t_int32) t_int32)
                       (Val.of_bool (Z.eqb (tr_src tr) st))).
    { eapply eval_Ebinop; [constructor; exact Hcur | constructor |].
      rewrite Z.eqb_sym. exact (cop_sem_rel_any_cenv (genv_cenv ge) REq st (tr_src tr) m Hst_rng Hsrc_rng). }
    set (b_en := Z.eqb (tr_src tr) st && eval_aorai_cond ev s (tr_guard tr)).
    assert (Hev_cond : Clight.eval_expr ge e le m
                         (Clight.Ebinop Oand
                            (Clight.Ebinop Oeq (Etempvar (loc_to_id (aa_cur_state_loc A)) t_int32)
                                               (Econst_int (Int.repr (tr_src tr)) t_int32) t_int32)
                            (compile_aorai_cond ev g_eff) t_int32)
                         (Val.of_bool b_en)).
    { eapply eval_Ebinop; [exact Hev_eq | exact Hev_g |].
      simpl (typeof (Clight.Ebinop Oeq _ _ _)). rewrite compile_aorai_cond_typeof.
      unfold b_en. destruct (Z.eqb (tr_src tr) st), (eval_aorai_cond ev s (tr_guard tr));
        unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_binarith, t_int32; simpl;
        rewrite ?Int.and_idem, ?Int.and_zero, ?Int.and_zero_l; reflexivity. }
    destruct b_en eqn:Hb_en.
    + destruct (compile_aorai_actions_exec fe ge e m (tr_actions tr) (aorai_sync_from A) le s
                  Hact_wf (z_subset_trans _ _ _ Hact_sub (z_subset_union_r _ _)) Hmod)
        as [le_act [Hexec_act [Hmod_act Hframe_act]]].
      pose proof (in_trans_writes_subset (aa_trans A) tr Htr_in) as Hwsub.
      assert (Hcur_act : le_act ! (loc_to_id (aa_cur_state_loc A)) = Some (Vint (Int.repr st))).
      { rewrite Hframe_act; [exact Hcur | rewrite id_to_loc_to_id by exact Hcur_pos].
        destruct (z_mem (aa_cur_state_loc A) (action_written_locs (tr_actions tr))) eqn:Hm; [| reflexivity].
        rewrite z_subset_spec in Hwsub. unfold aorai_all_action_writes in Hcur_nw. rewrite (Hwsub _ Hm) in Hcur_nw. discriminate. }
      destruct (aorai_shift_and_set_exec fe ge e m A st (tr_dst tr) le_act (exec_aorai_actions s (tr_actions tr))
                  Hcur_pos Hnd Hhpos Hst_rng Hdst_rng Hcur_act
                  (le_models_store_on_subset _ _ _ _ (z_subset_union_l _ _) Hmod_act))
        as [le' [Hexec_sh [Hcur' [Hmod' Hfr_sh]]]].
      exists le'. split; [eapply exec_Sifthenelse; [exact Hev_cond | apply cop_bool_val_of_bool | change E0 with (E0 ** E0); eapply exec_Sseq_1; [exact Hexec_act | exact Hexec_sh]]
                         | split; [exact Hcur' | split; [exact Hmod' |]]].
      intros id Hid. unfold aorai_sync_assigns in Hid.
      rewrite z_mem_add, orb_false_iff, z_mem_union, orb_false_iff in Hid.
      destruct Hid as [Hne [Hnh Hnw]].
      rewrite Hfr_sh by (try (rewrite Z.eqb_neq in Hne; exact Hne); exact Hnh).
      apply Hframe_act. destruct (z_mem (id_to_loc id) (action_written_locs (tr_actions tr))) eqn:Hm; [| reflexivity].
      rewrite z_subset_spec in Hwsub. unfold aorai_all_action_writes in Hnw. rewrite (Hwsub _ Hm) in Hnw. discriminate.
    + specialize (IH use_simp st ev le s (fun t0 Ht0 => Htrs t0 (or_intror Ht0)) Hwf_full Hcur Hmod).
      destruct (find_enabled_trans tl st ev s) as [tr2 |];
        (simpl in IH |- *; destruct IH as [le' [Hexec_tl [Hcur' [Hmod' Hframe']]]]; exists le';
         split; [eapply exec_Sifthenelse; [exact Hev_cond | apply cop_bool_val_of_bool | exact Hexec_tl]
                | split; [exact Hcur' | split; [exact Hmod' | exact Hframe']]]).
Qed.

Theorem compcert_aorai_trace_preservation :
  forall fe ge e m A spec_off reach use_simp st ev le s,
    z_mem st (effective_reach A spec_off reach) = true ->
    aorai_clight_step_wf A st s ->
    le ! (loc_to_id (aa_cur_state_loc A)) = Some (Vint (Int.repr st)) ->
    le_models_store_on (aorai_sync_from A) le s ->
    let res := aorai_sync_step A spec_off reach st ev s in
    let '(st_ref, s_ref) := aorai_auto_step A st ev s in
    exists le',
      ClightBigstep.exec_stmt fe ge e le m (compile_aorai_sync_stmt A spec_off reach use_simp ev)
        E0 le' m Out_normal /\
      sr_state res = st_ref /\
      le' ! (loc_to_id (aa_cur_state_loc A)) = Some (Vint (Int.repr st_ref)) /\
      le_models_store_on (aorai_sync_from A) le' (sr_store res) /\
      (forall x, z_mem x (aorai_sync_from A) = true -> x <> aa_cur_state_loc A ->
         z_mem x (aa_history_locs A) = false -> le' ! (loc_to_id x) = Some (Vint (Int.repr (s_ref x)))) /\
      (forall id, z_mem (id_to_loc id) (sr_assigns res) = false -> le' ! id = le ! id).
Proof.
  intros fe ge e m A spec_off reach use_simp st ev le s Hreach Hwf Hcur Hmod. cbv zeta.
  pose proof (aorai_instrumentation_sound A spec_off reach st ev s Hreach) as Hinst.
  destruct (aorai_auto_step A st ev s) as [st_ref s_ref] eqn:Hauto.
  destruct Hinst as [Hst_eq [_ [Href_store _]]].
  assert (Hfilt_in : forall tr, In tr (filter_reach_trans (effective_reach A spec_off reach) (aa_trans A)) -> In tr (aa_trans A))
    by (intros tr Htr; apply filter_In in Htr; exact (proj1 Htr)).
  pose proof (compile_aorai_dispatch_exec fe ge e m A
                (filter_reach_trans (effective_reach A spec_off reach) (aa_trans A))
                use_simp st ev le s Hfilt_in Hwf Hcur Hmod) as Hdisp.
  unfold aorai_sync_step in *.
  set (trs := filter_reach_trans (effective_reach A spec_off reach) (aa_trans A)) in *.
  destruct (find_enabled_trans trs st ev s) as [tr |] eqn:Hfind;
    (simpl in Hdisp, Hst_eq, Href_store |- *;
     destruct Hdisp as [le' [Hexec [Hcur' [Hmod' Hframe']]]]; exists le';
     split; [exact Hexec
            | split; [exact Hst_eq
                     | split; [rewrite <- Hst_eq; exact Hcur'
                              | split; [exact Hmod'
                                       | split; [intros y Hy Hne Hnh; destruct (Hmod' y Hy) as [_ [_ Hley]];
                                                 rewrite (Href_store y Hne Hnh) in Hley; exact Hley
                                                | exact Hframe']]]]]).
Qed.

(** ======================================================================== *)
(** ** Section 3: Instantiate Memory & IEEE-754 Float Bridge (SP-10..SP-12)  *)
(** ======================================================================== *)

Theorem compcert_mem_store_disjoint_load :
  forall chunk1 chunk2 m m' b1 ofs1 b2 ofs2 v,
    Mem.store chunk1 m b1 ofs1 v = Some m' ->
    (b1 <> b2 \/ ofs1 + size_chunk chunk1 <= ofs2 \/ ofs2 + size_chunk chunk2 <= ofs1) ->
    Mem.load chunk2 m' b2 ofs2 = Mem.load chunk2 m b2 ofs2.
Proof.
  intros chunk1 chunk2 m m' b1 ofs1 b2 ofs2 v Hstore Hsep.
  eapply Mem.load_store_other; [exact Hstore |].
  destruct Hsep as [Hb | [H1 | H2]];
    [left; exact (not_eq_sym Hb) | right; right; exact H1 | right; left; exact H2].
Qed.

Definition mem_models_bmem (m : mem) (b : block) (lo hi : Z) (bm : bmem) : Prop :=
  forall a, lo <= a < hi -> Mem.loadbytes m b a 1 = Some [Byte (Byte.repr (bm a))].

Lemma loadbytes_single_at : forall m b ofs len bytes i,
  Mem.loadbytes m b ofs len = Some bytes -> 0 <= i < len ->
  Mem.loadbytes m b (ofs + i) 1 = Some [nth (Z.to_nat i) bytes Undef].
Proof.
  intros m b ofs len bytes i Hlb Hi.
  replace len with (i + (len - i)) in Hlb by lia.
  destruct (Mem.loadbytes_split m b ofs i (len - i) bytes Hlb ltac:(lia) ltac:(lia)) as [bs1 [bs2 [Hlb1 [Hlb2 Hcat1]]]].
  replace (len - i) with (1 + (len - i - 1)) in Hlb2 by lia.
  destruct (Mem.loadbytes_split m b (ofs + i) 1 (len - i - 1) bs2 Hlb2 ltac:(lia) ltac:(lia)) as [b_mid [bs3 [Hlb_mid [_ Hcat2]]]].
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb1) as Hlen1.
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb_mid) as Hlen_mid.
  destruct b_mid as [| mv [| mv2 rest]]; simpl in Hlen_mid; try lia.
  rewrite Hcat1, Hcat2, app_nth2 by lia. rewrite Hlen1, Nat.sub_diag. exact Hlb_mid.
Qed.

Theorem compcert_instantiate_memmove_refinement :
  forall m m' b lo hi dst src elem_sz len bytes m_pre,
    0 < elem_sz -> 0 <= len -> len mod elem_sz = 0 ->
    lo <= src -> src + len <= hi -> lo <= dst -> dst + len <= hi ->
    mem_models_bmem m b lo hi m_pre ->
    Mem.loadbytes m b src len = Some bytes ->
    Mem.storebytes m b dst bytes = Some m' ->
    let m_post := bmem_copy m_pre dst src len in
    mem_models_bmem m' b lo hi m_post /\
    inst_memmove_post m_pre m_post dst src elem_sz (len / elem_sz) = true /\
    (forall b' ofs' n, 0 <= n -> (b' <> b \/ ofs' + n <= dst \/ dst + len <= ofs') ->
       Mem.loadbytes m' b' ofs' n = Mem.loadbytes m b' ofs' n).
Proof.
  intros m m' b lo hi dst src elem_sz len bytes m_pre Hsz Hlen Hmod Hlo_s Hhi_s Hlo_d Hhi_d Hmod_pre Hlb Hsb.
  cbv zeta.
  pose proof (Mem.loadbytes_length _ _ _ _ _ Hlb) as Hblen.
  assert (Hblen_Z : Z.of_nat (Datatypes.length bytes) = len) by lia.
  pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hsb) as Hsame. rewrite Hblen_Z in Hsame.
  pose proof (proj1 (instantiate_memmove_sound m_pre dst src elem_sz len Hsz Hlen Hmod)) as Hpost.
  split; [| split; [exact Hpost | intros b' ofs' n Hn Hsep; eapply Mem.loadbytes_storebytes_other; [exact Hsb | lia | rewrite Hblen_Z; exact Hsep]]].
  intros a Ha. destruct (Z_le_gt_dec dst a) as [Hge | Hlt].
  - destruct (Z_lt_ge_dec a (dst + len)) as [Hin | Hout].
    + set (i := a - dst). assert (Hi : 0 <= i < len) by (unfold i; lia).
      replace a with (dst + i) by (unfold i; lia). rewrite bmem_copy_in_range by exact Hi.
      rewrite (loadbytes_single_at m' b dst len bytes i Hsame Hi).
      pose proof (loadbytes_single_at m b src len bytes i Hlb Hi) as Hsrc_i.
      rewrite (Hmod_pre (src + i) ltac:(lia)) in Hsrc_i. inversion Hsrc_i; reflexivity.
    + rewrite bmem_copy_outside by lia.
      rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hsb b a 1 ltac:(lia) ltac:(right; right; lia)).
      apply Hmod_pre; exact Ha.
  - rewrite bmem_copy_outside by lia.
    rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hsb b a 1 ltac:(lia) ltac:(right; left; lia)).
    apply Hmod_pre; exact Ha.
Qed.

Corollary compcert_instantiate_memset_refinement :
  forall m m' b lo hi dst val t len m_pre,
    inst_memset_aligned t len = true -> lo <= dst -> dst + len <= hi ->
    mem_models_bmem m b lo hi m_pre ->
    Mem.storebytes m b dst (repeat (Byte (Byte.repr val)) (Z.to_nat len)) = Some m' ->
    mem_models_bmem m' b lo hi (bmem_set m_pre dst val len) /\ inst_memset_assigns_bytes t len = len.
Proof.
  intros m m' b lo hi dst val t len m_pre Hal Hlo Hhi Hmod_pre Hsb.
  pose proof (proj1 (proj1 instantiate_memset_sound m_pre dst val t len Hal)) as Hcov.
  unfold inst_memset_aligned in Hal. rewrite !andb_true_iff, Z.ltb_lt, Z.leb_le, Z.eqb_eq in Hal.
  destruct Hal as [[Hsz Hlen] Hmod].
  pose proof (Mem.loadbytes_storebytes_same _ _ _ _ _ Hsb) as Hsame.
  rewrite repeat_length, Z2Nat.id in Hsame by exact Hlen.
  split; [| exact Hcov]. intros a Ha. destruct (Z_le_gt_dec dst a) as [Hge | Hlt].
  - destruct (Z_lt_ge_dec a (dst + len)) as [Hin | Hout].
    + set (i := a - dst). assert (Hi : 0 <= i < len) by (unfold i; lia).
      replace a with (dst + i) by (unfold i; lia). rewrite bmem_set_in_range by exact Hi.
      rewrite (loadbytes_single_at m' b dst len _ i Hsame Hi).
      assert (Hnth : nth (Z.to_nat i) (repeat (Byte (Byte.repr val)) (Z.to_nat len)) Undef = Byte (Byte.repr val)).
      { assert (Hlt_nat : (Z.to_nat i < Z.to_nat len)%nat) by lia. clear - Hlt_nat.
        revert Hlt_nat. generalize (Z.to_nat i) (Z.to_nat len).
        intros idx n0. revert idx. induction n0 as [| n0 IH]; intros idx Hlt0; [lia | destruct idx; [reflexivity | apply IH; lia]]. }
      rewrite Hnth. f_equal. f_equal. f_equal.
      apply Byte.eqm_samerepr. change 256 with Byte.modulus. exists (val / Byte.modulus).
      pose proof (Z.div_mod val Byte.modulus ltac:(vm_compute; discriminate)). lia.
    + rewrite bmem_set_outside by lia.
      rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hsb b a 1 ltac:(lia) ltac:(rewrite repeat_length, Z2Nat.id by exact Hlen; right; right; lia)).
      apply Hmod_pre; exact Ha.
  - rewrite bmem_set_outside by lia.
    rewrite (Mem.loadbytes_storebytes_other _ _ _ _ _ Hsb b a 1 ltac:(lia) ltac:(rewrite repeat_length, Z2Nat.id by exact Hlen; right; left; lia)).
    apply Hmod_pre; exact Ha.
Qed.

Theorem compcert_instantiate_memcmp_float_witness :
  Float.cmp Ceq Float.zero (Float.neg Float.zero) = true /\
  Int64.unsigned (Float.to_bits Float.zero) = 0 /\
  Int64.unsigned (Float.to_bits (Float.neg Float.zero)) = 9223372036854775808 /\
  Float.to_bits Float.zero <> Float.to_bits (Float.neg Float.zero) /\
  encode_val Mfloat64 (Vfloat Float.zero) <> encode_val Mfloat64 (Vfloat (Float.neg Float.zero)) /\
  inst_memcmp_iff_admissible CTFloat = false /\
  inst_memcmp_iff_upstream CTFloat = true /\
  cp_format_float (Int64.unsigned (Float.to_bits Float.zero)) true <>
    cp_format_float (Int64.unsigned (Float.to_bits (Float.neg Float.zero))) true /\
  (forall f1 f2 : float, Float.to_bits f1 = Float.to_bits f2 -> f1 = f2).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intro H. assert (Hu : Int64.unsigned (Float.to_bits Float.zero) = Int64.unsigned (Float.to_bits (Float.neg Float.zero))) by (f_equal; exact H).
    vm_compute in Hu. discriminate.
  - intro H. vm_compute in H. discriminate.
  - reflexivity.
  - reflexivity.
  - intro H. vm_compute in H. discriminate.
  - intros f1 f2 Hbits. rewrite <- (Float.of_to_bits f1), <- (Float.of_to_bits f2), Hbits. reflexivity.
Qed.

(** ======================================================================== *)
(** ** Section 4: Inout Non-Interference over ClightBigstep.exec_stmt        *)
(** ======================================================================== *)

Inductive clight_inout_ok : statement -> Prop :=
  | CIO_Skip : clight_inout_ok Clight.Sskip
  | CIO_Set : forall id a, clight_expr_ok a -> clight_inout_ok (Sset id a)
  | CIO_Seq : forall s1 s2, clight_inout_ok s1 -> clight_inout_ok s2 -> clight_inout_ok (Ssequence s1 s2)
  | CIO_If : forall a s1 s2,
      clight_expr_ok a -> clight_inout_ok s1 -> clight_inout_ok s2 -> clight_inout_ok (Sifthenelse a s1 s2).

Lemma clight_inout_ok_stmt_ok : forall s, clight_inout_ok s -> clight_stmt_ok s.
Proof. intros s H. induction H; constructor; assumption. Qed.

Fixpoint clight_to_inout_stmt (s : statement) : inout_stmt :=
  match s with
  | Sset id a => IAssign [id_to_loc id] (clight_expr_deps a) true
  | Ssequence s1 s2 => ISeq (clight_to_inout_stmt s1) (clight_to_inout_stmt s2)
  | Sifthenelse a s1 s2 => IIf (clight_expr_deps a) (clight_to_inout_stmt s1) (clight_to_inout_stmt s2)
  | _ => ISkip
  end.

Lemma inout_eval_over_in_mono : forall vol_z pad_z s st,
  z_subset st.(os_over_in) (inout_eval vol_z pad_z s st).(os_over_in) = true.
Proof.
  intros vol_z pad_z s. induction s; intro st; simpl;
    try apply z_subset_refl; try apply z_subset_union_l.
  - unfold inout_asm, inout_add_out, inout_add_read; simpl; eapply z_subset_trans; apply z_subset_union_l.
  - eapply z_subset_trans; [apply IHs1 | apply IHs2].
  - unfold op_state_join; simpl; eapply z_subset_trans with (z2 := (inout_add_read cond_deps st).(os_over_in));
      [apply z_subset_union_l | eapply z_subset_trans; [apply IHs1 | apply z_subset_union_l]].
Qed.

Definition clight_inout_rel (le1_0 le2_0 : temp_env) (st : op_state) (le1 le2 : temp_env) : Prop :=
  (forall id, (z_mem (id_to_loc id) st.(os_under_out) = true \/ le1_0 ! id = le2_0 ! id) -> le1 ! id = le2 ! id) /\
  (forall id, z_mem (id_to_loc id) st.(os_over_out) = false -> le1 ! id = le1_0 ! id /\ le2 ! id = le2_0 ! id).

Lemma clight_inout_rel_deps_agree : forall le1_0 le2_0 st le1 le2 z_in deps,
  le_agree_on z_in le1_0 le2_0 -> z_subset (z_diff deps st.(os_under_out)) z_in = true ->
  clight_inout_rel le1_0 le2_0 st le1 le2 -> le_agree_on deps le1 le2.
Proof.
  intros le1_0 le2_0 st le1 le2 z_in deps Hag Hsub [Hrel _] id Hid. apply Hrel.
  destruct (z_mem (id_to_loc id) st.(os_under_out)) eqn:Hu; [left; reflexivity |].
  right. apply Hag. rewrite z_subset_spec in Hsub. apply Hsub. rewrite z_mem_diff, Hid, Hu. reflexivity.
Qed.

Lemma clight_inout_noninterference_aux :
  forall fe ge e m s t1 le1 le1' m1' out1,
    ClightBigstep.exec_stmt fe ge e le1 m s t1 le1' m1' out1 ->
    forall le1_0 le2_0 z_in st le2 le2' t2 m2' out2,
      clight_inout_ok s -> le_agree_on z_in le1_0 le2_0 ->
      z_subset (inout_eval [] [] (clight_to_inout_stmt s) st).(os_over_in) z_in = true ->
      clight_inout_rel le1_0 le2_0 st le1 le2 ->
      ClightBigstep.exec_stmt fe ge e le2 m s t2 le2' m2' out2 ->
      clight_inout_rel le1_0 le2_0 (inout_eval [] [] (clight_to_inout_stmt s) st) le1' le2'.
Proof.
  intros fe ge e m s t1 le1 le1' m1' out1 Hexec1.
  induction Hexec1; intros le1_0 le2_0 z_in st leB leB' tB mB' outB Hok Hag Hsub Hrel Hexec2;
    inversion Hok; subst; simpl in Hsub |- *.
  - inversion Hexec2; subst. exact Hrel.
  - inversion Hexec2; subst.
    pose proof (clight_inout_rel_deps_agree le1_0 le2_0 st le leB z_in (clight_expr_deps a) Hag
                  (z_subset_trans _ _ _ (z_subset_union_r _ _) Hsub) Hrel) as Hdeps.
    assert (Hv_eq : v = v0)
      by (eapply clight_eval_expr_det with (a := a) (le := leB);
          [assumption | eapply clight_eval_expr_agree; [assumption | exact Hdeps | eassumption] | eassumption]).
    subst v0. destruct Hrel as [HrelA HrelB]. split.
    + intros k Hk. destruct (Pos.eq_dec k id) as [-> | Hne]; [rewrite !PTree.gss; reflexivity |].
      rewrite !PTree.gso by exact Hne. apply HrelA. destruct Hk as [Hu | H0]; [| right; exact H0].
      left. simpl in Hu. rewrite z_mem_union, orb_true_iff in Hu. destruct Hu as [Hu | Hid]; [exact Hu |].
      simpl in Hid. rewrite orb_false_r in Hid. apply Pos.eqb_eq in Hid. contradiction.
    + intros k Hk. simpl in Hk. rewrite z_mem_union, orb_false_iff in Hk. destruct Hk as [Hout Hkid].
      simpl in Hkid. rewrite orb_false_r in Hkid.
      rewrite !PTree.gso by (intro Hc; subst; rewrite Pos.eqb_refl in Hkid; discriminate).
      apply HrelB; exact Hout.
  - match goal with Hs1 : clight_inout_ok s1, Hs2 : clight_inout_ok s2 |- _ =>
      inversion Hexec2; subst;
      [ match goal with He21 : ClightBigstep.exec_stmt _ _ _ leB _ s1 _ ?le2m _ Out_normal,
                        He22 : ClightBigstep.exec_stmt _ _ _ ?le2m _ s2 _ _ _ _ |- _ =>
          destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ (clight_inout_ok_stmt_ok _ Hs1) Hexec1_1) as [-> [-> _]];
          destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ (clight_inout_ok_stmt_ok _ Hs1) He21) as [-> [-> _]];
          eapply IHHexec1_2; [exact Hs2 | exact Hag | exact Hsub | | exact He22];
          eapply IHHexec1_1; [exact Hs1 | exact Hag | eapply z_subset_trans; [apply inout_eval_over_in_mono | exact Hsub] | exact Hrel | exact He21]
        end
      | match goal with He21 : ClightBigstep.exec_stmt _ _ _ leB _ s1 _ _ _ _ |- _ =>
          destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ (clight_inout_ok_stmt_ok _ Hs1) He21) as [_ [_ Hn]]; contradiction
        end ]
    end.
  - match goal with Hs1 : clight_inout_ok s1 |- _ =>
      destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ (clight_inout_ok_stmt_ok _ Hs1) Hexec1) as [_ [_ Hn]]; contradiction
    end.
  - inversion Hexec2; subst. set (st_c := inout_add_read (clight_expr_deps a) st) in *.
    assert (Hstc_sub : z_subset st_c.(os_over_in) z_in = true)
      by (eapply z_subset_trans; [eapply z_subset_trans; [apply (inout_eval_over_in_mono [] [] (clight_to_inout_stmt s1) st_c) | apply z_subset_union_l] | exact Hsub]).
    pose proof (clight_inout_rel_deps_agree le1_0 le2_0 st le leB z_in (clight_expr_deps a) Hag
                  (z_subset_trans _ _ _ (z_subset_union_r _ _) Hstc_sub) Hrel) as Hdeps.
    match goal with
    | Ha0 : clight_expr_ok a, Hs10 : clight_inout_ok s1, Hs20 : clight_inout_ok s2,
      Hev10 : Clight.eval_expr _ _ le _ a ?va1, Hb10 : Cop.bool_val ?va1 _ _ = Some b,
      Hev20 : Clight.eval_expr _ _ leB _ a ?va2, Hb20 : Cop.bool_val ?va2 _ _ = Some ?b2,
      Hbr20 : ClightBigstep.exec_stmt _ _ _ leB _ (if ?b2 then s1 else s2) _ _ _ _ |- _ =>
        rename Ha0 into Ha; rename Hs10 into Hs1; rename Hs20 into Hs2;
        rename Hev10 into Hev1; rename Hb10 into Hb1; rename Hev20 into Hev2; rename Hb20 into Hb2; rename Hbr20 into Hbr2
    end.
    assert (Hv_eq : v1 = v0)
      by (eapply clight_eval_expr_det with (a := a) (le := leB);
          [exact Ha | eapply clight_eval_expr_agree; [exact Ha | exact Hdeps | exact Hev1] | exact Hev2]).
    subst v0. assert (Hb_eq : b = b0) by congruence. subst b0.
    destruct b.
    + destruct (IHHexec1 le1_0 le2_0 z_in st_c leB leB' tB mB' outB Hs1 Hag
                  (z_subset_trans _ _ _ (z_subset_union_l _ _) Hsub) Hrel Hbr2) as [HA HB].
      split; [ intros k [Hu | H0]; [apply HA; left; simpl in Hu; rewrite z_mem_inter, andb_true_iff in Hu; exact (proj1 Hu) | apply HA; right; exact H0]
             | intros k Hk; apply HB; simpl in Hk; rewrite z_mem_union, orb_false_iff in Hk; exact (proj1 Hk) ].
    + destruct (IHHexec1 le1_0 le2_0 z_in st_c leB leB' tB mB' outB Hs2 Hag
                  (z_subset_trans _ _ _ (z_subset_union_r _ _) Hsub) Hrel Hbr2) as [HA HB].
      split; [ intros k [Hu | H0]; [apply HA; left; simpl in Hu; rewrite z_mem_inter, andb_true_iff in Hu; exact (proj2 Hu) | apply HA; right; exact H0]
             | intros k Hk; apply HB; simpl in Hk; rewrite z_mem_union, orb_false_iff in Hk; exact (proj2 Hk) ].
Qed.

Theorem compcert_inout_noninterference :
  forall fe ge e m s le1 le2 le1' le2' t1 t2 m1' m2' out1 out2,
    clight_inout_ok s ->
    ClightBigstep.exec_stmt fe ge e le1 m s t1 le1' m1' out1 ->
    ClightBigstep.exec_stmt fe ge e le2 m s t2 le2' m2' out2 ->
    let st := inout_eval [] [] (clight_to_inout_stmt s) op_state_init in
    le_agree_on st.(os_over_in) le1 le2 ->
    le_agree_on st.(os_under_out) le1' le2' /\
    (forall id, z_mem (id_to_loc id) st.(os_over_out) = false -> le1' ! id = le1 ! id /\ le2' ! id = le2 ! id) /\
    (forall id, le1 ! id = le2 ! id -> le1' ! id = le2' ! id).
Proof.
  intros fe ge e m s le1 le2 le1' le2' t1 t2 m1' m2' out1 out2 Hok He1 He2 st Hag.
  assert (Hrel0 : clight_inout_rel le1 le2 op_state_init le1 le2)
    by (split; [intros id [Hu | H0]; [discriminate | exact H0] | intros id _; split; reflexivity]).
  destruct (clight_inout_noninterference_aux fe ge e m s t1 le1 le1' m1' out1 He1
              le1 le2 st.(os_over_in) op_state_init le2 le2' t2 m2' out2 Hok Hag (z_subset_refl _) Hrel0 He2) as [HA HB].
  split; [intros id Hid; apply HA; left; exact Hid | split; [exact HB | intros id H0; apply HA; right; exact H0]].
Qed.

(** ======================================================================== *)
(** ** Section 5: Constant Propagation Preservation over ClightBigstep       *)
(** ======================================================================== *)

Fixpoint clight_expr_to_cp (a : Clight.expr) : cp_expr :=
  match a with
  | Econst_int i _ => CPEConst (CPInt (Int.signed i))
  | Etempvar id _ => CPEVar (id_to_loc id) false
  | Clight.Ebinop Oadd a1 a2 _ => CPEBinop CPBAdd (clight_expr_to_cp a1) (clight_expr_to_cp a2)
  | Clight.Ebinop Osub a1 a2 _ => CPEBinop CPBSub (clight_expr_to_cp a1) (clight_expr_to_cp a2)
  | Clight.Ebinop Omul a1 a2 _ => CPEBinop CPBMul (clight_expr_to_cp a1) (clight_expr_to_cp a2)
  | _ => CPEVar 1 false
  end.

Lemma clight_expr_to_cp_non_volatile : forall a, cp_has_volatile (clight_expr_to_cp a) = false.
Proof. induction a; simpl; try reflexivity. destruct b; simpl; try reflexivity; rewrite IHa1, IHa2; reflexivity. Qed.

Definition cp_expr_to_clight (fallback : Clight.expr) (ce : cp_expr) : Clight.expr :=
  match ce with CPEConst (CPInt n) => Econst_int (Int.repr n) t_int32 | _ => fallback end.

Lemma cp_expr_to_clight_id : forall a, clight_expr_ok a -> cp_expr_to_clight a (clight_expr_to_cp a) = a.
Proof.
  intros a Hok. destruct a; simpl in *; try contradiction; try reflexivity;
    [subst; rewrite Int.repr_signed; reflexivity | destruct b; reflexivity].
Qed.

Lemma compcert_cp_fold_expr_preserves_eval :
  forall ge e le m a has_ub_alarm eva_cand,
    clight_expr_ok a -> typeof a = t_int32 ->
    (has_ub_alarm = false -> forall n, eva_cand = Some (CPInt n) -> Clight.eval_expr ge e le m a (Vint (Int.repr n))) ->
    let a' := cp_expr_to_clight a (cp_fold_verified (clight_expr_to_cp a) has_ub_alarm eva_cand) in
    typeof a' = t_int32 /\ (forall v, Clight.eval_expr ge e le m a v -> Clight.eval_expr ge e le m a' v).
Proof.
  intros ge e le m a has_ub_alarm eva_cand Hok Hty Heva a'.
  pose proof (cp_expr_to_clight_id a Hok) as Hid. unfold a', cp_fold_verified.
  destruct eva_cand as [[n | b fin | is_heap sz off] |]; simpl;
    try (rewrite Hid; split; [exact Hty | intros v H; exact H]).
  - destruct has_ub_alarm; simpl; [rewrite Hid; split; [exact Hty | intros v H; exact H] |].
    unfold cp_fold_expr. rewrite clight_expr_to_cp_non_volatile. simpl. split; [reflexivity |].
    intros v Hv. pose proof (clight_eval_expr_det ge e m a le v (Vint (Int.repr n)) Hok Hv (Heva eq_refl n eq_refl)) as ->.
    constructor.
  - destruct has_ub_alarm; simpl; [rewrite Hid; split; [exact Hty | intros v H; exact H] |].
    destruct fin; simpl; [unfold cp_fold_expr; rewrite clight_expr_to_cp_non_volatile; simpl | rewrite Hid];
      (split; [exact Hty | intros v H; exact H]).
  - destruct has_ub_alarm; simpl; [rewrite Hid; split; [exact Hty | intros v H; exact H] |].
    destruct is_heap; simpl; [rewrite Hid; split; [exact Hty | intros v H; exact H] |].
    destruct (0 <? sz); simpl; rewrite Hid; split; [exact Hty | intros v H; exact H | exact Hty | intros v H; exact H].
Qed.

Fixpoint clight_cp_fold_stmt (fold_e : Clight.expr -> Clight.expr) (s : statement) : statement :=
  match s with
  | Clight.Sskip => Clight.Sskip
  | Sset id a => Sset id (fold_e a)
  | Ssequence s1 s2 => Ssequence (clight_cp_fold_stmt fold_e s1) (clight_cp_fold_stmt fold_e s2)
  | Sifthenelse a s1 s2 => Sifthenelse (fold_e a) (clight_cp_fold_stmt fold_e s1) (clight_cp_fold_stmt fold_e s2)
  | Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip =>
      Sloop (Ssequence (Sifthenelse (fold_e a) Clight.Sskip Sbreak) (clight_cp_fold_stmt fold_e body)) Clight.Sskip
  | _ => s
  end.

Definition cp_folder_sound (ge : genv) (e : env) (m : mem) (fold_e : Clight.expr -> Clight.expr) : Prop :=
  forall a, clight_expr_ok a ->
    typeof (fold_e a) = typeof a /\
    (forall le v, Clight.eval_expr ge e le m a v <-> Clight.eval_expr ge e le m (fold_e a) v).

Lemma clight_cp_preserves_exec_aux :
  forall fe ge e m s t le le' m' out,
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    forall fold_e, cp_folder_sound ge e m fold_e ->
      (clight_stmt_ok s -> ClightBigstep.exec_stmt fe ge e le m (clight_cp_fold_stmt fold_e s) t le' m' out) /\
      (forall a body, s = Ssequence (Sifthenelse a Clight.Sskip Sbreak) body ->
         clight_expr_ok a -> clight_stmt_ok body ->
         ClightBigstep.exec_stmt fe ge e le m
           (Ssequence (Sifthenelse (fold_e a) Clight.Sskip Sbreak) (clight_cp_fold_stmt fold_e body)) t le' m' out).
Proof.
  intros fe ge e m s t le le' m' out Hexec.
  induction Hexec; intros fold_e Hfold; split;
    try (intros a0 bd0 Heq _ _; discriminate);
    try (match goal with |- clight_stmt_ok _ -> _ => intro Hok; inversion Hok; subst; simpl end).
  - apply exec_Sskip.
  - match goal with Ha : clight_expr_ok ?ex, Hev : Clight.eval_expr _ _ _ _ ?ex _ |- _ =>
      constructor; eapply (proj1 (proj2 (Hfold ex Ha) _ _)); exact Hev end.
  - match goal with Hs1 : clight_stmt_ok s1, Hs2 : clight_stmt_ok s2 |- _ =>
      destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hs1 Hexec1) as [-> [-> _]];
      eapply exec_Sseq_1; [apply (proj1 (IHHexec1 fold_e Hfold)); exact Hs1 | apply (proj1 (IHHexec2 fold_e Hfold)); exact Hs2] end.
  - intros a0 bd0 Heq Ha0 Hbd0. injection Heq as -> ->.
    destruct (clight_exec_class_inv _ _ _ _ _ _ _ _ _ _ (or_intror (or_intror (or_introl (ex_intro _ a0 (conj eq_refl Ha0))))) Hexec1) as [-> [-> _]].
    inversion Hexec1; subst.
    match goal with Hev : Clight.eval_expr _ _ _ _ a0 ?v0, Hb : Cop.bool_val ?v0 _ _ = Some ?bv,
                    Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ =>
      destruct bv; [inversion Hbr; subst | inversion Hbr; subst; discriminate];
      destruct (Hfold a0 Ha0) as [Hty Hev_iff]; eapply exec_Sseq_1;
      [eapply exec_Sifthenelse; [eapply (proj1 (Hev_iff _ _)); exact Hev | rewrite Hty; exact Hb | apply exec_Sskip]
      | apply (proj1 (IHHexec2 fold_e Hfold)); exact Hbd0] end.
  - match goal with Hs1 : clight_stmt_ok s1 |- _ =>
      destruct (clight_ok_normal _ _ _ _ _ _ _ _ _ _ Hs1 Hexec) as [_ [_ Hn]]; contradiction end.
  - intros a0 bd0 Heq Ha0 Hbd0. injection Heq as -> ->. inversion Hexec; subst.
    match goal with Hev : Clight.eval_expr _ _ _ _ a0 ?v0, Hb : Cop.bool_val ?v0 _ _ = Some ?bv,
                    Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ =>
      destruct bv; [inversion Hbr; subst; contradiction | inversion Hbr; subst];
      destruct (Hfold a0 Ha0) as [Hty Hev_iff]; eapply exec_Sseq_2; [| exact H];
      eapply exec_Sifthenelse; [eapply (proj1 (Hev_iff _ _)); exact Hev | rewrite Hty; exact Hb | apply exec_Sbreak] end.
  - match goal with Ha : clight_expr_ok ?ex, Hs1 : clight_stmt_ok s1, Hs2 : clight_stmt_ok s2,
                    Hev : Clight.eval_expr _ _ _ _ ?ex ?v0, Hb : Cop.bool_val ?v0 _ _ = Some b |- _ =>
      destruct (Hfold ex Ha) as [Hty Hev_iff];
      eapply exec_Sifthenelse; [eapply (proj1 (Hev_iff _ _)); exact Hev | rewrite Hty; exact Hb |];
      destruct b; apply (proj1 (IHHexec fold_e Hfold)); [exact Hs1 | exact Hs2] end.
  - match goal with Ha : clight_expr_ok ?ex, Hbd : clight_stmt_ok ?body |- _ =>
      eapply exec_Sloop_stop1; [eapply (proj2 (IHHexec fold_e Hfold)); [reflexivity | exact Ha | exact Hbd] | exact H] end.
  - inversion Hexec2; subst. inversion H0.
  - match goal with Ha : clight_expr_ok ?ex, Hbd : clight_stmt_ok ?body |- _ =>
      destruct (clight_exec_class_inv _ _ _ _ _ _ _ _ _ _ (or_intror (or_introl (ex_intro _ ex (ex_intro _ body (conj eq_refl (conj Ha Hbd)))))) Hexec1) as [-> [-> _]];
      inversion Hexec2; subst; eapply exec_Sloop_loop;
      [eapply (proj2 (IHHexec1 fold_e Hfold)); [reflexivity | exact Ha | exact Hbd] | exact H | apply exec_Sskip | apply (proj1 (IHHexec3 fold_e Hfold)); exact Hok] end.
Qed.

Theorem compcert_cp_preserves_exec :
  forall fe ge e m fold_e s t le le' m' out,
    clight_stmt_ok s -> cp_folder_sound ge e m fold_e ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    ClightBigstep.exec_stmt fe ge e le m (clight_cp_fold_stmt fold_e s) t le' m' out.
Proof.
  intros fe ge e m fold_e s t le le' m' out Hok Hfold Hexec.
  exact (proj1 (clight_cp_preserves_exec_aux fe ge e m s t le le' m' out Hexec fold_e Hfold) Hok).
Qed.

Corollary compcert_cp_verified_set_preserves_exec :
  forall fe ge e m id a has_ub_alarm eva_cand t le le' m' out,
    clight_expr_ok a -> typeof a = t_int32 ->
    (has_ub_alarm = false -> forall n, eva_cand = Some (CPInt n) -> Clight.eval_expr ge e le m a (Vint (Int.repr n))) ->
    ClightBigstep.exec_stmt fe ge e le m (Sset id a) t le' m' out ->
    let a_folded := cp_expr_to_clight a (cp_fold_verified (clight_expr_to_cp a) has_ub_alarm eva_cand) in
    ClightBigstep.exec_stmt fe ge e le m (Sset id a_folded) t le' m' out.
Proof.
  intros fe ge e m id a has_ub_alarm eva_cand t le le' m' out Hok Hty Heva Hexec a_folded.
  inversion Hexec; subst. constructor.
  destruct (compcert_cp_fold_expr_preserves_eval ge e le m' a has_ub_alarm eva_cand Hok Hty Heva) as [_ Hpres].
  apply Hpres; assumption.
Qed.

(** ======================================================================== *)
(** ** Section 6: Nonterm Soundness on Terminating Clight Executions         *)
(** ======================================================================== *)

Inductive clight_nt_stmt_ok : statement -> Prop :=
  | CNTO_Skip : clight_nt_stmt_ok Clight.Sskip
  | CNTO_Set : forall id a, clight_expr_ok a -> clight_nt_stmt_ok (Sset id a)
  | CNTO_Return : forall oa, (match oa with Some a => clight_expr_ok a | None => True end) -> clight_nt_stmt_ok (Sreturn oa)
  | CNTO_Seq : forall s1 s2, clight_nt_stmt_ok s1 -> clight_nt_stmt_ok s2 -> clight_nt_stmt_ok (Ssequence s1 s2)
  | CNTO_If : forall a s1 s2,
      clight_expr_ok a -> clight_nt_stmt_ok s1 -> clight_nt_stmt_ok s2 -> clight_nt_stmt_ok (Sifthenelse a s1 s2)
  | CNTO_While : forall a body,
      clight_expr_ok a -> clight_nt_stmt_ok body ->
      clight_nt_stmt_ok (Sloop (Ssequence (Sifthenelse a Clight.Sskip Sbreak) body) Clight.Sskip).

Fixpoint clight_cfg_covers (cfg : nt_cfg) (entry exit : stmt_id) (s : statement) : Prop :=
  match s with
  | Clight.Sskip | Sset _ _ => SpNontermMisc.dg_path (nt_graph cfg) entry exit
  | Sreturn _ => SpNontermMisc.dg_path (nt_graph cfg) entry (nt_ret cfg)
  | Ssequence s1 s2 => exists mid, clight_cfg_covers cfg entry mid s1 /\ clight_cfg_covers cfg mid exit s2
  | Sifthenelse _ s1 s2 => clight_cfg_covers cfg entry exit s1 /\ clight_cfg_covers cfg entry exit s2
  | Sloop (Ssequence (Sifthenelse _ Clight.Sskip Sbreak) body) Clight.Sskip =>
      SpNontermMisc.dg_path (nt_graph cfg) entry exit /\ clight_cfg_covers cfg entry entry body
  | _ => False
  end.

Lemma dg_path_trans : forall g u v w,
  SpNontermMisc.dg_path g u v -> SpNontermMisc.dg_path g v w -> SpNontermMisc.dg_path g u w.
Proof.
  intros g u v w H1 H2. induction H1; [exact H2 | eapply DGP_Step; eauto].
Qed.

Lemma clight_exec_induces_cfg_path_aux :
  forall fe ge e m s t le le' m' out,
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    forall cfg entry exit,
      (clight_nt_stmt_ok s -> clight_cfg_covers cfg entry exit s ->
       (out = Out_normal -> SpNontermMisc.dg_path (nt_graph cfg) entry exit) /\
       (forall ov, out = Out_return ov -> SpNontermMisc.dg_path (nt_graph cfg) entry (nt_ret cfg))) /\
      (forall a body, s = Ssequence (Sifthenelse a Clight.Sskip Sbreak) body ->
         clight_nt_stmt_ok body -> clight_cfg_covers cfg entry entry body ->
         (out = Out_normal -> SpNontermMisc.dg_path (nt_graph cfg) entry entry) /\
         (forall ov, out = Out_return ov -> SpNontermMisc.dg_path (nt_graph cfg) entry (nt_ret cfg))).
Proof.
  intros fe ge e m s t le le' m' out Hexec.
  induction Hexec; intros cfg entry exit; split;
    try (intros a0 bd0 Heq _ _; discriminate);
    try (match goal with |- clight_nt_stmt_ok _ -> _ => intros Hok Hcov; inversion Hok; subst; simpl in Hcov end).
  - split; [intros _; exact Hcov | intros ov Hc; discriminate].
  - split; [intros _; exact Hcov | intros ov Hc; discriminate].
  - destruct Hcov as [mid [Hc1 Hc2]].
    destruct (proj1 (IHHexec1 cfg entry mid) ltac:(assumption) Hc1) as [H1n _].
    destruct (proj1 (IHHexec2 cfg mid exit) ltac:(assumption) Hc2) as [H2n H2r].
    split; [intro Hn; eapply dg_path_trans; [apply H1n; reflexivity | apply H2n; exact Hn]
           | intros ov Hr; eapply dg_path_trans; [apply H1n; reflexivity | exact (H2r ov Hr)]].
  - intros a0 bd0 Heq Hbd Hcov. injection Heq as -> ->. apply (proj1 (IHHexec2 cfg entry entry)); assumption.
  - destruct Hcov as [mid [Hc1 _]].
    destruct (proj1 (IHHexec cfg entry mid) ltac:(assumption) Hc1) as [_ H1r].
    split; [intro Hn; contradiction | exact H1r].
  - intros a0 bd0 Heq Hbd Hcov. injection Heq as -> ->. inversion Hexec; subst.
    match goal with Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if ?bv then _ else _) _ _ _ _ |- _ =>
      destruct bv; [inversion Hbr; subst; contradiction | inversion Hbr; subst] end.
    split; [intro; discriminate | intros ov Hc; discriminate].
  - destruct Hcov as [Hc1 Hc2]. destruct b; apply (proj1 (IHHexec cfg entry exit)); assumption.
  - split; [intro Hc; discriminate | intros ov _; exact Hcov].
  - split; [intro Hc; discriminate | intros ov _; exact Hcov].
  - destruct Hcov as [Hexit Hbd]. inversion H; subst;
      [split; [intros _; exact Hexit | intros ov Hc; discriminate] |].
    match goal with Ha : clight_expr_ok ?ex, Hbdok : clight_nt_stmt_ok ?body |- _ =>
      destruct (proj2 (IHHexec cfg entry entry) ex body eq_refl Hbdok Hbd) as [_ Hr] end.
    split; [intro Hc; discriminate | intros ov0 Heq; inversion Heq; subst; exact (Hr ov0 eq_refl)].
  - inversion Hexec2; subst. inversion H0.
  - destruct Hcov as [Hexit Hbd]. inversion Hexec2; subst.
    apply (proj1 (IHHexec3 cfg entry exit)); [exact Hok | split; assumption].
Qed.

Theorem compcert_nonterm_terminating_no_fp :
  forall fe ge e m cfg entry s t le le' m' out dc,
    dg_edges_wf (nt_graph cfg) -> clight_nt_stmt_ok s ->
    clight_cfg_covers cfg entry (nt_ret cfg) s ->
    ClightBigstep.exec_stmt fe ge e le m s t le' m' out ->
    (out = Out_normal \/ exists ov, out = Out_return ov) ->
    SpNontermMisc.dg_path (nt_graph cfg) entry (nt_ret cfg) /\
    ~ In (NTWarnCycle entry) (nonterm_analyze cfg dc) /\
    (nt_ret_reachable cfg = true -> ~ In (NTWarnUnreachReturn (nt_ret cfg)) (nonterm_analyze cfg dc)).
Proof.
  intros fe ge e m cfg entry s t le le' m' out dc Hwf Hok Hcov Hexec Hterm.
  destruct (proj1 (clight_exec_induces_cfg_path_aux fe ge e m s t le le' m' out Hexec cfg entry (nt_ret cfg)) Hok Hcov)
    as [Hnorm Hret].
  assert (Hreach : SpNontermMisc.dg_path (nt_graph cfg) entry (nt_ret cfg))
    by (destruct Hterm as [Hn | [ov Hr]]; [apply Hnorm; exact Hn | exact (Hret ov Hr)]).
  split; [exact Hreach | split].
  - intro Hwarn. destruct (proj1 nonterm_sound cfg dc entry Hwf Hwarn) as [_ Hno_ret]. exact (Hno_ret Hreach).
  - intros Hret_reach Hwarn. unfold nonterm_analyze in Hwarn. rewrite !in_app_iff in Hwarn.
    destruct Hwarn as [Hsw | [Hur | Hdead]].
    + unfold nonterm_stmt_warns in Hsw. rewrite in_flat_map in Hsw. destruct Hsw as [n [_ Hnw]].
      unfold nonterm_node_warns in Hnw. destruct (ntn_eva_before n); simpl in Hnw; [| contradiction].
      destruct (ntn_kind n); simpl in Hnw; try contradiction;
        try (destruct (nt_is_closed_cycle cfg (ntn_id n)); [destruct Hnw as [Heq | []]; discriminate |]);
        try (destruct (ntn_eva_after_empty n && negb (ntn_has_ub_alarm n)); [destruct Hnw as [Heq | []]; discriminate | contradiction]).
      destruct (nonterm_call_status _ _ _ _ _ _); simpl in Hnw; try contradiction; destruct Hnw as [Heq | []]; discriminate.
    + unfold nonterm_unreach_ret_warns in Hur. rewrite Hret_reach in Hur. exact Hur.
    + destruct dc; [| contradiction]. unfold nonterm_dead_warns in Hdead. rewrite in_flat_map in Hdead.
      destruct Hdead as [n [_ Hnd]]. destruct (ntn_syntactic_dead n); simpl in Hnd; [destruct Hnd as [Heq | []]; discriminate | contradiction].
Qed.

(** ======================================================================== *)
(** ** Section 7: LoopAnalysis Machine-Integer Wraparound Bridge (SP-25)     *)
(** ======================================================================== *)

Lemma compcert_int_unsigned_eq_wrap : forall v, Int.unsigned (Int.repr v) = wrap_int W32 false v.
Proof. intro v. rewrite Int.unsigned_repr_eq. reflexivity. Qed.

Lemma compcert_int_signed_eq_wrap : forall v, Int.signed (Int.repr v) = wrap_int W32 true v.
Proof.
  intro v. rewrite Int.signed_repr_eq. unfold wrap_int. simpl.
  change Int.modulus with 4294967296. change Int.half_modulus with 2147483648.
  destruct (zlt (v mod 4294967296) 2147483648); destruct (Z.ltb_spec (v mod 4294967296) 2147483648);
    try lia; reflexivity.
Qed.

Fixpoint clight_int_iter (j : nat) (init inc : Z) : int :=
  match j with O => Int.repr init | S j' => Int.add (clight_int_iter j' init inc) (Int.repr inc) end.

Lemma clight_int_iter_repr : forall j init inc,
  clight_int_iter j init inc = Int.repr (init + Z.of_nat j * inc).
Proof.
  induction j as [| j' IH]; intros init inc; cbn [clight_int_iter];
    [f_equal; lia | rewrite IH, int_add_repr, Nat2Z.inj_succ; f_equal; lia].
Qed.

Theorem compcert_loop_int_wraparound :
  (forall j init inc,
     Int.unsigned (clight_int_iter j init inc) = wrap_int W32 false (init + Z.of_nat j * inc) /\
     Int.signed (clight_int_iter j init inc) = wrap_int W32 true (init + Z.of_nat j * inc)) /\
  (forall signed init inc n j,
     loop_no_wrap_check W32 signed None init inc n = true -> 0 <= Z.of_nat j <= n ->
     if signed then Int.signed (clight_int_iter j init inc) = init + Z.of_nat j * inc
     else Int.unsigned (clight_int_iter j init inc) = init + Z.of_nat j * inc) /\
  (forall m,
     Int.unsigned (clight_int_iter 11 10 (-1)) = 4294967295 /\
     wrap_int W32 false (10 + Z.of_nat 11 * (-1)) = 4294967295 /\
     Cop.sem_cmp Cge (Vint (clight_int_iter 11 10 (-1))) t_uint32 (Vint Int.zero) t_uint32 m = Some Vtrue /\
     loop_no_wrap_check W32 false None 10 (-1) 11 = false /\
     loop_no_wrap_check_upstream W32 false None 10 (-1) 11 = true).
Proof.
  repeat match goal with |- _ /\ _ => split end.
  - intros j init inc. rewrite clight_int_iter_repr.
    split; [apply compcert_int_unsigned_eq_wrap | apply compcert_int_signed_eq_wrap].
  - intros signed init inc n j Hchk Hj. rewrite clight_int_iter_repr.
    pose proof (proj1 (proj2 loop_store_and_wrap_sound W32 signed None init inc n (Z.of_nat j) Hchk Hj)) as Hw.
    destruct signed; [rewrite compcert_int_signed_eq_wrap | rewrite compcert_int_unsigned_eq_wrap]; exact Hw.
  - intro m. repeat match goal with |- _ /\ _ => split end; vm_compute; reflexivity.
Qed.

Corollary compcert_int64_and_byte_wraparound :
  (forall v, Int64.unsigned (Int64.repr v) = wrap_int W64 false v) /\
  (forall v, Int64.signed (Int64.repr v) = wrap_int W64 true v) /\
  (forall v, Byte.unsigned (Byte.repr v) = wrap_int W8 false v) /\
  (forall v, Byte.signed (Byte.repr v) = wrap_int W8 true v).
Proof.
  repeat match goal with |- _ /\ _ => split end; intro v.
  - rewrite Int64.unsigned_repr_eq. reflexivity.
  - rewrite Int64.signed_repr_eq. unfold wrap_int. simpl.
    change Int64.modulus with 18446744073709551616. change Int64.half_modulus with 9223372036854775808.
    destruct (zlt (v mod 18446744073709551616) 9223372036854775808);
      destruct (Z.ltb_spec (v mod 18446744073709551616) 9223372036854775808); try lia; reflexivity.
  - rewrite Byte.unsigned_repr_eq. reflexivity.
  - rewrite Byte.signed_repr_eq. unfold wrap_int. simpl.
    change Byte.modulus with 256. change Byte.half_modulus with 128.
    destruct (zlt (v mod 256) 128); destruct (Z.ltb_spec (v mod 256) 128); try lia; reflexivity.
Qed.
