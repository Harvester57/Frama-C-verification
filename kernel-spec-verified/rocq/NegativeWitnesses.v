(** * NegativeWitnesses: refutations of the Frama-C kernel-spec defects

    For every defect confirmed live on Frama-C 35.0~~dev (git 438c6df4c2)
    by [../diff/run_diff.sh] (class [bug]) and every warned, by-design
    unsoundness of the generated contracts (class [design]), this file
    proves a pair:
    - [refute_buggy_<stem>]: the faithful upstream model violates the
      specification (stated as a negation), on a concrete witness that
      mirrors the live reproducer of [../diff/live/];
    - [fixed_<stem>_satisfies_spec]: the verified model satisfies it.
    [companion_<stem>_*] theorems pin the concrete values the live
    reproducers observe (query-order dependence, the "%.12g" literal, the
    accepted ghost program).

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=cycle_memo_order class=bug lines=src/kernel/services/ast_data/property_status.ml:1052-1059,1125-1135 diff=bug_cycle_memo_order
    WITNESS stem=classify_invalid_under_hyp class=bug lines=plugins/report/src/classify.ml:381-390,446 diff=bug_classify_invalid_under_hyp
    WITNESS stem=callsite_fptr_proxy class=bug lines=src/kernel/services/ast_data/statuses_by_call.ml:106-124 diff=bug_callsite_fptr_proxy
    WITNESS stem=false_reachable_dead class=bug lines=src/kernel/services/ast_data/property_status.ml:1002-1024 diff=bug_false_reachable_dead
    WITNESS stem=ghost_builtin_write class=bug lines=src/kernel/internals/typing/ghost_accesses.ml:64-81,155-211 diff=bug_ghost_builtin_write
    WITNESS stem=ghost_nonterm_call class=bug lines=src/kernel/internals/typing/ghost_cfg.ml:157 diff=bug_ghost_nonterm_call
    WITNESS stem=reduc_nan_false class=bug lines=plugins/reduc/src/value2acsl.ml:53-62,plugins/reduc/src/misc.ml:31 diff=bug_reduc_nan_false
    WITNESS stem=reduc_float_bound_inward class=bug lines=plugins/reduc/src/value2acsl.ml:25,src/kernel/services/ast_building/logic_const.ml:181-184 diff=bug_reduc_float_bound_inward
    WITNESS stem=reduc_congruence_negative class=bug lines=plugins/reduc/src/value2acsl.ml:43-51 diff=bug_reduc_congruence_negative
    WITNESS stem=infer_assigns_ptr_to_ptr class=design lines=src/kernel/internals/typing/infer_assigns.ml:25-28,97-105 diff=design_infer_assigns_ptr_to_ptr
    WITNESS stem=asm_memory_clobber class=design lines=src/kernel/internals/typing/asm_contracts.ml:128-136,194 diff=design_asm_memory_clobber
    WITNESS stem=allocates_nothing class=design lines=src/kernel/internals/typing/populate_spec.ml:582-591 diff=none

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List QArith.
From KernelSpecVerified Require Import KernelSpecTypes PropertyConsolidation GhostNonInterference
  SpecPopulate ReducValue2Acsl.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Property consolidation                                                    *)
(* ========================================================================= *)

Definition sound_db (db : pdb) (tv : Z -> Prop) : Prop :=
  (forall p e, In e (db_ems db p) -> em_status e = ETrue -> (forall h, In h (em_hyps e) -> tv h) -> tv p) /\
  (forall p e, In e (db_ems db p) -> is_false_em e = true -> (forall h, In h (em_hyps e) -> tv h) -> ~ tv p) /\
  (forall p, db_kind db p = KAdmitted -> tv p) /\
  (forall p, db_kind db p = KUnverifiable -> db_ems db p = [] -> tv p).

(** A consolidation function is sound when [Valid] / [Considered_valid]
    entail the property in every sound interpretation. *)
Definition consolidation_spec (f : Z -> cstatus) (db : pdb) : Prop :=
  forall tv p, sound_db db tv -> valid_like (f p) = true -> tv p.

(** [loop_cycle.c]: invariant A (1) depends on D (4) and C (3); D depends
    on A; C (the assertion after [x = input()]) is unproved. *)
Definition db_cycle : pdb :=
  [ mkPE 1 KNormal [mkEm 10 ETrue [4; 3]];
    mkPE 4 KNormal [mkEm 10 ETrue [1]];
    mkPE 3 KNormal [] ].

Lemma db_ems_in : forall db p e, In e (db_ems db p) -> exists pe, In pe db /\ In e (pe_ems pe).
Proof.
  intros db p e; unfold db_ems; induction db as [|x db IH]; simpl; [contradiction|].
  destruct (Z.eqb (pe_id x) p); intro I; [exists x; auto|].
  destruct (IH I) as (pe & A & B); exists pe; auto.
Qed.

Lemma db_kind_normal : forall db p, (forall pe, In pe db -> pe_kind pe = KNormal) -> db_kind db p = KNormal.
Proof.
  intros db p H; unfold db_kind; induction db as [|x db IH]; simpl; auto.
  destruct (Z.eqb (pe_id x) p); [apply H; left; auto|apply IH; intros pe I; apply H; right; auto].
Qed.

Lemma db_cycle_hyps_nonempty : forall p e, In e (db_ems db_cycle p) -> em_hyps e <> [].
Proof.
  intros p e I; destruct (db_ems_in _ _ _ I) as (pe & A & B).
  destruct A as [<-|[<-|[<-|[]]]]; simpl in B;
    [destruct B as [<-|[]] | destruct B as [<-|[]] | destruct B]; discriminate.
Qed.

Lemma db_cycle_normal : forall p, db_kind db_cycle p = KNormal.
Proof. intros p; apply db_kind_normal; intros pe [<-|[<-|[<-|[]]]]; reflexivity. Qed.

Theorem refute_buggy_cycle_memo_order :
  ~ consolidation_spec (consolidate_upstream db_cycle [1]) db_cycle.
Proof.
  intro H; apply (H (fun _ => False) 4).
  - unfold sound_db; split; [|split; [|split]].
    + intros p e I _ Hh; destruct (em_hyps e) as [|h r] eqn:E;
        [exact (db_cycle_hyps_nonempty p e I E)|apply (Hh h); try rewrite E; left; reflexivity].
    + intros p e _ _ _ F; exact F.
    + intros p K; rewrite db_cycle_normal in K; discriminate.
    + intros p K; rewrite db_cycle_normal in K; discriminate.
  - vm_compute; reflexivity.
Qed.

Theorem fixed_cycle_memo_order_satisfies_spec : forall db, consolidation_spec (consolidate db) db.
Proof.
  intros db tv p (T & F & A & U) V; unfold consolidate in V.
  exact (proj1 (consolidation_sound db tv T F A U (S (length db)) [] p) V).
Qed.

(** The upstream status of D depends on the query order; the verified one
    is [Valid_under_hyp]. *)
Theorem companion_cycle_memo_order_values :
  consolidate_upstream db_cycle [1] 4 = CValid /\
  consolidate_upstream db_cycle [] 4 = CValidUnderHyp /\
  consolidate_upstream db_cycle [] 1 = CValidUnderHyp /\
  consolidate db_cycle 4 = CValidUnderHyp /\
  consolidate db_cycle 1 = CValidUnderHyp.
Proof. vm_compute; repeat split. Qed.

(** [eva_invalid.c]: [Invalid_under_hyp] pending on an untried
    reachability property. *)
Definition classify_spec (f : cstatus -> list rcat -> rcat) : Prop :=
  forall s pend, invalid_like s = true -> rsev (f s pend) >= 3.

Theorem refute_buggy_classify_invalid_under_hyp : ~ classify_spec classify_up.
Proof. intro H; specialize (H CInvalidUnderHyp [RSkip] eq_refl); vm_compute in H; apply H; reflexivity. Qed.

Theorem fixed_classify_invalid_under_hyp_satisfies_spec : classify_spec classify_v.
Proof. intros s pend H; apply classify_sound; exact H. Qed.

Theorem companion_classify_invalid_under_hyp_unknown_reviewed :
  classify_up CUnknown [] = RReview /\ classify_up CInvalidUnderHyp [RSkip] = RSkip /\
  classify_v CInvalidUnderHyp [RSkip] = RInvalid.
Proof. repeat split. Qed.

(** [fptr2.c]: [f(1)] (valid instance) and [fp(-1)] (indirect call). *)
Definition proxy_spec (f : list callsite -> cstatus) : Prop :=
  forall sites, f sites = CValid ->
  forall c, In c sites -> reduce (cs_status c) = HValid \/ reduce (cs_status c) = HDead.

Definition sites_fptr : list callsite := [mkCs true CValid; mkCs false CUnknown].

Theorem refute_buggy_callsite_fptr_proxy : ~ proxy_spec proxy_up.
Proof.
  intro H; destruct (H sites_fptr eq_refl (mkCs false CUnknown) (or_intror (or_introl eq_refl))) as [E|E];
    discriminate.
Qed.

Theorem fixed_callsite_fptr_proxy_satisfies_spec : proxy_spec proxy_v.
Proof. intros sites H c I; exact (proj2 (callsite_proxy_sound sites H) c I). Qed.

Theorem companion_callsite_fptr_proxy_values :
  proxy_up sites_fptr = CValid /\ proxy_v sites_fptr = CUnknown.
Proof. split; reflexivity. Qed.

(** [conflict.c] + probe: E1 emits [True] under the untried [pU] (2), E2
    emits a hypothesis-free [False_and_reachable] on [pP] (1). *)
Definition reported_spec (f : Z -> cstatus) (db : pdb) : Prop :=
  forall p e, db_kind db p <> KAdmitted -> In e (db_ems db p) ->
  em_status e = EFalseAndReach -> em_hyps e = [] -> f p = CInvalid \/ f p = CInconsistent.

Definition db_conflict : pdb :=
  [ mkPE 1 KNormal [mkEm 1 ETrue [2]; mkEm 2 EFalseAndReach []];
    mkPE 2 KNormal [] ].

Theorem refute_buggy_false_reachable_dead :
  ~ reported_spec (consolidate_upstream db_conflict []) db_conflict.
Proof.
  intro H; destruct (H 1 (mkEm 2 EFalseAndReach []) ltac:(discriminate)
    ltac:(right; left; reflexivity) eq_refl eq_refl) as [E|E]; vm_compute in E; discriminate.
Qed.

Theorem fixed_false_reachable_dead_satisfies_spec : forall db, reported_spec (consolidate db) db.
Proof.
  intros db p e K I S Hy; unfold consolidate.
  exact (false_reachable_reported db (length db) [] p e (fun x => x) K I S Hy).
Qed.

Theorem companion_false_reachable_dead_values :
  consolidate_upstream db_conflict [] 1 = CInvalidButDead /\ consolidate db_conflict 1 = CInvalid /\
  dump (consolidate_upstream db_conflict [] 1) = TDead /\ classify_base CInvalidButDead = RProved.
Proof. vm_compute; repeat split. Qed.

(* ========================================================================= *)
(* Ghost code                                                                *)
(* ========================================================================= *)

(** Location 1 is the non-ghost [x], location 2 a ghost variable; no
    pointer variable. *)
Definition gi_x : ginfo := mkGI (fun l => Z.eqb l 2) (fun _ => false) (fun _ => false).
Definition m0 : gmem := fun _ => 0.

Lemma wt_m0 : wt gi_x m0.
Proof. intros p H; discriminate. Qed.

Definition ghost_spec (chkf : gstmt -> bool) (fe : gfenv) : Prop :=
  forall s, chkf s = true -> erasure_spec gi_x fe s.

(** [gC_builtin_spec.c]: [/*@ ghost __builtin_memset(&x, 1, 1); */]. *)
Definition prog_builtin : gstmt := SGhost (SInstr (IBuiltin (LVar 1) (GConst 1))).

Theorem refute_buggy_ghost_builtin_write : ~ ghost_spec (ghost_check_upstream gi_x []) [].
Proof.
  intro H; destruct (H prog_builtin eq_refl) as [Fw _].
  destruct (Fw 2%nat m0 m0 (upd m0 1 1) wt_m0 wt_m0 (agree_refl gi_x m0) eq_refl) as (n & m2 & E & A).
  destruct n as [|n]; [discriminate|]; simpl in E; inversion E; subst.
  specialize (A 1 eq_refl); vm_compute in A; discriminate.
Qed.

Theorem fixed_ghost_builtin_write_satisfies_spec : forall fe, ghost_spec (ghost_check gi_x fe) fe.
Proof. intros fe s H; exact (ghost_erasure_sound gi_x fe s H). Qed.

Theorem companion_ghost_builtin_write_rejected :
  ghost_check gi_x [] prog_builtin = false /\
  ghost_check gi_x [] (SGhost (SInstr (ISet (LVar 1) (GConst 1)))) = false /\
  ghost_check_upstream gi_x [] (SGhost (SInstr (ISet (LVar 1) (GConst 1)))) = false /\
  ghost_check gi_x [] (SGhost (SInstr (IBuiltin (LVar 2) (GConst 1)))) = true.
Proof. vm_compute; repeat split. Qed.

(** [gE_spin.c]: [/*@ ghost void spin(void) { while (1); } */] called from
    ghost code. *)
Definition spin_body : gstmt := SWhile (GConst 1) SSkip.
Definition fe_spin : gfenv := [(7, spin_body)].
Definition prog_spin : gstmt := SGhost (SInstr (ICall 7)).

Lemma spin_diverges : forall n m, gexec fe_spin n spin_body m = None.
Proof.
  induction n as [|n IH]; intros m; [reflexivity|].
  destruct n as [|n]; [reflexivity|exact (IH m)].
Qed.

Lemma prog_spin_diverges : forall n m, gexec fe_spin n prog_spin m = None.
Proof.
  intros [|[|[|n]]] m; try reflexivity; exact (spin_diverges (S n) m).
Qed.

Theorem refute_buggy_ghost_nonterm_call : ~ ghost_spec (ghost_check_upstream gi_x fe_spin) fe_spin.
Proof.
  intro H; destruct (H prog_spin eq_refl) as [_ Bw].
  destruct (Bw 1%nat m0 m0 m0 wt_m0 wt_m0 (agree_refl gi_x m0) eq_refl) as (n & m1 & E & _).
  rewrite prog_spin_diverges in E; discriminate.
Qed.

Theorem fixed_ghost_nonterm_call_satisfies_spec : forall fe, ghost_spec (ghost_check gi_x fe) fe.
Proof. intros fe s H; exact (ghost_erasure_sound gi_x fe s H). Qed.

Theorem companion_ghost_nonterm_call_rejected :
  ghost_check gi_x fe_spin prog_spin = false /\
  ghost_check gi_x fe_spin (SGhost (SWhile (GConst 1) SSkip)) = false /\
  ghost_check_upstream gi_x fe_spin (SGhost (SWhile (GConst 1) SSkip)) = false.
Proof. vm_compute; repeat split. Qed.

(** Termination-aware ghost checker: still rejects unannotated loops,
    unannotated direct/mutual recursion, and [terminates \false], while
    accepting variant-annotated ghost loops and [decreases]-annotated
    recursive ghost lemma functions (and non-recursive callers). *)
Definition tfe_spin : gtfenv := [mkGFT 7 spin_body false true].
Definition tfe_unann_rec : gtfenv := [mkGFT 8 (SInstr (ICall 8)) false true].
Definition tfe_unann_mutual : gtfenv :=
  [mkGFT 8 (SInstr (ICall 9)) true true; mkGFT 9 (SInstr (ICall 8)) false true].
Definition tfe_term_false : gtfenv :=
  [mkGFT 10 (SWhileVar 1 (GVar 2) (SInstr (ISet (LVar 2) (GConst 0)))) false false].

Definition verker_loop_body : gstmt :=
  SWhileVar 1 (GVar 2) (SInstr (ISet (LVar 2) (GConst 0))).
Definition verker_rec_body : gstmt :=
  SIf (GVar 2) (SSeq (SInstr (ISet (LVar 2) (GConst 0))) (SInstr (ICall 11))) SSkip.
Definition verker_wrap_body : gstmt :=
  SSeq (SInstr (ICall 10)) (SInstr (ICall 11)).
Definition tfe_verker : gtfenv :=
  [ mkGFT 10 verker_loop_body false true;
    mkGFT 11 verker_rec_body true true;
    mkGFT 12 verker_wrap_body false true ].
Definition prog_verker : gstmt := SGhost (SInstr (ICall 12)).

Theorem companion_ghost_nonterm_call_term_checker :
  ghost_check_term gi_x tfe_spin prog_spin = false /\
  ghost_check_term gi_x tfe_unann_rec (SGhost (SInstr (ICall 8))) = false /\
  ghost_check_term gi_x tfe_unann_mutual (SGhost (SInstr (ICall 8))) = false /\
  ghost_check_term gi_x tfe_term_false (SGhost (SInstr (ICall 10))) = false /\
  ghost_check_term gi_x tfe_verker (SGhost (SInstr (ICall 10))) = true /\
  ghost_check_term gi_x tfe_verker (SGhost (SInstr (ICall 11))) = true /\
  ghost_check_term gi_x tfe_verker prog_verker = true.
Proof. vm_compute; repeat split. Qed.

Definition verker_measure (_ : Z) (m : gmem) : Z :=
  if Z.eqb (m 2) 0 then 0 else 1.

Theorem companion_ghost_nonterm_call_verker_erasure :
  erasure_spec gi_x (gtf_to_gfenv tfe_verker) prog_verker.
Proof.
  eapply (ghost_erasure_term_sound gi_x tfe_verker verker_measure verker_measure prog_verker).
  - vm_compute; reflexivity.
  - split.
    + split.
      * intros vid e b Hs; unfold prog_verker in Hs;
          repeat match goal with H : sub_gstmt _ _ |- _ => inversion H; clear H; subst end.
      * intros g fg vid e b _ Ef _ Hs.
        unfold tfe_verker in Ef; cbn [gtf_find gft_id] in Ef.
        destruct (Z.eqb 10 g); [inversion Ef; subst; simpl in Hs; unfold verker_loop_body in Hs|].
        { inversion Hs; subst; [|match goal with H : sub_gstmt _ _ |- _ => inversion H end].
          intros m f m' _ Hcond Exec.
          destruct f as [|f]; [discriminate|]; simpl in Exec; inversion Exec; subst.
          unfold verker_measure, upd; simpl in Hcond; rewrite Hcond; simpl; split; [discriminate | reflexivity]. }
        destruct (Z.eqb 11 g); [inversion Ef; subst; simpl in Hs; unfold verker_rec_body in Hs|].
        { repeat match goal with H : sub_gstmt _ _ |- _ => inversion H; clear H; subst end. }
        destruct (Z.eqb 12 g); [inversion Ef; subst; simpl in Hs; unfold verker_wrap_body in Hs | discriminate].
        { repeat match goal with H : sub_gstmt _ _ |- _ => inversion H; clear H; subst end. }
    + intros f fg g gg m0 m Eff Efg Hdf Hdg _ _ _ _ Hrc.
      unfold tfe_verker in Eff; cbn [gtf_find gft_id] in Eff.
      destruct (Z.eqb 10 f); [inversion Eff; subst; discriminate|].
      destruct (Z.eqb 11 f); [inversion Eff; subst; simpl in Hrc; unfold verker_rec_body in Hrc|].
      * simpl in Hrc; inversion Hrc as [| | | |? ? ? ? ? ? Hcond H1|? ? ? ? ? ? _ H1| | | |]; subst;
          [|inversion H1].
        inversion H1 as [| |? ? ? ? ? H2|? ? ? f0 m1 ? ? Exec H2| | | | | |]; subst; [inversion H2|].
        destruct f0 as [|f0]; [discriminate|]; simpl in Exec; inversion Exec; subst.
        inversion H2; subst; unfold verker_measure, upd; simpl in Hcond; rewrite Hcond; simpl; split; [discriminate | reflexivity].
      * destruct (Z.eqb 12 f); [inversion Eff; subst; discriminate | discriminate].
Qed.

(* ========================================================================= *)
(* Reduc                                                                     *)
(* ========================================================================= *)

Definition reduc_spec (f : ival -> apred) : Prop :=
  forall a v, in_gamma a v = true -> eval_pred (f a) v = true.

Definition bits_one : Z := 4607182418800017408.
Definition bits_quarter : Z := 4598175219545276416.
Definition bits_third : Z := 4599676419421066581.
Definition bits_1e308 : Z := 9214871658872686752.
Definition bits_nan : Z := 9221120237041090560.

(** [t9_nanunion.c] / [t3_nan.c]: a possibly-NaN interval containing 1.0. *)
Theorem refute_buggy_reduc_nan_false : ~ reduc_spec value2acsl_up.
Proof.
  intro H; specialize (H (IFloat bits_one bits_one true) (VF bits_one)).
  vm_compute in H; discriminate (H eq_refl).
Qed.

Theorem fixed_reduc_nan_false_satisfies_spec : reduc_spec value2acsl_v.
Proof. intros a v H; exact (value2acsl_sound a v H). Qed.

Theorem companion_reduc_nan_false_values :
  value2acsl_up (IFloat bits_one bits_one true) = PFalse /\
  in_gamma (IFloat bits_one bits_one true) (VF bits_nan) = true /\
  eval_pred (value2acsl_v (IFloat bits_one bits_one true)) (VF bits_nan) = true.
Proof. vm_compute; repeat split. Qed.

(** [t1b_float.c]: [x] in [[0.25, 1.0/3.0]], value [1.0/3.0]. *)
Theorem refute_buggy_reduc_float_bound_inward : ~ reduc_spec value2acsl_up.
Proof.
  intro H; specialize (H (IFloat bits_quarter bits_third false) (VF bits_third)).
  vm_compute in H; discriminate (H eq_refl).
Qed.

Theorem fixed_reduc_float_bound_inward_satisfies_spec : reduc_spec value2acsl_v.
Proof. intros a v H; exact (value2acsl_sound a v H). Qed.

(** The modelled "%.12g" literals of [1.0/3.0] and [(double)1e308] are the
    ones printed live ([0.333333333333], [1e+308]); [t5b_big.c]: the
    upstream bound excludes [(double)1e308]. *)
Theorem companion_reduc_float_bound_inward_literals :
  match ext_bits bits_third with XFin q => Qeq_bool (q12 q) (333333333333 # 1000000000000) | _ => false end = true /\
  match ext_bits bits_1e308 with XFin q => Qeq_bool (q12 q) (inject_Z (10 ^ 308)) | _ => false end = true /\
  eval_pred (value2acsl_up (IFloat bits_1e308 bits_1e308 false)) (VF bits_1e308) = false.
Proof. vm_compute; repeat split. Qed.

(** [t14_inout_mod.c]: [x] in [[-399, 397]] with [x mod 4 = 1], value
    [-399]. *)
Theorem refute_buggy_reduc_congruence_negative : ~ reduc_spec value2acsl_up.
Proof.
  intro H; specialize (H (IItv (-399) 397 1 4) (VZ (-399))).
  vm_compute in H; discriminate (H eq_refl).
Qed.

Theorem fixed_reduc_congruence_negative_satisfies_spec : reduc_spec value2acsl_v.
Proof. intros a v H; exact (value2acsl_sound a v H). Qed.

Theorem companion_reduc_congruence_negative_values :
  Z.rem (-399) 4 = -3 /\ Z.modulo (-399) 4 = 1 /\
  eval_pred (value2acsl_v (IItv (-399) 397 1 4)) (VZ (-399)) = true.
Proof. vm_compute; repeat split. Qed.

(* ========================================================================= *)
(* Generated contracts (warned, by design)                                   *)
(* ========================================================================= *)

Definition frame_spec (gen : proto -> aclause) : Prop :=
  forall pr l, may_write pr l -> covers (gen pr) l = true.

(** [ia_main.c]: [void f_pp(int **pp);] writing [**pp]. *)
Definition proto_pp : proto := mkProto [CPtr false (CPtr false CInt)] false.

Theorem refute_buggy_infer_assigns_ptr_to_ptr : ~ frame_spec infer_up.
Proof.
  intro H; specialize (H proto_pp (ADeref 0 2)).
  assert (M : may_write proto_pp (ADeref 0 2)).
  { apply (mw_deref proto_pp 0 (CPtr false (CPtr false CInt))); [reflexivity|].
    apply wr_deeper, wr_here. }
  specialize (H M); vm_compute in H; discriminate.
Qed.

Theorem fixed_infer_assigns_ptr_to_ptr_satisfies_spec : frame_spec infer_v.
Proof. intros pr l M; exact (inferred_assigns_sound pr l M). Qed.

Theorem companion_infer_assigns_ptr_to_ptr_values :
  infer_up proto_pp = Some [] /\
  infer_up (mkProto [CInt] true) = Some [] /\
  infer_up (mkProto [CPtr false (CStruct true)] false) = Some [AElem 0] /\
  infer_up (mkProto [CPtr false CVoid] false) = Some [ARange 0].
Proof. vm_compute; repeat split. Qed.

(** [asm1_addr_memory.c]: [movl $5, (%0)] with ["r"(&x)] and a ["memory"]
    clobber. *)
Definition asm_addr_memory : asm_stmt := mkAsm [] [AInAddrOf 0] true.

Definition asm_spec (gen : asm_stmt -> list asmloc) : Prop :=
  forall a l, asm_may_write a l -> asm_covers (gen a) l = true.

Theorem refute_buggy_asm_memory_clobber : ~ asm_spec asm_assigns_up.
Proof.
  intro H; specialize (H asm_addr_memory (ALObj 0) (amw_mem asm_addr_memory (ALObj 0) eq_refl)).
  vm_compute in H; discriminate.
Qed.

Theorem fixed_asm_memory_clobber_satisfies_spec : asm_spec asm_assigns_v.
Proof. intros a l M; exact (asm_contract_sound a l M). Qed.

(** Prototypes: [allocates \nothing] is generated in the acsl and frama-c
    modes, although a prototype may allocate (no plugin requests it). *)
Theorem refute_buggy_allocates_nothing : ~ (forall m, populate_allocates_up m false = None).
Proof. intro H; specialize (H GMFramac); discriminate. Qed.

Theorem fixed_allocates_nothing_satisfies_spec : forall m, populate_allocates_v m false = None.
Proof. exact allocates_sound. Qed.
