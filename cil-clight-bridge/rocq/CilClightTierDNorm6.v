(** * CilClightTierDNorm6: Round-5 CompCert 3.18 ClightBigstep-proved
      Tier D normalizers:
      1. CIL constant-chain propagation (`norm_tierd_const_chain_cil`):
         propagates `lv1 = c; lv2 = lv1; lv3 = lv2; ...` -> `lv1 = c; lv2 = c; lv3 = c; ...`
         for pure constants `c` and exact store-load lvalues `lv`
         (`chrony/sched.c`, `chrony/sources.c :: combine_sources`).
      2. CIL volatile-load conditional assignment sinking
         (`norm_tierd_sink_if_vload_cil`):
         sinks `CSAssign lv (CETemp k _)` (or pointer cast thereof) into
         `CSIf c (CSVolatileLoad k addr ty) (CSSetTemp k e)` (and symmetric)
         when `k` is dead afterward (`freertos/tasks.c :: uxTask*PriorityGet*`).
      3. Clight call-return temp-copy collapsing (`norm_tierd_call_copy_clight`):
         collapses `KSCall (Some k1) fn args; KSSet k2 (KETemp k1 _)` ->
         `KSCall (Some k2) fn args` when `k1` is dead afterward
         (`chrony/sourcestats.c`, `chrony/sources.c`).

    All passes are unconditionally sound in CompCert 3.18 `ClightBigstep`
    with zero Admitted, zero custom axioms, and zero section-scoped variables. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit
  CilClightNormalize CilClightStmtNorm CilClightTierCCfgInit
  ValidatorTierCCfgInitSound CilClightTierDNorm2 CilClightTierDNorm3
  CilClightTierDNorm5.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.
Ltac inv_eval H :=
  inv H;
  try match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.

(* ========================================================================= *)
(* 1. CIL constant-chain propagation (`chrony/sched.c`, `chrony/sources.c`)  *)
(* ========================================================================= *)

Definition is_pure_const_cexpr (e : cil_expr) : bool :=
  match e with
  | CEConstInt _ (BTint _ _ false)
  | CEConstLong _ (BTlong _ false)
  | CEConstFloat32 _ (BTfloat BF32 false)
  | CEConstFloat64 _ (BTfloat BF64 false) => true
  | CECast (CEConstInt 0 (BTint BI32 BSigned false)) (BTpointer _ false) => true
  | CEAddrof (CEVar _ _) (BTpointer _ false) => true
  | _ => false
  end.

Definition is_chain_lval_cil (lv : cil_lval) : bool :=
  match lv with
  | CLVar _ ty => is_store_load_exact_tierd ty
  | CLField (CLVar _ (BTstruct _ false)) _ ty => is_nonint_exact_tierd ty
  | _ => false
  end.

Definition cil_chain_lval_expr_match (lv : cil_lval) (e : cil_expr) : bool :=
  match lv, e with
  | CLVar x1 ty1, CEVar x2 ty2 =>
      Z.eqb x1 x2 && btype_eqb ty1 ty2
  | CLField (CLVar s1 sty1) f1 ty1, CEField (CEVar s2 sty2) f2 ty2 =>
      Z.eqb s1 s2 && btype_eqb sty1 sty2 && Z.eqb f1 f2 && btype_eqb ty1 ty2
  | _, _ => false
  end.

Fixpoint prop_const_chain_cil (lv1 : cil_lval) (c : cil_expr) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign lv2 rhs =>
      if cil_chain_lval_expr_match lv1 rhs then CSAssign lv2 c else s
  | CSSeq (CSAssign lv2 rhs) tl =>
      if cil_chain_lval_expr_match lv1 rhs then
        let tl' :=
          if is_chain_lval_cil lv2 && btype_eqb (cil_typeof (cil_lval_to_expr lv2)) (cil_typeof c) then
            prop_const_chain_cil lv2 c tl
          else tl in
        CSSeq (CSAssign lv2 c) tl'
      else s
  | _ => s
  end.

Fixpoint norm_tierd_const_chain_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq (CSAssign lv1 c) rest =>
      let rest' := norm_tierd_const_chain_cil rest in
      if is_pure_const_cexpr c && is_chain_lval_cil lv1 &&
         btype_eqb (cil_typeof (cil_lval_to_expr lv1)) (cil_typeof c) then
        CSSeq (CSAssign lv1 c) (prop_const_chain_cil lv1 c rest')
      else CSSeq (CSAssign lv1 c) rest'
  | CSSeq a b => CSSeq (norm_tierd_const_chain_cil a) (norm_tierd_const_chain_cil b)
  | CSIf c t f => CSIf c (norm_tierd_const_chain_cil t) (norm_tierd_const_chain_cil f)
  | CSLoop b i => CSLoop (norm_tierd_const_chain_cil b) (norm_tierd_const_chain_cil i)
  | CSSwitch c cs =>
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_const_chain_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierd_const_chain_cil b)
  | other => other
  end.

Lemma eval_pure_const_cexpr_mem_indep : forall ge e le m1 m2 c v,
  is_pure_const_cexpr c = true ->
  Clight.eval_expr ge e le m1 (cil_to_clight_expr c) v ->
  Clight.eval_expr ge e le m2 (cil_to_clight_expr c) v.
Proof.
  intros ge e le m1 m2 c v Hp Hev.
  destruct c; simpl in Hp; try discriminate.
  - destruct ty as [|sz sg [|]| | | | | | |]; simpl in Hp; try discriminate; simpl in Hev |- *; inv_eval Hev; constructor.
  - destruct ty as [| |sg [|]| | | | | |]; simpl in Hp; try discriminate; simpl in Hev |- *; inv_eval Hev; constructor.
  - destruct ty as [| | |[] [|]| | | | |]; simpl in Hp; try discriminate; simpl in Hev |- *; inv_eval Hev; constructor.
  - destruct ty as [| | |[] [|]| | | | |]; simpl in Hp; try discriminate; simpl in Hev |- *; inv_eval Hev; constructor.
  - destruct c; simpl in Hp; try discriminate.
    destruct ty as [| | | |pt [|]| | | |]; simpl in Hp; try discriminate.
    simpl in Hev |- *; inv Hev;
      [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv H end].
    constructor; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Evar _ _) _ _ _ |- _ =>
      inv Hl; [eapply Clight.eval_Evar_local; eassumption | eapply Clight.eval_Evar_global; eassumption] end.
  - destruct c; simpl in Hp; try discriminate.
    destruct v0; simpl in Hp; try discriminate.
    destruct ty0 as [|[] [] [|]| | | | | | |]; simpl in Hp; try discriminate.
    destruct ty as [| | | |pt [|]| | | |]; simpl in Hp; try discriminate.
    simpl in Hev |- *; inv_eval Hev.
    lazymatch goal with
    | H0 : Clight.eval_expr _ _ _ m1 (Clight.Econst_int _ _) ?v1,
      Hc : Cop.sem_cast ?v1 _ _ m1 = Some v |- _ =>
      inv_eval H0; unfold Cop.sem_cast in Hc; simpl in Hc; change Archi.ptr64 with true in Hc; inv Hc;
      eapply Clight.eval_Ecast; [apply Clight.eval_Econst_int | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity] end.
Qed.

Lemma cil_chain_lval_expr_match_eq : forall lv e,
  cil_chain_lval_expr_match lv e = true ->
  e = cil_lval_to_expr lv.
Proof.
  intros lv e Hm.
  destruct lv as [x1 ty1 | | [s1 sty1 | | |] f1 ty1 |]; destruct e; simpl in Hm; try discriminate.
  - apply andb_true_iff in Hm as [Hx Ht]; apply Z.eqb_eq in Hx; apply btype_eqb_eq in Ht; subst; reflexivity.
  - lazymatch goal with
    | |- CEField ?eb _ _ = _ =>
      destruct eb; simpl in Hm; try discriminate;
      repeat rewrite andb_true_iff in Hm; destruct Hm as [[[Hs Hst] Hf] Ht];
      apply Z.eqb_eq in Hs; apply btype_eqb_eq in Hst; apply Z.eqb_eq in Hf; apply btype_eqb_eq in Ht; subst; reflexivity
    end.
Qed.

Lemma chain_lval_cil_det_and_exact : forall ge e le m m1 lv loc1 ofs1 bf1 loc2 ofs2 bf2 v v' v2,
  is_chain_lval_cil lv = true ->
  Clight.eval_lvalue ge e le m (cil_to_clight_expr (cil_lval_to_expr lv)) loc1 ofs1 bf1 ->
  Cop.sem_cast v (to_ctype (cil_typeof (cil_lval_to_expr lv))) (to_ctype (cil_typeof (cil_lval_to_expr lv))) m = Some v' ->
  Clight.assign_loc (genv_cenv ge) (to_ctype (cil_typeof (cil_lval_to_expr lv))) m loc1 ofs1 bf1 v' m1 ->
  Clight.eval_lvalue ge e le m1 (cil_to_clight_expr (cil_lval_to_expr lv)) loc2 ofs2 bf2 ->
  Clight.deref_loc (to_ctype (cil_typeof (cil_lval_to_expr lv))) m1 loc2 ofs2 bf2 v2 ->
  v' = v /\ v2 = v.
Proof.
  intros ge e le m m1 lv loc1 ofs1 bf1 loc2 ofs2 bf2 v v' v2 Hlv Hl1 Hca Has Hl2 Hdr.
  destruct lv as [x ty | | base f ty |]; simpl in Hlv; try discriminate.
  - simpl in Hl1, Hl2, Hca, Has, Hdr.
    assert (Heq : loc1 = loc2 /\ ofs1 = ofs2 /\ bf1 = bf2 /\ bf1 = Ctypes.Full)
      by (inv Hl1; inv Hl2; repeat split; congruence).
    destruct Heq as [<- [<- [<- Hbf]]].
    eapply store_load_exact_tierd_spec; [exact Hlv | left; exact Hbf | exact Hca | exact Has | exact Hdr].
  - destruct base as [s [| | | | | |cid [|]| |] | | |]; simpl in Hlv; try discriminate.
    simpl in Hl1, Hl2, Hca, Has, Hdr.
    inv Hl1; [|simpl in *; discriminate]; inv Hl2; [|simpl in *; discriminate].
    lazymatch goal with
    | Ha : Clight.eval_expr _ _ _ m (Clight.Evar _ _) (Vptr ?b1 ?o1),
      Hb : Clight.eval_expr _ _ _ m1 (Clight.Evar _ _) (Vptr ?b2 ?o2) |- _ =>
      inv Ha; inv Hb;
      lazymatch goal with
      | Hla : Clight.eval_lvalue _ _ _ m (Clight.Evar _ _) _ _ _,
        Hda : Clight.deref_loc _ m _ _ _ (Vptr b1 o1),
        Hlb : Clight.eval_lvalue _ _ _ m1 (Clight.Evar _ _) _ _ _,
        Hdb : Clight.deref_loc _ m1 _ _ _ (Vptr b2 o2) |- _ =>
        assert (Hb12 : b1 = b2 /\ o1 = o2) by
          (inv Hla; inv Hda; simpl in *; try discriminate;
           inv Hlb; inv Hdb; simpl in *; try discriminate; split; congruence);
        destruct Hb12 as [<- <-] end end.
    simpl in *; repeat match goal with H : Ctypes.Tstruct _ _ = Ctypes.Tstruct _ _ |- _ => inv H end;
    lazymatch goal with
    | H1 : Maps.PTree.get (pos_of_z cid) (genv_cenv ge) = Some ?c1,
      H2 : Maps.PTree.get (pos_of_z cid) (genv_cenv ge) = Some ?c2 |- _ =>
      rewrite H1 in H2; inv H2 end.
    lazymatch goal with
    | Hf1 : Ctypes.field_offset _ _ _ = Errors.OK (?d1, bf1),
      Hf2 : Ctypes.field_offset _ _ _ = Errors.OK (?d2, bf2) |- _ =>
      rewrite Hf1 in Hf2; inv Hf2 end.
    assert (Hsl : is_store_load_exact_tierd ty = true)
      by (destruct ty as [| |? []|? []|? []| | | |]; simpl in Hlv |- *; try discriminate; reflexivity).
    eapply store_load_exact_tierd_spec; [exact Hsl | right; exact Hlv | exact Hca | exact Has | exact Hdr].
Qed.

Lemma eval_chain_lval_cil_deref : forall ge e le m lv v,
  is_chain_lval_cil lv = true ->
  Clight.eval_expr ge e le m (cil_to_clight_expr (cil_lval_to_expr lv)) v ->
  exists loc ofs bf,
    Clight.eval_lvalue ge e le m (cil_to_clight_expr (cil_lval_to_expr lv)) loc ofs bf /\
    Clight.deref_loc (to_ctype (cil_typeof (cil_lval_to_expr lv))) m loc ofs bf v.
Proof.
  intros ge e le m lv v Hcl Hev.
  destruct lv as [x ty | | base f ty |]; simpl in Hcl; try discriminate;
    simpl in Hev; inv Hev; repeat eexists; eassumption.
Qed.

Lemma prop_const_chain_cil_sound : forall fe ge e c v s,
  is_pure_const_cexpr c = true ->
  forall lv1 le m m1 tr le' m' out,
  is_chain_lval_cil lv1 = true ->
  cil_typeof (cil_lval_to_expr lv1) = cil_typeof c ->
  Clight.eval_expr ge e le m (cil_to_clight_expr c) v ->
  (forall loc1 ofs1 bf1 v2,
     Clight.eval_lvalue ge e le m1 (cil_to_clight_expr (cil_lval_to_expr lv1)) loc1 ofs1 bf1 ->
     Clight.deref_loc (to_ctype (cil_typeof (cil_lval_to_expr lv1))) m1 loc1 ofs1 bf1 v2 ->
     v2 = v) ->
  ClightBigstep.exec_stmt fe ge e le m1 (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m1 (cil_to_clight_stmt (prop_const_chain_cil lv1 c s)) tr le' m' out.
Proof.
  intros fe ge e c v s Hpc.
  induction s using cil_stmt_ind_full;
    intros lv1 le m m1 tr le' m' out Hcl1 Hty1 Hevc Hrd1 Hx;
    cbn [prop_const_chain_cil]; try exact Hx.
  - destruct (cil_chain_lval_expr_match lv1 r) eqn:Em; [|exact Hx].
    apply cil_chain_lval_expr_match_eq in Em; subst r.
    simpl in Hx |- *; inv Hx.
    lazymatch goal with
    | Hlv : Clight.eval_lvalue _ _ _ m1 _ _ _ _,
      Hev : Clight.eval_expr _ _ _ m1 (cil_to_clight_expr (cil_lval_to_expr lv1)) ?v2,
      Hca : Cop.sem_cast ?v2 _ _ m1 = Some ?v2',
      Has : Clight.assign_loc _ _ m1 _ _ _ ?v2' m' |- _ =>
      destruct (eval_chain_lval_cil_deref ge e _ m1 lv1 v2 Hcl1 Hev) as [loc1 [ofs1 [bf1 [Hl1 Hd1]]]];
      pose proof (Hrd1 loc1 ofs1 bf1 v2 Hl1 Hd1) as ->;
      rewrite !cil_to_clight_expr_typeof in Hca; rewrite Hty1 in Hca;
      eapply ClightBigstep.exec_Sassign;
        [exact Hlv
        |exact (eval_pure_const_cexpr_mem_indep ge e _ m m1 c v Hpc Hevc)
        |rewrite !cil_to_clight_expr_typeof; exact Hca
        |exact Has] end.
  - destruct s1 as [|lv2 r2| | | | | | | | | | | | | | |]; try exact Hx.
    destruct (cil_chain_lval_expr_match lv1 r2) eqn:Em; [|exact Hx].
    apply cil_chain_lval_expr_match_eq in Em; subst r2.
    simpl in Hx |- *; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with
    | Ha : ClightBigstep.exec_stmt _ _ _ ?le0 m1 (Clight.Sassign _ _) _ _ ?m2 ClightBigstep.Out_normal,
      Ht : ClightBigstep.exec_stmt _ _ _ _ ?m2 (cil_to_clight_stmt s2) ?tt le' m' out |- _ =>
      inv Ha;
      lazymatch goal with
      | Hlv : Clight.eval_lvalue _ _ ?le0 m1 (cil_to_clight_expr (cil_lval_to_expr lv2)) ?loc2 ?ofs2 ?bf2,
        Hev : Clight.eval_expr _ _ ?le0 m1 (cil_to_clight_expr (cil_lval_to_expr lv1)) ?v2,
        Hca : Cop.sem_cast ?v2 _ _ m1 = Some ?v2',
        Has : Clight.assign_loc _ _ m1 ?loc2 ?ofs2 ?bf2 ?v2' m2 |- _ =>
        destruct (eval_chain_lval_cil_deref ge e le0 m1 lv1 v2 Hcl1 Hev) as [loc1 [ofs1 [bf1 [Hl1 Hd1]]]];
        pose proof (Hrd1 loc1 ofs1 bf1 v2 Hl1 Hd1) as ->;
        repeat rewrite cil_to_clight_expr_typeof in Hca; rewrite cil_to_clight_expr_typeof in Has; rewrite Hty1 in Hca;
        assert (Ha' : ClightBigstep.exec_stmt fe ge e le0 m1 (cil_to_clight_stmt (CSAssign lv2 c)) E0 le0 m2 ClightBigstep.Out_normal)
          by (simpl; eapply ClightBigstep.exec_Sassign;
              [exact Hlv
              |exact (eval_pure_const_cexpr_mem_indep ge e le0 m m1 c v Hpc Hevc)
              |repeat rewrite cil_to_clight_expr_typeof; exact Hca
              |rewrite cil_to_clight_expr_typeof; exact Has]);
        cbv zeta;
        destruct (is_chain_lval_cil lv2 && btype_eqb (cil_typeof (cil_lval_to_expr lv2)) (cil_typeof c)) eqn:Ec2;
        [ apply andb_true_iff in Ec2 as [Hcl2 Hty2]; apply btype_eqb_eq in Hty2;
          eapply ClightBigstep.exec_Sseq_1; [exact Ha'|];
          eapply IHs2; [exact Hcl2 | exact Hty2 | exact Hevc | | exact Ht];
          intros loc2b ofs2b bf2b v3 Hl2b Hd2b;
          rewrite <- Hty2 in Hca;
          exact (proj2 (chain_lval_cil_det_and_exact ge e le0 m1 m2 lv2 loc2 ofs2 bf2 loc2b ofs2b bf2b v v2' v3 Hcl2 Hlv Hca Has Hl2b Hd2b))
        | eapply ClightBigstep.exec_Sseq_1; [exact Ha' | exact Ht] ] end end.
Qed.

Theorem norm_tierd_const_chain_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierd_const_chain_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierd_const_chain_cil]; try exact Hx.
  - destruct s1 as [|lv1 c| | | | | | | | | | | | | | |];
      try (simpl in Hx |- *; inv Hx;
           [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
           |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]]).
    destruct (is_pure_const_cexpr c && is_chain_lval_cil lv1 &&
              btype_eqb (cil_typeof (cil_lval_to_expr lv1)) (cil_typeof c)) eqn:Eg.
    + repeat rewrite andb_true_iff in Eg; destruct Eg as [[Hpc Hcl] Hty]; apply btype_eqb_eq in Hty.
      simpl in Hx |- *; inv Hx;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with
      | Ha : ClightBigstep.exec_stmt _ _ _ ?le0 m (Clight.Sassign _ _) _ _ ?m1 ClightBigstep.Out_normal,
        Hr : ClightBigstep.exec_stmt _ _ _ _ ?m1 (cil_to_clight_stmt s2) ?tr2 le' m' out |- _ =>
        pose proof (IHs2 _ _ _ _ _ _ Hr) as Hr';
        inv Ha;
        lazymatch goal with
        | Hlv : Clight.eval_lvalue _ _ ?le0 m (cil_to_clight_expr (cil_lval_to_expr lv1)) ?loc1 ?ofs1 ?bf1,
          Hev : Clight.eval_expr _ _ ?le0 m (cil_to_clight_expr c) ?v,
          Hca : Cop.sem_cast ?v _ _ m = Some ?v',
          Has : Clight.assign_loc _ _ m ?loc1 ?ofs1 ?bf1 ?v' m1 |- _ =>
          eapply ClightBigstep.exec_Sseq_1;
            [eapply ClightBigstep.exec_Sassign; eassumption|];
          eapply prop_const_chain_cil_sound; [exact Hpc | exact Hcl | exact Hty | exact Hev | | exact Hr'];
          intros loc2 ofs2 bf2 v3 Hl2 Hd2;
          repeat rewrite cil_to_clight_expr_typeof in Hca; rewrite cil_to_clight_expr_typeof in Has; rewrite <- Hty in Hca;
          exact (proj2 (chain_lval_cil_det_and_exact ge e le0 m m1 lv1 loc1 ofs1 bf1 loc2 ofs2 bf2 v v' v3 Hcl Hlv Hca Has Hl2 Hd2)) end end.
    + simpl in Hx |- *; inv Hx;
        [eapply ClightBigstep.exec_Sseq_1; [eassumption | apply IHs2; eassumption]
        |eapply ClightBigstep.exec_Sseq_2; [eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sifthenelse;
      [eassumption | eassumption | destruct b; [apply IHs1 | apply IHs2]; eassumption].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption |];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 2. CIL volatile-load conditional assignment sinking (`freertos/tasks.c`)  *)
(* ========================================================================= *)

Definition subst_temp_rhs_cil (k : Z) (e rhs : cil_expr) : option cil_expr :=
  match rhs with
  | CETemp k' ty =>
      if Pos.eqb (pos_of_z k') (pos_of_z k) && btype_eqb (cil_typeof e) ty then Some e else None
  | CECast (CETemp k' ty) ty_dst =>
      if Pos.eqb (pos_of_z k') (pos_of_z k) && btype_eqb (cil_typeof e) ty then Some (CECast e ty_dst) else None
  | _ => None
  end.

Lemma subst_temp_rhs_cil_reads_sub : forall k e rhs e' id,
  subst_temp_rhs_cil k e rhs = Some e' ->
  cil_expr_reads_id id e' = true ->
  cil_expr_reads_id id e = true.
Proof.
  intros k e rhs e' id Hs Hrd.
  destruct rhs as [| | | | |k' ty| | | | |e0 ty_dst| | | | | |]; simpl in Hs; try discriminate.
  - destruct (Pos.eqb (pos_of_z k') (pos_of_z k) && btype_eqb (cil_typeof e) ty); [inv Hs; exact Hrd | discriminate].
  - destruct e0 as [| | | | |k' ty| | | | | | | | | | |]; simpl in Hs; try discriminate.
    destruct (Pos.eqb (pos_of_z k') (pos_of_z k) && btype_eqb (cil_typeof e) ty); [inv Hs; simpl in Hrd; exact Hrd | discriminate].
Qed.

Lemma subst_temp_rhs_cil_typeof : forall k e rhs e',
  subst_temp_rhs_cil k e rhs = Some e' ->
  cil_typeof e' = cil_typeof rhs.
Proof.
  intros k e rhs e' Hs.
  destruct rhs as [| | | | |k' ty| | | | |e0 ty_dst| | | | | |]; simpl in Hs; try discriminate.
  - destruct (Pos.eqb (pos_of_z k') (pos_of_z k) && btype_eqb (cil_typeof e) ty) eqn:Eg; [|discriminate].
    apply andb_true_iff in Eg as [_ Ht]; apply btype_eqb_eq in Ht; inv Hs; reflexivity.
  - destruct e0 as [| | | | |k' ty| | | | | | | | | | |]; simpl in Hs; try discriminate.
    destruct (Pos.eqb (pos_of_z k') (pos_of_z k) && btype_eqb (cil_typeof e) ty); [inv Hs; reflexivity | discriminate].
Qed.

Lemma subst_temp_rhs_cil_eval : forall ge e_env le m k e rhs e' ve v,
  subst_temp_rhs_cil k e rhs = Some e' ->
  Clight.eval_expr ge e_env le m (cil_to_clight_expr e) ve ->
  Clight.eval_expr ge e_env (Maps.PTree.set (pos_of_z k) ve le) m (cil_to_clight_expr rhs) v ->
  Clight.eval_expr ge e_env le m (cil_to_clight_expr e') v.
Proof.
  intros ge e_env le m k e rhs e' ve v Hs Heve Hevr.
  destruct rhs as [| | | | |k' ty| | | | |e0 ty_dst| | | | | |]; simpl in Hs; try discriminate.
  - destruct (Pos.eqb (pos_of_z k') (pos_of_z k) && btype_eqb (cil_typeof e) ty) eqn:Eg; [|discriminate].
    apply andb_true_iff in Eg as [Hk _]; apply Pos.eqb_eq in Hk; inv Hs.
    simpl in Hevr; inv_eval Hevr; lazymatch goal with Hg : Maps.PTree.get (pos_of_z k') _ = Some v |- _ =>
      rewrite Hk, Maps.PTree.gss in Hg; inv Hg; exact Heve end.
  - destruct e0 as [| | | | |k' ty| | | | | | | | | | |]; simpl in Hs; try discriminate.
    destruct (Pos.eqb (pos_of_z k') (pos_of_z k) && btype_eqb (cil_typeof e) ty) eqn:Eg; [|discriminate].
    apply andb_true_iff in Eg as [Hk Ht]; apply Pos.eqb_eq in Hk; apply btype_eqb_eq in Ht; inv Hs.
    simpl in Hevr |- *; inv_eval Hevr.
    lazymatch goal with H0 : Clight.eval_expr _ _ _ _ (Clight.Etempvar _ _) ?v0,
                        Hc : Cop.sem_cast ?v0 _ _ _ = Some v |- _ =>
      inv_eval H0; lazymatch goal with Hg : Maps.PTree.get (pos_of_z k') _ = Some v0 |- _ =>
        rewrite Hk, Maps.PTree.gss in Hg; inv Hg;
        eapply Clight.eval_Ecast; [exact Heve | rewrite cil_to_clight_expr_typeof; exact Hc] end end.
Qed.

Fixpoint norm_tierd_sink_if_vload_cil_aux (after : ident -> bool) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq (CSIf c (CSVolatileLoad k addr ty_vl) (CSSetTemp k2 e)) rest =>
      let rest' := norm_tierd_sink_if_vload_cil_aux after rest in
      if Z.gtb k 0 && Pos.eqb (pos_of_z k2) (pos_of_z k) && negb (after (pos_of_z k)) then
        match rest' with
        | CSAssign lv rhs =>
            if negb (cil_lval_reads_id (pos_of_z k) lv) then
              match subst_temp_rhs_cil k e rhs with
              | Some e' => CSIf c (CSSeq (CSVolatileLoad k addr ty_vl) (CSAssign lv rhs)) (CSAssign lv e')
              | None => CSSeq (CSIf c (CSVolatileLoad k addr ty_vl) (CSSetTemp k2 e)) rest'
              end
            else CSSeq (CSIf c (CSVolatileLoad k addr ty_vl) (CSSetTemp k2 e)) rest'
        | CSSeq (CSAssign lv rhs) tl =>
            if negb (cil_lval_reads_id (pos_of_z k) lv) && negb (cil_stmt_reads_id (pos_of_z k) tl) then
              match subst_temp_rhs_cil k e rhs with
              | Some e' => CSSeq (CSIf c (CSSeq (CSVolatileLoad k addr ty_vl) (CSAssign lv rhs)) (CSAssign lv e')) tl
              | None => CSSeq (CSIf c (CSVolatileLoad k addr ty_vl) (CSSetTemp k2 e)) rest'
              end
            else CSSeq (CSIf c (CSVolatileLoad k addr ty_vl) (CSSetTemp k2 e)) rest'
        | _ => CSSeq (CSIf c (CSVolatileLoad k addr ty_vl) (CSSetTemp k2 e)) rest'
        end
      else CSSeq (CSIf c (CSVolatileLoad k addr ty_vl) (CSSetTemp k2 e)) rest'
  | CSSeq (CSIf c (CSSetTemp k2 e) (CSVolatileLoad k addr ty_vl)) rest =>
      let rest' := norm_tierd_sink_if_vload_cil_aux after rest in
      if Z.gtb k 0 && Pos.eqb (pos_of_z k2) (pos_of_z k) && negb (after (pos_of_z k)) then
        match rest' with
        | CSAssign lv rhs =>
            if negb (cil_lval_reads_id (pos_of_z k) lv) then
              match subst_temp_rhs_cil k e rhs with
              | Some e' => CSIf c (CSAssign lv e') (CSSeq (CSVolatileLoad k addr ty_vl) (CSAssign lv rhs))
              | None => CSSeq (CSIf c (CSSetTemp k2 e) (CSVolatileLoad k addr ty_vl)) rest'
              end
            else CSSeq (CSIf c (CSSetTemp k2 e) (CSVolatileLoad k addr ty_vl)) rest'
        | CSSeq (CSAssign lv rhs) tl =>
            if negb (cil_lval_reads_id (pos_of_z k) lv) && negb (cil_stmt_reads_id (pos_of_z k) tl) then
              match subst_temp_rhs_cil k e rhs with
              | Some e' => CSSeq (CSIf c (CSAssign lv e') (CSSeq (CSVolatileLoad k addr ty_vl) (CSAssign lv rhs))) tl
              | None => CSSeq (CSIf c (CSSetTemp k2 e) (CSVolatileLoad k addr ty_vl)) rest'
              end
            else CSSeq (CSIf c (CSSetTemp k2 e) (CSVolatileLoad k addr ty_vl)) rest'
        | _ => CSSeq (CSIf c (CSSetTemp k2 e) (CSVolatileLoad k addr ty_vl)) rest'
        end
      else CSSeq (CSIf c (CSSetTemp k2 e) (CSVolatileLoad k addr ty_vl)) rest'
  | CSSeq a b =>
      let b' := norm_tierd_sink_if_vload_cil_aux after b in
      let la := fun id => cil_stmt_reads_id id b' || after id in
      CSSeq (norm_tierd_sink_if_vload_cil_aux la a) b'
  | CSIf c t f =>
      CSIf c (norm_tierd_sink_if_vload_cil_aux after t) (norm_tierd_sink_if_vload_cil_aux after f)
  | CSLoop b i =>
      let la := fun id => cil_stmt_reads_id id b || cil_stmt_reads_id id i || after id in
      CSLoop (norm_tierd_sink_if_vload_cil_aux la b) (norm_tierd_sink_if_vload_cil_aux la i)
  | CSSwitch c cs =>
      let la := fun id => cil_cases_reads_id id cs || after id in
      CSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_sink_if_vload_cil_aux la b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierd_sink_if_vload_cil_aux after b)
  | other => other
  end.

Definition norm_tierd_sink_if_vload_cil (s : cil_stmt) : cil_stmt :=
  norm_tierd_sink_if_vload_cil_aux (fun _ => false) s.

Lemma norm_tierd_sink_if_vload_cil_aux_reads_sub : forall s after id,
  cil_stmt_reads_id id (norm_tierd_sink_if_vload_cil_aux after s) = true ->
  cil_stmt_reads_id id s = true.
Proof.
  intros s; induction s using cil_stmt_ind_full; intros after id Hrd;
    cbn [norm_tierd_sink_if_vload_cil_aux] in Hrd; try exact Hrd.
  - assert (Hseq : forall a b a' b',
      (cil_stmt_reads_id id a' = true -> cil_stmt_reads_id id a = true) ->
      (cil_stmt_reads_id id b' = true -> cil_stmt_reads_id id b = true) ->
      cil_stmt_reads_id id (CSSeq a' b') = true ->
      cil_stmt_reads_id id (CSSeq a b) = true)
      by (intros a b a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [Ha|Hb];
          [rewrite (H1 Ha); reflexivity | rewrite (H2 Hb), orb_true_r; reflexivity]).
    destruct s1 as [| | | | | | |c bt bf| | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    set (r' := norm_tierd_sink_if_vload_cil_aux after s2) in *.
    assert (IHr' : cil_stmt_reads_id id r' = true -> cil_stmt_reads_id id s2 = true) by exact (IHs2 after id).
    destruct bt as [| |k2 e| |k addr ty_vl| | | | | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd);
      destruct bf as [| |k2' e'| |k' addr' ty_vl'| | | | | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd);
      (destruct (Z.gtb _ 0 && Pos.eqb _ _ && negb (after _));
       [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)];
       revert IHr' Hrd; generalize r'; intros r0 IHr' Hrd;
       destruct r0 as [|lv rhs| | | | |t1 t2| | | | | | | | | |];
         try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd);
       [ destruct (negb (cil_lval_reads_id _ lv)); [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)];
         destruct (subst_temp_rhs_cil _ _ rhs) as [es|] eqn:Es; [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)];
         simpl in Hrd |- *; repeat rewrite orb_true_iff in *;
         repeat match goal with H : _ \/ _ |- _ => destruct H end;
         try (pose proof (subst_temp_rhs_cil_reads_sub _ _ _ _ id Es); tauto);
         right; apply IHr'; simpl; repeat rewrite orb_true_iff; tauto
       | destruct t1 as [|lv rhs| | | | | | | | | | | | | | |]; try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd);
         destruct (negb (cil_lval_reads_id _ lv) && negb (cil_stmt_reads_id _ t2));
           [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)];
         destruct (subst_temp_rhs_cil _ _ rhs) as [es|] eqn:Es; [|exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd)];
         simpl in Hrd |- *; repeat rewrite orb_true_iff in *;
         repeat match goal with H : _ \/ _ |- _ => destruct H end;
         try (pose proof (subst_temp_rhs_cil_reads_sub _ _ _ _ id Es); tauto);
         right; apply IHr'; simpl; repeat rewrite orb_true_iff; tauto ]).
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [apply orb_true_iff in Hrd as [Hrd|Hrd]; [rewrite Hrd; reflexivity | rewrite (IHs1 _ _ Hrd), orb_true_r; reflexivity]
      |rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [rewrite (IHs1 _ _ Hrd); reflexivity | rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    apply orb_true_intro; right; match goal with Hca : cil_cases_all _ ?cs |- _ =>
      set (la := fun id1 => cil_cases_reads_id id1 cs || after id1) in Hcs; clearbody la;
      clear - Hca Hcs; induction cs as [|[k b] tl IHc]; simpl in *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [Hb0|Htl0];
        [rewrite (Hb la id Hb0); reflexivity | rewrite (IHc Htl Htl0), orb_true_r; reflexivity] end.
  - apply IHs in Hrd; exact Hrd.
Qed.

Lemma sink_set_assign_step_cil : forall fe ge e_env k k2 e lv rhs es le m m' tr le1,
  pos_of_z k2 = pos_of_z k ->
  cil_lval_reads_id (pos_of_z k) lv = false ->
  subst_temp_rhs_cil k e rhs = Some es ->
  ClightBigstep.exec_stmt fe ge e_env le m (cil_to_clight_stmt (CSSetTemp k2 e)) E0 le1 m ClightBigstep.Out_normal ->
  ClightBigstep.exec_stmt fe ge e_env le1 m (cil_to_clight_stmt (CSAssign lv rhs)) tr le1 m' ClightBigstep.Out_normal ->
  ClightBigstep.exec_stmt fe ge e_env le m (cil_to_clight_stmt (CSAssign lv es)) tr le m' ClightBigstep.Out_normal /\
  te_agree_on (fun id => id <> pos_of_z k) le1 le.
Proof.
  intros fe ge e_env k k2 e lv rhs es le m m' tr le1 Hk2 Hnlv Hs Hset Hass.
  inv Hset; inv Hass.
  rewrite Hk2 in *.
  lazymatch goal with
  | Heve : Clight.eval_expr _ _ le m (cil_to_clight_expr e) ?ve,
    Hlv  : Clight.eval_lvalue _ _ (Maps.PTree.set (pos_of_z k) ?ve le) m _ _ _ _,
    Hevr : Clight.eval_expr _ _ (Maps.PTree.set (pos_of_z k) ?ve le) m (cil_to_clight_expr rhs) ?v,
    Hca  : Cop.sem_cast ?v _ _ m = Some ?v',
    Has  : Clight.assign_loc _ _ m _ _ _ ?v' m' |- _ =>
    assert (Hag : te_agree_on (fun id => id <> pos_of_z k) (Maps.PTree.set (pos_of_z k) ve le) le)
      by (intros id Hid; rewrite Maps.PTree.gso by exact Hid; reflexivity);
    split; [|exact Hag];
    eapply ClightBigstep.exec_Sassign;
      [eapply cil_eval_lval_te_agree; [exact Hlv | intros id Hid; apply Hag; intro Heq; subst; congruence]
      |exact (subst_temp_rhs_cil_eval ge e_env le m k e rhs es ve v Hs Heve Hevr)
      |rewrite cil_to_clight_expr_typeof, (subst_temp_rhs_cil_typeof _ _ _ _ Hs), <- (cil_to_clight_expr_typeof rhs); exact Hca
      |exact Has] end.
Qed.

Lemma norm_tierd_sink_if_vload_cil_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  cil_te_sim_fwd fe ge e s (norm_tierd_sink_if_vload_cil_aux after s) P.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full; intros after P Hna;
    cbn [norm_tierd_sink_if_vload_cil_aux]; try apply cil_te_sim_fwd_id.
  - assert (Hgen :
      let b' := norm_tierd_sink_if_vload_cil_aux after s2 in
      let la := fun id => cil_stmt_reads_id id b' || after id in
      cil_te_sim_fwd fe ge e (CSSeq s1 s2) (CSSeq (norm_tierd_sink_if_vload_cil_aux la s1) b') P).
    { intros b' la le1 le2 m tr le1' m' out Hx Hag.
      assert (Hag1 : te_agree_on (fun id => cil_stmt_reads_id id s1 = true \/ (cil_stmt_reads_id id b' = true \/ P id)) le1 le2)
        by (intros id [H0|[Hb|Hp]]; apply Hag;
            [left; simpl; rewrite H0; reflexivity
            |left; simpl; rewrite (norm_tierd_sink_if_vload_cil_aux_reads_sub s2 after id Hb), orb_true_r; reflexivity
            |right; exact Hp]).
      assert (Hna1 : forall id, la id = false -> ~ (cil_stmt_reads_id id b' = true \/ P id))
        by (intros id Hf [Hb|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb' Ha']; [congruence | exact (Hna id Ha' Hp)]).
      simpl in Hx; inv Hx.
      - lazymatch goal with
        | H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ ?le0 _ ClightBigstep.Out_normal,
          H2 : ClightBigstep.exec_stmt _ _ _ ?le0 _ (cil_to_clight_stmt s2) _ _ _ _ |- _ =>
          destruct (IHs1 la (fun id => cil_stmt_reads_id id b' = true \/ P id) Hna1 le1 le2 m _ le0 _ ClightBigstep.Out_normal H1 Hag1) as [lem [H1' Hagm]];
          destruct (IHs2 after P Hna le0 le0 _ _ le1' m' out H2 (te_agree_on_refl _ _)) as [le2b [Hb' Hagb]];
          destruct (cil_exec_stmt_te_agree fe ge e b' le0 lem _ _ le2b m' out Hb'
                      (fun id => cil_stmt_reads_id id b' = true \/ P id) (fun id Hid => or_introl Hid) Hagm) as [le2' [Hb'' Hag'']];
          exists le2'; split;
            [simpl; eapply ClightBigstep.exec_Sseq_1; [exact H1' | exact Hb'']
            |intros id Hp; rewrite (Hagb id Hp); apply Hag''; right; exact Hp] end.
      - lazymatch goal with
        | H1 : ClightBigstep.exec_stmt _ _ _ _ _ (cil_to_clight_stmt s1) _ _ _ _ |- _ =>
          destruct (IHs1 la (fun id => cil_stmt_reads_id id b' = true \/ P id) Hna1 le1 le2 m tr le1' m' out H1 Hag1) as [le2' [H1' Hag']];
          exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_2; eassumption | intros id Hp; apply Hag'; right; exact Hp] end. }
    destruct s1 as [| | | | | | |c bt bf| | | | | | | | |]; try exact Hgen.
    set (r' := norm_tierd_sink_if_vload_cil_aux after s2).
    assert (Hdef : cil_te_sim_fwd fe ge e (CSSeq (CSIf c bt bf) s2) (CSSeq (CSIf c bt bf) r') P)
      by (apply cil_te_sim_fwd_seq; [apply cil_te_sim_fwd_id | apply IHs2; exact Hna]).
    destruct bt as [| |k2 eb| |k addr ty_vl| | | | | | | | | | | |]; try exact Hgen;
    destruct bf as [| |k2' eb'| |k' addr' ty_vl'| | | | | | | | | | | |]; try exact Hgen.
    + destruct (Z.gtb k' 0 && Pos.eqb (pos_of_z k2) (pos_of_z k') && negb (after (pos_of_z k'))) eqn:Ek; [|exact Hdef].
      repeat rewrite andb_true_iff in Ek; destruct Ek as [[_ Hk2] Haf]; apply Pos.eqb_eq in Hk2; apply negb_true_iff in Haf.
      assert (Hnp : ~ P (pos_of_z k')) by (exact (Hna _ Haf)).
      destruct r' as [|lv rhs| | | | |t1 t2| | | | | | | | | |] eqn:Er; try exact Hdef.
      * destruct (negb (cil_lval_reads_id (pos_of_z k') lv)) eqn:Enlv; [|exact Hdef]; apply negb_true_iff in Enlv.
        destruct (subst_temp_rhs_cil k' eb rhs) as [es|] eqn:Es; [|exact Hdef].
        intros le1 le2 m tr le1' m' out Hx Hag.
        destruct (Hdef le1 le2 m tr le1' m' out Hx Hag) as [le2a [HseqA HagA]].
        simpl in HseqA; inv HseqA;
          [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
              inv H; destruct b; match goal with H0 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv H0; contradiction end end].
        lazymatch goal with
        | Hif : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sifthenelse _ _ _) ?t1 ?lm ?m1 ClightBigstep.Out_normal,
          Has : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (Clight.Sassign _ _) ?t2 le2a m' out |- _ =>
          inv Hif; destruct b;
          [ lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sset _ _) _ _ _ ClightBigstep.Out_normal |- _ =>
              pose proof Hset as Hset0; inv Hset0;
              pose proof Has as Has0; inv Has0;
              destruct (sink_set_assign_step_cil fe ge e k' k2 eb lv rhs es le2 _ m' E0 _ Hk2 Enlv Es Hset Has) as [Has' Hag_s];
              exists le2; split;
              [ simpl; try rewrite E0_left; eapply ClightBigstep.exec_Sifthenelse with (b := true); [eassumption | eassumption | exact Has']
              | intros id Hp; rewrite (HagA id Hp); exact (Hag_s id (fun Heq0 => ltac:(subst; exact (Hnp Hp)))) ] end
          | exists le2a; split;
            [ simpl; eapply ClightBigstep.exec_Sifthenelse with (b := false);
                [eassumption | eassumption | simpl; eapply ClightBigstep.exec_Sseq_1; [eassumption | exact Has]]
            | exact HagA ] ] end.
      * destruct t1 as [|lv rhs| | | | | | | | | | | | | | |]; try exact Hdef.
        destruct (negb (cil_lval_reads_id (pos_of_z k') lv) && negb (cil_stmt_reads_id (pos_of_z k') t2)) eqn:En; [|exact Hdef].
        apply andb_true_iff in En as [Enlv Ent2]; apply negb_true_iff in Enlv; apply negb_true_iff in Ent2.
        destruct (subst_temp_rhs_cil k' eb rhs) as [es|] eqn:Es; [|exact Hdef].
        intros le1 le2 m tr le1' m' out Hx Hag.
        destruct (Hdef le1 le2 m tr le1' m' out Hx Hag) as [le2a [HseqA HagA]].
        simpl in HseqA; inv HseqA;
          [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
              inv H; destruct b; match goal with H0 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv H0; contradiction end end].
        lazymatch goal with
        | Hif : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sifthenelse _ _ _) ?t1 ?lm ?m1 ClightBigstep.Out_normal,
          Hr  : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (Clight.Ssequence _ _) ?tr2 le2a m' out |- _ =>
          inv Hif; inv Hr;
          [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end];
          lazymatch goal with
          | Has : ClightBigstep.exec_stmt _ _ _ lm m1 (Clight.Sassign _ _) _ _ ?m2 ClightBigstep.Out_normal,
            Ht2 : ClightBigstep.exec_stmt _ _ _ _ ?m2 (cil_to_clight_stmt t2) ?tt2 le2a m' out |- _ =>
            destruct b;
            [ lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sset _ _) _ _ _ ClightBigstep.Out_normal |- _ =>
                pose proof Hset as Hset0; inv Hset0;
                pose proof Has as Has0; inv Has0;
                destruct (sink_set_assign_step_cil fe ge e k' k2 eb lv rhs es le2 _ m2 E0 _ Hk2 Enlv Es Hset Has) as [Has' Hag_s];
                destruct (cil_exec_stmt_te_agree fe ge e t2 _ le2 m2 tt2 le2a m' out Ht2 (fun id => id <> pos_of_z k')
                            (fun id Hid Heq0 => ltac:(subst; congruence)) Hag_s) as [le2' [Ht2' Hag_t]];
                exists le2'; split;
                [ simpl; rewrite <- (E0_left tt2); eapply ClightBigstep.exec_Sseq_1;
                    [eapply ClightBigstep.exec_Sifthenelse with (b := true); [eassumption | eassumption | exact Has'] | exact Ht2']
                | intros id Hp; rewrite (HagA id Hp); exact (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hp)))) ] end
            | exists le2a; split;
              [ simpl; rewrite <- Eapp_assoc; eapply ClightBigstep.exec_Sseq_1;
                  [eapply ClightBigstep.exec_Sifthenelse with (b := false);
                     [eassumption | eassumption | simpl; eapply ClightBigstep.exec_Sseq_1; [eassumption | exact Has]]
                  | exact Ht2]
              | exact HagA ] ] end end.
    + destruct (Z.gtb k 0 && Pos.eqb (pos_of_z k2') (pos_of_z k) && negb (after (pos_of_z k))) eqn:Ek; [|exact Hdef].
      repeat rewrite andb_true_iff in Ek; destruct Ek as [[_ Hk2] Haf]; apply Pos.eqb_eq in Hk2; apply negb_true_iff in Haf.
      assert (Hnp : ~ P (pos_of_z k)) by (exact (Hna _ Haf)).
      destruct r' as [|lv rhs| | | | |t1 t2| | | | | | | | | |] eqn:Er; try exact Hdef.
      * destruct (negb (cil_lval_reads_id (pos_of_z k) lv)) eqn:Enlv; [|exact Hdef]; apply negb_true_iff in Enlv.
        destruct (subst_temp_rhs_cil k eb' rhs) as [es|] eqn:Es; [|exact Hdef].
        intros le1 le2 m tr le1' m' out Hx Hag.
        destruct (Hdef le1 le2 m tr le1' m' out Hx Hag) as [le2a [HseqA HagA]].
        simpl in HseqA; inv HseqA;
          [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
              inv H; destruct b; match goal with H0 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv H0; contradiction end end].
        lazymatch goal with
        | Hif : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sifthenelse _ _ _) ?t1 ?lm ?m1 ClightBigstep.Out_normal,
          Has : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (Clight.Sassign _ _) ?t2 le2a m' out |- _ =>
          inv Hif; destruct b;
          [ exists le2a; split;
            [ simpl; eapply ClightBigstep.exec_Sifthenelse with (b := true);
                [eassumption | eassumption | simpl; eapply ClightBigstep.exec_Sseq_1; [eassumption | exact Has]]
            | exact HagA ]
          | lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sset _ _) _ _ _ ClightBigstep.Out_normal |- _ =>
              pose proof Hset as Hset0; inv Hset0;
              pose proof Has as Has0; inv Has0;
              destruct (sink_set_assign_step_cil fe ge e k k2' eb' lv rhs es le2 _ m' E0 _ Hk2 Enlv Es Hset Has) as [Has' Hag_s];
              exists le2; split;
              [ simpl; try rewrite E0_left; eapply ClightBigstep.exec_Sifthenelse with (b := false); [eassumption | eassumption | exact Has']
              | intros id Hp; rewrite (HagA id Hp); exact (Hag_s id (fun Heq0 => ltac:(subst; exact (Hnp Hp)))) ] end ] end.
      * destruct t1 as [|lv rhs| | | | | | | | | | | | | | |]; try exact Hdef.
        destruct (negb (cil_lval_reads_id (pos_of_z k) lv) && negb (cil_stmt_reads_id (pos_of_z k) t2)) eqn:En; [|exact Hdef].
        apply andb_true_iff in En as [Enlv Ent2]; apply negb_true_iff in Enlv; apply negb_true_iff in Ent2.
        destruct (subst_temp_rhs_cil k eb' rhs) as [es|] eqn:Es; [|exact Hdef].
        intros le1 le2 m tr le1' m' out Hx Hag.
        destruct (Hdef le1 le2 m tr le1' m' out Hx Hag) as [le2a [HseqA HagA]].
        simpl in HseqA; inv HseqA;
          [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
              inv H; destruct b; match goal with H0 : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ _ |- _ => inv H0; contradiction end end].
        lazymatch goal with
        | Hif : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sifthenelse _ _ _) ?t1 ?lm ?m1 ClightBigstep.Out_normal,
          Hr  : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (Clight.Ssequence _ _) ?tr2 le2a m' out |- _ =>
          inv Hif; inv Hr;
          [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end];
          lazymatch goal with
          | Has : ClightBigstep.exec_stmt _ _ _ lm m1 (Clight.Sassign _ _) _ _ ?m2 ClightBigstep.Out_normal,
            Ht2 : ClightBigstep.exec_stmt _ _ _ _ ?m2 (cil_to_clight_stmt t2) ?tt2 le2a m' out |- _ =>
            destruct b;
            [ exists le2a; split;
              [ simpl; rewrite <- Eapp_assoc; eapply ClightBigstep.exec_Sseq_1;
                  [eapply ClightBigstep.exec_Sifthenelse with (b := true);
                     [eassumption | eassumption | simpl; eapply ClightBigstep.exec_Sseq_1; [eassumption | exact Has]]
                  | exact Ht2]
              | exact HagA ]
            | lazymatch goal with Hset : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sset _ _) _ _ _ ClightBigstep.Out_normal |- _ =>
                pose proof Hset as Hset0; inv Hset0;
                pose proof Has as Has0; inv Has0;
                destruct (sink_set_assign_step_cil fe ge e k k2' eb' lv rhs es le2 _ m2 E0 _ Hk2 Enlv Es Hset Has) as [Has' Hag_s];
                destruct (cil_exec_stmt_te_agree fe ge e t2 _ le2 m2 tt2 le2a m' out Ht2 (fun id => id <> pos_of_z k)
                            (fun id Hid Heq0 => ltac:(subst; congruence)) Hag_s) as [le2' [Ht2' Hag_t]];
                exists le2'; split;
                [ simpl; rewrite <- (E0_left tt2); eapply ClightBigstep.exec_Sseq_1;
                    [eapply ClightBigstep.exec_Sifthenelse with (b := false); [eassumption | eassumption | exact Has'] | exact Ht2']
                | intros id Hp; rewrite (HagA id Hp); exact (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hp)))) ] end ] end end.
  - apply cil_te_sim_fwd_if; [apply IHs1 | apply IHs2]; exact Hna.
  - set (la := fun id => cil_stmt_reads_id id s1 || cil_stmt_reads_id id s2 || after id).
    apply cil_te_sim_fwd_loop; [apply IHs1 | apply IHs2];
      intros id Hf [H1|[H2|Hp]]; unfold la in Hf;
      repeat rewrite orb_false_iff in Hf; destruct Hf as [[Hb Hi] Ha];
      try congruence; exact (Hna id Ha Hp).
  - apply cil_te_sim_fwd_switch.
    lazymatch goal with Hca : cil_cases_all _ ?cs |- _ =>
      set (la := fun id => cil_cases_reads_id id cs || after id);
      assert (Hna_la : forall id, la id = false -> ~ (cil_cases_reads_id id cs = true \/ P id))
        by (intros id Hf [Hcs|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hc Ha];
            [congruence | exact (Hna id Ha Hp)]);
      set (Q := fun id => cil_cases_reads_id id cs = true \/ P id);
      assert (Hna_q : forall id, la id = false -> ~ Q id) by exact Hna_la;
      change (fun id => cil_cases_reads_id id cs = true \/ P id) with Q;
      change (fun id => cil_cases_reads_id id cs || after id) with la;
      clearbody la Q; clear - Hca Hna_q; induction cs as [|[k b] tl IHc];
      [apply Forall2_nil | destruct Hca as [Hb Htl]; apply Forall2_cons;
       [split; [reflexivity | exact (Hb la Q Hna_q)] | exact (IHc Htl)]] end.
  - intros le1 le2 m tr le1' m' out Hx; inv Hx.
Qed.

Theorem norm_tierd_sink_if_vload_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le_norm,
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierd_sink_if_vload_cil s)) tr le_norm m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierd_sink_if_vload_cil_aux_sound fe ge e s (fun _ => false) (fun _ => False)
              (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le2 [Hx2 _]].
  exists le2; exact Hx2.
Qed.

(* ========================================================================= *)
(* 3. Clight call-return temp-copy collapsing (`chrony/sourcestats.c`)       *)
(* ========================================================================= *)

Fixpoint norm_tierd_call_copy_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSCall (Some k1) fn args) rest =>
      let rest' := norm_tierd_call_copy_aux after rest in
      if Z.gtb k1 0 && negb (after (pos_of_z k1)) then
        match rest' with
        | KSSet k2 (KETemp k1' _) =>
            if Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
               negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) then
              KSCall (Some k2) fn args
            else KSSeq (KSCall (Some k1) fn args) rest'
        | KSSeq (KSSet k2 (KETemp k1' _)) tl =>
            if Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
               negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
               negb (sc_stmt_reads_id (pos_of_z k1) tl) then
              KSSeq (KSCall (Some k2) fn args) tl
            else KSSeq (KSCall (Some k1) fn args) rest'
        | _ => KSSeq (KSCall (Some k1) fn args) rest'
        end
      else KSSeq (KSCall (Some k1) fn args) rest'
  | KSSeq a b =>
      let b' := norm_tierd_call_copy_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      KSSeq (norm_tierd_call_copy_aux la a) b'
  | KSIf c t f =>
      KSIf c (norm_tierd_call_copy_aux after t) (norm_tierd_call_copy_aux after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierd_call_copy_aux la b) (norm_tierd_call_copy_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_call_copy_aux la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierd_call_copy_aux after b)
  | other => other
  end.

Definition norm_tierd_call_copy_clight (s : clight_stmt) : clight_stmt :=
  norm_tierd_call_copy_aux (fun _ => false) s.

Lemma norm_tierd_call_copy_aux_reads_sub : forall s after id,
  sc_stmt_reads_id id (norm_tierd_call_copy_aux after s) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id Hrd;
    cbn [norm_tierd_call_copy_aux] in Hrd; try exact Hrd.
  - assert (Hseq : forall a b a' b',
      (sc_stmt_reads_id id a' = true -> sc_stmt_reads_id id a = true) ->
      (sc_stmt_reads_id id b' = true -> sc_stmt_reads_id id b = true) ->
      sc_stmt_reads_id id (KSSeq a' b') = true ->
      sc_stmt_reads_id id (KSSeq a b) = true)
      by (intros a b a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [Ha|Hb];
          [rewrite (H1 Ha); reflexivity | rewrite (H2 Hb), orb_true_r; reflexivity]).
    destruct s1 as [| | |oret fn args| | | | | | | | | | | |];
      try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    destruct oret as [k1|]; try exact (Hseq _ _ _ _ (IHs1 _ id) (IHs2 _ id) Hrd).
    destruct (Z.gtb k1 0 && negb (after (pos_of_z k1)));
      [|exact (Hseq _ _ _ _ (fun H => H) (IHs2 after id) Hrd)].
    set (r' := norm_tierd_call_copy_aux after s2) in *.
    assert (IHr' : sc_stmt_reads_id id r' = true -> sc_stmt_reads_id id s2 = true) by exact (IHs2 after id).
    revert IHr' Hrd; generalize r'; intros r0 IHr' Hrd.
    destruct r0 as [| |k2 e2| | | |t1 t2| | | | | | | | |];
      try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    + destruct e2 as [| | | | |k1' ty1'| | | | | | | |];
        try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') && negb (Pos.eqb (pos_of_z k1) (pos_of_z k2))).
      * simpl in Hrd |- *; rewrite Hrd; reflexivity.
      * exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
    + destruct t1 as [| |k2 e2| | | | | | | | | | | | |];
        try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct e2 as [| | | | |k1' ty1'| | | | | | | |];
        try exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
      destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
                negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
                negb (sc_stmt_reads_id (pos_of_z k1) t2)).
      * simpl in Hrd |- *; apply orb_true_iff in Hrd as [Ha|Ht]; [rewrite Ha; reflexivity|].
        assert (Hr : sc_stmt_reads_id id (KSSeq (KSSet k2 (KETemp k1' ty1')) t2) = true)
          by (simpl; rewrite Ht, orb_true_r; reflexivity).
        rewrite (IHr' Hr), orb_true_r; reflexivity.
      * exact (Hseq _ _ _ _ (fun H => H) IHr' Hrd).
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [apply orb_true_iff in Hrd as [Hrd|Hrd]; [rewrite Hrd; reflexivity | rewrite (IHs1 _ _ Hrd), orb_true_r; reflexivity]
      |rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [rewrite (IHs1 _ _ Hrd); reflexivity | rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    apply orb_r; match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id1 => sc_cases_reads_id id1 cs || after id1) in Hcs; clearbody la;
      clear - Hca Hcs; induction cs as [|[k b] tl IHc]; simpl in *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [Hb0|Htl0];
        [rewrite (Hb la id Hb0); reflexivity | rewrite (IHc Htl Htl0), orb_true_r; reflexivity] end.
  - apply IHs in Hrd; exact Hrd.
Qed.

Lemma norm_tierd_call_copy_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierd_call_copy_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna;
    cbn [norm_tierd_call_copy_aux]; try apply clight_te_sim_id.
  - assert (Hgen :
      let b' := norm_tierd_call_copy_aux after s2 in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      clight_te_sim fe ge e (KSSeq (norm_tierd_call_copy_aux la s1) b') (KSSeq s1 s2) P)
      by (intros b' la; apply clight_te_sim_seq;
          [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha];
            [congruence | exact (Hna id Ha Hp)]
          |apply IHs2; exact Hna]).
    destruct s1 as [| | |oret fn args| | | | | | | | | | | |]; try exact Hgen.
    destruct oret as [k1|]; try exact Hgen.
    set (r' := norm_tierd_call_copy_aux after s2).
    assert (Hdef : clight_te_sim fe ge e (KSSeq (KSCall (Some k1) fn args) r') (KSSeq (KSCall (Some k1) fn args) s2) P)
      by (apply clight_te_sim_seq; [apply clight_te_sim_id | apply IHs2; exact Hna]).
    destruct (Z.gtb k1 0 && negb (after (pos_of_z k1))) eqn:Ek1; [|exact Hdef].
    apply andb_true_iff in Ek1 as [_ Haf]; apply negb_true_iff in Haf.
    assert (Hnp : ~ P (pos_of_z k1)) by (exact (Hna _ Haf)).
    destruct r' as [| |k2 e2| | | |t1 t2| | | | | | | | |] eqn:Er; try exact Hdef.
    + destruct e2 as [| | | | |k1' ty1| | | | | | | |]; try exact Hdef.
      destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
                negb (Pos.eqb (pos_of_z k1) (pos_of_z k2))) eqn:Eg; [|exact Hdef].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[_ Heq] Hne].
      apply Pos.eqb_eq in Heq; apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (clight_te_sim_id fe ge e (KSCall (Some k2) fn args) P _ _ _ _ _ _ _ Hx Hag)
        as [le2a [Hca HagA]].
      simpl in Hca; inv Hca.
      assert (Hr0 : ClightBigstep.exec_stmt fe ge e (Maps.PTree.set (pos_of_z k1) vres le2) m'
                      (to_clight_stmt (norm_tierd_call_copy_aux after s2)) E0
                      (Maps.PTree.set (pos_of_z k2) vres (Maps.PTree.set (pos_of_z k1) vres le2)) m' ClightBigstep.Out_normal)
        by (change (norm_tierd_call_copy_aux after s2) with r'; rewrite Er; simpl;
            eapply ClightBigstep.exec_Sset; apply Clight.eval_Etempvar; rewrite <- Heq, Maps.PTree.gss; reflexivity).
      destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]].
      exists le2'; split.
      * simpl; rewrite <- (E0_right tr); eapply ClightBigstep.exec_Sseq_1;
          [eapply ClightBigstep.exec_Scall; eassumption | exact Hs2].
      * intros id Hid; rewrite (HagA id Hid); rewrite <- (Hag2 id Hid);
          cbn [Clight.set_opttemp];
          destruct (Pos.eq_dec id (pos_of_z k2)) as [->|Hne2];
          [rewrite !Maps.PTree.gss; reflexivity
          |rewrite !Maps.PTree.gso by exact Hne2; rewrite Maps.PTree.gso; [reflexivity | intro Heq1; subst; exact (Hnp Hid)]].
    + destruct t1 as [| |k2 e2| | | | | | | | | | | | |]; try exact Hdef.
      destruct e2 as [| | | | |k1' ty1| | | | | | | |]; try exact Hdef.
      destruct (Z.gtb k2 0 && Pos.eqb (pos_of_z k1) (pos_of_z k1') &&
                negb (Pos.eqb (pos_of_z k1) (pos_of_z k2)) &&
                negb (sc_stmt_reads_id (pos_of_z k1) t2)) eqn:Eg; [|exact Hdef].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[[_ Heq] Hne] Hnr2].
      apply Pos.eqb_eq in Heq; apply negb_true_iff in Hne; apply Pos.eqb_neq in Hne; apply negb_true_iff in Hnr2.
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (clight_te_sim_id fe ge e (KSSeq (KSCall (Some k2) fn args) t2) P _ _ _ _ _ _ _ Hx Hag)
        as [le2a [HseqA HagA]].
      simpl in HseqA; inv HseqA;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Scall _ _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with
      | Hca : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Scall _ _ _) ?tc ?lm ?m1 ClightBigstep.Out_normal,
        Ht2 : ClightBigstep.exec_stmt _ _ _ ?lm ?m1 (to_clight_stmt t2) ?tt2 le2a m' out |- _ =>
        inv Hca; cbn [Clight.set_opttemp] in Ht2;
        set (le_s := Maps.PTree.set (pos_of_z k2) vres (Maps.PTree.set (pos_of_z k1) vres le2));
        assert (Hag_s : te_agree_on (fun id => id <> pos_of_z k1) (Maps.PTree.set (pos_of_z k2) vres le2) le_s)
          by (intros id Hid; unfold le_s; destruct (Pos.eq_dec id (pos_of_z k2)) as [->|Hne2];
              [rewrite !Maps.PTree.gss; reflexivity | rewrite !Maps.PTree.gso; try assumption; reflexivity]);
        destruct (exec_stmt_te_agree fe ge e t2 _ le_s _ _ _ _ _ Ht2 (fun id => id <> pos_of_z k1)
                    (fun id Hid Heq0 => ltac:(subst; congruence)) Hag_s) as [le_t [Ht2' Hag_t]];
        assert (Hr0 : ClightBigstep.exec_stmt fe ge e (Maps.PTree.set (pos_of_z k1) vres le2) m1
                        (to_clight_stmt (norm_tierd_call_copy_aux after s2)) tt2 le_t m' out)
          by (change (norm_tierd_call_copy_aux after s2) with r'; rewrite Er; simpl;
              rewrite <- (E0_left tt2); eapply ClightBigstep.exec_Sseq_1;
                [ eapply ClightBigstep.exec_Sset; apply Clight.eval_Etempvar; rewrite <- Heq, Maps.PTree.gss; reflexivity
                | exact Ht2' ]);
        destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]];
        exists le2'; split;
        [ simpl; eapply ClightBigstep.exec_Sseq_1;
            [eapply ClightBigstep.exec_Scall; eassumption | exact Hs2]
        | intros id Hid; rewrite (HagA id Hid), (Hag_t id (fun Heq0 => ltac:(subst; exact (Hnp Hid))));
          exact (Hag2 id Hid) ] end.
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna.
  - apply clight_te_sim_loop; [apply IHs1 | apply IHs2];
      intros id Hf [Hr1|[Hr2|Hp]];
      repeat rewrite orb_false_iff in Hf; destruct Hf as [[Hb Hi] Ha];
      try (apply norm_tierd_call_copy_aux_reads_sub in Hr1; congruence);
      try (apply norm_tierd_call_copy_aux_reads_sub in Hr2; congruence);
      exact (Hna id Ha Hp).
  - apply clight_te_sim_switch.
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id => sc_cases_reads_id id cs || after id);
      eapply clight_cases_all_mono; [|exact Hca];
      intros b Hb; apply Hb; intros id Hf [Hcs|Hp];
      unfold la in Hf; apply orb_false_iff in Hf as [Hc Ha];
      [pose proof (sc_cases_reads_id_map_sub (norm_tierd_call_copy_aux la) cs id
                     (fun b0 H0 => norm_tierd_call_copy_aux_reads_sub b0 la id H0) Hcs); congruence
      |exact (Hna id Ha Hp)] end.
  - intros le1 le2 m tr le1' m' out Hx; simpl in Hx; inv Hx.
Qed.

Theorem norm_tierd_call_copy_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_call_copy_clight s)) tr le' m' out ->
  exists le0, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierd_call_copy_aux_sound fe ge e s (fun _ => false) (fun _ => False)
              (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _))
    as [le0 [H0 _]].
  exists le0; exact H0.
Qed.
