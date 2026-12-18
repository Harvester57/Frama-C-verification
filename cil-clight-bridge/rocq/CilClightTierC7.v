(** * CilClightTierC7: Wave 2b round-4 field assign-use Tier C passes & CompCert 3.18 proofs.

    Provides two formally proved Clight field assign-use passes with zero
    Admitted and zero custom axioms:
    1. Clight local struct-field void-cast assign-use alignment
       (`norm_tierc6_struct_field_voidcast_clight`): after `v.f = t`
       (void-pointer temp to pointer field), aligns cast of `t` in the
       immediately following `KSIf` condition with `v.f` (under `cenv_no_bitfields`).
    2. Clight pointer-field pre-decrement / assign-use alignment
       (`norm_tierc6_ptr_field_predec_clight`): rewrites
       `SET(t = rhs); ASGN(p->f = t); IF(c(t) ? bt : bf)` ->
       `ASGN(p->f = rhs); IF(c(p->f) ? bt : bf)` when `p->f` is a
       non-volatile 32-bit int field and `t` is dead after the `if`
       (under `cenv_no_bitfields` and `ptr_var_no_self_alias`). *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightNormalize
  CilClightShortCircuit CilClightPreInc CilClightStmtNorm
  CilClightTierCCfgInit ValidatorTierCCfgInitSound
  CilClightTierC2 CilClightTierC3 CilClightTierC4 CilClightTierC5.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.

(* ========================================================================= *)
(* 1. Clight local struct-field void-cast assign-use alignment               *)
(*    v.f = t; if (... cast(t) ...) -> v.f = t; if (... v.f ...)             *)
(* ========================================================================= *)

Fixpoint subst_clight_voidcast_to_expr (tid : Z) (fty : btype) (rep : clight_expr) (e : clight_expr)
  : clight_expr :=
  match e with
  | KECast (KETemp t1 (BTpointer BTvoid false)) ty1 =>
      if Z.eqb t1 tid && btype_eqb ty1 fty then rep else e
  | KEDeref a t => KEDeref (subst_clight_voidcast_to_expr tid fty rep a) t
  | KEUnop op a t => KEUnop op (subst_clight_voidcast_to_expr tid fty rep a) t
  | KEBinop op a b t =>
      KEBinop op (subst_clight_voidcast_to_expr tid fty rep a)
        (subst_clight_voidcast_to_expr tid fty rep b) t
  | KECast a t => KECast (subst_clight_voidcast_to_expr tid fty rep a) t
  | other => other
  end.

Lemma subst_clight_voidcast_to_expr_typeof : forall tid fty rep e,
  clight_typeof rep = fty ->
  clight_typeof (subst_clight_voidcast_to_expr tid fty rep e) = clight_typeof e.
Proof.
  intros tid fty rep e Hrep; induction e; simpl; try reflexivity.
  destruct e as [| | | | |t1 [| | | |[| | | | | | | |] [|]| | | |]| | | | | | | |]; try reflexivity.
  destruct (Z.eqb t1 tid && btype_eqb ty fty) eqn:Eg; [|reflexivity].
  apply andb_true_iff in Eg as [_ Hty]; apply btype_eqb_eq in Hty; subst ty; exact Hrep.
Qed.

Lemma subst_clight_voidcast_to_expr_eval :
  forall ge e le m tid fty rep vt ke,
    clight_typeof rep = fty ->
    Maps.PTree.get (pos_of_z tid) le = Some vt ->
    Cop.sem_cast vt (Ctypes.Tpointer Ctypes.Tvoid Ctypes.noattr) (to_ctype fty) m = Some vt ->
    (forall v, Clight.eval_expr ge e le m (to_clight_expr rep) v -> v = vt) ->
    forall v,
      Clight.eval_expr ge e le m (to_clight_expr (subst_clight_voidcast_to_expr tid fty rep ke)) v ->
      Clight.eval_expr ge e le m (to_clight_expr ke) v.
Proof.
  intros ge e le m tid fty rep vt ke Hrep Hget Hca Hdet; subst fty.
  induction ke; intros v0 Hev; try exact Hev.
  - (* KEDeref *)
    simpl in Hev |- *; inv Hev;
      lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ =>
        inv Hl; eapply Clight.eval_Elvalue; [econstructor; apply IHke; eassumption | eassumption] end.
  - (* KEUnop *)
    simpl in Hev |- *; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    eapply Clight.eval_Eunop; [apply IHke; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (subst_clight_voidcast_to_expr_typeof tid (clight_typeof rep) rep ke eq_refl) in *; eassumption].
  - (* KEBinop *)
    simpl in Hev |- *; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    eapply Clight.eval_Ebinop;
      [apply IHke1; eassumption | apply IHke2; eassumption
      | rewrite !to_clight_expr_typeof in *; rewrite (subst_clight_voidcast_to_expr_typeof tid (clight_typeof rep) rep ke1 eq_refl), (subst_clight_voidcast_to_expr_typeof tid (clight_typeof rep) rep ke2 eq_refl) in *; eassumption].
  - (* KECast *)
    assert (Hdef : subst_clight_voidcast_to_expr tid (clight_typeof rep) rep (KECast ke ty) =
                   KECast (subst_clight_voidcast_to_expr tid (clight_typeof rep) rep ke) ty ->
                   Clight.eval_expr ge e le m (to_clight_expr (KECast ke ty)) v0).
    { intro Heq; rewrite Heq in Hev; simpl in Hev |- *;
      inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      eapply Clight.eval_Ecast; [apply IHke; eassumption | rewrite !to_clight_expr_typeof in *; rewrite (subst_clight_voidcast_to_expr_typeof tid (clight_typeof rep) rep ke eq_refl) in *; eassumption]. }
    destruct ke as [| | | | |z ty0| | | | | | | |]; try (apply Hdef; reflexivity).
    destruct ty0 as [| | | |pt pv| | | |]; try (apply Hdef; reflexivity).
    destruct pt; try (apply Hdef; reflexivity).
    destruct pv; try (apply Hdef; reflexivity).
    simpl in Hev |- *; destruct (Z.eqb z tid && btype_eqb ty (clight_typeof rep)) eqn:Eg.
    + apply andb_true_iff in Eg as [Ht Hty]; apply Z.eqb_eq in Ht; apply btype_eqb_eq in Hty; subst z ty.
      pose proof (Hdet v0 Hev) as ->.
      eapply Clight.eval_Ecast; [constructor; exact Hget | exact Hca].
    + inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      eapply Clight.eval_Ecast; eassumption.
Qed.

Lemma sem_cast_voidptr_ptr_load_result : forall vt elem m vc,
  Cop.sem_cast vt (Ctypes.Tpointer Ctypes.Tvoid Ctypes.noattr)
    (Ctypes.Tpointer (to_ctype elem) Ctypes.noattr) m = Some vc ->
  vc = vt /\ Val.load_result AST.Mptr vt = vt.
Proof.
  intros vt elem m vc Hca.
  unfold Cop.sem_cast, AST.Mptr, Val.load_result in Hca |- *.
  change Archi.ptr64 with true in *.
  destruct vt; simpl in Hca |- *; try discriminate; inv Hca; split; reflexivity.
Qed.

Definition rewrite_field_voidcast_clight (s1 s2 : clight_stmt) : clight_stmt :=
  match s1, s2 with
  | KSAssign (KEField (KEVar v (BTstruct cid false)) f (BTpointer elem false))
             (KETemp tid (BTpointer BTvoid false)),
    KSIf c bt bf =>
      let rep := KEField (KEVar v (BTstruct cid false)) f (BTpointer elem false) in
      KSSeq s1 (KSIf (subst_clight_voidcast_to_expr tid (BTpointer elem false) rep c) bt bf)
  | KSAssign (KEField (KEVar v (BTstruct cid false)) f (BTpointer elem false))
             (KETemp tid (BTpointer BTvoid false)),
    KSSeq (KSIf c bt bf) rest =>
      let rep := KEField (KEVar v (BTstruct cid false)) f (BTpointer elem false) in
      KSSeq s1 (KSSeq (KSIf (subst_clight_voidcast_to_expr tid (BTpointer elem false) rep c) bt bf) rest)
  | _, _ => KSSeq s1 s2
  end.

Fixpoint norm_tierc6_struct_field_voidcast_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b =>
      rewrite_field_voidcast_clight
        (norm_tierc6_struct_field_voidcast_clight a)
        (norm_tierc6_struct_field_voidcast_clight b)
  | KSIf c t f =>
      KSIf c (norm_tierc6_struct_field_voidcast_clight t)
             (norm_tierc6_struct_field_voidcast_clight f)
  | KSLoop b i =>
      KSLoop (norm_tierc6_struct_field_voidcast_clight b)
             (norm_tierc6_struct_field_voidcast_clight i)
  | KSSwitch c cs =>
      KSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc6_struct_field_voidcast_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc6_struct_field_voidcast_clight b)
  | other => other
  end.

Lemma exec_assign_field_var_voidptr_det :
  forall fe ge e le m tr le1 m1 out v cid f elem tid,
    cenv_no_bitfields (Clight.genv_cenv ge) ->
    let rep := KEField (KEVar v (BTstruct cid false)) f (BTpointer elem false) in
    ClightBigstep.exec_stmt fe ge e le m
      (to_clight_stmt (KSAssign rep (KETemp tid (BTpointer BTvoid false))))
      tr le1 m1 out ->
    tr = E0 /\ le1 = le /\ out = ClightBigstep.Out_normal /\
    exists vt,
      Maps.PTree.get (pos_of_z tid) le = Some vt /\
      Cop.sem_cast vt (Ctypes.Tpointer Ctypes.Tvoid Ctypes.noattr)
        (Ctypes.Tpointer (to_ctype elem) Ctypes.noattr) m1 = Some vt /\
      (forall vv, Clight.eval_expr ge e le m1 (to_clight_expr rep) vv -> vv = vt).
Proof.
  intros fe ge e le m tr le1 m1 out v cid f elem tid Hnb rep Ha.
  unfold rep in Ha; simpl in Ha; inv Ha.
  lazymatch goal with
  | Hlv0 : Clight.eval_lvalue _ _ _ _ _ _ _ _,
    Hrv0 : Clight.eval_expr _ _ _ _ _ _,
    Hca0 : Cop.sem_cast _ _ _ _ = Some _,
    Has0 : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
    rename Hlv0 into Hlv, Hrv0 into Hrv, Hca0 into Hca, Has0 into Has end.
  inv Hrv; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
  lazymatch type of Hca with Cop.sem_cast ?vt _ _ _ = Some ?vc =>
    destruct (sem_cast_voidptr_ptr_load_result vt elem m vc Hca) as [Hvc Hlr]; subst vc end.
  inv Hlv; lazymatch goal with Ht : Clight.typeof _ = _ |- _ => simpl in Ht; inv Ht end.
  lazymatch goal with
  | Hbv0 : Clight.eval_expr ge e _ m (Clight.Evar _ _) (Vptr _ _),
    Hco0 : Maps.PTree.get (pos_of_z cid) _ = Some _,
    Hfo0 : Ctypes.field_offset _ (pos_of_z f) _ = Errors.OK (_, _) |- _ =>
    rename Hbv0 into Hbv, Hco0 into Hco, Hfo0 into Hfo end.
  pose proof (field_offset_no_bitfields _ _ _ _ _ _ Hnb Hco Hfo) as Hbf_eq; subst.
  inv Hbv.
  lazymatch goal with
  | Hlv00 : Clight.eval_lvalue ge e _ m (Clight.Evar _ _) _ _ _,
    Hdr00 : Clight.deref_loc _ m _ _ _ (Vptr _ _) |- _ =>
    rename Hlv00 into Hlv0, Hdr00 into Hdr0 end.
  inv Hdr0; try (simpl in *; discriminate);
    try (lazymatch goal with Hbf : Cop.load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
  inv Has; try (simpl in *; discriminate);
    try (lazymatch goal with Hbf : Cop.store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
  lazymatch goal with
  | Hch0 : Ctypes.access_mode _ = Ctypes.By_value _,
    Hst0 : Mem.storev _ m _ _ = Some m1 |- _ =>
    simpl in Hch0; inv Hch0; unfold Mem.storev in Hst0;
    try (destruct (zle _ _); [|discriminate]); rename Hst0 into Hst end.
  repeat split; try reflexivity.
  eexists; repeat split; try eassumption.
  intros vv Hvv; unfold rep in Hvv; simpl in Hvv; inv Hvv.
  lazymatch goal with
  | Hlv2a : Clight.eval_lvalue ge e _ m1 (Clight.Efield (Clight.Evar _ _) _ _) _ _ _,
    Hdr2a : Clight.deref_loc _ m1 _ _ _ vv |- _ =>
    rename Hlv2a into Hlv2, Hdr2a into Hdr2 end.
  inv Hlv2; lazymatch goal with Ht : Clight.typeof _ = _ |- _ => simpl in Ht; inv Ht end.
  lazymatch goal with
  | Hbv2a : Clight.eval_expr ge e _ m1 (Clight.Evar _ _) (Vptr _ _),
    Hco2a : Maps.PTree.get (pos_of_z cid) _ = Some _,
    Hfo2a : Ctypes.field_offset _ (pos_of_z f) _ = Errors.OK (_, _) |- _ =>
    rename Hbv2a into Hbv2, Hco2a into Hco2, Hfo2a into Hfo2 end.
  rewrite Hco in Hco2; inv Hco2; rewrite Hfo in Hfo2; inv Hfo2.
  inv Hbv2.
  lazymatch goal with
  | Hlv0a : Clight.eval_lvalue ge e _ m1 (Clight.Evar _ _) _ _ _,
    Hdr0a : Clight.deref_loc _ m1 _ _ _ (Vptr _ _) |- _ =>
    rename Hlv0a into Hlv0', Hdr0a into Hdr0' end.
  inv Hdr0'; try (simpl in *; discriminate);
    try (lazymatch goal with Hbf : Cop.load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
  lazymatch type of Hlv0 with Clight.eval_lvalue _ _ _ _ _ ?b1 ?o1 _ =>
    lazymatch type of Hlv0' with Clight.eval_lvalue _ _ _ _ _ ?b2 ?o2 _ =>
      assert (Hb_eq : b2 = b1 /\ o2 = o1) by (inv Hlv0; inv Hlv0'; split; congruence);
      destruct Hb_eq as [-> ->] end end.
  inv Hdr2; try (simpl in *; discriminate);
    try (lazymatch goal with Hbf : Cop.load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
  lazymatch goal with Hch2 : Ctypes.access_mode _ = Ctypes.By_value _,
                      Hld2 : Mem.loadv _ m1 _ = Some vv |- _ =>
    simpl in Hch2; inv Hch2; unfold Mem.loadv in Hld2;
    try (destruct (zle _ _); [|discriminate]);
    pose proof (Mem.load_store_same _ _ _ _ _ _ Hst) as Hls;
    rewrite Hls in Hld2; inv Hld2; exact Hlr end.
Qed.

Lemma rewrite_field_voidcast_clight_sound : forall fe ge e s1 s2 le m tr le' m' out,
  cenv_no_bitfields (Clight.genv_cenv ge) ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (rewrite_field_voidcast_clight s1 s2)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq s1 s2)) tr le' m' out.
Proof.
  intros fe ge e s1 s2 le m tr le' m' out Hnb Hx.
  unfold rewrite_field_voidcast_clight in Hx.
  destruct s1 as [|lv rhs| | | | | | | | | | | | | |]; try exact Hx.
  destruct lv as [| | | | | | | | | | |base f fty| |]; try exact Hx.
  destruct base as [| | | |v sty| | | | | | | | |]; try exact Hx.
  destruct sty as [| | | | | |cid [|]| |]; try exact Hx.
  destruct fty as [| | | |elem [|]| | | |]; try exact Hx.
  destruct rhs as [| | | | |tid rty| | | | | | | |]; try exact Hx.
  destruct rty as [| | | |[| | | | | | | |] [|]| | | |]; try exact Hx.
  set (rep := KEField (KEVar v (BTstruct cid false)) f (BTpointer elem false)) in *.
  destruct s2 as [| | | | | |s2a s2b|c bt bf| | | | | | | |]; try exact Hx.
  - destruct s2a as [| | | | | | |c bt bf| | | | | | | |]; try exact Hx.
    simpl in Hx |- *; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with
    | Ha : ClightBigstep.exec_stmt fe ge e le m (Clight.Sassign _ _) ?ta ?le1 ?m1 ClightBigstep.Out_normal,
      Hs : ClightBigstep.exec_stmt fe ge e ?le1 ?m1 (Clight.Ssequence _ _) ?ts le' m' out |- _ =>
      destruct (exec_assign_field_var_voidptr_det fe ge e le m ta le1 m1 ClightBigstep.Out_normal v cid f elem tid Hnb Ha)
        as [-> [-> [_ [vt [Hget [Hca Hdet]]]]]];
      inv Hs;
      [ lazymatch goal with
        | Hi : ClightBigstep.exec_stmt fe ge e le m1 (Clight.Sifthenelse _ _ _) ?ti ?le2 ?m2 ClightBigstep.Out_normal,
          Hr : ClightBigstep.exec_stmt fe ge e ?le2 ?m2 (to_clight_stmt s2b) ?trr le' m' out |- _ =>
          inv Hi;
          eapply ClightBigstep.exec_Sseq_1; [exact Ha|];
          eapply ClightBigstep.exec_Sseq_1; [|exact Hr];
          eapply ClightBigstep.exec_Sifthenelse with (b := b);
            [ eapply (subst_clight_voidcast_to_expr_eval ge e le m1 tid (BTpointer elem false) rep vt c eq_refl Hget Hca Hdet); eassumption
            | rewrite !to_clight_expr_typeof, subst_clight_voidcast_to_expr_typeof in * by reflexivity; eassumption
            | eassumption ] end
      | lazymatch goal with
        | Hi : ClightBigstep.exec_stmt fe ge e le m1 (Clight.Sifthenelse _ _ _) ?ti le' m' out,
          Hnn : out <> ClightBigstep.Out_normal |- _ =>
          inv Hi;
          eapply ClightBigstep.exec_Sseq_1; [exact Ha|];
          eapply ClightBigstep.exec_Sseq_2; [|exact Hnn];
          eapply ClightBigstep.exec_Sifthenelse with (b := b);
            [ eapply (subst_clight_voidcast_to_expr_eval ge e le m1 tid (BTpointer elem false) rep vt c eq_refl Hget Hca Hdet); eassumption
            | rewrite !to_clight_expr_typeof, subst_clight_voidcast_to_expr_typeof in * by reflexivity; eassumption
            | eassumption ] end ] end.
  - simpl in Hx |- *; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with
    | Ha : ClightBigstep.exec_stmt fe ge e le m (Clight.Sassign _ _) ?ta ?le1 ?m1 ClightBigstep.Out_normal,
      Hi : ClightBigstep.exec_stmt fe ge e ?le1 ?m1 (Clight.Sifthenelse _ _ _) ?ti le' m' out |- _ =>
      destruct (exec_assign_field_var_voidptr_det fe ge e le m ta le1 m1 ClightBigstep.Out_normal v cid f elem tid Hnb Ha)
        as [-> [-> [_ [vt [Hget [Hca Hdet]]]]]];
      inv Hi;
      eapply ClightBigstep.exec_Sseq_1; [exact Ha|];
      eapply ClightBigstep.exec_Sifthenelse with (b := b);
        [ eapply (subst_clight_voidcast_to_expr_eval ge e le m1 tid (BTpointer elem false) rep vt c eq_refl Hget Hca Hdet); eassumption
        | rewrite !to_clight_expr_typeof, subst_clight_voidcast_to_expr_typeof in * by reflexivity; eassumption
        | eassumption ] end.
Qed.

Lemma norm_tierc6_struct_field_voidcast_clight_sound : forall fe ge e s le m tr le' m' out,
  cenv_no_bitfields (Clight.genv_cenv ge) ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc6_struct_field_voidcast_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hnb Hx; cbn [norm_tierc6_struct_field_voidcast_clight] in *; try exact Hx.
  - apply (rewrite_field_voidcast_clight_sound fe ge e _ _ le m tr le' m' out Hnb) in Hx.
    simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; destruct b;
      eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [intros; apply IHs1; eassumption | intros; apply IHs2; eassumption | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca Hnb; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [intros; apply Hb; eassumption | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 2. Clight pointer-field pre-decrement / assign-use alignment              *)
(*    SET(t = rhs); ASGN(p->.f = t); IF(c(t) ? bt : bf)                     *)
(*    -> ASGN(p->.f = rhs); IF(c(p->.f) ? bt : bf)                         *)
(* ========================================================================= *)

Definition ptr_var_no_self_alias (ge : Clight.genv) (e : Clight.env) : Prop :=
  forall p b_p ty m b_s ofs_s,
    (Maps.PTree.get p e = Some (b_p, ty) \/
     (Maps.PTree.get p e = None /\ Globalenvs.Genv.find_symbol ge p = Some b_p)) ->
    Mem.loadv AST.Mptr m (Vptr b_p Ptrofs.zero) = Some (Vptr b_s ofs_s) ->
    b_s <> b_p.

Definition match_ptr_field_i32_lv (lv : clight_expr) : option (Z * Z * Z * bsignedness) :=
  match lv with
  | KEField (KEDeref (KEVar p (BTpointer (BTstruct cid false) false)) (BTstruct cid' false)) f (BTint BI32 sg false) =>
      if Z.eqb cid cid' then Some (p, cid, f, sg) else None
  | _ => None
  end.

Lemma match_ptr_field_i32_lv_eq : forall lv p cid f sg,
  match_ptr_field_i32_lv lv = Some (p, cid, f, sg) ->
  lv = KEField (KEDeref (KEVar p (BTpointer (BTstruct cid false) false)) (BTstruct cid false)) f (BTint BI32 sg false).
Proof.
  intros lv p cid f sg H; unfold match_ptr_field_i32_lv in H.
  repeat (match type of H with
          | (if Z.eqb ?a ?b then _ else _) = _ => destruct (Z.eqb a b) eqn:Ec; try discriminate
          | match ?x with _ => _ end = _ => destruct x; try discriminate
          end).
  apply Z.eqb_eq in Ec; inv H; reflexivity.
Qed.

Fixpoint clight_expr_no_addrof (e : clight_expr) : bool :=
  match e with
  | KEAddrof _ _ => false
  | KEDeref a _ => clight_expr_no_addrof a
  | KEUnop _ a _ => clight_expr_no_addrof a
  | KEBinop _ a b _ => clight_expr_no_addrof a && clight_expr_no_addrof b
  | KECast a _ => clight_expr_no_addrof a
  | KEField a _ _ => clight_expr_no_addrof a
  | _ => true
  end.

Definition try_ptr_field_predec_seq (after : ident -> bool) (a b : clight_stmt) : clight_stmt :=
  match a, b with
  | KSSet t rhs, KSSeq (KSAssign lv (KETemp t' (BTint BI32 sg' false))) b2 =>
      match match_ptr_field_i32_lv lv with
      | Some (p, cid, f, sg) =>
          let c_ok c bt bf rest_ok :=
            let c' := subst_clight_temp_expr t lv c in
            Z.gtb t 0 && Z.gtb p 0 &&
            Pos.eqb (pos_of_z t) (pos_of_z t') &&
            bsignedness_eqb sg sg' &&
            btype_eqb (clight_typeof rhs) (BTint BI32 sg false) &&
            clight_expr_no_addrof c &&
            negb (sc_expr_reads_id (pos_of_z t) rhs) &&
            negb (sc_expr_reads_id (pos_of_z t) c') &&
            negb (sc_stmt_reads_id (pos_of_z t) bt) &&
            negb (sc_stmt_reads_id (pos_of_z t) bf) &&
            rest_ok &&
            negb (after (pos_of_z t)) in
          match b2 with
          | KSIf c bt bf =>
              if c_ok c bt bf true then
                KSSeq (KSAssign lv rhs) (KSIf (subst_clight_temp_expr t lv c) bt bf)
              else KSSeq a b
          | KSSeq (KSIf c bt bf) rest =>
              if c_ok c bt bf (negb (sc_stmt_reads_id (pos_of_z t) rest)) then
                KSSeq (KSAssign lv rhs) (KSSeq (KSIf (subst_clight_temp_expr t lv c) bt bf) rest)
              else KSSeq a b
          | _ => KSSeq a b
          end
      | None => KSSeq a b
      end
  | _, _ => KSSeq a b
  end.

Fixpoint norm_tierc6_ptr_field_predec_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b =>
      let b' := norm_tierc6_ptr_field_predec_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      let a' := norm_tierc6_ptr_field_predec_aux la a in
      try_ptr_field_predec_seq after a' b'
  | KSIf c t f =>
      KSIf c (norm_tierc6_ptr_field_predec_aux after t)
             (norm_tierc6_ptr_field_predec_aux after f)
  | KSLoop b i =>
      let b0 := norm_tierc6_ptr_field_predec_aux after b in
      let i0 := norm_tierc6_ptr_field_predec_aux after i in
      let la0 := fun id => sc_stmt_reads_id id b0 || sc_stmt_reads_id id i0 || after id in
      let b1 := norm_tierc6_ptr_field_predec_aux la0 b in
      let i1 := norm_tierc6_ptr_field_predec_aux la0 i in
      if clight_stmt_eqb b1 b0 && clight_stmt_eqb i1 i0 then
        KSLoop b1 i1
      else
        let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
        KSLoop (norm_tierc6_ptr_field_predec_aux la b)
               (norm_tierc6_ptr_field_predec_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc6_ptr_field_predec_aux la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc6_ptr_field_predec_aux after b)
  | other => other
  end.

Definition norm_tierc6_ptr_field_predec_clight (s : clight_stmt) : clight_stmt :=
  norm_tierc6_ptr_field_predec_aux (fun _ => false) s.

Lemma subst_clight_temp_expr_reads_sub_pure : forall t rep c id,
  (forall k, sc_expr_reads_id k rep = false) ->
  sc_expr_reads_id id (subst_clight_temp_expr t rep c) = true ->
  sc_expr_reads_id id c = true.
Proof.
  intros t rep c id Hrep; induction c; simpl; intro H; try exact H; try (apply IHc; exact H).
  - lazymatch type of H with context [if ?g then _ else _] =>
      destruct g; [rewrite Hrep in H; discriminate | exact H] end.
  - apply orb_true_iff in H as [H|H]; apply orb_true_iff; [left; apply IHc1 | right; apply IHc2]; exact H.
Qed.

Lemma try_ptr_field_predec_reads_sub : forall after a b id,
  sc_stmt_reads_id id (try_ptr_field_predec_seq after a b) = true ->
  sc_stmt_reads_id id (KSSeq a b) = true.
Proof.
  intros after a b id H; unfold try_ptr_field_predec_seq in H.
  destruct a as [| |t rhs| | | | | | | | | | | | |]; try exact H.
  destruct b as [| | | | | |b1 b2| | | | | | | | |]; try exact H.
  destruct b1 as [|lv r1| | | | | | | | | | | | | |]; try exact H.
  destruct r1 as [| | | | |t' t'ty| | | | | | | |]; try exact H.
  destruct t'ty as [|[] sg' [|]| | | | | | |]; try exact H.
  destruct (match_ptr_field_i32_lv lv) as [[[[p cid] f] sg]|] eqn:Hlv; [|exact H].
  apply match_ptr_field_i32_lv_eq in Hlv; subst lv.
  cbv zeta in H.
  destruct b2 as [| | | | | |b2a rest|c bt bf| | | | | | | |]; try exact H.
  - destruct b2a as [| | | | | | |c bt bf| | | | | | | |]; try exact H.
    destruct (_ && _ && _ && _ && _ && _ && _ && _ && _ && _ && _); [|exact H].
    pose proof (subst_clight_temp_expr_reads_sub_pure t
      (KEField (KEDeref (KEVar p (BTpointer (BTstruct cid false) false)) (BTstruct cid false)) f (BTint BI32 sg false))
      c id (fun _ => eq_refl)) as Hsub.
    simpl in H |- *; repeat rewrite orb_true_iff in H; repeat rewrite orb_true_iff; tauto.
  - destruct (_ && _ && _ && _ && _ && _ && _ && _ && _ && _ && _); [|exact H].
    pose proof (subst_clight_temp_expr_reads_sub_pure t
      (KEField (KEDeref (KEVar p (BTpointer (BTstruct cid false) false)) (BTstruct cid false)) f (BTint BI32 sg false))
      c id (fun _ => eq_refl)) as Hsub.
    simpl in H |- *; repeat rewrite orb_true_iff in H; repeat rewrite orb_true_iff; tauto.
Qed.

Lemma norm_tierc6_ptr_field_predec_reads_sub : forall s after id,
  sc_stmt_reads_id id (norm_tierc6_ptr_field_predec_aux after s) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id Hr;
    cbn [norm_tierc6_ptr_field_predec_aux] in Hr; try exact Hr.
  - apply try_ptr_field_predec_reads_sub in Hr; simpl in Hr |- *.
    apply orb_true_iff in Hr as [Hr|Hr]; apply orb_true_iff;
      [left; eapply IHs1; exact Hr | right; eapply IHs2; exact Hr].
  - simpl in Hr |- *; repeat rewrite orb_true_iff in Hr |- *.
    destruct Hr as [[Hr|Hr]|Hr]; [left; left; exact Hr | left; right; eapply IHs1; exact Hr | right; eapply IHs2; exact Hr].
  - cbv zeta in Hr;
    destruct (clight_stmt_eqb _ _ && clight_stmt_eqb _ _) in Hr;
    simpl in Hr |- *; apply orb_true_iff in Hr as [Hr|Hr]; apply orb_true_iff;
      [left; eapply IHs1; exact Hr | right; eapply IHs2; exact Hr
      |left; eapply IHs1; exact Hr | right; eapply IHs2; exact Hr].
  - simpl in Hr |- *; apply orb_true_iff in Hr as [Hr|Hr]; apply orb_true_iff; [left; exact Hr | right].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      cbv zeta in Hr; revert Hr; generalize (fun id0 : ident => sc_cases_reads_id id0 cs || after id0); intros la Hr;
      clear - Hca Hr; revert Hr; induction cs as [|[k b] tl IHc]; intros Hr; simpl in *; [exact Hr|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hr as [H1|H2]; apply orb_true_iff;
      [left; eapply Hb; exact H1 | right; apply IHc; [exact Htl | exact H2]] end.
  - eapply IHs; exact Hr.
Qed.

Lemma exec_assign_ptr_field_i32_det :
  forall fe ge e le m tr le1 m1 out p cid f sg rhs,
    cenv_no_bitfields (Clight.genv_cenv ge) ->
    ptr_var_no_self_alias ge e ->
    clight_typeof rhs = BTint BI32 sg false ->
    let lv := KEField (KEDeref (KEVar p (BTpointer (BTstruct cid false) false)) (BTstruct cid false)) f (BTint BI32 sg false) in
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSAssign lv rhs)) tr le1 m1 out ->
    tr = E0 /\ le1 = le /\ out = ClightBigstep.Out_normal /\
    exists iv,
      Clight.eval_expr ge e le m (to_clight_expr rhs) (Vint iv) /\
      (forall le2,
         Maps.PTree.get (pos_of_z p) e = Maps.PTree.get (pos_of_z p) e ->
         forall t',
           Maps.PTree.get (pos_of_z t') le2 = Some (Vint iv) ->
           ClightBigstep.exec_stmt fe ge e le2 m
             (to_clight_stmt (KSAssign lv (KETemp t' (BTint BI32 sg false))))
             E0 le2 m1 ClightBigstep.Out_normal) /\
      (forall le2 vv, Clight.eval_expr ge e le2 m1 (to_clight_expr lv) vv -> vv = Vint iv).
Proof.
  intros fe ge e le m tr le1 m1 out p cid f sg rhs Hnb Hnsa Hrty lv Ha.
  unfold lv in Ha; simpl in Ha; inv Ha.
  lazymatch goal with
  | Hlv0 : Clight.eval_lvalue _ _ _ _ _ _ _ _,
    Hrv0 : Clight.eval_expr _ _ _ _ _ _,
    Hca0 : Cop.sem_cast _ _ _ _ = Some _,
    Has0 : Clight.assign_loc _ _ _ _ _ _ _ _ |- _ =>
    rename Hlv0 into Hlv, Hrv0 into Hrv, Hca0 into Hca, Has0 into Has end.
  rewrite to_clight_expr_typeof, Hrty in Hca.
  lazymatch type of Hca with Cop.sem_cast ?vr _ _ _ = Some ?vc =>
    assert (Hvc : exists iv, vr = Vint iv /\ vc = Vint iv)
      by (destruct vr as [|iv| | | |]; destruct sg;
          unfold Cop.sem_cast, Cop.classify_cast in Hca;
          change Archi.ptr64 with true in Hca;
          simpl in Hca; try discriminate; inv Hca; exists iv; split; reflexivity);
    destruct Hvc as [iv [-> ->]] end.
  inv Hlv; lazymatch goal with Ht : Clight.typeof _ = _ |- _ => simpl in Ht; inv Ht end.
  lazymatch goal with
  | Hbd0 : Clight.eval_expr ge e _ m (Clight.Ederef (Clight.Evar _ _) _) (Vptr _ _),
    Hco0 : Maps.PTree.get (pos_of_z cid) _ = Some _,
    Hfo0 : Ctypes.field_offset _ (pos_of_z f) _ = Errors.OK (_, _) |- _ =>
    rename Hbd0 into Hbd, Hco0 into Hco, Hfo0 into Hfo end.
  pose proof (field_offset_no_bitfields _ _ _ _ _ _ Hnb Hco Hfo) as Hbf_eq; subst.
  inv Hbd.
  lazymatch goal with
  | Hlvd0 : Clight.eval_lvalue ge e _ m (Clight.Ederef (Clight.Evar _ _) _) _ _ _,
    Hdrd0 : Clight.deref_loc _ m _ _ _ (Vptr _ _) |- _ =>
    rename Hlvd0 into Hlvd, Hdrd0 into Hdrd end.
  inv Hdrd; try (simpl in *; discriminate);
    try (lazymatch goal with Hbf : Cop.load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
  inv Hlvd.
  lazymatch goal with Hp_ev0 : Clight.eval_expr ge e _ m (Clight.Evar _ _) (Vptr _ _) |- _ =>
    rename Hp_ev0 into Hp_ev end.
  inv Hp_ev.
  lazymatch goal with
  | Hp_lv0 : Clight.eval_lvalue ge e _ m (Clight.Evar _ _) _ _ _,
    Hp_dr0 : Clight.deref_loc _ m _ _ _ (Vptr _ _) |- _ =>
    rename Hp_lv0 into Hp_lv, Hp_dr0 into Hp_dr end.
  inv Hp_dr; try (simpl in *; discriminate);
    try (lazymatch goal with Hbf : Cop.load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
  lazymatch goal with
  | Hchp0 : Ctypes.access_mode _ = Ctypes.By_value _,
    Hldp0 : Mem.loadv _ m _ = Some (Vptr _ _) |- _ =>
    simpl in Hchp0; inv Hchp0; rename Hldp0 into Hldp end.
  inv Has; try (simpl in *; discriminate);
    try (lazymatch goal with Hbf : Cop.store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
  lazymatch goal with
  | Hchf0 : Ctypes.access_mode _ = Ctypes.By_value _,
    Hst0 : Mem.storev _ m _ _ = Some m1 |- _ =>
    simpl in Hchf0; inv Hchf0; rename Hst0 into Hst_v end.
  repeat split; try reflexivity.
  exists iv; repeat split; [exact Hrv| |].
  - intros le2 _ t' Hgt'.
    unfold lv; simpl; inv Hp_lv; eapply ClightBigstep.exec_Sassign.
    + eapply Clight.eval_Efield_struct;
      [ eapply Clight.eval_Elvalue;
        [ eapply Clight.eval_Ederef; eapply Clight.eval_Elvalue;
          [ eapply Clight.eval_Evar_local; eassumption
          | eapply Clight.deref_loc_value; [reflexivity | exact Hldp] ]
        | apply Clight.deref_loc_copy; reflexivity ]
      | reflexivity | exact Hco | exact Hfo ].
    + constructor; exact Hgt'.
    + unfold Cop.sem_cast, Cop.classify_cast; change Archi.ptr64 with true; destruct sg; simpl; reflexivity.
    + eapply Clight.assign_loc_value; [reflexivity | exact Hst_v].
    + eapply Clight.eval_Efield_struct;
      [ eapply Clight.eval_Elvalue;
        [ eapply Clight.eval_Ederef; eapply Clight.eval_Elvalue;
          [ eapply Clight.eval_Evar_global; eassumption
          | eapply Clight.deref_loc_value; [reflexivity | exact Hldp] ]
        | apply Clight.deref_loc_copy; reflexivity ]
      | reflexivity | exact Hco | exact Hfo ].
    + constructor; exact Hgt'.
    + unfold Cop.sem_cast, Cop.classify_cast; change Archi.ptr64 with true; destruct sg; simpl; reflexivity.
    + eapply Clight.assign_loc_value; [reflexivity | exact Hst_v].
  - intros le2 vv Hvv; unfold lv in Hvv; simpl in Hvv; inv Hvv.
    lazymatch goal with
    | Hlv2a : Clight.eval_lvalue ge e le2 m1 (Clight.Efield (Clight.Ederef (Clight.Evar _ _) _) _ _) _ _ _,
      Hdr2a : Clight.deref_loc _ m1 _ _ _ vv |- _ =>
      rename Hlv2a into Hlv2, Hdr2a into Hdr2 end.
    inv Hlv2; lazymatch goal with Ht : Clight.typeof _ = _ |- _ => simpl in Ht; inv Ht end.
    lazymatch goal with
    | Hbd2a : Clight.eval_expr ge e le2 m1 (Clight.Ederef (Clight.Evar _ _) _) (Vptr _ _),
      Hco2a : Maps.PTree.get (pos_of_z cid) _ = Some _,
      Hfo2a : Ctypes.field_offset _ (pos_of_z f) _ = Errors.OK (_, _) |- _ =>
      rename Hbd2a into Hbd2, Hco2a into Hco2, Hfo2a into Hfo2 end.
    rewrite Hco in Hco2; inv Hco2; rewrite Hfo in Hfo2; inv Hfo2.
    inv Hbd2.
    lazymatch goal with
    | Hlvd2a : Clight.eval_lvalue ge e le2 m1 (Clight.Ederef (Clight.Evar _ _) _) _ _ _,
      Hdrd2a : Clight.deref_loc _ m1 _ _ _ (Vptr _ _) |- _ =>
      rename Hlvd2a into Hlvd2, Hdrd2a into Hdrd2 end.
    inv Hdrd2; try (simpl in *; discriminate);
      try (lazymatch goal with Hbf : Cop.load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
    inv Hlvd2.
    lazymatch goal with Hp_ev2a : Clight.eval_expr ge e le2 m1 (Clight.Evar _ _) (Vptr _ _) |- _ =>
      rename Hp_ev2a into Hp_ev2 end.
    inv Hp_ev2.
    lazymatch goal with
    | Hp_lv2a : Clight.eval_lvalue ge e le2 m1 (Clight.Evar _ _) _ _ _,
      Hp_dr2a : Clight.deref_loc _ m1 _ _ _ (Vptr _ _) |- _ =>
      rename Hp_lv2a into Hp_lv2, Hp_dr2a into Hp_dr2 end.
    inv Hp_dr2; try (simpl in *; discriminate);
      try (lazymatch goal with Hbf : Cop.load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
    lazymatch goal with
    | Hchp2a : Ctypes.access_mode _ = Ctypes.By_value _,
      Hldp2a : Mem.loadv _ m1 _ = Some (Vptr _ _) |- _ =>
      simpl in Hchp2a; inv Hchp2a; rename Hldp2a into Hldp2 end.
    lazymatch type of Hp_lv with Clight.eval_lvalue _ _ _ _ _ ?bp ?op _ =>
      lazymatch type of Hp_lv2 with Clight.eval_lvalue _ _ _ _ _ ?bp2 ?op2 _ =>
        assert (Hp_eq : bp2 = bp /\ op2 = op) by (inv Hp_lv; inv Hp_lv2; split; congruence);
        destruct Hp_eq as [-> ->] end end.
    unfold Mem.storev in Hst_v; try (destruct (zle _ _); [|discriminate]).
    lazymatch type of Hst_v with Mem.store _ m ?bs _ _ = Some m1 =>
      lazymatch type of Hp_lv with Clight.eval_lvalue _ _ _ _ _ ?bp _ _ =>
        assert (Hneq_b : bs <> bp)
          by (inv Hp_lv; [eapply Hnsa; [left; eassumption | exact Hldp]
                         |eapply (Hnsa _ _ Ctypes.Tvoid); [right; split; eassumption | exact Hldp]]);
        unfold Mem.loadv in Hldp, Hldp2;
        try (destruct (zle _ _); [|discriminate]);
        try (destruct (zle _ _); [|discriminate]);
        lazymatch type of Hldp with Mem.load AST.Mptr m bp ?zp = Some _ =>
          pose proof (Mem.load_store_other _ _ _ _ _ _ Hst_v AST.Mptr bp zp (or_introl (not_eq_sym Hneq_b))) as Hlo;
          rewrite Hlo, Hldp in Hldp2; inv Hldp2 end end end.
    inv Hdr2; try (simpl in *; discriminate);
      try (lazymatch goal with Hbf : Cop.load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hbf end).
    lazymatch goal with
    | Hchf2 : Ctypes.access_mode _ = Ctypes.By_value _,
      Hld2 : Mem.loadv _ m1 _ = Some vv |- _ =>
      simpl in Hchf2; inv Hchf2; unfold Mem.loadv in Hld2;
      try (destruct (zle _ _); [|discriminate]);
      pose proof (Mem.load_store_same _ _ _ _ _ _ Hst_v) as Hls;
      rewrite Hls in Hld2; inv Hld2; reflexivity end.
Qed.

Lemma subst_clight_temp_expr_eval_pure :
  forall ge e m le_orig le_norm tid rep vt,
    Maps.PTree.get (pos_of_z tid) le_orig = Some vt ->
    (forall v, Clight.eval_expr ge e le_norm m (to_clight_expr rep) v -> v = vt) ->
    (forall id, sc_expr_reads_id id rep = false) ->
    forall c,
      clight_expr_no_addrof c = true ->
      sc_expr_reads_id (pos_of_z tid) (subst_clight_temp_expr tid rep c) = false ->
      (forall id, sc_expr_reads_id id c = true -> id <> pos_of_z tid ->
                  Maps.PTree.get id le_orig = Maps.PTree.get id le_norm) ->
      forall v,
        Clight.eval_expr ge e le_norm m (to_clight_expr (subst_clight_temp_expr tid rep c)) v ->
        Clight.eval_expr ge e le_orig m (to_clight_expr c) v.
Proof.
  intros ge e m le_orig le_norm tid rep vt Hget Hdet Hrep c.
  induction c; intros Hna Hnc Hag vv Hev; cbn [subst_clight_temp_expr clight_expr_no_addrof] in Hna, Hev |- *; try discriminate;
    try (eapply (proj1 (eval_expr_te_agree ge e m le_norm le_orig));
         [exact Hev | reflexivity | intros id0 Hid0; simpl in Hid0; discriminate]).
  - simpl in Hev |- *; lazymatch goal with |- context [Clight.Etempvar (pos_of_z ?z0) (to_ctype ?ty0)] =>
      destruct (Pos.eqb (pos_of_z z0) (pos_of_z tid) && btype_eqb ty0 (clight_typeof rep)) eqn:Eg end.
    + apply andb_true_iff in Eg as [Ht _]; apply Pos.eqb_eq in Ht.
      pose proof (Hdet vv Hev) as ->; apply Clight.eval_Etempvar; rewrite Ht; exact Hget.
    + inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
      apply Clight.eval_Etempvar; rewrite Hag; [assumption | simpl; apply Pos.eqb_refl | intro Heq; simpl in Hnc; rewrite Eg in Hnc; simpl in Hnc; rewrite Heq, Pos.eqb_refl in Hnc; discriminate].
  - simpl in Hev |- *; inv Hev; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ =>
      inv Hl; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHc; [exact Hna | exact Hnc | exact Hag | eassumption] | eassumption] end.
  - simpl in Hev |- *; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    econstructor; [apply IHc; [exact Hna | exact Hnc | exact Hag | eassumption]
      | rewrite !to_clight_expr_typeof, subst_clight_temp_expr_typeof in *; eassumption].
  - simpl in Hev |- *; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    apply andb_true_iff in Hna as [Hna1 Hna2].
    simpl in Hnc; apply orb_false_iff in Hnc as [Hnc1 Hnc2].
    econstructor;
      [ apply IHc1; [exact Hna1 | exact Hnc1 | intros id Hid Hne; apply Hag; [simpl; rewrite Hid; reflexivity | exact Hne] | eassumption]
      | apply IHc2; [exact Hna2 | exact Hnc2 | intros id Hid Hne; apply Hag; [simpl; rewrite Hid, orb_true_r; reflexivity | exact Hne] | eassumption]
      | rewrite !to_clight_expr_typeof, !subst_clight_temp_expr_typeof in *; eassumption ].
  - simpl in Hev |- *; inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    econstructor; [apply IHc; [exact Hna | exact Hnc | exact Hag | eassumption]
      | rewrite !to_clight_expr_typeof, subst_clight_temp_expr_typeof in *; eassumption].
  - simpl in Hev |- *; inv Hev; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _ |- _ =>
      inv Hl;
      [ eapply Clight.eval_Elvalue;
        [ eapply Clight.eval_Efield_struct;
          [ apply IHc; [exact Hna | exact Hnc | exact Hag | eassumption]
          | rewrite !to_clight_expr_typeof, subst_clight_temp_expr_typeof in *; eassumption
          | eassumption | eassumption ]
        | eassumption ]
      | eapply Clight.eval_Elvalue;
        [ eapply Clight.eval_Efield_union;
          [ apply IHc; [exact Hna | exact Hnc | exact Hag | eassumption]
          | rewrite !to_clight_expr_typeof, subst_clight_temp_expr_typeof in *; eassumption
          | eassumption | eassumption ]
        | eassumption ] ] end.
Qed.

Lemma try_ptr_field_predec_seq_sound : forall fe ge e after P a b,
  cenv_no_bitfields (Clight.genv_cenv ge) ->
  ptr_var_no_self_alias ge e ->
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (try_ptr_field_predec_seq after a b) (KSSeq a b) P.
Proof.
  intros fe ge e after P a b Hnb Hnsa Hna.
  unfold try_ptr_field_predec_seq.
  destruct a as [| |t rhs| | | | | | | | | | | | |]; try apply clight_te_sim_id.
  destruct b as [| | | | | |b1 b2| | | | | | | | |]; try apply clight_te_sim_id.
  destruct b1 as [|lv r1| | | | | | | | | | | | | |]; try apply clight_te_sim_id.
  destruct r1 as [| | | | |t' t'ty| | | | | | | |]; try apply clight_te_sim_id.
  destruct t'ty as [|[] sg' [|]| | | | | | |]; try apply clight_te_sim_id.
  destruct (match_ptr_field_i32_lv lv) as [[[[p cid] f] sg]|] eqn:Hlv; [|apply clight_te_sim_id].
  apply match_ptr_field_i32_lv_eq in Hlv; subst lv.
  set (lv := KEField (KEDeref (KEVar p (BTpointer (BTstruct cid false) false)) (BTstruct cid false)) f (BTint BI32 sg false)).
  cbv zeta.
  destruct b2 as [| | | | | |b2a rest|c bt bf| | | | | | | |]; try apply clight_te_sim_id.
  - destruct b2a as [| | | | | | |c bt bf| | | | | | | |]; try apply clight_te_sim_id.
    destruct (Z.gtb t 0 && Z.gtb p 0 &&
              Pos.eqb (pos_of_z t) (pos_of_z t') &&
              bsignedness_eqb sg sg' &&
              btype_eqb (clight_typeof rhs) (BTint BI32 sg false) &&
              clight_expr_no_addrof c &&
              negb (sc_expr_reads_id (pos_of_z t) rhs) &&
              negb (sc_expr_reads_id (pos_of_z t) (subst_clight_temp_expr t lv c)) &&
              negb (sc_stmt_reads_id (pos_of_z t) bt) &&
              negb (sc_stmt_reads_id (pos_of_z t) bf) &&
              negb (sc_stmt_reads_id (pos_of_z t) rest) &&
              negb (after (pos_of_z t))) eqn:Eg; [|apply clight_te_sim_id].
    repeat rewrite andb_true_iff in Eg.
    destruct Eg as [[[[[[[[[[[_ _] Htt'] Hsg] Hrty] Hnoa] Hnrhs] Hnc'] Hnbt] Hnbf] Hnrest] Hnat].
    apply Pos.eqb_eq in Htt'.
    assert (Hsg_eq : sg' = sg) by (destruct sg, sg'; simpl in Hsg; try discriminate; reflexivity); subst sg'; clear Hsg.
    apply btype_eqb_eq in Hrty; apply negb_true_iff in Hnrhs; apply negb_true_iff in Hnc';
      apply negb_true_iff in Hnbt; apply negb_true_iff in Hnbf; apply negb_true_iff in Hnrest; apply negb_true_iff in Hnat;
      intros le1 le2 m tr le1' m' out Hx Hag;
      simpl in Hx; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end];
      lazymatch goal with
      | Ha : ClightBigstep.exec_stmt fe ge e le1 m (Clight.Sassign _ _) ?ta ?le1a ?m1 ClightBigstep.Out_normal,
        Hs : ClightBigstep.exec_stmt fe ge e ?le1a ?m1 (Clight.Ssequence _ _) ?ts le1' m' out |- _ =>
        destruct (exec_assign_ptr_field_i32_det fe ge e le1 m ta le1a m1 ClightBigstep.Out_normal p cid f _ rhs Hnb Hnsa Hrty Ha)
          as [-> [-> [_ [iv [Hrhs [Hset_asgn Hdet]]]]]];
        set (le2s := Maps.PTree.set (pos_of_z t) (Vint iv) le2);
        assert (Hrhs2 : Clight.eval_expr ge e le2 m (to_clight_expr rhs) (Vint iv))
          by (eapply (proj1 (eval_expr_te_agree ge e m le1 le2));
              [exact Hrhs | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
        assert (Hasgn2 : ClightBigstep.exec_stmt fe ge e le2s m
                           (to_clight_stmt (KSAssign lv (KETemp t' (BTint BI32 _ false))))
                           E0 le2s m1 ClightBigstep.Out_normal)
          by (apply Hset_asgn; [reflexivity | unfold le2s; rewrite <- Htt', Maps.PTree.gss; reflexivity]);
        assert (Hget_t : Maps.PTree.get (pos_of_z t) le2s = Some (Vint iv))
          by (unfold le2s; rewrite Maps.PTree.gss; reflexivity);
        assert (Hag_c : forall id, sc_expr_reads_id id c = true -> id <> pos_of_z t ->
                          Maps.PTree.get id le2s = Maps.PTree.get id le1)
          by (intros id Hid Hne; unfold le2s; rewrite Maps.PTree.gso;
              [symmetry; apply Hag; left; simpl; rewrite (subst_clight_temp_expr_reads_other t lv c id Hne Hid), !orb_true_r; reflexivity
              |exact Hne]);
        assert (Hsq2 : exists le2',
                  ClightBigstep.exec_stmt fe ge e le2s m1 (to_clight_stmt (KSSeq (KSIf c bt bf) rest)) ts le2' m' out /\
                  te_agree_on P le1' le2');
        [ inv Hs;
          [ lazymatch goal with
            | Hi : ClightBigstep.exec_stmt fe ge e le1 m1 (Clight.Sifthenelse _ _ _) ?ti ?le1b ?m2 ClightBigstep.Out_normal,
              Hr : ClightBigstep.exec_stmt fe ge e ?le1b ?m2 (to_clight_stmt rest) ?trr le1' m' out |- _ =>
              inv Hi;
              lazymatch goal with Hec : Clight.eval_expr _ _ le1 m1 (to_clight_expr (subst_clight_temp_expr t lv c)) ?vc,
                                  Hbv : Cop.bool_val ?vc _ m1 = Some ?b0,
                                  Hbr : ClightBigstep.exec_stmt _ _ _ le1 m1 (if ?b0 then _ else _) ?ti _ _ _ |- _ =>
                set (br := if b0 then bt else bf);
                assert (Hnbr : sc_stmt_reads_id (pos_of_z t) br = false) by (unfold br; destruct b0; assumption);
                assert (Hbr_ag : te_agree_on (fun id => sc_stmt_reads_id id br = true \/ sc_stmt_reads_id id rest = true \/ P id) le1 le2s)
                  by (intros id Hid; unfold le2s; rewrite Maps.PTree.gso;
                      [apply Hag; destruct Hid as [H1|[H2|Hp]];
                        [left; simpl; unfold br in H1; destruct b0; rewrite H1, !orb_true_r; reflexivity
                        |left; simpl; rewrite H2, !orb_true_r; reflexivity | right; exact Hp]
                      |intro Heq; subst; destruct Hid as [H1|[H2|Hp]]; [congruence | congruence | exact (Hna _ Hnat Hp)]]);
                destruct (exec_stmt_te_agree fe ge e br le1 le2s m1 ti le1b m2 ClightBigstep.Out_normal
                            (match b0 as x return (ClightBigstep.exec_stmt fe ge e le1 m1 (if x then to_clight_stmt bt else to_clight_stmt bf) ti le1b m2 ClightBigstep.Out_normal -> ClightBigstep.exec_stmt fe ge e le1 m1 (to_clight_stmt (if x then bt else bf)) ti le1b m2 ClightBigstep.Out_normal) with true => fun h => h | false => fun h => h end Hbr)
                            (fun id => sc_stmt_reads_id id br = true \/ sc_stmt_reads_id id rest = true \/ P id)
                            (fun _ H => or_introl H) Hbr_ag) as [le2b [Hbr2 Hagb]];
                destruct (exec_stmt_te_agree fe ge e rest le1b le2b m2 trr le1' m' out Hr
                            (fun id => sc_stmt_reads_id id rest = true \/ P id)
                            (fun _ H => or_introl H) (te_agree_on_mono _ _ _ _ (fun _ H => or_intror H) Hagb)) as [le2' [Hrt2 Hag2]];
                exists le2'; split; [|eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp];
                simpl; eapply ClightBigstep.exec_Sseq_1;
                  [eapply ClightBigstep.exec_Sifthenelse with (b := b0);
                    [eapply (subst_clight_temp_expr_eval_pure ge e m1 le2s le1 t lv (Vint iv) Hget_t (Hdet le1) (fun _ => eq_refl) c Hnoa Hnc' Hag_c); exact Hec
                    |rewrite to_clight_expr_typeof, subst_clight_temp_expr_typeof in Hbv; rewrite to_clight_expr_typeof; exact Hbv
                    |destruct b0; exact Hbr2]
                  |exact Hrt2] end end
          | lazymatch goal with
            | Hi : ClightBigstep.exec_stmt fe ge e le1 m1 (Clight.Sifthenelse _ _ _) ?ti le1' m' out,
              Hnn : out <> ClightBigstep.Out_normal |- _ =>
              inv Hi;
              lazymatch goal with Hec : Clight.eval_expr _ _ le1 m1 (to_clight_expr (subst_clight_temp_expr t lv c)) ?vc,
                                  Hbv : Cop.bool_val ?vc _ m1 = Some ?b0,
                                  Hbr : ClightBigstep.exec_stmt _ _ _ le1 m1 (if ?b0 then _ else _) ?ti le1' m' out |- _ =>
                set (br := if b0 then bt else bf);
                assert (Hnbr : sc_stmt_reads_id (pos_of_z t) br = false) by (unfold br; destruct b0; assumption);
                assert (Hbr_ag : te_agree_on (fun id => sc_stmt_reads_id id br = true \/ P id) le1 le2s)
                  by (intros id Hid; unfold le2s; rewrite Maps.PTree.gso;
                      [apply Hag; destruct Hid as [H1|Hp]; [left; simpl; unfold br in H1; destruct b0; rewrite H1, !orb_true_r; reflexivity | right; exact Hp]
                      |intro Heq; subst; destruct Hid as [H1|Hp]; [congruence | exact (Hna _ Hnat Hp)]]);
                destruct (exec_stmt_te_agree fe ge e br le1 le2s m1 ti le1' m' out
                            (match b0 as x return (ClightBigstep.exec_stmt fe ge e le1 m1 (if x then to_clight_stmt bt else to_clight_stmt bf) ti le1' m' out -> ClightBigstep.exec_stmt fe ge e le1 m1 (to_clight_stmt (if x then bt else bf)) ti le1' m' out) with true => fun h => h | false => fun h => h end Hbr)
                            (fun id => sc_stmt_reads_id id br = true \/ P id)
                            (fun _ H => or_introl H) Hbr_ag) as [le2' [Hbr2 Hag2]];
                exists le2'; split; [|eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp];
                simpl; eapply ClightBigstep.exec_Sseq_2;
                  [eapply ClightBigstep.exec_Sifthenelse with (b := b0);
                    [eapply (subst_clight_temp_expr_eval_pure ge e m1 le2s le1 t lv (Vint iv) Hget_t (Hdet le1) (fun _ => eq_refl) c Hnoa Hnc' Hag_c); exact Hec
                    |rewrite to_clight_expr_typeof, subst_clight_temp_expr_typeof in Hbv; rewrite to_clight_expr_typeof; exact Hbv
                    |destruct b0; exact Hbr2]
                  |exact Hnn] end end ]
        | destruct Hsq2 as [le2' [Hsq2 Hag2]]; exists le2'; split; [|exact Hag2];
          cbn [to_clight_stmt]; rewrite !E0_left; rewrite <- (E0_left ts);
          eapply ClightBigstep.exec_Sseq_1;
            [eapply ClightBigstep.exec_Sset; exact Hrhs2
            |rewrite <- (E0_left ts); eapply ClightBigstep.exec_Sseq_1; [exact Hasgn2 | exact Hsq2]] ] end.
  - destruct (Z.gtb t 0 && Z.gtb p 0 &&
              Pos.eqb (pos_of_z t) (pos_of_z t') &&
              bsignedness_eqb sg sg' &&
              btype_eqb (clight_typeof rhs) (BTint BI32 sg false) &&
              clight_expr_no_addrof c &&
              negb (sc_expr_reads_id (pos_of_z t) rhs) &&
              negb (sc_expr_reads_id (pos_of_z t) (subst_clight_temp_expr t lv c)) &&
              negb (sc_stmt_reads_id (pos_of_z t) bt) &&
              negb (sc_stmt_reads_id (pos_of_z t) bf) &&
              true &&
              negb (after (pos_of_z t))) eqn:Eg; [|apply clight_te_sim_id].
    repeat rewrite andb_true_iff in Eg.
    destruct Eg as [[[[[[[[[[[_ _] Htt'] Hsg] Hrty] Hnoa] Hnrhs] Hnc'] Hnbt] Hnbf] _] Hnat].
    apply Pos.eqb_eq in Htt'.
    assert (Hsg_eq : sg' = sg) by (destruct sg, sg'; simpl in Hsg; try discriminate; reflexivity); subst sg'; clear Hsg.
    apply btype_eqb_eq in Hrty; apply negb_true_iff in Hnrhs; apply negb_true_iff in Hnc';
      apply negb_true_iff in Hnbt; apply negb_true_iff in Hnbf; apply negb_true_iff in Hnat;
      intros le1 le2 m tr le1' m' out Hx Hag;
      simpl in Hx; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end];
      lazymatch goal with
      | Ha : ClightBigstep.exec_stmt fe ge e le1 m (Clight.Sassign _ _) ?ta ?le1a ?m1 ClightBigstep.Out_normal,
        Hi : ClightBigstep.exec_stmt fe ge e ?le1a ?m1 (Clight.Sifthenelse _ _ _) ?ti le1' m' out |- _ =>
        destruct (exec_assign_ptr_field_i32_det fe ge e le1 m ta le1a m1 ClightBigstep.Out_normal p cid f _ rhs Hnb Hnsa Hrty Ha)
          as [-> [-> [_ [iv [Hrhs [Hset_asgn Hdet]]]]]];
        set (le2s := Maps.PTree.set (pos_of_z t) (Vint iv) le2);
        assert (Hrhs2 : Clight.eval_expr ge e le2 m (to_clight_expr rhs) (Vint iv))
          by (eapply (proj1 (eval_expr_te_agree ge e m le1 le2));
              [exact Hrhs | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
        assert (Hasgn2 : ClightBigstep.exec_stmt fe ge e le2s m
                           (to_clight_stmt (KSAssign lv (KETemp t' (BTint BI32 _ false))))
                           E0 le2s m1 ClightBigstep.Out_normal)
          by (apply Hset_asgn; [reflexivity | unfold le2s; rewrite <- Htt', Maps.PTree.gss; reflexivity]);
        assert (Hget_t : Maps.PTree.get (pos_of_z t) le2s = Some (Vint iv))
          by (unfold le2s; rewrite Maps.PTree.gss; reflexivity);
        assert (Hag_c : forall id, sc_expr_reads_id id c = true -> id <> pos_of_z t ->
                          Maps.PTree.get id le2s = Maps.PTree.get id le1)
          by (intros id Hid Hne; unfold le2s; rewrite Maps.PTree.gso;
              [symmetry; apply Hag; left; simpl; rewrite (subst_clight_temp_expr_reads_other t lv c id Hne Hid), !orb_true_r; reflexivity
              |exact Hne]);
        inv Hi;
        lazymatch goal with Hec : Clight.eval_expr _ _ le1 m1 (to_clight_expr (subst_clight_temp_expr t lv c)) ?vc,
                            Hbv : Cop.bool_val ?vc _ m1 = Some ?b0,
                            Hbr : ClightBigstep.exec_stmt _ _ _ le1 m1 (if ?b0 then _ else _) ?ti le1' m' out |- _ =>
          set (br := if b0 then bt else bf);
          assert (Hnbr : sc_stmt_reads_id (pos_of_z t) br = false) by (unfold br; destruct b0; assumption);
          assert (Hbr_ag : te_agree_on (fun id => sc_stmt_reads_id id br = true \/ P id) le1 le2s)
            by (intros id Hid; unfold le2s; rewrite Maps.PTree.gso;
                [apply Hag; destruct Hid as [H1|Hp]; [left; simpl; unfold br in H1; destruct b0; rewrite H1, !orb_true_r; reflexivity | right; exact Hp]
                |intro Heq; subst; destruct Hid as [H1|Hp]; [congruence | exact (Hna _ Hnat Hp)]]);
          destruct (exec_stmt_te_agree fe ge e br le1 le2s m1 ti le1' m' out
                      (match b0 as x return (ClightBigstep.exec_stmt fe ge e le1 m1 (if x then to_clight_stmt bt else to_clight_stmt bf) ti le1' m' out -> ClightBigstep.exec_stmt fe ge e le1 m1 (to_clight_stmt (if x then bt else bf)) ti le1' m' out) with true => fun h => h | false => fun h => h end Hbr)
                      (fun id => sc_stmt_reads_id id br = true \/ P id)
                      (fun _ H => or_introl H) Hbr_ag) as [le2' [Hbr2 Hag2]];
          exists le2'; split; [|eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp];
          cbn [to_clight_stmt]; rewrite !E0_left; rewrite <- (E0_left ti);
          eapply ClightBigstep.exec_Sseq_1;
            [eapply ClightBigstep.exec_Sset; exact Hrhs2
            |rewrite <- (E0_left ti); eapply ClightBigstep.exec_Sseq_1;
              [exact Hasgn2
              |eapply ClightBigstep.exec_Sifthenelse with (b := b0);
                [eapply (subst_clight_temp_expr_eval_pure ge e m1 le2s le1 t lv (Vint iv) Hget_t (Hdet le1) (fun _ => eq_refl) c Hnoa Hnc' Hag_c); exact Hec
                |rewrite to_clight_expr_typeof, subst_clight_temp_expr_typeof in Hbv; rewrite to_clight_expr_typeof; exact Hbv
                |destruct b0; exact Hbr2]]] end end.
Qed.

Lemma norm_tierc6_ptr_field_predec_aux_sound : forall fe ge e s after P,
  cenv_no_bitfields (Clight.genv_cenv ge) ->
  ptr_var_no_self_alias ge e ->
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierc6_ptr_field_predec_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hnb Hnsa Hna;
    cbn [norm_tierc6_ptr_field_predec_aux]; try apply clight_te_sim_id.
  - cbv zeta.
    eapply clight_te_sim_trans; [apply try_ptr_field_predec_seq_sound; assumption|].
    apply clight_te_sim_seq.
    + apply IHs1; [exact Hnb | exact Hnsa | intros id Hf [Hr|Hp]; apply orb_false_iff in Hf as [Hb Ha]; [congruence | exact (Hna id Ha Hp)]].
    + apply IHs2; assumption.
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; assumption.
  - cbv zeta.
    set (b0 := norm_tierc6_ptr_field_predec_aux after s1);
    set (i0 := norm_tierc6_ptr_field_predec_aux after s2);
    set (la0 := fun id : ident => sc_stmt_reads_id id b0 || sc_stmt_reads_id id i0 || after id);
    set (b1 := norm_tierc6_ptr_field_predec_aux la0 s1);
    set (i1 := norm_tierc6_ptr_field_predec_aux la0 s2);
    destruct (clight_stmt_eqb b1 b0 && clight_stmt_eqb i1 i0) eqn:Efp.
    + apply andb_true_iff in Efp as [Eb Ei]; apply clight_stmt_eqb_eq in Eb; apply clight_stmt_eqb_eq in Ei.
      assert (Hna_la0 : forall id, la0 id = false -> ~ (sc_stmt_reads_id id b1 = true \/ sc_stmt_reads_id id i1 = true \/ P id))
        by (intros id Hf [H1|[H2|Hp]]; unfold la0 in Hf; apply orb_false_iff in Hf as [H12 Ha]; apply orb_false_iff in H12 as [Hb0 Hi0];
            [rewrite Eb in H1; congruence | rewrite Ei in H2; congruence | exact (Hna id Ha Hp)]).
      apply clight_te_sim_loop; [apply IHs1 | apply IHs2]; assumption.
    + set (la := fun id : ident => sc_stmt_reads_id id s1 || sc_stmt_reads_id id s2 || after id);
      assert (Hna_la : forall id, la id = false -> ~ (sc_stmt_reads_id id (norm_tierc6_ptr_field_predec_aux la s1) = true \/ sc_stmt_reads_id id (norm_tierc6_ptr_field_predec_aux la s2) = true \/ P id))
        by (intros id Hf [H1|[H2|Hp]]; unfold la in Hf; apply orb_false_iff in Hf as [H12 Ha]; apply orb_false_iff in H12 as [Hs1 Hs2];
            [pose proof (norm_tierc6_ptr_field_predec_reads_sub s1 la id H1); congruence
            |pose proof (norm_tierc6_ptr_field_predec_reads_sub s2 la id H2); congruence
            |exact (Hna id Ha Hp)]);
      apply clight_te_sim_loop; [apply IHs1 | apply IHs2]; assumption.
  - set (la := fun id : ident => sc_cases_reads_id id cases || after id);
    set (Psw := fun id : ident => sc_cases_reads_id id ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc6_ptr_field_predec_aux la b) :: go tl end) cases) = true \/ P id);
    assert (Hna_la : forall id, la id = false -> ~ Psw id)
      by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hcs Ha];
          [pose proof (sc_cases_reads_id_map_sub _ cases id (fun b => norm_tierc6_ptr_field_predec_reads_sub b la id) Hr); congruence | exact (Hna id Ha Hp)]);
    eapply clight_te_sim_switch; fold Psw; clearbody Psw la;
    lazymatch goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca Hnb Hnsa Hna_la; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; split; [apply Hb; assumption | apply IHc; exact Htl] end.
  - intros le1 le2 m tr le1' m' out Hx Hag; simpl in Hx; inv Hx.
Qed.

Lemma norm_tierc6_ptr_field_predec_clight_sound : forall fe ge e s le m tr le' m' out,
  cenv_no_bitfields (Clight.genv_cenv ge) ->
  ptr_var_no_self_alias ge e ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc6_ptr_field_predec_clight s)) tr le' m' out ->
  exists le0,
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hnb Hnsa Hx.
  destruct (norm_tierc6_ptr_field_predec_aux_sound fe ge e s (fun _ => false) (fun _ => False) Hnb Hnsa (fun _ _ H => H)
              le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le0 [H0 _]].
  exists le0; exact H0.
Qed.

(* ========================================================================= *)
(* 3. Clight extended assign-use temp->var rewrite (unconditional)           *)
(*    ASGN(v = t); ASGN(lhs(t) = rhs(t)) -> ASGN(v = t); ASGN(lhs(v)=rhs(v)) *)
(*    ASGN(v = t); CALL(ret = fn(args(t))) -> ASGN(v=t); CALL(ret=fn(args(v)))*)
(* ========================================================================= *)

Fixpoint subst_clight_temp_to_var_deep (tid vid : Z) (ty : btype) (e : clight_expr) : clight_expr :=
  match e with
  | KETemp id' ty' =>
      if Pos.eqb (pos_of_z id') (pos_of_z tid) && btype_eqb ty' ty then KEVar vid ty else e
  | KEDeref a t0 => KEDeref (subst_clight_temp_to_var_deep tid vid ty a) t0
  | KEUnop op a t0 => KEUnop op (subst_clight_temp_to_var_deep tid vid ty a) t0
  | KEBinop op a b t0 =>
      KEBinop op (subst_clight_temp_to_var_deep tid vid ty a) (subst_clight_temp_to_var_deep tid vid ty b) t0
  | KECast a t0 => KECast (subst_clight_temp_to_var_deep tid vid ty a) t0
  | KEField a f t0 => KEField (subst_clight_temp_to_var_deep tid vid ty a) f t0
  | other => other
  end.

Definition is_ext_assign_lhs (e : clight_expr) : bool :=
  match e with
  | KEVar _ _ | KEDeref _ _ | KEField _ _ _ => clight_expr_no_addrof e
  | _ => false
  end.

Definition rewrite_assign_use_ext_clight (s1 s2 : clight_stmt) : clight_stmt :=
  match s1 with
  | KSAssign (KEVar vid ty) (KETemp tid ty1) =>
      if is_store_load_exact_c3 ty && btype_eqb ty ty1 then
        match s2 with
        | KSAssign lhs rhs =>
            if is_ext_assign_lhs lhs && clight_expr_no_addrof rhs then
              KSSeq s1 (KSAssign (subst_clight_temp_to_var_deep tid vid ty lhs)
                                 (subst_clight_temp_to_var_deep tid vid ty rhs))
            else KSSeq s1 s2
        | KSSeq (KSAssign lhs rhs) rest =>
            if is_ext_assign_lhs lhs && clight_expr_no_addrof rhs then
              KSSeq s1 (KSSeq (KSAssign (subst_clight_temp_to_var_deep tid vid ty lhs)
                                        (subst_clight_temp_to_var_deep tid vid ty rhs)) rest)
            else KSSeq s1 s2
        | KSCall ret fn args =>
            if forallb clight_expr_no_addrof args then
              KSSeq s1 (KSCall ret fn (map (subst_clight_temp_to_var_deep tid vid ty) args))
            else KSSeq s1 s2
        | KSSeq (KSCall ret fn args) rest =>
            if forallb clight_expr_no_addrof args then
              KSSeq s1 (KSSeq (KSCall ret fn (map (subst_clight_temp_to_var_deep tid vid ty) args)) rest)
            else KSSeq s1 s2
        | _ => KSSeq s1 s2
        end
      else KSSeq s1 s2
  | _ => KSSeq s1 s2
  end.

Fixpoint norm_tierc7_assign_use_ext_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b => rewrite_assign_use_ext_clight (norm_tierc7_assign_use_ext_clight a) (norm_tierc7_assign_use_ext_clight b)
  | KSIf c bt bf => KSIf c (norm_tierc7_assign_use_ext_clight bt) (norm_tierc7_assign_use_ext_clight bf)
  | KSLoop b i => KSLoop (norm_tierc7_assign_use_ext_clight b) (norm_tierc7_assign_use_ext_clight i)
  | KSSwitch c cs =>
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc7_assign_use_ext_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc7_assign_use_ext_clight b)
  | other => other
  end.

Lemma subst_clight_temp_to_var_deep_typeof : forall tid vid ty e,
  clight_typeof (subst_clight_temp_to_var_deep tid vid ty e) = clight_typeof e.
Proof.
  intros tid vid ty; induction e; simpl; try reflexivity.
  destruct (Pos.eqb (pos_of_z tid0) (pos_of_z tid) && btype_eqb ty0 ty) eqn:Eg; [|reflexivity].
  apply andb_true_iff in Eg as [_ Ht]; apply btype_eqb_eq in Ht; symmetry; exact Ht.
Qed.

Lemma subst_clight_temp_to_var_deep_eval : forall ge e le m tid vid ty v loc ofs,
  Maps.PTree.get (pos_of_z tid) le = Some v ->
  Clight.eval_lvalue ge e le m (Clight.Evar (pos_of_z vid) (to_ctype ty)) loc ofs Ctypes.Full ->
  (forall v2, Clight.deref_loc (to_ctype ty) m loc ofs Ctypes.Full v2 -> v2 = v) ->
  forall ex,
    clight_expr_no_addrof ex = true ->
    forall vx,
      Clight.eval_expr ge e le m (to_clight_expr (subst_clight_temp_to_var_deep tid vid ty ex)) vx ->
      Clight.eval_expr ge e le m (to_clight_expr ex) vx.
Proof.
  intros ge e le m tid vid ty v loc ofs Hget Hlv0 Hdr ex.
  induction ex; intros Hna vx Hev; simpl in Hna, Hev |- *; try discriminate; try exact Hev.
  - lazymatch goal with |- context [Clight.Etempvar (pos_of_z ?z0) (to_ctype ?ty0)] =>
      destruct (Pos.eqb (pos_of_z z0) (pos_of_z tid) && btype_eqb ty0 ty) eqn:Eg end; [|exact Hev].
    apply andb_true_iff in Eg as [Ht Hty]; apply Pos.eqb_eq in Ht; apply btype_eqb_eq in Hty; subst.
    simpl in Hev; inv Hev.
    lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Evar _ _) ?l2 ?o2 ?bf2,
                        Hd : Clight.deref_loc _ _ ?l2 ?o2 ?bf2 vx |- _ =>
      assert (Heq : l2 = loc /\ o2 = ofs /\ bf2 = Ctypes.Full) by (inv Hl; inv Hlv0; repeat split; congruence);
      destruct Heq as [-> [-> ->]]; rewrite (Hdr vx Hd); apply Clight.eval_Etempvar; rewrite Ht; exact Hget end.
  - inv Hev; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ =>
      inv Hl; eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHex; [exact Hna | eassumption] | eassumption] end.
  - inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    econstructor; [apply IHex; [exact Hna | eassumption]
      | rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_deep_typeof in *; eassumption].
  - inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    apply andb_true_iff in Hna as [Hna1 Hna2].
    econstructor; [apply IHex1; [exact Hna1 | eassumption] | apply IHex2; [exact Hna2 | eassumption]
      | rewrite !to_clight_expr_typeof, !subst_clight_temp_to_var_deep_typeof in *; eassumption].
  - inv Hev; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    econstructor; [apply IHex; [exact Hna | eassumption]
      | rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_deep_typeof in *; eassumption].
  - inv Hev; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _ |- _ =>
      inv Hl;
      [ eapply Clight.eval_Elvalue;
        [ eapply Clight.eval_Efield_struct;
          [apply IHex; [exact Hna | eassumption]
          | rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_deep_typeof in *; eassumption
          | eassumption | eassumption]
        | eassumption]
      | eapply Clight.eval_Elvalue;
        [ eapply Clight.eval_Efield_union;
          [apply IHex; [exact Hna | eassumption]
          | rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_deep_typeof in *; eassumption
          | eassumption | eassumption]
        | eassumption]] end.
Qed.

Lemma subst_clight_temp_to_var_deep_lval : forall ge e le m tid vid ty v loc ofs lhs l2 o2 bf2,
  Maps.PTree.get (pos_of_z tid) le = Some v ->
  Clight.eval_lvalue ge e le m (Clight.Evar (pos_of_z vid) (to_ctype ty)) loc ofs Ctypes.Full ->
  (forall v2, Clight.deref_loc (to_ctype ty) m loc ofs Ctypes.Full v2 -> v2 = v) ->
  is_ext_assign_lhs lhs = true ->
  Clight.eval_lvalue ge e le m (to_clight_expr (subst_clight_temp_to_var_deep tid vid ty lhs)) l2 o2 bf2 ->
  Clight.eval_lvalue ge e le m (to_clight_expr lhs) l2 o2 bf2.
Proof.
  intros ge e le m tid vid ty v loc ofs lhs l2 o2 bf2 Hget Hlv0 Hdr Hlhs Hlv.
  destruct lhs; simpl in Hlhs; try discriminate; simpl in Hlv |- *.
  - exact Hlv.
  - inv Hlv; eapply Clight.eval_Ederef;
      eapply (subst_clight_temp_to_var_deep_eval ge e le m tid vid ty v loc ofs Hget Hlv0 Hdr); [exact Hlhs | eassumption].
  - inv Hlv;
      [ eapply Clight.eval_Efield_struct;
        [ eapply (subst_clight_temp_to_var_deep_eval ge e le m tid vid ty v loc ofs Hget Hlv0 Hdr); [exact Hlhs | eassumption]
        | rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_deep_typeof in *; eassumption
        | eassumption | eassumption ]
      | eapply Clight.eval_Efield_union;
        [ eapply (subst_clight_temp_to_var_deep_eval ge e le m tid vid ty v loc ofs Hget Hlv0 Hdr); [exact Hlhs | eassumption]
        | rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_deep_typeof in *; eassumption
        | eassumption | eassumption ] ].
Qed.

Lemma subst_clight_temp_to_var_deep_exprlist : forall ge e le m tid vid ty v loc ofs args tys vs,
  Maps.PTree.get (pos_of_z tid) le = Some v ->
  Clight.eval_lvalue ge e le m (Clight.Evar (pos_of_z vid) (to_ctype ty)) loc ofs Ctypes.Full ->
  (forall v2, Clight.deref_loc (to_ctype ty) m loc ofs Ctypes.Full v2 -> v2 = v) ->
  forallb clight_expr_no_addrof args = true ->
  Clight.eval_exprlist ge e le m (map to_clight_expr (map (subst_clight_temp_to_var_deep tid vid ty) args)) tys vs ->
  Clight.eval_exprlist ge e le m (map to_clight_expr args) tys vs.
Proof.
  intros ge e le m tid vid ty v loc ofs args; induction args as [|a tl IH];
    intros tys vs Hget Hlv0 Hdr Hall Hel; simpl in Hall, Hel |- *; inv Hel; [constructor|].
  apply andb_true_iff in Hall as [Ha Htl].
  econstructor;
    [ eapply (subst_clight_temp_to_var_deep_eval ge e le m tid vid ty v loc ofs Hget Hlv0 Hdr); [exact Ha | eassumption]
    | rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_deep_typeof in *; eassumption
    | eapply IH; eassumption ].
Qed.

Lemma assign_use_ext_assign_step : forall fe ge e vid ty tid lhs rhs le m tr le' m' out,
  is_store_load_exact_c3 ty = true ->
  is_ext_assign_lhs lhs = true ->
  clight_expr_no_addrof rhs = true ->
  ClightBigstep.exec_stmt fe ge e le m
    (to_clight_stmt (KSSeq (KSAssign (KEVar vid ty) (KETemp tid ty))
      (KSAssign (subst_clight_temp_to_var_deep tid vid ty lhs) (subst_clight_temp_to_var_deep tid vid ty rhs)))) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m
    (to_clight_stmt (KSSeq (KSAssign (KEVar vid ty) (KETemp tid ty)) (KSAssign lhs rhs))) tr le' m' out.
Proof.
  intros fe ge e vid ty tid lhs rhs le m tr le' m' out Hex Hlhs Hrhs Hx.
  simpl in Hx |- *; inv Hx;
    [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
  lazymatch goal with
  | Ha1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) _ ?le1 ?m1 ClightBigstep.Out_normal,
    Ha2 : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Sassign _ _) _ le' m' out |- _ =>
    inv Ha1; inv Ha2;
    lazymatch goal with
    | Hlv0 : Clight.eval_lvalue _ _ ?le0 m (Clight.Evar _ _) ?loc ?ofs ?bf0,
      Hrv0 : Clight.eval_expr _ _ ?le0 m (Clight.Etempvar _ _) ?v1,
      Hca0 : Cop.sem_cast ?v1 _ _ m = Some ?vc0,
      Has0 : Clight.assign_loc _ _ m ?loc ?ofs ?bf0 ?vc0 ?m1' |- _ =>
      inv Hrv0; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      assert (Hbf0 : bf0 = Ctypes.Full) by (inv Hlv0; reflexivity); subst bf0;
      assert (Hlv1 : Clight.eval_lvalue ge e le0 m1' (Clight.Evar (pos_of_z vid) (to_ctype ty)) loc ofs Ctypes.Full)
        by (inv Hlv0; [eapply Clight.eval_Evar_local | eapply Clight.eval_Evar_global]; eassumption);
      assert (Hdr1 : forall vx2, Clight.deref_loc (to_ctype ty) m1' loc ofs Ctypes.Full vx2 -> vx2 = v1)
        by (intros vx2 Hd2; eapply store_load_exact_c3_spec; [exact Hex | exact Hca0 | exact Has0 | exact Hd2]);
      eapply ClightBigstep.exec_Sseq_1;
      [ eapply ClightBigstep.exec_Sassign; [exact Hlv0 | apply Clight.eval_Etempvar; eassumption | exact Hca0 | exact Has0]
      | eapply ClightBigstep.exec_Sassign;
        [ eapply subst_clight_temp_to_var_deep_lval; [eassumption | exact Hlv1 | exact Hdr1 | exact Hlhs | eassumption]
        | eapply subst_clight_temp_to_var_deep_eval; [eassumption | exact Hlv1 | exact Hdr1 | exact Hrhs | eassumption]
        | rewrite !to_clight_expr_typeof, !subst_clight_temp_to_var_deep_typeof in *; eassumption
        | rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_deep_typeof in *; eassumption ] ] end end.
Qed.

Lemma assign_use_ext_call_step : forall fe ge e vid ty tid ret fn args le m tr le' m' out,
  is_store_load_exact_c3 ty = true ->
  forallb clight_expr_no_addrof args = true ->
  ClightBigstep.exec_stmt fe ge e le m
    (to_clight_stmt (KSSeq (KSAssign (KEVar vid ty) (KETemp tid ty))
      (KSCall ret fn (map (subst_clight_temp_to_var_deep tid vid ty) args)))) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m
    (to_clight_stmt (KSSeq (KSAssign (KEVar vid ty) (KETemp tid ty)) (KSCall ret fn args))) tr le' m' out.
Proof.
  intros fe ge e vid ty tid ret fn args le m tr le' m' out Hex Hargs Hx.
  simpl in Hx |- *; inv Hx;
    [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
  lazymatch goal with
  | Ha1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) _ ?le1 ?m1 ClightBigstep.Out_normal,
    Hc2 : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Scall _ _ _) _ le' m' out |- _ =>
    inv Ha1; inv Hc2;
    lazymatch goal with
    | Hlv0 : Clight.eval_lvalue _ _ ?le0 m (Clight.Evar _ _) ?loc ?ofs ?bf0,
      Hrv0 : Clight.eval_expr _ _ ?le0 m (Clight.Etempvar _ _) ?v1,
      Hca0 : Cop.sem_cast ?v1 _ _ m = Some ?vc0,
      Has0 : Clight.assign_loc _ _ m ?loc ?ofs ?bf0 ?vc0 ?m1' |- _ =>
      inv Hrv0; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
      assert (Hbf0 : bf0 = Ctypes.Full) by (inv Hlv0; reflexivity); subst bf0;
      assert (Hlv1 : Clight.eval_lvalue ge e le0 m1' (Clight.Evar (pos_of_z vid) (to_ctype ty)) loc ofs Ctypes.Full)
        by (inv Hlv0; [eapply Clight.eval_Evar_local | eapply Clight.eval_Evar_global]; eassumption);
      assert (Hdr1 : forall vx2, Clight.deref_loc (to_ctype ty) m1' loc ofs Ctypes.Full vx2 -> vx2 = v1)
        by (intros vx2 Hd2; eapply store_load_exact_c3_spec; [exact Hex | exact Hca0 | exact Has0 | exact Hd2]);
      eapply ClightBigstep.exec_Sseq_1;
      [ eapply ClightBigstep.exec_Sassign; [exact Hlv0 | apply Clight.eval_Etempvar; eassumption | exact Hca0 | exact Has0]
      | eapply ClightBigstep.exec_Scall;
        [ eassumption | eassumption
        | eapply subst_clight_temp_to_var_deep_exprlist; [eassumption | exact Hlv1 | exact Hdr1 | exact Hargs | eassumption]
        | eassumption | eassumption | eassumption ] ] end end.
Qed.

Lemma rewrite_assign_use_ext_clight_sound : forall fe ge e s1 s2 le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (rewrite_assign_use_ext_clight s1 s2)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq s1 s2)) tr le' m' out.
Proof.
  intros fe ge e s1 s2 le m tr le' m' out Hx; unfold rewrite_assign_use_ext_clight in Hx.
  destruct s1 as [|lv rv| | | | | | | | | | | | | |]; try exact Hx.
  destruct lv as [| | | |vid ty| | | | | | | | |]; try exact Hx.
  destruct rv as [| | | | |tid ty1| | | | | | | |]; try exact Hx.
  destruct (is_store_load_exact_c3 ty && btype_eqb ty ty1) eqn:Eg; [|exact Hx].
  apply andb_true_iff in Eg as [Hex Hty]; apply btype_eqb_eq in Hty; subst ty1.
  destruct s2 as [|lhs rhs| |ret fn args| | |s2a rest| | | | | | | | |]; try exact Hx.
  - destruct (is_ext_assign_lhs lhs && clight_expr_no_addrof rhs) eqn:Eok; [|exact Hx].
    apply andb_true_iff in Eok as [Hlhs Hrhs].
    exact (assign_use_ext_assign_step fe ge e vid ty tid lhs rhs le m tr le' m' out Hex Hlhs Hrhs Hx).
  - destruct (forallb clight_expr_no_addrof args) eqn:Eok; [|exact Hx].
    exact (assign_use_ext_call_step fe ge e vid ty tid ret fn args le m tr le' m' out Hex Eok Hx).
  - destruct s2a as [|lhs rhs| |ret fn args| | | | | | | | | | | |]; try exact Hx.
    + destruct (is_ext_assign_lhs lhs && clight_expr_no_addrof rhs) eqn:Eok; [|exact Hx].
      apply andb_true_iff in Eok as [Hlhs Hrhs].
      simpl in Hx |- *; inv Hx;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with
      | Ha1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) ?t1 ?le1 ?m1 ClightBigstep.Out_normal,
        Hsq : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Ssequence _ _) _ le' m' out |- _ =>
        assert (Ht1 : t1 = E0) by (inv Ha1; reflexivity); subst t1;
        inv Hsq;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end];
        lazymatch goal with
        | Ha2 : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Sassign _ _) ?t2 ?le2 ?m2 ClightBigstep.Out_normal,
          Hr : ClightBigstep.exec_stmt _ _ _ ?le2 ?m2 (to_clight_stmt rest) ?trr le' m' out |- _ =>
          assert (Ht2 : t2 = E0) by (inv Ha2; reflexivity); subst t2;
          assert (Hp : ClightBigstep.exec_stmt fe ge e le m
            (to_clight_stmt (KSSeq (KSAssign (KEVar vid ty) (KETemp tid ty))
              (KSAssign (subst_clight_temp_to_var_deep tid vid ty lhs) (subst_clight_temp_to_var_deep tid vid ty rhs))))
            (E0 ** E0) le2 m2 ClightBigstep.Out_normal)
            by (cbn [to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1; [exact Ha1 | exact Ha2]);
          pose proof (assign_use_ext_assign_step fe ge e vid ty tid lhs rhs le m (E0 ** E0) le2 m2 ClightBigstep.Out_normal Hex Hlhs Hrhs Hp) as Hst;
          simpl in Hst; inv Hst;
          [ lazymatch goal with Ha1' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) ?ta1' _ _ _,
                                Ha2' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) ?ta2' _ _ _ |- _ =>
              assert (Hta1' : ta1' = E0) by (inv Ha1'; reflexivity); subst ta1';
              assert (Hta2' : ta2' = E0) by (inv Ha2'; reflexivity); subst ta2';
              rewrite !E0_left; rewrite <- (E0_left trr);
              eapply ClightBigstep.exec_Sseq_1; [exact Ha1' | rewrite <- (E0_left trr); eapply ClightBigstep.exec_Sseq_1; [exact Ha2' | exact Hr]] end
          | lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end ] end end.
    + destruct (forallb clight_expr_no_addrof args) eqn:Eok; [|exact Hx].
      simpl in Hx |- *; inv Hx;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with
      | Ha1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) ?t1 ?le1 ?m1 ClightBigstep.Out_normal,
        Hsq : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Ssequence _ _) _ le' m' out |- _ =>
        assert (Ht1 : t1 = E0) by (inv Ha1; reflexivity); subst t1;
        inv Hsq;
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Scall _ _ _) _ _ _ _ |- _ => inv H; contradiction end];
        lazymatch goal with
        | Hc2 : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Scall _ _ _) ?tc ?le2 ?m2 ClightBigstep.Out_normal,
          Hr : ClightBigstep.exec_stmt _ _ _ ?le2 ?m2 (to_clight_stmt rest) ?trr le' m' out |- _ =>
          assert (Hp : ClightBigstep.exec_stmt fe ge e le m
            (to_clight_stmt (KSSeq (KSAssign (KEVar vid ty) (KETemp tid ty))
              (KSCall ret fn (map (subst_clight_temp_to_var_deep tid vid ty) args))))
            (E0 ** tc) le2 m2 ClightBigstep.Out_normal)
            by (cbn [to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1; [exact Ha1 | exact Hc2]);
          pose proof (assign_use_ext_call_step fe ge e vid ty tid ret fn args le m (E0 ** tc) le2 m2 ClightBigstep.Out_normal Hex Eok Hp) as Hst;
          simpl in Hst; inv Hst;
          [ lazymatch goal with Ha1' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) ?ta1' _ _ _,
                                Hc2' : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Scall _ _ _) ?tc' _ _ _ |- _ =>
              assert (Hta1' : ta1' = E0) by (inv Ha1'; reflexivity); subst ta1';
              eapply ClightBigstep.exec_Sseq_1; [exact Ha1' | eapply ClightBigstep.exec_Sseq_1; [exact Hc2' | exact Hr]] end
          | lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end ] end end.
Qed.

Lemma norm_tierc7_assign_use_ext_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc7_assign_use_ext_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc7_assign_use_ext_clight] in *; try exact Hx.
  - apply rewrite_assign_use_ext_clight_sound in Hx; simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 4. Clight redundant (u32)nonneg-s32-const cast strip on u32 assignment    *)
(*    ASGN(lv:u32 = (u32)I(k:s32)) -> ASGN(lv:u32 = I(k:s32)) (0<=k<=2^31-1) *)
(* ========================================================================= *)

Fixpoint norm_tierc7_assign_u32_cast_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv (KECast (KEConstInt k (BTint BI32 BSigned false)) (BTint BI32 BUnsigned false)) =>
      if btype_eqb (clight_typeof lv) (BTint BI32 BUnsigned false) &&
         Z.leb 0 k && Z.leb k 2147483647 then
        KSAssign lv (KEConstInt k (BTint BI32 BSigned false))
      else s
  | KSSeq a b => KSSeq (norm_tierc7_assign_u32_cast_clight a) (norm_tierc7_assign_u32_cast_clight b)
  | KSIf c bt bf => KSIf c (norm_tierc7_assign_u32_cast_clight bt) (norm_tierc7_assign_u32_cast_clight bf)
  | KSLoop b i => KSLoop (norm_tierc7_assign_u32_cast_clight b) (norm_tierc7_assign_u32_cast_clight i)
  | KSSwitch c cs =>
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc7_assign_u32_cast_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc7_assign_u32_cast_clight b)
  | other => other
  end.

Lemma norm_tierc7_assign_u32_cast_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc7_assign_u32_cast_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc7_assign_u32_cast_clight] in *; try exact Hx.
  - lazymatch goal with |- context [KSAssign ?lv ?rhs] =>
      destruct rhs as [| | | | | | | | | |a ct| | |]; try exact Hx;
      destruct a as [k kt| | | | | | | | | | | | |]; try exact Hx;
      destruct kt as [|[] [] [|]| | | | | | |]; try exact Hx;
      destruct ct as [|[] [] [|]| | | | | | |]; try exact Hx;
      cbn [norm_tierc7_assign_u32_cast_clight] in Hx;
      destruct (btype_eqb (clight_typeof lv) (BTint BI32 BUnsigned false) && Z.leb 0 k && Z.leb k 2147483647) eqn:Eg; [|exact Hx];
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[Hty _] _]; apply btype_eqb_eq in Hty;
      simpl in Hx |- *; inv Hx;
      lazymatch goal with
      | Hlv : Clight.eval_lvalue _ _ _ _ (to_clight_expr lv) ?loc ?ofs ?bf,
        Hk : Clight.eval_expr _ _ _ _ (Clight.Econst_int _ _) ?v1,
        Hca : Cop.sem_cast ?v1 _ _ m = Some ?vc,
        Has : Clight.assign_loc _ _ m ?loc ?ofs ?bf ?vc m' |- _ =>
        inv Hk; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        rewrite to_clight_expr_typeof, Hty in Hca;
        unfold Cop.sem_cast, Cop.classify_cast in Hca; change Archi.ptr64 with true in Hca; simpl in Hca; inv Hca;
        eapply ClightBigstep.exec_Sassign;
          [ exact Hlv
          | eapply Clight.eval_Ecast; [apply Clight.eval_Econst_int | unfold Cop.sem_cast, Cop.classify_cast; change Archi.ptr64 with true; reflexivity]
          | rewrite to_clight_expr_typeof, Hty; unfold Cop.sem_cast, Cop.classify_cast; change Archi.ptr64 with true; reflexivity
          | exact Has ] end end.
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl] end.
  - inv Hx.
Qed.



