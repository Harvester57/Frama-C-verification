(** * CilClightTierC4: Wave 2b round-2 Clight assign-use and return array-decay passes.

    Provides unconditionally sound normalization passes with zero Admitted
    and zero custom axioms:
    1. Clight post-assign temp-to-var alignment (`norm_tierc3_assign_use_clight`):
       after `KSAssign (KEVar vid ty) (KETemp tid ty1)`, replaces `KETemp tid ty1`
       (or `KECast (KETemp tid *void) ty`) with `KEVar vid ty` in immediately
       following `KSIf` condition or `KSAssign (KEDeref ...) _` so Clight temp
       inlining matches CIL (unlocks `mbedtls/asn1parse.c` & `mbedtls/bignum.c`).
    2. Clight return array-decay `+ 0` strip (`norm_tierc3_ret_arr0_clight`):
       strips `+ 0` on `KSReturn` of array decay (unlocks `freertos/tasks.c`). *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightNormalize
  CilClightShortCircuit CilClightPreInc CilClightStmtNorm
  CilClightTierCCfgInit ValidatorTierCCfgInitSound CilClightTierC2.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.

(* ========================================================================= *)
(* 5. Clight assign-use temp->var rewrite (unlocks asn1parse.c & bignum.c)   *)
(* ========================================================================= *)

Definition is_store_load_exact_c3 (t : btype) : bool :=
  match t with
  | BTint BI32 _ false | BTlong _ false | BTpointer _ false => true
  | _ => false
  end.

Fixpoint subst_clight_temp_to_var (tid vid : Z) (ty : btype) (e : clight_expr) : clight_expr :=
  match e with
  | KETemp id' ty' =>
      if Pos.eqb (pos_of_z id') (pos_of_z tid) && btype_eqb ty' ty then KEVar vid ty else e
  | KEUnop op a t0 => KEUnop op (subst_clight_temp_to_var tid vid ty a) t0
  | KEBinop op a b t0 =>
      KEBinop op (subst_clight_temp_to_var tid vid ty a) (subst_clight_temp_to_var tid vid ty b) t0
  | KECast a t0 => KECast (subst_clight_temp_to_var tid vid ty a) t0
  | other => other
  end.

Fixpoint subst_clight_voidcast_to_var (tid vid : Z) (pt : btype) (e : clight_expr) : clight_expr :=
  match e with
  | KECast (KETemp id' (BTpointer BTvoid false)) (BTpointer pt' false) =>
      if Pos.eqb (pos_of_z id') (pos_of_z tid) && btype_eqb pt' pt then
        KEVar vid (BTpointer pt false)
      else e
  | KEUnop op a t0 => KEUnop op (subst_clight_voidcast_to_var tid vid pt a) t0
  | KEBinop op a b t0 =>
      KEBinop op (subst_clight_voidcast_to_var tid vid pt a) (subst_clight_voidcast_to_var tid vid pt b) t0
  | KECast a t0 => KECast (subst_clight_voidcast_to_var tid vid pt a) t0
  | other => other
  end.

Definition rewrite_assign_use_clight (s1 s2 : clight_stmt) : clight_stmt :=
  match s1 with
  | KSAssign (KEVar vid ty) (KETemp tid ty1) =>
      match s2 with
      | KSIf c bt bf =>
          if is_store_load_exact_c3 ty && btype_eqb ty ty1 then
            KSSeq s1 (KSIf (subst_clight_temp_to_var tid vid ty c) bt bf)
          else match ty, ty1 with
          | BTpointer pt false, BTpointer BTvoid false =>
              KSSeq s1 (KSIf (subst_clight_voidcast_to_var tid vid pt c) bt bf)
          | _, _ => KSSeq s1 s2
          end
      | KSSeq (KSIf c bt bf) rest =>
          if is_store_load_exact_c3 ty && btype_eqb ty ty1 then
            KSSeq s1 (KSSeq (KSIf (subst_clight_temp_to_var tid vid ty c) bt bf) rest)
          else match ty, ty1 with
          | BTpointer pt false, BTpointer BTvoid false =>
              KSSeq s1 (KSSeq (KSIf (subst_clight_voidcast_to_var tid vid pt c) bt bf) rest)
          | _, _ => KSSeq s1 s2
          end
      | KSAssign (KEDeref (KETemp tid' ty_d) ety) rhs =>
          match ty, ty1 with
          | BTpointer pt false, BTpointer pt' false =>
              if btype_eqb pt pt' && Pos.eqb (pos_of_z tid) (pos_of_z tid') &&
                 btype_eqb ty_d (BTpointer pt false) then
                KSSeq s1 (KSAssign (KEDeref (KEVar vid (BTpointer pt false)) ety) rhs)
              else KSSeq s1 s2
          | _, _ => KSSeq s1 s2
          end
      | KSSeq (KSAssign (KEDeref (KETemp tid' ty_d) ety) rhs) rest =>
          match ty, ty1 with
          | BTpointer pt false, BTpointer pt' false =>
              if btype_eqb pt pt' && Pos.eqb (pos_of_z tid) (pos_of_z tid') &&
                 btype_eqb ty_d (BTpointer pt false) then
                KSSeq s1 (KSSeq (KSAssign (KEDeref (KEVar vid (BTpointer pt false)) ety) rhs) rest)
              else KSSeq s1 s2
          | _, _ => KSSeq s1 s2
          end
      | _ => KSSeq s1 s2
      end
  | _ => KSSeq s1 s2
  end.

Fixpoint norm_tierc3_assign_use_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b => rewrite_assign_use_clight (norm_tierc3_assign_use_clight a) (norm_tierc3_assign_use_clight b)
  | KSIf c bt bf => KSIf c (norm_tierc3_assign_use_clight bt) (norm_tierc3_assign_use_clight bf)
  | KSLoop b i => KSLoop (norm_tierc3_assign_use_clight b) (norm_tierc3_assign_use_clight i)
  | KSSwitch c cs =>
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc3_assign_use_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc3_assign_use_clight b)
  | other => other
  end.

Lemma subst_clight_temp_to_var_typeof : forall tid vid ty e,
  clight_typeof (subst_clight_temp_to_var tid vid ty e) = clight_typeof e.
Proof.
  intros tid vid ty; induction e; simpl; try reflexivity.
  destruct (Pos.eqb (pos_of_z tid0) (pos_of_z tid) && btype_eqb ty0 ty) eqn:Eg; [|reflexivity].
  apply andb_true_iff in Eg as [_ Ht]; apply btype_eqb_eq in Ht; symmetry; exact Ht.
Qed.

Lemma subst_clight_voidcast_to_var_typeof : forall tid vid pt e,
  clight_typeof (subst_clight_voidcast_to_var tid vid pt e) = clight_typeof e.
Proof.
  intros tid vid pt; induction e; simpl; try reflexivity.
  destruct e; try reflexivity.
  destruct ty0 as [| | | |[] []| | | |]; try reflexivity.
  destruct ty as [| | | |pt' []| | | |]; try reflexivity.
  destruct (Pos.eqb (pos_of_z tid0) (pos_of_z tid) && btype_eqb pt' pt) eqn:Eg; [|reflexivity].
  apply andb_true_iff in Eg as [_ Ht]; apply btype_eqb_eq in Ht; subst; reflexivity.
Qed.

Lemma store_load_exact_c3_spec : forall ty v m v' ce loc ofs m1 v2,
  is_store_load_exact_c3 ty = true ->
  Cop.sem_cast v (to_ctype ty) (to_ctype ty) m = Some v' ->
  Clight.assign_loc ce (to_ctype ty) m loc ofs Ctypes.Full v' m1 ->
  Clight.deref_loc (to_ctype ty) m1 loc ofs Ctypes.Full v2 ->
  v2 = v.
Proof.
  intros ty v m v' ce loc ofs m1 v2 Hty Hc Has Hdr.
  assert (Hcast : v' = v /\ Ctypes.type_is_volatile (to_ctype ty) = false /\
    exists ch, Ctypes.access_mode (to_ctype ty) = Ctypes.By_value ch /\ Val.load_result ch v = v).
  { destruct ty as [|[] [] []|[] []| |? []| | | |]; simpl in Hty; try discriminate;
      unfold Cop.sem_cast in Hc; simpl in Hc; change Archi.ptr64 with true in Hc;
      destruct v; simpl in Hc; try discriminate; inv Hc;
      (split; [reflexivity | split; [reflexivity | eexists; split; [reflexivity | try reflexivity; unfold Mptr; change Archi.ptr64 with true; reflexivity]]]). }
  destruct Hcast as [-> [Hnv [ch [Ham Hlr]]]].
  inv Has; try congruence; rewrite Ham in H; inv H.
  inv Hdr; try congruence; rewrite Ham in H; inv H.
  lazymatch goal with Hst : Mem.storev ?c m (Vptr loc ofs) v = Some m1,
                      Hld : Mem.loadv ?c m1 (Vptr loc ofs) = Some v2 |- _ =>
    unfold Mem.storev in Hst; unfold Mem.loadv in Hld;
    destruct (zle (Ptrofs.unsigned ofs + size_chunk c) Ptrofs.modulus); [|discriminate];
    pose proof (Mem.load_store_same c m loc (Ptrofs.unsigned ofs) v m1 Hst) as Hls;
    rewrite Hld in Hls; inv Hls; exact Hlr end.
Qed.

Lemma ptr_void_assign_load_spec : forall pt v m v' ce loc ofs m1 v2,
  Cop.sem_cast v (Ctypes.Tpointer Ctypes.Tvoid Ctypes.noattr) (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr) m = Some v' ->
  Clight.assign_loc ce (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr) m loc ofs Ctypes.Full v' m1 ->
  Clight.deref_loc (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr) m1 loc ofs Ctypes.Full v2 ->
  v' = v /\ v2 = v /\
  Cop.sem_cast v (Ctypes.Tpointer Ctypes.Tvoid Ctypes.noattr) (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr) m1 = Some v.
Proof.
  intros pt v m v' ce loc ofs m1 v2 Hc Has Hdr.
  assert (Hval : v' = v /\ Val.load_result Mptr v = v /\
    Cop.sem_cast v (Ctypes.Tpointer Ctypes.Tvoid Ctypes.noattr) (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr) m1 = Some v).
  { unfold Cop.sem_cast in Hc |- *; simpl in Hc |- *; change Archi.ptr64 with true in Hc |- *;
      destruct v; try discriminate; inv Hc; repeat split; unfold Mptr; change Archi.ptr64 with true; reflexivity. }
  destruct Hval as [-> [Hlr Hcm1]].
  inv Has; try discriminate; simpl in H; inv H.
  inv Hdr; try discriminate; simpl in H; inv H.
  lazymatch goal with Hst : Mem.storev Mptr m (Vptr loc ofs) v = Some m1,
                      Hld : Mem.loadv Mptr m1 (Vptr loc ofs) = Some v2 |- _ =>
    unfold Mem.storev in Hst; unfold Mem.loadv in Hld;
    destruct (zle (Ptrofs.unsigned ofs + size_chunk Mptr) Ptrofs.modulus); [|discriminate];
    pose proof (Mem.load_store_same Mptr m loc (Ptrofs.unsigned ofs) v m1 Hst) as Hls;
    rewrite Hld in Hls; inv Hls; repeat split; [exact Hlr | exact Hcm1] end.
Qed.

Lemma eval_lvalue_Evar_det_c3 : forall ge e le m id ty loc1 ofs1 bf1 loc2 ofs2 bf2,
  Clight.eval_lvalue ge e le m (Clight.Evar id ty) loc1 ofs1 bf1 ->
  Clight.eval_lvalue ge e le m (Clight.Evar id ty) loc2 ofs2 bf2 ->
  loc1 = loc2 /\ ofs1 = ofs2 /\ bf1 = bf2.
Proof.
  intros ge e le m id ty l1 o1 b1 l2 o2 b2 H1 H2; inv H1; inv H2; repeat split; congruence.
Qed.

Lemma subst_clight_temp_to_var_eval : forall ge e le m tid vid ty v loc ofs bf,
  Maps.PTree.get (pos_of_z tid) le = Some v ->
  Clight.eval_lvalue ge e le m (Clight.Evar (pos_of_z vid) (to_ctype ty)) loc ofs bf ->
  (forall v2, Clight.deref_loc (to_ctype ty) m loc ofs bf v2 -> v2 = v) ->
  forall ex vx,
    Clight.eval_expr ge e le m (to_clight_expr (subst_clight_temp_to_var tid vid ty ex)) vx ->
    Clight.eval_expr ge e le m (to_clight_expr ex) vx.
Proof.
  intros ge e le m tid vid ty v loc ofs bf Hget Hlv0 Hdr0 ex; induction ex; intros vx Hev; simpl in *; try exact Hev.
  - destruct (Pos.eqb (pos_of_z tid0) (pos_of_z tid) && btype_eqb ty0 ty) eqn:Eg; [|exact Hev].
    apply andb_true_iff in Eg as [Ht Hty]; apply Pos.eqb_eq in Ht; apply btype_eqb_eq in Hty; subst ty0.
    inv Hev; destruct (eval_lvalue_Evar_det_c3 _ _ _ _ _ _ _ _ _ _ _ _ H Hlv0) as [-> [-> ->]].
    rewrite (Hdr0 vx H0); apply Clight.eval_Etempvar; rewrite Ht; exact Hget.
  - inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    eapply Clight.eval_Eunop; [apply IHex; eassumption | rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_typeof in *; eassumption].
  - inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    eapply Clight.eval_Ebinop; [apply IHex1; eassumption | apply IHex2; eassumption | rewrite !to_clight_expr_typeof, !subst_clight_temp_to_var_typeof in *; eassumption].
  - inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    eapply Clight.eval_Ecast; [apply IHex; eassumption | rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_typeof in *; eassumption].
Qed.

Lemma subst_clight_voidcast_to_var_eval : forall ge e le m tid vid pt v loc ofs bf,
  Maps.PTree.get (pos_of_z tid) le = Some v ->
  Cop.sem_cast v (Ctypes.Tpointer Ctypes.Tvoid Ctypes.noattr) (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr) m = Some v ->
  Clight.eval_lvalue ge e le m (Clight.Evar (pos_of_z vid) (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr)) loc ofs bf ->
  (forall v2, Clight.deref_loc (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr) m loc ofs bf v2 -> v2 = v) ->
  forall ex vx,
    Clight.eval_expr ge e le m (to_clight_expr (subst_clight_voidcast_to_var tid vid pt ex)) vx ->
    Clight.eval_expr ge e le m (to_clight_expr ex) vx.
Proof.
  intros ge e le m tid vid pt v loc ofs bf Hget Hcm Hlv0 Hdr0 ex; induction ex; intros vx Hev;
    try solve [cbn [subst_clight_voidcast_to_var] in Hev; exact Hev].
  - cbn [subst_clight_voidcast_to_var to_clight_expr] in Hev |- *; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    eapply Clight.eval_Eunop; [apply IHex; eassumption | rewrite !to_clight_expr_typeof, subst_clight_voidcast_to_var_typeof in *; eassumption].
  - cbn [subst_clight_voidcast_to_var to_clight_expr] in Hev |- *; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end].
    eapply Clight.eval_Ebinop; [apply IHex1; eassumption | apply IHex2; eassumption | rewrite !to_clight_expr_typeof, !subst_clight_voidcast_to_var_typeof in *; eassumption].
  - assert (Hcast_gen : forall e0,
        Clight.eval_expr ge e le m (to_clight_expr (KECast (subst_clight_voidcast_to_var tid vid pt e0) ty)) vx ->
        (forall v1, Clight.eval_expr ge e le m (to_clight_expr (subst_clight_voidcast_to_var tid vid pt e0)) v1 ->
           Clight.eval_expr ge e le m (to_clight_expr e0) v1) ->
        Clight.eval_expr ge e le m (to_clight_expr (KECast e0 ty)) vx)
      by (intros e0 Hc IH0; cbn [to_clight_expr] in Hc |- *; inv Hc;
          [|match goal with H : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end];
          eapply Clight.eval_Ecast; [apply IH0; eassumption | rewrite !to_clight_expr_typeof, subst_clight_voidcast_to_var_typeof in *; eassumption]).
    change (subst_clight_voidcast_to_var tid vid pt (KECast ex ty)) with
      (match ex with
       | KETemp id' (BTpointer BTvoid false) =>
           match ty with
           | BTpointer pt' false =>
               if Pos.eqb (pos_of_z id') (pos_of_z tid) && btype_eqb pt' pt then KEVar vid (BTpointer pt false) else KECast ex ty
           | _ => KECast (subst_clight_voidcast_to_var tid vid pt ex) ty
           end
       | _ => KECast (subst_clight_voidcast_to_var tid vid pt ex) ty
       end) in Hev.
    destruct ex as [| | | | |tid0 ty0| | | | | | | |];
      try solve [cbv iota in Hev; exact (Hcast_gen _ Hev IHex)].
    destruct ty0 as [| | | |[] []| | | |];
      try solve [cbv iota in Hev; exact (Hcast_gen _ Hev IHex)].
    destruct ty as [| | | |pt' []| | | |];
      try solve [cbv iota in Hev; exact (Hcast_gen _ Hev IHex)].
    cbv iota in Hev; destruct (Pos.eqb (pos_of_z tid0) (pos_of_z tid) && btype_eqb pt' pt) eqn:Eg.
    + apply andb_true_iff in Eg as [Ht Hpt]; apply Pos.eqb_eq in Ht; apply btype_eqb_eq in Hpt; subst pt'.
      cbn [to_clight_expr] in Hev |- *; inv Hev; destruct (eval_lvalue_Evar_det_c3 _ _ _ _ _ _ _ _ _ _ _ _ H Hlv0) as [-> [-> ->]].
      rewrite (Hdr0 vx H0).
      eapply Clight.eval_Ecast; [apply Clight.eval_Etempvar; rewrite Ht; exact Hget | exact Hcm].
    + exact Hev.
Qed.

Lemma rewrite_assign_use_clight_sound : forall fe ge e s1 s2 le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (rewrite_assign_use_clight s1 s2)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq s1 s2)) tr le' m' out.
Proof.
  intros fe ge e s1 s2 le m tr le' m' out Hx; unfold rewrite_assign_use_clight in Hx.
  destruct s1 as [|lv rv| | | | | | | | | | | | | |]; try exact Hx.
  destruct lv as [| | | |vid ty| | | | | | | | |]; try exact Hx.
  destruct rv as [| | | | |tid ty1| | | | | | | |]; try exact Hx.
  destruct s2 as [|lv2 rhs2| | | | |s2a rest|c bt bf| | | | | | | |]; try exact Hx.
  - (* KSAssign (KEDeref (KETemp tid' ty_d) ety) rhs2 *)
    destruct lv2 as [| | | | | |ptr ety| | | | | | |]; try exact Hx.
    destruct ptr as [| | | | |tid' ty_d| | | | | | | |]; try exact Hx.
    destruct ty as [| | | |pt [|]| | | |]; try exact Hx.
    destruct ty1 as [| | | |pt' [|]| | | |]; try exact Hx.
    destruct (btype_eqb pt pt' && Pos.eqb (pos_of_z tid) (pos_of_z tid') && btype_eqb ty_d (BTpointer pt false)) eqn:Eg; [|exact Hx].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[Hpt Ht] Hd]; apply btype_eqb_eq in Hpt; apply Pos.eqb_eq in Ht; apply btype_eqb_eq in Hd; subst pt' ty_d.
    simpl in Hx |- *; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with Ha1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) _ _ ?m1 ClightBigstep.Out_normal,
                        Ha2 : ClightBigstep.exec_stmt _ _ _ _ ?m1 (Clight.Sassign _ _) _ le' m' out |- _ =>
      inv Ha1;
      lazymatch goal with
      | Hlv1 : Clight.eval_lvalue _ _ ?le1 m (Clight.Evar _ _) ?l1 ?o1 ?bf1,
        Hrv1 : Clight.eval_expr _ _ ?le1 m (Clight.Etempvar _ _) ?v1,
        Hca1 : Cop.sem_cast ?v1 _ _ m = Some ?vc1,
        Has1 : Clight.assign_loc _ _ m ?l1 ?o1 ?bf1 ?vc1 m1 |- _ =>
        inv Hrv1; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Etempvar _ _) _ _ _ |- _ => inv H end];
        inv Ha2;
        lazymatch goal with
        | Hlv2 : Clight.eval_lvalue _ _ ?le0 m1 (Clight.Ederef _ _) ?l2 ?o2 ?bf2,
          Hrv2 : Clight.eval_expr _ _ ?le0 m1 (to_clight_expr rhs2) ?vr2,
          Hca2 : Cop.sem_cast ?vr2 _ _ m1 = Some ?vc2,
          Has2 : Clight.assign_loc _ _ m1 ?l2 ?o2 ?bf2 ?vc2 m' |- _ =>
          inv Hlv2;
          lazymatch goal with Hp2 : Clight.eval_expr _ _ le0 m1 (Clight.Evar _ _) (Vptr l2 o2) |- _ =>
            inv Hp2;
            assert (Hlv1' : Clight.eval_lvalue ge e le0 m1 (Clight.Evar (pos_of_z vid) (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr)) l1 o1 bf1)
              by (inv Hlv1; [eapply Clight.eval_Evar_local; eassumption | eapply Clight.eval_Evar_global; eassumption]);
            simpl in H, H0, Hca1, Has1;
            destruct (eval_lvalue_Evar_det_c3 _ _ _ _ _ _ _ _ _ _ _ _ H Hlv1') as [-> [-> ->]];
            assert (Hbf1 : bf1 = Ctypes.Full) by (inv Hlv1; reflexivity); subst bf1;
            pose proof (store_load_exact_c3_spec (BTpointer pt false) v1 m vc1 (Clight.genv_cenv ge) l1 o1 m1 (Vptr l2 o2) eq_refl Hca1 Has1 H0) as Heqv;
            eapply ClightBigstep.exec_Sseq_1;
              [eapply ClightBigstep.exec_Sassign; [exact Hlv1 | apply Clight.eval_Etempvar; eassumption | exact Hca1 | exact Has1]
              |eapply ClightBigstep.exec_Sassign;
                [eapply Clight.eval_Ederef; apply Clight.eval_Etempvar; rewrite <- Ht, Heqv; eassumption | exact Hrv2 | exact Hca2 | exact Has2]] end end end end.
  - (* KSSeq s2a rest *)
    destruct s2a as [|lv2 rhs2| | | | | |c bt bf| | | | | | | |]; try exact Hx.
    + destruct lv2 as [| | | | | |ptr ety| | | | | | |]; try exact Hx.
      destruct ptr as [| | | | |tid' ty_d| | | | | | | |]; try exact Hx.
      destruct ty as [| | | |pt [|]| | | |]; try exact Hx.
      destruct ty1 as [| | | |pt' [|]| | | |]; try exact Hx.
      destruct (btype_eqb pt pt' && Pos.eqb (pos_of_z tid) (pos_of_z tid') && btype_eqb ty_d (BTpointer pt false)) eqn:Eg; [|exact Hx].
      repeat rewrite andb_true_iff in Eg; destruct Eg as [[Hpt Ht] Hd]; apply btype_eqb_eq in Hpt; apply Pos.eqb_eq in Ht; apply btype_eqb_eq in Hd; subst pt' ty_d.
      simpl in Hx |- *; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with Ha1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) _ _ ?m1 ClightBigstep.Out_normal,
                          Hsq : ClightBigstep.exec_stmt _ _ _ _ ?m1 (Clight.Ssequence _ _) _ le' m' out |- _ =>
        inv Ha1; inv Hsq; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end];
        lazymatch goal with Ha2 : ClightBigstep.exec_stmt _ _ _ _ m1 (Clight.Sassign _ _) _ _ ?m2 ClightBigstep.Out_normal,
                            Hrt : ClightBigstep.exec_stmt _ _ _ _ ?m2 (to_clight_stmt rest) _ le' m' out |- _ =>
          inv Ha2;
          lazymatch goal with
          | Hlv1 : Clight.eval_lvalue _ _ ?le1 m (Clight.Evar _ _) ?l1 ?o1 ?bf1,
            Hrv1 : Clight.eval_expr _ _ ?le1 m (Clight.Etempvar _ _) ?v1,
            Hca1 : Cop.sem_cast ?v1 _ _ m = Some ?vc1,
            Has1 : Clight.assign_loc _ _ m ?l1 ?o1 ?bf1 ?vc1 m1,
            Hlv2 : Clight.eval_lvalue _ _ ?le1 m1 (Clight.Ederef (Clight.Evar _ _) _) ?l2 ?o2 ?bf2,
            Hrv2 : Clight.eval_expr _ _ ?le1 m1 (to_clight_expr rhs2) ?vr2,
            Hca2 : Cop.sem_cast ?vr2 _ _ m1 = Some ?vc2,
            Has2 : Clight.assign_loc _ _ m1 ?l2 ?o2 ?bf2 ?vc2 m2 |- _ =>
            inv Hrv1; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Etempvar _ _) _ _ _ |- _ => inv H end];
            inv Hlv2;
            lazymatch goal with Hp2 : Clight.eval_expr _ _ le1 m1 (Clight.Evar _ _) (Vptr l2 o2) |- _ =>
              inv Hp2;
              assert (Hlv1' : Clight.eval_lvalue ge e le1 m1 (Clight.Evar (pos_of_z vid) (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr)) l1 o1 bf1)
                by (inv Hlv1; [eapply Clight.eval_Evar_local; eassumption | eapply Clight.eval_Evar_global; eassumption]);
              simpl in H, H0, Hca1, Has1;
              destruct (eval_lvalue_Evar_det_c3 _ _ _ _ _ _ _ _ _ _ _ _ H Hlv1') as [-> [-> ->]];
              assert (Hbf1 : bf1 = Ctypes.Full) by (inv Hlv1; reflexivity); subst bf1;
              pose proof (store_load_exact_c3_spec (BTpointer pt false) v1 m vc1 (Clight.genv_cenv ge) l1 o1 m1 (Vptr l2 o2) eq_refl Hca1 Has1 H0) as Heqv;
              eapply ClightBigstep.exec_Sseq_1;
                [eapply ClightBigstep.exec_Sassign; [exact Hlv1 | apply Clight.eval_Etempvar; eassumption | exact Hca1 | exact Has1]
                |eapply ClightBigstep.exec_Sseq_1;
                  [eapply ClightBigstep.exec_Sassign;
                    [eapply Clight.eval_Ederef; apply Clight.eval_Etempvar; rewrite <- Ht, Heqv; eassumption | exact Hrv2 | exact Hca2 | exact Has2]
                  |exact Hrt]] end end end end.
    + destruct (is_store_load_exact_c3 ty && btype_eqb ty ty1) eqn:Eg.
      * apply andb_true_iff in Eg as [Hex Hty]; apply btype_eqb_eq in Hty; subst ty1.
        simpl in Hx |- *; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
        lazymatch goal with Ha1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) _ _ ?m1 ClightBigstep.Out_normal,
                            Hsq : ClightBigstep.exec_stmt _ _ _ _ ?m1 (Clight.Ssequence _ _) _ le' m' out |- _ =>
          inv Ha1;
          lazymatch goal with
          | Hlv1 : Clight.eval_lvalue _ _ ?le1 m (Clight.Evar _ _) ?l1 ?o1 ?bf1,
            Hrv1 : Clight.eval_expr _ _ ?le1 m (Clight.Etempvar _ _) ?v1,
            Hca1 : Cop.sem_cast ?v1 _ _ m = Some ?vc1,
            Has1 : Clight.assign_loc _ _ m ?l1 ?o1 ?bf1 ?vc1 m1 |- _ =>
            inv Hrv1; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Etempvar _ _) _ _ _ |- _ => inv H end];
            assert (Hbf1 : bf1 = Ctypes.Full) by (inv Hlv1; reflexivity); subst bf1;
            assert (Hlv1' : Clight.eval_lvalue ge e le1 m1 (Clight.Evar (pos_of_z vid) (to_ctype ty)) l1 o1 Ctypes.Full)
              by (inv Hlv1; [eapply Clight.eval_Evar_local; eassumption | eapply Clight.eval_Evar_global; eassumption]);
            eapply ClightBigstep.exec_Sseq_1;
              [eapply ClightBigstep.exec_Sassign; [exact Hlv1 | apply Clight.eval_Etempvar; eassumption | exact Hca1 | exact Has1]|];
            inv Hsq;
              [lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m1 (Clight.Sifthenelse _ _ _) _ _ _ _,
                                   Hrt : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt rest) _ le' m' out |- _ =>
                 inv Hif; eapply ClightBigstep.exec_Sseq_1;
                   [eapply ClightBigstep.exec_Sifthenelse;
                     [eapply (subst_clight_temp_to_var_eval ge e le1 m1 tid vid ty v1 l1 o1 Ctypes.Full);
                       [eassumption | exact Hlv1' | intros vx2 Hdr; eapply store_load_exact_c3_spec; eassumption | eassumption]
                     |rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_typeof in *; eassumption
                     |eassumption]
                   |exact Hrt] end
              |lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m1 (Clight.Sifthenelse _ _ _) _ le' m' out |- _ =>
                 inv Hif; eapply ClightBigstep.exec_Sseq_2;
                   [eapply ClightBigstep.exec_Sifthenelse;
                     [eapply (subst_clight_temp_to_var_eval ge e le1 m1 tid vid ty v1 l1 o1 Ctypes.Full);
                       [eassumption | exact Hlv1' | intros vx2 Hdr; eapply store_load_exact_c3_spec; eassumption | eassumption]
                     |rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_typeof in *; eassumption
                     |eassumption]
                   |assumption] end] end end.
      * destruct ty as [| | | |pt [|]| | | |]; try exact Hx.
        destruct ty1 as [| | | |[] [|]| | | |]; try exact Hx.
        simpl in Hx |- *; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
        lazymatch goal with Ha1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) _ _ ?m1 ClightBigstep.Out_normal,
                            Hsq : ClightBigstep.exec_stmt _ _ _ _ ?m1 (Clight.Ssequence _ _) _ le' m' out |- _ =>
          inv Ha1;
          lazymatch goal with
          | Hlv1 : Clight.eval_lvalue _ _ ?le1 m (Clight.Evar _ _) ?l1 ?o1 ?bf1,
            Hrv1 : Clight.eval_expr _ _ ?le1 m (Clight.Etempvar _ _) ?v1,
            Hca1 : Cop.sem_cast ?v1 _ _ m = Some ?vc1,
            Has1 : Clight.assign_loc _ _ m ?l1 ?o1 ?bf1 ?vc1 m1 |- _ =>
            inv Hrv1; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Etempvar _ _) _ _ _ |- _ => inv H end];
            assert (Hbf1 : bf1 = Ctypes.Full) by (inv Hlv1; reflexivity); subst bf1;
            simpl in Hca1, Has1;
            assert (Hlv1' : Clight.eval_lvalue ge e le1 m1 (Clight.Evar (pos_of_z vid) (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr)) l1 o1 Ctypes.Full)
              by (inv Hlv1; [eapply Clight.eval_Evar_local; eassumption | eapply Clight.eval_Evar_global; eassumption]);
            assert (Hcm : Cop.sem_cast v1 (Ctypes.Tpointer Ctypes.Tvoid Ctypes.noattr) (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr) m1 = Some v1)
              by (unfold Cop.sem_cast in Hca1 |- *; simpl in Hca1 |- *; change Archi.ptr64 with true in Hca1 |- *; destruct v1; try discriminate; reflexivity);
            eapply ClightBigstep.exec_Sseq_1;
              [eapply ClightBigstep.exec_Sassign; [exact Hlv1 | apply Clight.eval_Etempvar; eassumption | exact Hca1 | exact Has1]|];
            inv Hsq;
              [lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m1 (Clight.Sifthenelse _ _ _) _ _ _ _,
                                   Hrt : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt rest) _ le' m' out |- _ =>
                 inv Hif; eapply ClightBigstep.exec_Sseq_1;
                   [eapply ClightBigstep.exec_Sifthenelse;
                     [eapply (subst_clight_voidcast_to_var_eval ge e le1 m1 tid vid pt v1 l1 o1 Ctypes.Full);
                       [eassumption | exact Hcm | exact Hlv1' | intros vx2 Hdr; exact (proj1 (proj2 (ptr_void_assign_load_spec pt v1 m vc1 (Clight.genv_cenv ge) l1 o1 m1 vx2 Hca1 Has1 Hdr))) | eassumption]
                     |rewrite !to_clight_expr_typeof, subst_clight_voidcast_to_var_typeof in *; eassumption
                     |eassumption]
                   |exact Hrt] end
              |lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m1 (Clight.Sifthenelse _ _ _) _ le' m' out |- _ =>
                 inv Hif; eapply ClightBigstep.exec_Sseq_2;
                   [eapply ClightBigstep.exec_Sifthenelse;
                     [eapply (subst_clight_voidcast_to_var_eval ge e le1 m1 tid vid pt v1 l1 o1 Ctypes.Full);
                       [eassumption | exact Hcm | exact Hlv1' | intros vx2 Hdr; exact (proj1 (proj2 (ptr_void_assign_load_spec pt v1 m vc1 (Clight.genv_cenv ge) l1 o1 m1 vx2 Hca1 Has1 Hdr))) | eassumption]
                     |rewrite !to_clight_expr_typeof, subst_clight_voidcast_to_var_typeof in *; eassumption
                     |eassumption]
                   |assumption] end] end end.
  - (* KSIf c bt bf *)
    destruct (is_store_load_exact_c3 ty && btype_eqb ty ty1) eqn:Eg.
    + apply andb_true_iff in Eg as [Hex Hty]; apply btype_eqb_eq in Hty; subst ty1.
      simpl in Hx |- *; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with Ha1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) _ _ ?m1 ClightBigstep.Out_normal,
                          Hif : ClightBigstep.exec_stmt _ _ _ _ ?m1 (Clight.Sifthenelse _ _ _) _ le' m' out |- _ =>
        inv Ha1; inv Hif;
        lazymatch goal with
        | Hlv1 : Clight.eval_lvalue _ _ ?le1 m (Clight.Evar _ _) ?l1 ?o1 ?bf1,
          Hrv1 : Clight.eval_expr _ _ ?le1 m (Clight.Etempvar _ _) ?v1,
          Hca1 : Cop.sem_cast ?v1 _ _ m = Some ?vc1,
          Has1 : Clight.assign_loc _ _ m ?l1 ?o1 ?bf1 ?vc1 m1 |- _ =>
          inv Hrv1; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Etempvar _ _) _ _ _ |- _ => inv H end];
          assert (Hbf1 : bf1 = Ctypes.Full) by (inv Hlv1; reflexivity); subst bf1;
          assert (Hlv1' : Clight.eval_lvalue ge e le1 m1 (Clight.Evar (pos_of_z vid) (to_ctype ty)) l1 o1 Ctypes.Full)
            by (inv Hlv1; [eapply Clight.eval_Evar_local; eassumption | eapply Clight.eval_Evar_global; eassumption]);
          eapply ClightBigstep.exec_Sseq_1;
            [eapply ClightBigstep.exec_Sassign; [exact Hlv1 | apply Clight.eval_Etempvar; eassumption | exact Hca1 | exact Has1]
            |eapply ClightBigstep.exec_Sifthenelse;
              [eapply (subst_clight_temp_to_var_eval ge e le1 m1 tid vid ty v1 l1 o1 Ctypes.Full);
                [eassumption | exact Hlv1' | intros vx2 Hdr; eapply store_load_exact_c3_spec; eassumption | eassumption]
              |rewrite !to_clight_expr_typeof, subst_clight_temp_to_var_typeof in *; eassumption
              |eassumption]] end end.
    + destruct ty as [| | | |pt [|]| | | |]; try exact Hx.
      destruct ty1 as [| | | |[] [|]| | | |]; try exact Hx.
      simpl in Hx |- *; inv Hx; [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with Ha1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) _ _ ?m1 ClightBigstep.Out_normal,
                          Hif : ClightBigstep.exec_stmt _ _ _ _ ?m1 (Clight.Sifthenelse _ _ _) _ le' m' out |- _ =>
        inv Ha1; inv Hif;
        lazymatch goal with
        | Hlv1 : Clight.eval_lvalue _ _ ?le1 m (Clight.Evar _ _) ?l1 ?o1 ?bf1,
          Hrv1 : Clight.eval_expr _ _ ?le1 m (Clight.Etempvar _ _) ?v1,
          Hca1 : Cop.sem_cast ?v1 _ _ m = Some ?vc1,
          Has1 : Clight.assign_loc _ _ m ?l1 ?o1 ?bf1 ?vc1 m1 |- _ =>
          inv Hrv1; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Etempvar _ _) _ _ _ |- _ => inv H end];
          assert (Hbf1 : bf1 = Ctypes.Full) by (inv Hlv1; reflexivity); subst bf1;
          simpl in Hca1, Has1;
          assert (Hlv1' : Clight.eval_lvalue ge e le1 m1 (Clight.Evar (pos_of_z vid) (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr)) l1 o1 Ctypes.Full)
            by (inv Hlv1; [eapply Clight.eval_Evar_local; eassumption | eapply Clight.eval_Evar_global; eassumption]);
          assert (Hcm : Cop.sem_cast v1 (Ctypes.Tpointer Ctypes.Tvoid Ctypes.noattr) (Ctypes.Tpointer (to_ctype pt) Ctypes.noattr) m1 = Some v1)
            by (unfold Cop.sem_cast in Hca1 |- *; simpl in Hca1 |- *; change Archi.ptr64 with true in Hca1 |- *; destruct v1; try discriminate; reflexivity);
          eapply ClightBigstep.exec_Sseq_1;
            [eapply ClightBigstep.exec_Sassign; [exact Hlv1 | apply Clight.eval_Etempvar; eassumption | exact Hca1 | exact Has1]
            |eapply ClightBigstep.exec_Sifthenelse;
              [eapply (subst_clight_voidcast_to_var_eval ge e le1 m1 tid vid pt v1 l1 o1 Ctypes.Full);
                [eassumption | exact Hcm | exact Hlv1' | intros vx2 Hdr; exact (proj1 (proj2 (ptr_void_assign_load_spec pt v1 m vc1 (Clight.genv_cenv ge) l1 o1 m1 vx2 Hca1 Has1 Hdr))) | eassumption]
              |rewrite !to_clight_expr_typeof, subst_clight_voidcast_to_var_typeof in *; eassumption
              |eassumption]] end end.
Qed.

Lemma norm_tierc3_assign_use_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc3_assign_use_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc3_assign_use_clight] in *; try exact Hx.
  - apply rewrite_assign_use_clight_sound in Hx; simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|]; eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 6. Clight return array-decay + 0 strip (unlocks freertos/tasks.c)         *)
(* ========================================================================= *)

Definition is_lval_clight_expr (e : clight_expr) : bool :=
  match e with
  | KEVar _ _ | KEDeref _ _ | KEField _ _ _ => true
  | _ => false
  end.

Fixpoint norm_tierc3_ret_arr0_clight (ret_ty : btype) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSReturn (Some (KEBinop BAdd a (KEConstInt 0 (BTint _ _ false)) (BTpointer ety false))) =>
      match ret_ty, clight_typeof a with
      | BTpointer rty false, BTarray ety' _ false =>
          if is_lval_clight_expr a && btype_eqb ety ety' && btype_eqb ety rty then KSReturn (Some a) else s
      | _, _ => s
      end
  | KSReturn (Some (KEBinop BAdd a (KEConstLong 0 (BTlong _ false)) (BTpointer ety false))) =>
      match ret_ty, clight_typeof a with
      | BTpointer rty false, BTarray ety' _ false =>
          if is_lval_clight_expr a && btype_eqb ety ety' && btype_eqb ety rty then KSReturn (Some a) else s
      | _, _ => s
      end
  | KSSeq a b => KSSeq (norm_tierc3_ret_arr0_clight ret_ty a) (norm_tierc3_ret_arr0_clight ret_ty b)
  | KSIf c t f => KSIf c (norm_tierc3_ret_arr0_clight ret_ty t) (norm_tierc3_ret_arr0_clight ret_ty f)
  | KSLoop b i => KSLoop (norm_tierc3_ret_arr0_clight ret_ty b) (norm_tierc3_ret_arr0_clight ret_ty i)
  | KSSwitch c cs =>
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc3_ret_arr0_clight ret_ty b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc3_ret_arr0_clight ret_ty b)
  | other => other
  end.

Lemma sem_add_ptr_zero_int : forall ce ety n b ofs sz sg m,
  Cop.sem_binary_operation ce Cop.Oadd (Vptr b ofs) (Ctypes.Tarray (to_ctype ety) n Ctypes.noattr)
    (Vint (Int.repr 0)) (Ctypes.Tint (to_intsize sz) (to_signedness sg) Ctypes.noattr) m = Some (Vptr b ofs).
Proof.
  intros ce ety n b ofs sz sg m.
  unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_add_ptr_int; simpl.
  destruct sz, sg; simpl; unfold Cop.ptrofs_of_int, Val.addl; simpl; change Archi.ptr64 with true; simpl;
    change (Ptrofs.of_ints (Int.repr 0)) with Ptrofs.zero; change (Ptrofs.of_intu (Int.repr 0)) with Ptrofs.zero;
    try rewrite Ptrofs.mul_zero; try (rewrite Ptrofs.mul_commut, Ptrofs.mul_zero); rewrite Ptrofs.add_zero; reflexivity.
Qed.

Lemma sem_add_ptr_zero_long : forall ce ety n b ofs sg m,
  Cop.sem_binary_operation ce Cop.Oadd (Vptr b ofs) (Ctypes.Tarray (to_ctype ety) n Ctypes.noattr)
    (Vlong (Int64.repr 0)) (Ctypes.Tlong (to_signedness sg) Ctypes.noattr) m = Some (Vptr b ofs).
Proof.
  intros ce ety n b ofs sg m.
  unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_add_ptr_long; simpl.
  destruct sg; simpl; unfold Val.addl; simpl; change Archi.ptr64 with true; simpl;
    change (Ptrofs.of_int64 (Int64.repr 0)) with Ptrofs.zero;
    try rewrite Ptrofs.mul_zero; try (rewrite Ptrofs.mul_commut, Ptrofs.mul_zero); rewrite Ptrofs.add_zero; reflexivity.
Qed.

Lemma norm_tierc3_ret_arr0_clight_sound : forall fe ge e ret_ty s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc3_ret_arr0_clight ret_ty s)) tr le' m' out ->
  forall vres,
    ClightBigstep.outcome_result_value out (to_ctype ret_ty) vres m' ->
    exists out',
      ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out' /\
      ClightBigstep.outcome_result_value out' (to_ctype ret_ty) vres m'.
Proof.
  intros fe ge e ret_ty s.
  assert (Hmain : forall le m tr le' m' out,
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc3_ret_arr0_clight ret_ty s)) tr le' m' out ->
    exists out',
      ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out' /\
      (out' = out \/
       exists v ety n, ret_ty = BTpointer ety false /\
         out = ClightBigstep.Out_return (Some (v, Ctypes.Tarray (to_ctype ety) n Ctypes.noattr)) /\
         out' = ClightBigstep.Out_return (Some (v, Ctypes.Tpointer (to_ctype ety) Ctypes.noattr)))).
  { induction s using clight_stmt_ind_full;
      intros le m tr le' m' out Hx; cbn [norm_tierc3_ret_arr0_clight] in *;
      try (exists out; split; [exact Hx | left; reflexivity]).
    - simpl in Hx |- *; inv Hx.
      + lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ _ _ _ _ ClightBigstep.Out_normal,
                            Hb : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (norm_tierc3_ret_arr0_clight ret_ty s2)) _ _ _ _ |- _ =>
          destruct (IHs1 _ _ _ _ _ _ Ha) as [o1 [Hs1 [->|[v [ety [n [_ [Heq _]]]]]]]]; [|discriminate];
          destruct (IHs2 _ _ _ _ _ _ Hb) as [o2 [Hs2 Hr2]];
          exists o2; split; [eapply ClightBigstep.exec_Sseq_1; [exact Hs1 | exact Hs2] | exact Hr2] end.
      + lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (to_clight_stmt (norm_tierc3_ret_arr0_clight ret_ty s1)) _ _ _ out,
                            Hn : out <> ClightBigstep.Out_normal |- _ =>
          destruct (IHs1 _ _ _ _ _ _ Ha) as [o1 [Hs1 [->|[v [ety [n [Hrty [-> ->]]]]]]]];
          [ exists out; split; [eapply ClightBigstep.exec_Sseq_2; [exact Hs1 | exact Hn] | left; reflexivity]
          | exists (ClightBigstep.Out_return (Some (v, Ctypes.Tpointer (to_ctype ety) Ctypes.noattr))); split;
              [eapply ClightBigstep.exec_Sseq_2; [exact Hs1 | discriminate] | right; exists v, ety, n; repeat split; assumption] ] end.
    - simpl in Hx |- *; inv Hx;
        lazymatch goal with Hbr : ClightBigstep.exec_stmt _ _ _ _ _ (if ?b0 then _ else _) _ _ _ _ |- _ =>
          destruct b0;
          [destruct (IHs1 _ _ _ _ _ _ Hbr) as [o1 [Hs1 Hr1]]; exists o1; split; [eapply ClightBigstep.exec_Sifthenelse; try eassumption; exact Hs1 | exact Hr1]
          |destruct (IHs2 _ _ _ _ _ _ Hbr) as [o1 [Hs1 Hr1]]; exists o1; split; [eapply ClightBigstep.exec_Sifthenelse; try eassumption; exact Hs1 | exact Hr1]] end.
    - remember (to_clight_stmt (KSLoop (norm_tierc3_ret_arr0_clight ret_ty s1) (norm_tierc3_ret_arr0_clight ret_ty s2))) as sloop eqn:Eloop.
      induction Hx; try discriminate; inv Eloop.
      + destruct (IHs1 _ _ _ _ _ _ Hx) as [o1 [Hs1 [->|[v [ety [n [Hrty [-> ->]]]]]]]].
        * exists out; split; [eapply ClightBigstep.exec_Sloop_stop1; [exact Hs1 | exact H] | left; reflexivity].
        * inv H; exists (ClightBigstep.Out_return (Some (v, Ctypes.Tpointer (to_ctype ety) Ctypes.noattr))); split;
            [eapply ClightBigstep.exec_Sloop_stop1; [exact Hs1 | constructor] | right; exists v, ety, n; repeat split; assumption].
      + destruct (IHs1 _ _ _ _ _ _ Hx1) as [o1 [Hs1 [->|[v [ety [n [_ [Heq _]]]]]]]]; [|destruct H; discriminate].
        destruct (IHs2 _ _ _ _ _ _ Hx2) as [o2 [Hs2 [->|[v [ety [n [Hrty [-> ->]]]]]]]].
        * exists out; split; [eapply ClightBigstep.exec_Sloop_stop2; [exact Hs1 | exact H | exact Hs2 | exact H0] | left; reflexivity].
        * inv H0; exists (ClightBigstep.Out_return (Some (v, Ctypes.Tpointer (to_ctype ety) Ctypes.noattr))); split;
            [eapply ClightBigstep.exec_Sloop_stop2; [exact Hs1 | exact H | exact Hs2 | constructor] | right; exists v, ety, n; repeat split; assumption].
      + destruct (IHs1 _ _ _ _ _ _ Hx1) as [o1 [Hs1 [->|[v [ety [n [_ [Heq _]]]]]]]]; [|destruct H; discriminate].
        destruct (IHs2 _ _ _ _ _ _ Hx2) as [o2 [Hs2 [->|[v [ety [n [_ [Heq _]]]]]]]]; [|discriminate].
        destruct (IHHx3 IHs1 IHs2 eq_refl) as [o3 [Hs3 Hr3]].
        exists o3; split; [eapply ClightBigstep.exec_Sloop_loop; [exact Hs1 | exact H | exact Hs2 | exact Hs3] | exact Hr3].
    - simpl in Hx |- *; inv Hx.
      set (Rret := fun b1 b2 : Clight.statement =>
        forall l0 m0 t0 l0' m0' o0,
          ClightBigstep.exec_stmt fe ge e l0 m0 b1 t0 l0' m0' o0 ->
          exists o0', ClightBigstep.exec_stmt fe ge e l0 m0 b2 t0 l0' m0' o0' /\
            (o0' = o0 \/ exists vv ety nn, ret_ty = BTpointer ety false /\
               o0 = ClightBigstep.Out_return (Some (vv, Ctypes.Tarray (to_ctype ety) nn Ctypes.noattr)) /\
               o0' = ClightBigstep.Out_return (Some (vv, Ctypes.Tpointer (to_ctype ety) Ctypes.noattr)))).
      assert (Hls : forall ls1 ls2, ls_rel Rret ls1 ls2 ->
        forall l0 m0 t0 l0' m0' o0,
          ClightBigstep.exec_stmt fe ge e l0 m0 (Clight.seq_of_labeled_statement ls1) t0 l0' m0' o0 ->
          exists o0', ClightBigstep.exec_stmt fe ge e l0 m0 (Clight.seq_of_labeled_statement ls2) t0 l0' m0' o0' /\
            (o0' = o0 \/ exists vv ety nn, ret_ty = BTpointer ety false /\
               o0 = ClightBigstep.Out_return (Some (vv, Ctypes.Tarray (to_ctype ety) nn Ctypes.noattr)) /\
               o0' = ClightBigstep.Out_return (Some (vv, Ctypes.Tpointer (to_ctype ety) Ctypes.noattr)))).
      { induction ls1 as [|k1 b1 t1 IHls]; intros ls2 Hr l0 m0 t0 l0' m0' o0 Hseq; destruct ls2 as [|k2 b2 t2]; try contradiction.
        - exists o0; split; [exact Hseq | left; reflexivity].
        - destruct Hr as [_ [Hb Ht]]; simpl in Hseq |- *; inv Hseq.
          + lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ b1 _ _ _ ClightBigstep.Out_normal,
                                Htl : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement t1) _ _ _ _ |- _ =>
              destruct (Hb _ _ _ _ _ _ Ha) as [o1 [Hb2 [->|[vv [ety [nn [_ [Heq _]]]]]]]]; [|discriminate];
              destruct (IHls t2 Ht _ _ _ _ _ _ Htl) as [o2 [Ht2 Hr2]];
              exists o2; split; [eapply ClightBigstep.exec_Sseq_1; [exact Hb2 | exact Ht2] | exact Hr2] end.
          + lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ b1 _ _ _ o0,
                                Hn : o0 <> ClightBigstep.Out_normal |- _ =>
              destruct (Hb _ _ _ _ _ _ Ha) as [o1 [Hb2 [->|[vv [ety [nn [Hrty [-> ->]]]]]]]];
              [ exists o0; split; [eapply ClightBigstep.exec_Sseq_2; [exact Hb2 | exact Hn] | left; reflexivity]
              | exists (ClightBigstep.Out_return (Some (vv, Ctypes.Tpointer (to_ctype ety) Ctypes.noattr))); split;
                  [eapply ClightBigstep.exec_Sseq_2; [exact Hb2 | discriminate] | right; exists vv, ety, nn; repeat split; assumption] ] end. }
      assert (Hrel : ls_rel Rret
        (Clight.select_switch n (to_labeled_statements ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc3_ret_arr0_clight ret_ty b) :: go tl end) cases)))
        (Clight.select_switch n (to_labeled_statements cases))).
      { apply select_switch_rel.
        match goal with Hca : clight_cases_all _ ?cs |- _ =>
          clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end. }
      lazymatch goal with Hs : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.seq_of_labeled_statement _) _ _ _ _ |- _ =>
        destruct (Hls _ _ Hrel _ _ _ _ _ _ Hs) as [o' [Ho' Hr']];
        exists (ClightBigstep.outcome_switch o'); split;
          [econstructor; [eassumption | eassumption | exact Ho']
          |destruct Hr' as [->|[vv [ety [nn [Hrty [-> ->]]]]]]; [left; reflexivity | right; exists vv, ety, nn; repeat split; assumption]] end.
    - lazymatch goal with |- context [KSReturn ?eo] => destruct eo as [ex|] end;
        try (exists out; split; [exact Hx | left; reflexivity]).
      destruct ex as [| | | | | | | | |op a b ty| | | |]; try (exists out; split; [exact Hx | left; reflexivity]).
      destruct op; try (exists out; split; [exact Hx | left; reflexivity]).
      destruct b as [v bty|v bty| | | | | | | | | | | |]; try (exists out; split; [exact Hx | left; reflexivity]).
      + destruct v; try (exists out; split; [exact Hx | left; reflexivity]);
          destruct bty as [|sz sg [|]| | | | | | |]; try (exists out; split; [exact Hx | left; reflexivity]);
          destruct ty as [| | | |ety [|]| | | |]; try (exists out; split; [exact Hx | left; reflexivity]);
          destruct ret_ty as [| | | |rty [|]| | | |]; try (exists out; split; [exact Hx | left; reflexivity]).
        destruct (clight_typeof a) as [| | | | |ety' n [|]| | |] eqn:Eta; try (exists out; split; [exact Hx | left; reflexivity]).
        destruct (is_lval_clight_expr a && btype_eqb ety ety' && btype_eqb ety rty) eqn:Eg; [|exists out; split; [exact Hx | left; reflexivity]].
        repeat rewrite andb_true_iff in Eg; destruct Eg as [[Hlv H1] H2]; apply btype_eqb_eq in H1; apply btype_eqb_eq in H2; subst ety' rty.
        simpl in Hx |- *; inv Hx;
          lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (to_clight_expr a) ?va |- _ =>
            assert (Hptr : exists b0 o0, va = Vptr b0 o0)
              by (destruct a; try discriminate; simpl in Hev, Eta; inv Hev;
                  lazymatch goal with Hdr : Clight.deref_loc _ _ _ _ _ _ |- _ =>
                    simpl in Hdr; subst; simpl in Hdr; inv Hdr; try discriminate;
                    try (lazymatch goal with Hlb : Cop.load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end);
                    eexists; eexists; reflexivity end);
            destruct Hptr as [b0 [o0 ->]];
            exists (ClightBigstep.Out_return (Some (Vptr b0 o0, Ctypes.Tpointer (to_ctype ety) Ctypes.noattr))); split;
            [eapply ClightBigstep.exec_Sreturn_some;
              eapply Clight.eval_Ebinop;
              [exact Hev | apply Clight.eval_Econst_int | rewrite to_clight_expr_typeof, Eta; apply sem_add_ptr_zero_int]
            |right; exists (Vptr b0 o0), ety, n; repeat split; rewrite to_clight_expr_typeof, Eta; reflexivity] end.
      + destruct v; try (exists out; split; [exact Hx | left; reflexivity]);
          destruct bty as [| |sg [|]| | | | | |]; try (exists out; split; [exact Hx | left; reflexivity]);
          destruct ty as [| | | |ety [|]| | | |]; try (exists out; split; [exact Hx | left; reflexivity]);
          destruct ret_ty as [| | | |rty [|]| | | |]; try (exists out; split; [exact Hx | left; reflexivity]).
        destruct (clight_typeof a) as [| | | | |ety' n [|]| | |] eqn:Eta; try (exists out; split; [exact Hx | left; reflexivity]).
        destruct (is_lval_clight_expr a && btype_eqb ety ety' && btype_eqb ety rty) eqn:Eg; [|exists out; split; [exact Hx | left; reflexivity]].
        repeat rewrite andb_true_iff in Eg; destruct Eg as [[Hlv H1] H2]; apply btype_eqb_eq in H1; apply btype_eqb_eq in H2; subst ety' rty.
        simpl in Hx |- *; inv Hx;
          lazymatch goal with Hev : Clight.eval_expr _ _ _ _ (to_clight_expr a) ?va |- _ =>
            assert (Hptr : exists b0 o0, va = Vptr b0 o0)
              by (destruct a; try discriminate; simpl in Hev, Eta; inv Hev;
                  lazymatch goal with Hdr : Clight.deref_loc _ _ _ _ _ _ |- _ =>
                    simpl in Hdr; subst; simpl in Hdr; inv Hdr; try discriminate;
                    try (lazymatch goal with Hlb : Cop.load_bitfield _ _ _ _ _ _ _ _ |- _ => inv Hlb end);
                    eexists; eexists; reflexivity end);
            destruct Hptr as [b0 [o0 ->]];
            exists (ClightBigstep.Out_return (Some (Vptr b0 o0, Ctypes.Tpointer (to_ctype ety) Ctypes.noattr))); split;
            [eapply ClightBigstep.exec_Sreturn_some;
              eapply Clight.eval_Ebinop;
              [exact Hev | apply Clight.eval_Econst_long | rewrite to_clight_expr_typeof, Eta; apply sem_add_ptr_zero_long]
            |right; exists (Vptr b0 o0), ety, n; repeat split; rewrite to_clight_expr_typeof, Eta; reflexivity] end.
    - inv Hx. }
  intros le m tr le' m' out Hx vres Hres.
  destruct (Hmain le m tr le' m' out Hx) as [out' [Hx' [->|[v [ety [n [-> [-> ->]]]]]]]].
  - exists out; split; [exact Hx' | exact Hres].
  - exists (ClightBigstep.Out_return (Some (v, Ctypes.Tpointer (to_ctype ety) Ctypes.noattr))); split; [exact Hx'|].
    inv Hres; unfold Cop.sem_cast in *; simpl in *; change Archi.ptr64 with true in *;
      destruct v; try discriminate;
      lazymatch goal with Hc : Some _ = Some _ |- _ => inv Hc end;
      (constructor; [discriminate | unfold Cop.sem_cast; simpl; change Archi.ptr64 with true; reflexivity]).
Qed.

(* ========================================================================= *)
(* 3. Clight register-temp volatile qualifier strip                          *)
(*    (unlocks ring_buffer.c and 5/7 volatile functions in freertos/tasks.c) *)
(* ========================================================================= *)

Definition btype_strip_vol (t : btype) : btype :=
  match t with
  | BTint sz sg _ => BTint sz sg false
  | BTlong sg _ => BTlong sg false
  | BTfloat fsz _ => BTfloat fsz false
  | BTpointer pt _ => BTpointer pt false
  | other => other
  end.

Fixpoint norm_tierc4_strip_temp_vol_expr (e : clight_expr) : clight_expr :=
  match e with
  | KETemp tid ty => KETemp tid (btype_strip_vol ty)
  | KEDeref a ty => KEDeref (norm_tierc4_strip_temp_vol_expr a) ty
  | KEAddrof a ty => KEAddrof (norm_tierc4_strip_temp_vol_expr a) ty
  | KEUnop op a ty => KEUnop op (norm_tierc4_strip_temp_vol_expr a) ty
  | KEBinop op a b ty =>
      KEBinop op (norm_tierc4_strip_temp_vol_expr a) (norm_tierc4_strip_temp_vol_expr b) ty
  | KECast a ty => KECast (norm_tierc4_strip_temp_vol_expr a) ty
  | KEField a fid ty => KEField (norm_tierc4_strip_temp_vol_expr a) fid ty
  | other => other
  end.

Fixpoint norm_tierc4_strip_temp_vol_clight (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv rhs =>
      KSAssign (norm_tierc4_strip_temp_vol_expr lv) (norm_tierc4_strip_temp_vol_expr rhs)
  | KSSet tid rhs => KSSet tid (norm_tierc4_strip_temp_vol_expr rhs)
  | KSCall ret fn args =>
      KSCall ret (norm_tierc4_strip_temp_vol_expr fn) (map norm_tierc4_strip_temp_vol_expr args)
  | KSVolatileLoad r a t => KSVolatileLoad r (norm_tierc4_strip_temp_vol_expr a) t
  | KSVolatileStore a r t =>
      KSVolatileStore (norm_tierc4_strip_temp_vol_expr a) (norm_tierc4_strip_temp_vol_expr r) t
  | KSSeq a b => KSSeq (norm_tierc4_strip_temp_vol_clight a) (norm_tierc4_strip_temp_vol_clight b)
  | KSIf c t f =>
      KSIf (norm_tierc4_strip_temp_vol_expr c)
        (norm_tierc4_strip_temp_vol_clight t) (norm_tierc4_strip_temp_vol_clight f)
  | KSLoop b i =>
      KSLoop (norm_tierc4_strip_temp_vol_clight b) (norm_tierc4_strip_temp_vol_clight i)
  | KSSwitch c cs =>
      KSSwitch (norm_tierc4_strip_temp_vol_expr c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc4_strip_temp_vol_clight b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc4_strip_temp_vol_clight b)
  | other => other
  end.

Definition ctype_same_unvol (t1 t2 : Ctypes.type) : Prop :=
  t1 = t2 \/
  (exists sz sg a1 a2, t1 = Ctypes.Tint sz sg a1 /\ t2 = Ctypes.Tint sz sg a2) \/
  (exists sg a1 a2, t1 = Ctypes.Tlong sg a1 /\ t2 = Ctypes.Tlong sg a2) \/
  (exists fsz a1 a2, t1 = Ctypes.Tfloat fsz a1 /\ t2 = Ctypes.Tfloat fsz a2) \/
  (exists pt a1 a2, t1 = Ctypes.Tpointer pt a1 /\ t2 = Ctypes.Tpointer pt a2).

Lemma norm_tierc4_strip_temp_vol_typeof : forall e,
  ctype_same_unvol (Clight.typeof (to_clight_expr (norm_tierc4_strip_temp_vol_expr e)))
                   (Clight.typeof (to_clight_expr e)).
Proof.
  intros e; destruct e; simpl; try (left; reflexivity).
  destruct ty; simpl; try (left; reflexivity).
  - right; left; eexists; eexists; eexists; eexists; split; reflexivity.
  - right; right; left; eexists; eexists; eexists; split; reflexivity.
  - right; right; right; left; eexists; eexists; eexists; split; reflexivity.
  - right; right; right; right; eexists; eexists; eexists; split; reflexivity.
Qed.

Lemma sem_cast_same_unvol : forall v t1 t1' t2 m,
  ctype_same_unvol t1 t1' ->
  Cop.sem_cast v t1 t2 m = Cop.sem_cast v t1' t2 m.
Proof.
  intros v t1 t1' t2 m [->|[[sz [sg [a1 [a2 [-> ->]]]]]|[[sg [a1 [a2 [-> ->]]]]|[[fsz [a1 [a2 [-> ->]]]]|[pt [a1 [a2 [-> ->]]]]]]]];
    unfold Cop.sem_cast, Cop.classify_cast; reflexivity.
Qed.

Lemma bool_val_same_unvol : forall v t1 t1' m,
  ctype_same_unvol t1 t1' ->
  Cop.bool_val v t1 m = Cop.bool_val v t1' m.
Proof.
  intros v t1 t1' m [->|[[sz [sg [a1 [a2 [-> ->]]]]]|[[sg [a1 [a2 [-> ->]]]]|[[fsz [a1 [a2 [-> ->]]]]|[pt [a1 [a2 [-> ->]]]]]]]];
    unfold Cop.bool_val, Cop.classify_bool; reflexivity.
Qed.

Lemma sem_switch_arg_same_unvol : forall v t1 t1',
  ctype_same_unvol t1 t1' ->
  Cop.sem_switch_arg v t1 = Cop.sem_switch_arg v t1'.
Proof.
  intros v t1 t1' [->|[[sz [sg [a1 [a2 [-> ->]]]]]|[[sg [a1 [a2 [-> ->]]]]|[[fsz [a1 [a2 [-> ->]]]]|[pt [a1 [a2 [-> ->]]]]]]]];
    unfold Cop.sem_switch_arg, Cop.classify_switch; reflexivity.
Qed.

Lemma classify_fun_same_unvol : forall t1 t1',
  ctype_same_unvol t1 t1' ->
  Cop.classify_fun t1 = Cop.classify_fun t1'.
Proof.
  intros t1 t1' [->|[[sz [sg [a1 [a2 [-> ->]]]]]|[[sg [a1 [a2 [-> ->]]]]|[[fsz [a1 [a2 [-> ->]]]]|[pt [a1 [a2 [-> ->]]]]]]]];
    unfold Cop.classify_fun; reflexivity.
Qed.

Lemma sem_unop_same_unvol : forall op v t1 t1' m,
  ctype_same_unvol t1 t1' ->
  Cop.sem_unary_operation op v t1 m = Cop.sem_unary_operation op v t1' m.
Proof.
  intros op v t1 t1' m [->|[[sz [sg [a1 [a2 [-> ->]]]]]|[[sg [a1 [a2 [-> ->]]]]|[[fsz [a1 [a2 [-> ->]]]]|[pt [a1 [a2 [-> ->]]]]]]]];
    destruct op; unfold Cop.sem_unary_operation, Cop.sem_notbool, Cop.sem_notint, Cop.sem_neg, Cop.sem_absfloat; reflexivity.
Qed.

Lemma typeconv_same_unvol : forall t1 t1',
  ctype_same_unvol t1 t1' ->
  ctype_same_unvol (Ctypes.typeconv t1) (Ctypes.typeconv t1').
Proof.
  intros t1 t1' [->|[[sz [sg [a1 [a2 [-> ->]]]]]|[[sg [a1 [a2 [-> ->]]]]|[[fsz [a1 [a2 [-> ->]]]]|[pt [a1 [a2 [-> ->]]]]]]]].
  - left; reflexivity.
  - destruct sz; simpl; [left; reflexivity | left; reflexivity | right; left; eexists; eexists; eexists; eexists; split; reflexivity | left; reflexivity].
  - right; right; left; eexists; eexists; eexists; split; reflexivity.
  - right; right; right; left; eexists; eexists; eexists; split; reflexivity.
  - right; right; right; right; eexists; eexists; eexists; split; reflexivity.
Qed.

Lemma sem_binop_same_unvol_l : forall ce op v1 t1 t1' v2 t2 m,
  ctype_same_unvol t1 t1' ->
  Cop.sem_binary_operation ce op v1 t1 v2 t2 m = Cop.sem_binary_operation ce op v1 t1' v2 t2 m.
Proof.
  intros ce op v1 t1 t1' v2 t2 m Hu.
  assert (Htc : forall x y, ctype_same_unvol x y -> Cop.classify_binarith x t2 = Cop.classify_binarith y t2 /\
    Cop.classify_add x t2 = Cop.classify_add y t2 /\
    Cop.classify_sub x t2 = Cop.classify_sub y t2 /\
    Cop.classify_shift x t2 = Cop.classify_shift y t2 /\
    Cop.classify_cmp x t2 = Cop.classify_cmp y t2).
  { intros x y [->|[[sz [sg [a1 [a2 [-> ->]]]]]|[[sg [a1 [a2 [-> ->]]]]|[[fsz [a1 [a2 [-> ->]]]]|[pt [a1 [a2 [-> ->]]]]]]]];
      repeat split; unfold Cop.classify_binarith, Cop.classify_add, Cop.classify_sub, Cop.classify_shift, Cop.classify_cmp;
      try destruct sz; reflexivity. }
  destruct (Htc t1 t1' Hu) as [Hba [Had [Hsu [Hsh Hcm]]]].
  destruct op;
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod,
           Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr, Cop.sem_cmp,
           Cop.sem_binarith, Cop.sem_shift;
    rewrite ?Had, ?Hsu, ?Hba, ?Hsh, ?Hcm;
    repeat match goal with |- context [Cop.sem_cast v1 t1 ?td m] => rewrite (sem_cast_same_unvol v1 t1 t1' td m Hu) end;
    reflexivity.
Qed.

Lemma sem_binop_same_unvol_r : forall ce op v1 t1 v2 t2 t2' m,
  ctype_same_unvol t2 t2' ->
  Cop.sem_binary_operation ce op v1 t1 v2 t2 m = Cop.sem_binary_operation ce op v1 t1 v2 t2' m.
Proof.
  intros ce op v1 t1 v2 t2 t2' m Hu.
  assert (Htc : forall x y, ctype_same_unvol x y -> Cop.classify_binarith t1 x = Cop.classify_binarith t1 y /\
    Cop.classify_add t1 x = Cop.classify_add t1 y /\
    Cop.classify_sub t1 x = Cop.classify_sub t1 y /\
    Cop.classify_shift t1 x = Cop.classify_shift t1 y /\
    Cop.classify_cmp t1 x = Cop.classify_cmp t1 y).
  { intros x y [->|[[sz [sg [a1 [a2 [-> ->]]]]]|[[sg [a1 [a2 [-> ->]]]]|[[fsz [a1 [a2 [-> ->]]]]|[pt [a1 [a2 [-> ->]]]]]]]];
      repeat split; unfold Cop.classify_binarith, Cop.classify_add, Cop.classify_sub, Cop.classify_shift, Cop.classify_cmp;
      destruct (Ctypes.typeconv t1); try destruct sz; reflexivity. }
  destruct (Htc t2 t2' Hu) as [Hba [Had [Hsu [Hsh Hcm]]]].
  destruct op;
    unfold Cop.sem_binary_operation, Cop.sem_add, Cop.sem_sub, Cop.sem_mul, Cop.sem_div, Cop.sem_mod,
           Cop.sem_and, Cop.sem_or, Cop.sem_xor, Cop.sem_shl, Cop.sem_shr, Cop.sem_cmp,
           Cop.sem_binarith, Cop.sem_shift;
    rewrite ?Had, ?Hsu, ?Hba, ?Hsh, ?Hcm;
    repeat match goal with |- context [Cop.sem_cast v2 t2 ?td m] => rewrite (sem_cast_same_unvol v2 t2 t2' td m Hu) end;
    reflexivity.
Qed.

Lemma norm_tierc4_strip_temp_vol_expr_sound : forall ge eenv le m,
  (forall e v,
    Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierc4_strip_temp_vol_expr e)) v ->
    Clight.eval_expr ge eenv le m (to_clight_expr e) v) /\
  (forall e loc ofs bf,
    Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_tierc4_strip_temp_vol_expr e)) loc ofs bf ->
    Clight.eval_lvalue ge eenv le m (to_clight_expr e) loc ofs bf).
Proof.
  intros ge eenv le m.
  assert (Hboth : forall e,
    (forall v, Clight.eval_expr ge eenv le m (to_clight_expr (norm_tierc4_strip_temp_vol_expr e)) v ->
       Clight.eval_expr ge eenv le m (to_clight_expr e) v) /\
    (forall loc ofs bf, Clight.eval_lvalue ge eenv le m (to_clight_expr (norm_tierc4_strip_temp_vol_expr e)) loc ofs bf ->
       Clight.eval_lvalue ge eenv le m (to_clight_expr e) loc ofs bf)).
  { induction e; split; intros; try exact H.
    - simpl in H |- *; inv H; [apply Clight.eval_Etempvar; eassumption | match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end].
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; destruct IHe as [IHev _];
        lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Ederef _ _) _ _ _ |- _ => inv Hl end;
        eapply Clight.eval_Elvalue; [eapply Clight.eval_Ederef; apply IHev; eassumption | eassumption].
    - simpl in H |- *; inv H; destruct IHe as [IHev _]; eapply Clight.eval_Ederef; apply IHev; eassumption.
    - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        destruct IHe as [_ IHlv]; eapply Clight.eval_Eaddrof; apply IHlv; eassumption.
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        destruct IHe as [IHev _]; eapply Clight.eval_Eunop;
        [apply IHev; eassumption | erewrite <- sem_unop_same_unvol; [eassumption | apply norm_tierc4_strip_temp_vol_typeof]].
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        destruct IHe1 as [IHev1 _]; destruct IHe2 as [IHev2 _]; eapply Clight.eval_Ebinop;
        [apply IHev1; eassumption | apply IHev2; eassumption
        |erewrite <- sem_binop_same_unvol_l; [erewrite <- sem_binop_same_unvol_r; [eassumption | apply norm_tierc4_strip_temp_vol_typeof] | apply norm_tierc4_strip_temp_vol_typeof]].
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hl end];
        destruct IHe as [IHev _]; eapply Clight.eval_Ecast;
        [apply IHev; eassumption | erewrite <- sem_cast_same_unvol; [eassumption | apply norm_tierc4_strip_temp_vol_typeof]].
    - simpl in H |- *; inv H.
    - simpl in H |- *; inv H; destruct IHe as [IHev _];
        pose proof (norm_tierc4_strip_temp_vol_typeof e) as Htu;
        eapply Clight.eval_Elvalue; [|eassumption];
        lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Efield _ _ _) _ _ _ |- _ => inv Hl end;
        [destruct Htu as [Heq|[[? [? [? [? [Ht _]]]]]|[[? [? [? [Ht _]]]]|[[? [? [? [Ht _]]]]|[? [? [? [Ht _]]]]]]]]; try congruence;
         eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite <- Heq; eassumption | eassumption | eassumption]
        |destruct Htu as [Heq|[[? [? [? [? [Ht _]]]]]|[[? [? [? [Ht _]]]]|[[? [? [? [Ht _]]]]|[? [? [? [Ht _]]]]]]]]; try congruence;
         eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite <- Heq; eassumption | eassumption | eassumption]].
    - simpl in H |- *; inv H; destruct IHe as [IHev _];
        pose proof (norm_tierc4_strip_temp_vol_typeof e) as Htu;
        [destruct Htu as [Heq|[[? [? [? [? [Ht _]]]]]|[[? [? [? [Ht _]]]]|[[? [? [? [Ht _]]]]|[? [? [? [Ht _]]]]]]]]; try congruence;
         eapply Clight.eval_Efield_struct; [apply IHev; eassumption | rewrite <- Heq; eassumption | eassumption | eassumption]
        |destruct Htu as [Heq|[[? [? [? [? [Ht _]]]]]|[[? [? [? [Ht _]]]]|[[? [? [? [Ht _]]]]|[? [? [? [Ht _]]]]]]]]; try congruence;
         eapply Clight.eval_Efield_union; [apply IHev; eassumption | rewrite <- Heq; eassumption | eassumption | eassumption]]. }
  split; intros e; apply Hboth.
Qed.

Lemma norm_tierc4_strip_temp_vol_exprlist_sound : forall ge eenv le m es tys vs,
  Clight.eval_exprlist ge eenv le m (map to_clight_expr (map norm_tierc4_strip_temp_vol_expr es)) tys vs ->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr es) tys vs.
Proof.
  intros ge eenv le m es; induction es as [|eh et IH]; intros tys vs H; simpl in *; inv H; [constructor|];
    econstructor;
    [apply (proj1 (norm_tierc4_strip_temp_vol_expr_sound ge eenv le m)); eassumption
    |erewrite <- sem_cast_same_unvol; [eassumption | apply norm_tierc4_strip_temp_vol_typeof]
    |apply IH; eassumption].
Qed.

Lemma norm_tierc4_strip_temp_vol_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc4_strip_temp_vol_clight s)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hx; cbn [norm_tierc4_strip_temp_vol_clight] in *; try exact Hx.
  - lazymatch goal with |- context [KSAssign ?lv _] =>
      simpl in Hx |- *; inv Hx;
      assert (Hlv_ty : Clight.typeof (to_clight_expr (norm_tierc4_strip_temp_vol_expr lv)) = Clight.typeof (to_clight_expr lv))
        by (destruct lv; try reflexivity; simpl in *; lazymatch goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Etempvar _ _) _ _ _ |- _ => inv Hl end);
      eapply ClightBigstep.exec_Sassign;
        [eapply (proj2 (norm_tierc4_strip_temp_vol_expr_sound _ _ _ _)); eassumption
        |eapply (proj1 (norm_tierc4_strip_temp_vol_expr_sound _ _ _ _)); eassumption
        |rewrite <- Hlv_ty; erewrite <- sem_cast_same_unvol; [eassumption | apply norm_tierc4_strip_temp_vol_typeof]
        |rewrite <- Hlv_ty; eassumption] end.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sset; eapply (proj1 (norm_tierc4_strip_temp_vol_expr_sound _ _ _ _)); eassumption.
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Scall;
      [erewrite <- classify_fun_same_unvol; [eassumption | apply norm_tierc4_strip_temp_vol_typeof]
      |eapply (proj1 (norm_tierc4_strip_temp_vol_expr_sound _ _ _ _)); eassumption
      |apply norm_tierc4_strip_temp_vol_exprlist_sound; eassumption
      |eassumption | eassumption | eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [eapply (norm_tierc4_strip_temp_vol_exprlist_sound _ _ _ _ [_]); eassumption | eassumption].
  - simpl in Hx |- *; inv Hx; eapply ClightBigstep.exec_Sbuiltin;
      [eapply (norm_tierc4_strip_temp_vol_exprlist_sound _ _ _ _ [_; _]); eassumption | eassumption].
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse;
      [eapply (proj1 (norm_tierc4_strip_temp_vol_expr_sound _ _ _ _)); eassumption
      |erewrite <- bool_val_same_unvol; [eassumption | apply norm_tierc4_strip_temp_vol_typeof]
      |apply IHs1; eassumption
      |eapply (proj1 (norm_tierc4_strip_temp_vol_expr_sound _ _ _ _)); eassumption
      |erewrite <- bool_val_same_unvol; [eassumption | apply norm_tierc4_strip_temp_vol_typeof]
      |apply IHs2; eassumption].
  - eapply exec_Sloop_exact_sim; [exact IHs1 | exact IHs2 | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor;
      [eapply (proj1 (norm_tierc4_strip_temp_vol_expr_sound _ _ _ _)); eassumption
      |erewrite <- sem_switch_arg_same_unvol; [eassumption | apply norm_tierc4_strip_temp_vol_typeof]
      |eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption];
       match goal with Hca : clight_cases_all _ ?cs |- _ =>
         clear - Hca; induction cs as [|[k b] tl IHc]; simpl in *; [exact I | destruct Hca as [Hb Htl]; repeat split; [exact Hb | apply IHc; exact Htl]] end].
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 4. Clight adjacent KSSet -> KSAssign (KEVar) inlining (unlocks asn1parse) *)
(* ========================================================================= *)

Definition try_set_assign_var_seq (after : ident -> bool) (a b : clight_stmt) : clight_stmt :=
  match a, b with
  | KSSet kid rhs, KSAssign (KEVar vid ty) (KETemp kid' ty1) =>
      if Z.gtb kid 0 && Pos.eqb (pos_of_z kid) (pos_of_z kid') &&
         btype_eqb (clight_typeof rhs) ty1 &&
         negb (sc_expr_reads_id (pos_of_z kid) rhs) &&
         negb (btype_volatile ty) &&
         negb (after (pos_of_z kid)) then
        KSAssign (KEVar vid ty) rhs
      else KSSeq a b
  | KSSet kid rhs, KSSeq (KSAssign (KEVar vid ty) (KETemp kid' ty1)) rest =>
      if Z.gtb kid 0 && Pos.eqb (pos_of_z kid) (pos_of_z kid') &&
         btype_eqb (clight_typeof rhs) ty1 &&
         negb (sc_expr_reads_id (pos_of_z kid) rhs) &&
         negb (sc_stmt_reads_id (pos_of_z kid) rest) &&
         negb (btype_volatile ty) &&
         negb (after (pos_of_z kid)) then
        KSSeq (KSAssign (KEVar vid ty) rhs) rest
      else KSSeq a b
  | _, _ => KSSeq a b
  end.

Fixpoint clight_expr_eqb (e1 e2 : clight_expr) : bool :=
  match e1, e2 with
  | KEConstInt v1 t1, KEConstInt v2 t2 => Z.eqb v1 v2 && btype_eqb t1 t2
  | KEConstLong v1 t1, KEConstLong v2 t2 => Z.eqb v1 v2 && btype_eqb t1 t2
  | KEConstFloat32 v1 t1, KEConstFloat32 v2 t2 => Z.eqb v1 v2 && btype_eqb t1 t2
  | KEConstFloat64 v1 t1, KEConstFloat64 v2 t2 => Z.eqb v1 v2 && btype_eqb t1 t2
  | KEVar id1 t1, KEVar id2 t2 => Z.eqb id1 id2 && btype_eqb t1 t2
  | KETemp id1 t1, KETemp id2 t2 => Z.eqb id1 id2 && btype_eqb t1 t2
  | KEDeref a1 t1, KEDeref a2 t2 => clight_expr_eqb a1 a2 && btype_eqb t1 t2
  | KEAddrof a1 t1, KEAddrof a2 t2 => clight_expr_eqb a1 a2 && btype_eqb t1 t2
  | KEUnop o1 a1 t1, KEUnop o2 a2 t2 => bunop_eqb o1 o2 && clight_expr_eqb a1 a2 && btype_eqb t1 t2
  | KEBinop o1 a1 b1 t1, KEBinop o2 a2 b2 t2 => bbinop_eqb o1 o2 && clight_expr_eqb a1 a2 && clight_expr_eqb b1 b2 && btype_eqb t1 t2
  | KECast a1 t1, KECast a2 t2 => clight_expr_eqb a1 a2 && btype_eqb t1 t2
  | KEField a1 f1 t1, KEField a2 f2 t2 => clight_expr_eqb a1 a2 && Z.eqb f1 f2 && btype_eqb t1 t2
  | KESizeof a1 t1, KESizeof a2 t2 => btype_eqb a1 a2 && btype_eqb t1 t2
  | KEAlignof a1 t1, KEAlignof a2 t2 => btype_eqb a1 a2 && btype_eqb t1 t2
  | _, _ => false
  end.

Definition opt_z_eqb_c4 (o1 o2 : option Z) : bool :=
  match o1, o2 with
  | None, None => true
  | Some a, Some b => Z.eqb a b
  | _, _ => false
  end.

Fixpoint clight_expr_list_eqb (l1 l2 : list clight_expr) : bool :=
  match l1, l2 with
  | nil, nil => true
  | a :: t1, b :: t2 => clight_expr_eqb a b && clight_expr_list_eqb t1 t2
  | _, _ => false
  end.

Fixpoint clight_stmt_eqb (s1 s2 : clight_stmt) : bool :=
  match s1, s2 with
  | KSSkip, KSSkip => true
  | KSAssign l1 r1, KSAssign l2 r2 => clight_expr_eqb l1 l2 && clight_expr_eqb r1 r2
  | KSSet t1 r1, KSSet t2 r2 => Z.eqb t1 t2 && clight_expr_eqb r1 r2
  | KSCall o1 f1 a1, KSCall o2 f2 a2 => opt_z_eqb_c4 o1 o2 && clight_expr_eqb f1 f2 && clight_expr_list_eqb a1 a2
  | KSVolatileLoad r1 a1 t1, KSVolatileLoad r2 a2 t2 => Z.eqb r1 r2 && clight_expr_eqb a1 a2 && btype_eqb t1 t2
  | KSVolatileStore a1 r1 t1, KSVolatileStore a2 r2 t2 => clight_expr_eqb a1 a2 && clight_expr_eqb r1 r2 && btype_eqb t1 t2
  | KSSeq a1 b1, KSSeq a2 b2 => clight_stmt_eqb a1 a2 && clight_stmt_eqb b1 b2
  | KSIf c1 t1 f1, KSIf c2 t2 f2 => clight_expr_eqb c1 c2 && clight_stmt_eqb t1 t2 && clight_stmt_eqb f1 f2
  | KSLoop b1 i1, KSLoop b2 i2 => clight_stmt_eqb b1 b2 && clight_stmt_eqb i1 i2
  | KSSwitch c1 cs1, KSSwitch c2 cs2 =>
      clight_expr_eqb c1 c2 &&
      (fix go l1 l2 :=
         match l1, l2 with
         | nil, nil => true
         | (k1, b1) :: t1, (k2, b2) :: t2 => opt_z_eqb_c4 k1 k2 && clight_stmt_eqb b1 b2 && go t1 t2
         | _, _ => false
         end) cs1 cs2
  | KSBreak, KSBreak => true
  | KSContinue, KSContinue => true
  | KSReturn None, KSReturn None => true
  | KSReturn (Some e1), KSReturn (Some e2) => clight_expr_eqb e1 e2
  | KSAsm c1, KSAsm c2 => Z.eqb c1 c2
  | KSGoto l1, KSGoto l2 => Z.eqb l1 l2
  | KSLabel l1 b1, KSLabel l2 b2 => Z.eqb l1 l2 && clight_stmt_eqb b1 b2
  | _, _ => false
  end.

Lemma clight_expr_eqb_eq : forall e1 e2, clight_expr_eqb e1 e2 = true -> e1 = e2.
Proof.
  induction e1; destruct e2; simpl; intro H; try discriminate;
    repeat rewrite andb_true_iff in H;
    repeat match goal with H0 : _ /\ _ |- _ => destruct H0 end;
    repeat match goal with
    | H0 : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H0; subst
    | H0 : btype_eqb _ _ = true |- _ => apply btype_eqb_eq in H0; subst
    | H0 : bunop_eqb _ _ = true |- _ => destruct op, op0; try discriminate
    | H0 : bbinop_eqb _ _ = true |- _ => destruct op, op0; try discriminate
    | H0 : clight_expr_eqb _ _ = true |- _ =>
        match goal with IH : forall _, clight_expr_eqb _ _ = true -> _ |- _ => apply IH in H0; subst end
    end; reflexivity.
Qed.

Lemma clight_expr_list_eqb_eq : forall l1 l2, clight_expr_list_eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|a t1 IH]; destruct l2 as [|b t2]; simpl; intro H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as [Hab Htl]; rewrite (clight_expr_eqb_eq _ _ Hab), (IH _ Htl); reflexivity.
Qed.

Lemma opt_z_eqb_c4_eq : forall o1 o2, opt_z_eqb_c4 o1 o2 = true -> o1 = o2.
Proof.
  intros [a|] [b|] H; simpl in H; try discriminate; [apply Z.eqb_eq in H; subst |]; reflexivity.
Qed.

Lemma clight_stmt_eqb_eq : forall s1 s2, clight_stmt_eqb s1 s2 = true -> s1 = s2.
Proof.
  intro s1; induction s1 using clight_stmt_ind_full; destruct s2;
    try (match goal with oe : option clight_expr |- _ => destruct oe end);
    simpl; intro Heq; try discriminate; try reflexivity;
    try (match goal with oe : option clight_expr |- _ => destruct oe; simpl in Heq; try discriminate; try reflexivity end);
    repeat rewrite andb_true_iff in Heq;
    repeat match goal with H0 : _ /\ _ |- _ => destruct H0 end;
    repeat match goal with
    | H0 : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H0; subst
    | H0 : btype_eqb _ _ = true |- _ => apply btype_eqb_eq in H0; subst
    | H0 : opt_z_eqb_c4 _ _ = true |- _ => apply opt_z_eqb_c4_eq in H0; subst
    | H0 : clight_expr_eqb _ _ = true |- _ => apply clight_expr_eqb_eq in H0; subst
    | H0 : clight_expr_list_eqb _ _ = true |- _ => apply clight_expr_list_eqb_eq in H0; subst
    end;
    try solve [f_equal; match goal with IH : forall _, clight_stmt_eqb ?a _ = true -> _ |- ?a = _ => apply IH; eassumption end].
  - f_equal; lazymatch goal with Hca : clight_cases_all _ ?cs1, Hgo : _ = true |- _ =>
      clear - Hca Hgo; revert cases0 Hgo; induction cs1 as [|[k1 b1] t1 IHc]; destruct cases0 as [|[k2 b2] t2];
        simpl; intro Hgo; try discriminate; [reflexivity|];
      destruct Hca as [Hb Htl]; repeat rewrite andb_true_iff in Hgo; destruct Hgo as [[Hk Hb'] Hrest];
      rewrite (opt_z_eqb_c4_eq _ _ Hk), (Hb _ Hb'), (IHc Htl _ Hrest); reflexivity end.
Qed.

Fixpoint norm_tierc4_set_assign_var_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq a b =>
      let b' := norm_tierc4_set_assign_var_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      let a' := norm_tierc4_set_assign_var_aux la a in
      try_set_assign_var_seq after a' b'
  | KSIf c t f => KSIf c (norm_tierc4_set_assign_var_aux after t) (norm_tierc4_set_assign_var_aux after f)
  | KSLoop b i =>
      let b0 := norm_tierc4_set_assign_var_aux after b in
      let i0 := norm_tierc4_set_assign_var_aux after i in
      let la0 := fun id => sc_stmt_reads_id id b0 || sc_stmt_reads_id id i0 || after id in
      let b1 := norm_tierc4_set_assign_var_aux la0 b in
      let i1 := norm_tierc4_set_assign_var_aux la0 i in
      if clight_stmt_eqb b1 b0 && clight_stmt_eqb i1 i0 then
        KSLoop b1 i1
      else
        let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
        KSLoop (norm_tierc4_set_assign_var_aux la b) (norm_tierc4_set_assign_var_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc4_set_assign_var_aux la b) :: go tl end) cs)
  | KSLabel l b => KSLabel l (norm_tierc4_set_assign_var_aux after b)
  | other => other
  end.

Definition norm_tierc4_set_assign_var_clight (s : clight_stmt) : clight_stmt :=
  norm_tierc4_set_assign_var_aux (fun _ => false) s.

Lemma try_set_assign_var_seq_reads_sub : forall after a b id,
  sc_stmt_reads_id id (try_set_assign_var_seq after a b) = true ->
  sc_stmt_reads_id id (KSSeq a b) = true.
Proof.
  intros after a b id Hr; unfold try_set_assign_var_seq in Hr.
  destruct a as [| |kid rhs| | | | | | | | | | | | |]; try exact Hr.
  destruct b as [|lv rv| | | | |b1 rest| | | | | | | | |]; try exact Hr.
  - destruct lv as [| | | |vid ty| | | | | | | | |]; try exact Hr.
    destruct rv as [| | | | |kid' ty1| | | | | | | |]; try exact Hr.
    destruct (Z.gtb kid 0 && Pos.eqb (pos_of_z kid) (pos_of_z kid') &&
              btype_eqb (clight_typeof rhs) ty1 &&
              negb (sc_expr_reads_id (pos_of_z kid) rhs) &&
              negb (btype_volatile ty) &&
              negb (after (pos_of_z kid))); [|exact Hr].
    simpl in Hr |- *; rewrite Hr; reflexivity.
  - destruct b1 as [|lv rv| | | | | | | | | | | | | |]; try exact Hr.
    destruct lv as [| | | |vid ty| | | | | | | | |]; try exact Hr.
    destruct rv as [| | | | |kid' ty1| | | | | | | |]; try exact Hr.
    destruct (Z.gtb kid 0 && Pos.eqb (pos_of_z kid) (pos_of_z kid') &&
              btype_eqb (clight_typeof rhs) ty1 &&
              negb (sc_expr_reads_id (pos_of_z kid) rhs) &&
              negb (sc_stmt_reads_id (pos_of_z kid) rest) &&
              negb (btype_volatile ty) &&
              negb (after (pos_of_z kid))); [|exact Hr].
    simpl in Hr |- *; repeat rewrite orb_true_iff in *; tauto.
Qed.

Lemma norm_tierc4_set_assign_var_reads_sub : forall s after id,
  sc_stmt_reads_id id (norm_tierc4_set_assign_var_aux after s) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id Hr;
    cbn [norm_tierc4_set_assign_var_aux] in Hr; try exact Hr.
  - apply try_set_assign_var_seq_reads_sub in Hr; simpl in Hr |- *.
    apply orb_true_iff in Hr as [H1|H2];
      [rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity].
  - simpl in Hr |- *; repeat rewrite orb_true_iff in Hr |- *.
    destruct Hr as [[Hc|Ht]|Hf];
      [left; left; exact Hc | left; right; apply IHs1 in Ht; exact Ht | right; apply IHs2 in Hf; exact Hf].
  - cbv zeta in Hr;
    destruct (clight_stmt_eqb (norm_tierc4_set_assign_var_aux (fun id0 => sc_stmt_reads_id id0 (norm_tierc4_set_assign_var_aux after s1) || sc_stmt_reads_id id0 (norm_tierc4_set_assign_var_aux after s2) || after id0) s1) (norm_tierc4_set_assign_var_aux after s1) &&
              clight_stmt_eqb (norm_tierc4_set_assign_var_aux (fun id0 => sc_stmt_reads_id id0 (norm_tierc4_set_assign_var_aux after s1) || sc_stmt_reads_id id0 (norm_tierc4_set_assign_var_aux after s2) || after id0) s2) (norm_tierc4_set_assign_var_aux after s2));
    simpl in Hr |- *; apply orb_true_iff in Hr as [H1|H2];
      [rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity
      |rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity].
  - cbn [sc_stmt_reads_id] in Hr |- *; apply orb_true_iff in Hr as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    rewrite orb_true_iff; right;
    set (la := fun id0 : ident => sc_cases_reads_id id0 cases || after id0);
    change (fun id0 : ident => sc_cases_reads_id id0 cases || after id0) with la in Hcs;
    clearbody la;
    lazymatch goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca Hcs; induction cases as [|[k b0] tl IHc]; simpl in Hcs |- *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [H1|H2];
      [rewrite (Hb la id H1); reflexivity | rewrite (IHc Htl H2), orb_true_r; reflexivity] end.
  - apply IHs in Hr; exact Hr.
Qed.

Lemma try_set_assign_var_seq_sound : forall fe ge e after a b P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (try_set_assign_var_seq after a b) (KSSeq a b) P.
Proof.
  intros fe ge e after a b P Hna; unfold try_set_assign_var_seq.
  destruct a as [| |kid rhs| | | | | | | | | | | | |]; try apply clight_te_sim_id.
  destruct b as [|lv rv| | | | |b1 rest| | | | | | | | |]; try apply clight_te_sim_id.
  - destruct lv as [| | | |vid ty| | | | | | | | |]; try apply clight_te_sim_id.
    destruct rv as [| | | | |kid' ty1| | | | | | | |]; try apply clight_te_sim_id.
    destruct (Z.gtb kid 0 && Pos.eqb (pos_of_z kid) (pos_of_z kid') &&
              btype_eqb (clight_typeof rhs) ty1 &&
              negb (sc_expr_reads_id (pos_of_z kid) rhs) &&
              negb (btype_volatile ty) &&
              negb (after (pos_of_z kid))) eqn:Eg; [|apply clight_te_sim_id].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[_ Hkk'] Hty] Hnr] _] Hna_k].
    apply Pos.eqb_eq in Hkk'; apply btype_eqb_eq in Hty; subst ty1;
      apply negb_true_iff in Hnr; apply negb_true_iff in Hna_k.
    intros le1 le2 m tr le1' m' out Hx Hag; simpl in Hx; inv Hx.
    lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ m (Clight.Evar _ _) ?loc ?ofs ?bf,
                        Hrv : Clight.eval_expr _ _ _ m (to_clight_expr rhs) ?vr,
                        Hca : Cop.sem_cast ?vr _ _ m = Some ?vc,
                        Has : Clight.assign_loc _ _ m ?loc ?ofs ?bf ?vc m' |- _ =>
      assert (Hrv2 : Clight.eval_expr ge e le2 m (to_clight_expr rhs) vr)
        by (eapply (proj1 (eval_expr_te_agree ge e m le1' le2)); [exact Hrv | reflexivity | intros id Hid; apply Hag; left; exact Hid]);
      set (le2s := Maps.PTree.set (pos_of_z kid) vr le2);
      assert (Hlv2 : Clight.eval_lvalue ge e le2s m (Clight.Evar (pos_of_z vid) (to_ctype ty)) loc ofs bf)
        by (inv Hlv; [eapply Clight.eval_Evar_local; eassumption | eapply Clight.eval_Evar_global; eassumption]);
      exists le2s; split;
      [ cbn [to_clight_stmt]; rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1;
        [ eapply ClightBigstep.exec_Sset; exact Hrv2
        | eapply ClightBigstep.exec_Sassign;
          [ exact Hlv2
          | apply Clight.eval_Etempvar; unfold le2s; rewrite <- Hkk', Maps.PTree.gss; reflexivity
          | rewrite to_clight_expr_typeof in Hca; exact Hca
          | exact Has ] ]
      | intros id Hp; unfold le2s; rewrite Maps.PTree.gso; [apply Hag; right; exact Hp | intro Heq; subst; exact (Hna _ Hna_k Hp)] ] end.
  - destruct b1 as [|lv rv| | | | | | | | | | | | | |]; try apply clight_te_sim_id.
    destruct lv as [| | | |vid ty| | | | | | | | |]; try apply clight_te_sim_id.
    destruct rv as [| | | | |kid' ty1| | | | | | | |]; try apply clight_te_sim_id.
    destruct (Z.gtb kid 0 && Pos.eqb (pos_of_z kid) (pos_of_z kid') &&
              btype_eqb (clight_typeof rhs) ty1 &&
              negb (sc_expr_reads_id (pos_of_z kid) rhs) &&
              negb (sc_stmt_reads_id (pos_of_z kid) rest) &&
              negb (btype_volatile ty) &&
              negb (after (pos_of_z kid))) eqn:Eg; [|apply clight_te_sim_id].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[[[_ Hkk'] Hty] Hnr] Hnrst] _] Hna_k].
    apply Pos.eqb_eq in Hkk'; apply btype_eqb_eq in Hty; subst ty1;
      apply negb_true_iff in Hnr; apply negb_true_iff in Hnrst; apply negb_true_iff in Hna_k.
    intros le1 le2 m tr le1' m' out Hx Hag; simpl in Hx; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv H; contradiction end].
    lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sassign _ _) _ _ ?m1 ClightBigstep.Out_normal,
                        Hr : ClightBigstep.exec_stmt _ _ _ _ ?m1 (to_clight_stmt rest) ?tr2 le1' m' out |- _ =>
      inv Ha;
      lazymatch goal with Hlv : Clight.eval_lvalue _ _ ?le0 m (Clight.Evar _ _) ?loc ?ofs ?bf,
                          Hrv : Clight.eval_expr _ _ ?le0 m (to_clight_expr rhs) ?vr,
                          Hca : Cop.sem_cast ?vr _ _ m = Some ?vc,
                          Has : Clight.assign_loc _ _ m ?loc ?ofs ?bf ?vc m1 |- _ =>
        assert (Hrv2 : Clight.eval_expr ge e le2 m (to_clight_expr rhs) vr)
          by (eapply (proj1 (eval_expr_te_agree ge e m le0 le2)); [exact Hrv | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
        set (le2s := Maps.PTree.set (pos_of_z kid) vr le2);
        assert (Hlv2 : Clight.eval_lvalue ge e le2s m (Clight.Evar (pos_of_z vid) (to_ctype ty)) loc ofs bf)
          by (inv Hlv; [eapply Clight.eval_Evar_local; eassumption | eapply Clight.eval_Evar_global; eassumption]);
        assert (Hrag : te_agree_on (fun id => sc_stmt_reads_id id rest = true \/ P id) le0 le2s)
          by (intros id Hid; unfold le2s; rewrite Maps.PTree.gso;
              [apply Hag; destruct Hid as [Hrd|Hp]; [left; simpl; rewrite Hrd, orb_true_r; reflexivity | right; exact Hp]
              |intro Heq; subst; destruct Hid as [Hrd|Hp]; [congruence | exact (Hna _ Hna_k Hp)]]);
        destruct (exec_stmt_te_agree fe ge e rest le0 le2s m1 tr2 le1' m' out Hr
                    (fun id => sc_stmt_reads_id id rest = true \/ P id)
                    (fun _ H => or_introl H) Hrag) as [le2' [Hrt2 Hag2]];
        exists le2'; split;
        [ cbn [to_clight_stmt]; rewrite !E0_left; rewrite <- (E0_left tr2); eapply ClightBigstep.exec_Sseq_1;
          [ eapply ClightBigstep.exec_Sset; exact Hrv2
          | rewrite <- (E0_left tr2); eapply ClightBigstep.exec_Sseq_1;
            [ eapply ClightBigstep.exec_Sassign;
              [ exact Hlv2
              | apply Clight.eval_Etempvar; unfold le2s; rewrite <- Hkk', Maps.PTree.gss; reflexivity
              | rewrite to_clight_expr_typeof in Hca; exact Hca
              | exact Has ]
            | exact Hrt2 ] ]
        | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp ] end end.
Qed.

Lemma clight_te_sim_trans_c4 : forall fe ge e s1 s2 s3 P,
  clight_te_sim fe ge e s1 s2 P ->
  clight_te_sim fe ge e s2 s3 P ->
  clight_te_sim fe ge e s1 s3 P.
Proof.
  intros fe ge e s1 s2 s3 P H1 H2 le1 le2 m tr le1' m' out Hx Hag.
  destruct (H1 le1 le2 m tr le1' m' out Hx Hag) as [le2a [Hx2 Hag1]].
  destruct (H2 le2 le2 m tr le2a m' out Hx2 (te_agree_on_refl _ _)) as [le2' [Hx3 Hag2]].
  exists le2'; split; [exact Hx3 | eapply te_agree_on_trans; [exact Hag1 | exact Hag2]].
Qed.

Lemma norm_tierc4_set_assign_var_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierc4_set_assign_var_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna;
    cbn [norm_tierc4_set_assign_var_aux]; try apply clight_te_sim_id.
  - cbv zeta.
    eapply clight_te_sim_trans_c4; [apply try_set_assign_var_seq_sound; exact Hna|].
    apply clight_te_sim_seq.
    + apply IHs1; intros id Hf [Hr|Hp]; apply orb_false_iff in Hf as [Hb Ha]; [congruence | exact (Hna id Ha Hp)].
    + apply IHs2; exact Hna.
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna.
  - cbv zeta.
    set (b0 := norm_tierc4_set_assign_var_aux after s1);
    set (i0 := norm_tierc4_set_assign_var_aux after s2);
    set (la0 := fun id : ident => sc_stmt_reads_id id b0 || sc_stmt_reads_id id i0 || after id);
    set (b1 := norm_tierc4_set_assign_var_aux la0 s1);
    set (i1 := norm_tierc4_set_assign_var_aux la0 s2);
    destruct (clight_stmt_eqb b1 b0 && clight_stmt_eqb i1 i0) eqn:Efp.
    + apply andb_true_iff in Efp as [Eb Ei]; apply clight_stmt_eqb_eq in Eb; apply clight_stmt_eqb_eq in Ei.
      assert (Hna_la0 : forall id, la0 id = false -> ~ (sc_stmt_reads_id id b1 = true \/ sc_stmt_reads_id id i1 = true \/ P id))
        by (intros id Hf [H1|[H2|Hp]]; unfold la0 in Hf; apply orb_false_iff in Hf as [H12 Ha]; apply orb_false_iff in H12 as [Hb0 Hi0];
            [rewrite Eb in H1; congruence | rewrite Ei in H2; congruence | exact (Hna id Ha Hp)]).
      apply clight_te_sim_loop; [apply IHs1 | apply IHs2]; exact Hna_la0.
    + set (la := fun id : ident => sc_stmt_reads_id id s1 || sc_stmt_reads_id id s2 || after id);
      assert (Hna_la : forall id, la id = false -> ~ (sc_stmt_reads_id id (norm_tierc4_set_assign_var_aux la s1) = true \/ sc_stmt_reads_id id (norm_tierc4_set_assign_var_aux la s2) = true \/ P id))
        by (intros id Hf [H1|[H2|Hp]]; unfold la in Hf; apply orb_false_iff in Hf as [H12 Ha]; apply orb_false_iff in H12 as [Hs1 Hs2];
            [pose proof (norm_tierc4_set_assign_var_reads_sub s1 la id H1); congruence
            |pose proof (norm_tierc4_set_assign_var_reads_sub s2 la id H2); congruence
            |exact (Hna id Ha Hp)]);
      apply clight_te_sim_loop; [apply IHs1 | apply IHs2]; exact Hna_la.
  - set (la := fun id : ident => sc_cases_reads_id id cases || after id);
    set (Psw := fun id : ident => sc_cases_reads_id id ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc4_set_assign_var_aux la b) :: go tl end) cases) = true \/ P id);
    assert (Hna_la : forall id, la id = false -> ~ Psw id)
      by (intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hcs Ha];
          [pose proof (sc_cases_reads_id_map_sub _ cases id (fun b => norm_tierc4_set_assign_var_reads_sub b la id) Hr); congruence | exact (Hna id Ha Hp)]);
    eapply clight_te_sim_switch; fold Psw; clearbody Psw la;
    lazymatch goal with Hca : clight_cases_all _ ?cs |- _ =>
      clear - Hca Hna_la; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; split; [apply Hb; exact Hna_la | apply IHc; exact Htl] end.
  - intros le1 le2 m tr le1' m' out Hx Hag; simpl in Hx; inv Hx.
Qed.

Lemma norm_tierc4_set_assign_var_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierc4_set_assign_var_clight s)) tr le' m' out ->
  exists le_orig', ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le_orig' m' out.
Proof.
  intros fe ge e s le m tr le' m' out Hx.
  destruct (norm_tierc4_set_assign_var_aux_sound fe ge e s (fun _ => false) (fun _ => False) (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _)) as [le2 [H2 _]]; exists le2; exact H2.
Qed.


