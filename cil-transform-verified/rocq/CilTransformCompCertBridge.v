(** * CilTransformCompCertBridge: CilTransform_core over upstream CompCert 3.18

    Direct bridges to [compcert.lib.Integers], [compcert.common.Values]
    and [compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}] (no
    mirror). [ClightBigstep.exec_stmt] has no [goto]; the bridge covers
    the goto-free fragments of the lowering:
    - short-circuit [&&] lowered to [Sifthenelse] (as CompCert's own
      [SimplExpr]): a false left operand stores [0] without evaluating
      the right operand ([bridge_and_short_circuit]), a true one stores
      [b != 0] ([bridge_and_right]);
    - [x = c ? -1 : 0u] with [long long x]: casting through the common
      type [unsigned int] gives [4294967295], the direct cast of the
      branch gives [-1] ([bridge_cond_tresult_cast]), and these are the
      values of the source and upstream models (#243);
    - [_Bool] stores: [Cop.sem_cast] of any [unsigned char] value to
      [_Bool] is [conv KBool] ([bridge_bool_cast_conv]), so the store of
      [2] that the collapsed call performs is not a C conversion (#244);
    - unrolling: for a loop body that never ends by [break] / [continue],
      every execution of [Sloop s Sskip] is an execution of
      [Ssequence s (Sloop s Sskip)] with the same trace, memory,
      temporaries and outcome ([bridge_unroll_once]; the general case
      with [break] / [continue] needs labels and is proved on [CtLang]
      in [CtUnroll.unroll_sound]).

    Zero custom axioms; the only parameters are CompCert's
    [Events.external_functions_sem] / [inline_assembly_sem]. *)

From Stdlib Require Import ZArith Bool List.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Events Globalenvs Ctypes Cop Clight ClightBigstep.
From CilTransformVerified Require Import CtTypes CtLower.
Import ListNotations.

Section BRIDGE.

Variable fe : genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop.
Variable ge : genv.

Definition c_int : type := Tint I32 Signed noattr.
Definition c_uint : type := Tint I32 Unsigned noattr.
Definition c_long : type := Tlong Signed noattr.
Definition c_uchar : type := Tint I8 Unsigned noattr.
Definition c_bool : type := Tint IBool Unsigned noattr.

Definition and_lowered (t : AST.ident) (a b : expr) : statement :=
  Sifthenelse a (Sset t (Ebinop One b (Econst_int Int.zero c_int) c_int)) (Sset t (Econst_int Int.zero c_int)).

Theorem bridge_and_short_circuit : forall e le m t a b v,
  eval_expr ge e le m a v -> bool_val v (typeof a) m = Some false ->
  exec_stmt fe ge e le m (and_lowered t a b) E0 (PTree.set t (Vint Int.zero) le) m Out_normal.
Proof.
  intros e le m t a b v Ea Ba; unfold and_lowered.
  eapply exec_Sifthenelse; [exact Ea|exact Ba|]; simpl.
  apply exec_Sset; constructor.
Qed.

Theorem bridge_and_right : forall e le m t a b v vb r,
  eval_expr ge e le m a v -> bool_val v (typeof a) m = Some true ->
  eval_expr ge e le m b vb ->
  sem_binary_operation ge One vb (typeof b) (Vint Int.zero) c_int m = Some r ->
  exec_stmt fe ge e le m (and_lowered t a b) E0 (PTree.set t r le) m Out_normal.
Proof.
  intros e le m t a b v vb r Ea Ba Eb Sb; unfold and_lowered.
  eapply exec_Sifthenelse; [exact Ea|exact Ba|]; simpl.
  apply exec_Sset; econstructor; [exact Eb|constructor|exact Sb].
Qed.

Theorem bridge_cond_tresult_cast : forall e le m,
  eval_expr ge e le m (Ecast (Ecast (Econst_int (Int.repr (-1)) c_int) c_uint) c_long)
            (Vlong (Int64.repr 4294967295)) /\
  eval_expr ge e le m (Ecast (Econst_int (Int.repr (-1)) c_int) c_long) (Vlong (Int64.repr (-1))) /\
  Int64.signed (Int64.repr 4294967295) = conv KLong (conv (uac KInt KUInt) (-1)) /\
  Int64.signed (Int64.repr (-1)) = conv KLong (-1) /\
  Int64.repr 4294967295 <> Int64.repr (-1).
Proof.
  intros e le m; split; [|split; [|split; [|split]]].
  - econstructor; [econstructor; [constructor|reflexivity]|reflexivity].
  - econstructor; [constructor|reflexivity].
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - intro H; apply (f_equal Int64.unsigned) in H; vm_compute in H; discriminate.
Qed.

Theorem bridge_bool_cast_conv : forall i m, exists r,
  sem_cast (Vint i) c_uchar c_bool m = Some (Vint r) /\ Int.unsigned r = conv KBool (Int.unsigned i).
Proof.
  intros i m; unfold sem_cast, c_uchar, c_bool; simpl.
  destruct (Int.eq i Int.zero) eqn:E.
  - exists Int.zero; split; [reflexivity|].
    apply Int.same_if_eq in E; subst; reflexivity.
  - exists Int.one; split; [reflexivity|].
    simpl; destruct (Z.eqb_spec (Int.unsigned i) 0) as [Z0|Z0]; [|reflexivity].
    exfalso. assert (i = Int.zero) by (rewrite <- (Int.repr_unsigned i), Z0; reflexivity).
    subst; rewrite Int.eq_true in E; discriminate.
Qed.

Theorem bridge_bool_store_2 : forall m,
  sem_cast (Vint (Int.repr 2)) c_uchar c_bool m = Some (Vint Int.one) /\
  Int.unsigned Int.one = conv KBool 2 /\ conv KBool 2 <> 2.
Proof. intros m; split; [reflexivity|split; [reflexivity|discriminate]]. Qed.

Theorem bridge_unroll_once : forall e le m s t le' m' out,
  (forall le0 m0 t0 le1 m1 o, exec_stmt fe ge e le0 m0 s t0 le1 m1 o -> o <> Out_break /\ o <> Out_continue) ->
  exec_stmt fe ge e le m (Sloop s Sskip) t le' m' out ->
  exec_stmt fe ge e le m (Ssequence s (Sloop s Sskip)) t le' m' out.
Proof.
  intros e le m s t le' m' out NB H.
  inversion H; subst; clear H.
  - (* the first iteration stops the loop: it returns *)
    match goal with
    | Hs : exec_stmt _ _ _ _ _ s _ _ _ ?o, Hb : out_break_or_return ?o _ |- _ =>
        destruct (NB _ _ _ _ _ _ Hs) as [N1 N2]; inversion Hb; subst;
          [contradiction|apply exec_Sseq_2; [exact Hs|discriminate]]
    end.
  - (* Sskip never stops a loop *)
    match goal with
    | Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ ?o, Hb : out_break_or_return ?o _ |- _ =>
        inversion Hk; subst; inversion Hb
    end.
  - (* normal first iteration, then the loop again *)
    match goal with
    | Hs : exec_stmt _ _ _ _ _ s ?t1 ?l1 ?m1 ?o, Hn : out_normal_or_continue ?o,
      Hk : exec_stmt _ _ _ ?l1 ?m1 Sskip _ _ _ _, Hl : exec_stmt _ _ _ _ _ (Sloop s Sskip) _ _ _ _ |- _ =>
        destruct (NB _ _ _ _ _ _ Hs) as [N1 N2]; inversion Hn; subst; [|contradiction];
        inversion Hk; subst; rewrite E0_left; eapply exec_Sseq_1; [exact Hs|exact Hl]
    end.
Qed.

End BRIDGE.
