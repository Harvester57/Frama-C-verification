(** * DomainProductCompCertBridge: direct upstream CompCert 3.18 bridge.

    Imports upstream CompCert 3.18 ([compcert.lib.*], [compcert.common.*],
    [compcert.cfrontend.*]) with zero manual mirrors:
    1. [mem_to_cst]: a CompCert [Memory.mem] (plus a taint shadow) seen as
       a concrete state of the domain contracts.
    2. [eval_funcall_copy_effect]: the exact memory effect of the Clight
       function [copy] ([dst = src; return;]) under
       [ClightBigstep.eval_funcall].
    3. [clight_restrict_copy_sound]: whatever the mode of [copy]
       (write: [Domain.assign]; no write: [logic_assign None]), a restricted
       sound domain covers the memory after [eval_funcall]; and
       [clight_mode_switch_call_sound] chains [Restrict.start_call],
       the callee assignment and [Restrict.finalize_call] across the call.
    4. [clight_product_extract_sound]: bidirectional reduction of
       [Domain_product] answers a sound value for a [Clight.eval_expr] of a
       global [int] variable. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Globalenvs Events.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From ModelVerified Require Import ModelTypes.
From DomainProductVerified Require Import ProductTypes ValueProduct DomainProduct
  DomainInstances DomainModeLift DomainProductApi.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: CompCert memories as concrete states                           *)
(** ========================================================================= *)

Definition mem_to_zstore (m : mem) (b : Z) : Z :=
  if 0 <? b then
    match Mem.load Mint32 m (Z.to_pos b) 0 with
    | Some (Vint i) => Int.signed i
    | _ => 0
    end
  else 0.

Definition mem_to_cst (m : mem) (ts : Z -> bool) : cst :=
  fun b => (mem_to_zstore m b, ts b).

Definition taint_copy (ts : Z -> bool) (bd bs : Z) : Z -> bool :=
  fun b => if Z.eqb b bd then ts bs else ts b.

Definition clight_i32 : type := Tint I32 Signed noattr.

(** ========================================================================= *)
(** Section 2: [eval_funcall] of [copy]                                       *)
(** ========================================================================= *)

Theorem eval_funcall_copy_effect :
  forall (ge : genv) f dst src bd bs vargs m m' vres i,
    fn_vars f = [] ->
    fn_body f = Ssequence (Sassign (Evar dst clight_i32) (Evar src clight_i32)) (Sreturn None) ->
    Genv.find_symbol ge dst = Some bd ->
    Genv.find_symbol ge src = Some bs ->
    Mem.load Mint32 m bs 0 = Some (Vint i) ->
    eval_funcall function_entry2 ge m (Internal f) vargs E0 m' vres ->
    Mem.load Mint32 m' bd 0 = Some (Vint i) /\
    (forall b ch ofs, b <> bd -> Mem.load ch m' b ofs = Mem.load ch m b ofs).
Proof.
  intros ge f dst src bd bs vargs m m' vres i Hvars Hbody Hd Hs Hld Hev.
  inversion Hev as [m0 f0 vargs0 t0 e0 le1_ le2_ m1_ m2_ out0 vres0 m3_ Hfe Hexec Hout Hfree | ]; subst.
  inversion Hfe as [Hnr1 Hnr2 Hdisj Halloc Hbind]; subst.
  rewrite Hvars in Halloc. inversion Halloc; subst e0 m1_.
  rewrite Hbody in Hexec.
  inversion Hexec; subst.
  - match goal with
    | He1 : exec_stmt _ ge _ ?le0 m (Sassign (Evar dst clight_i32) _) ?t1 ?le1' ?m1' Out_normal,
      He2 : exec_stmt _ ge _ ?le1' ?m1' (Sreturn None) ?t2 _ _ _,
      Hteq : ?t1 ** ?t2 = E0 |- _ =>
        destruct t1; [| discriminate]; simpl in *; subst t2;
        rename He1 into Hstep1, He2 into Hstep2
    end.
    inversion Hstep1 as [| ? ? ? ? ? loc0 ofs0 bf0 v2 v_cast m_st Hlv Hrhs Hcast Hass | | | | | | | | | | | | | |]; subst.
    inversion Hlv; subst;
      [match goal with Hn : empty_env ! dst = Some _ |- _ => rewrite PTree.gempty in Hn; discriminate end |].
    assert (Heqloc : loc0 = bd) by congruence; subst loc0.
    inversion Hrhs; subst.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar src _) _ _ _ |- _ => inversion Hl; subst end;
      [match goal with Hn : empty_env ! src = Some _ |- _ => rewrite PTree.gempty in Hn; discriminate end |].
    assert (Hl2 : loc = bs) by congruence; subst loc.
    match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inversion Hdr; subst end;
      try (simpl in *; discriminate).
    try (match goal with Ham : access_mode _ = By_value _ |- _ => simpl in Ham; inversion Ham; subst end).
    match goal with Hlv2 : Mem.loadv _ _ (Vptr _ _) = Some _ |- _ =>
      unfold Mem.loadv in Hlv2; rewrite Ptrofs.unsigned_zero, Hld in Hlv2; inversion Hlv2; subst end.
    simpl in Hcast. inversion Hcast; subst.
    inversion Hass as [v_s chunk_s m_s Hmode Hstv | |]; subst; try (simpl in *; discriminate).
    try (simpl in Hmode; inversion Hmode; subst chunk_s).
    unfold Mem.storev in Hstv. simpl in Hstv. rewrite Ptrofs.unsigned_zero in Hstv.
    inversion Hstep2; subst.
    unfold Clight.blocks_of_env in Hfree. simpl in Hfree. inversion Hfree; subst m'.
    split.
    + rewrite (Mem.load_store_same _ _ _ _ _ _ Hstv). reflexivity.
    + intros b ch ofs Hne. eapply Mem.load_store_other; [exact Hstv | left; exact Hne].
  - exfalso.
    match goal with
    | He1 : exec_stmt _ ge _ _ m (Sassign _ _) _ _ _ ?o,
      Hneq : ?o <> Out_normal |- _ =>
        inversion He1; subst; apply Hneq; reflexivity
    end.
Qed.

(** The concrete state after [copy] is the concrete assignment
    [dst := src] of the domain contracts. *)
Theorem copy_cst_is_cassign :
  forall (ge : genv) f dst src bd bs vargs m m' vres i ts,
    fn_vars f = [] ->
    fn_body f = Ssequence (Sassign (Evar dst clight_i32) (Evar src clight_i32)) (Sreturn None) ->
    Genv.find_symbol ge dst = Some bd ->
    Genv.find_symbol ge src = Some bs ->
    Mem.load Mint32 m bs 0 = Some (Vint i) ->
    eval_funcall function_entry2 ge m (Internal f) vargs E0 m' vres ->
    forall b, cassign (mem_to_cst m ts) (Z.pos bd) [Z.pos bs] (Int.signed i) b =
              mem_to_cst m' (taint_copy ts (Z.pos bd) (Z.pos bs)) b.
Proof.
  intros ge f dst src bd bs vargs m m' vres i ts Hv Hb Hd Hs Hld Hev b.
  destruct (eval_funcall_copy_effect ge f dst src bd bs vargs m m' vres i Hv Hb Hd Hs Hld Hev)
    as [Hnew Hold].
  unfold cassign, upd, mem_to_cst, taint_copy, srcs_taint, ctaint. simpl.
  destruct (Z.eqb_spec b (Z.pos bd)) as [E | E].
  - subst b. rewrite orb_false_r. unfold mem_to_zstore. simpl. rewrite ?Pos2Z.id, Hnew.
    reflexivity.
  - f_equal. unfold mem_to_zstore. destruct (Z.ltb_spec 0 b); [| reflexivity].
    rewrite Hold; [reflexivity |]. intro F. apply E. rewrite <- F. lia.
Qed.

(** ========================================================================= *)
(** Section 3: Restricted domains across [eval_funcall]                       *)
(** ========================================================================= *)

Theorem clight_restrict_copy_sound :
  forall (V : ValDom) (D : Dom V), DomOk D ->
  forall (ge : genv) f dst src bd bs vargs m m' vres i ts x a,
    fn_vars f = [] ->
    fn_body f = Ssequence (Sassign (Evar dst clight_i32) (Evar src clight_i32)) (Sreturn None) ->
    Genv.find_symbol ge dst = Some bd ->
    Genv.find_symbol ge src = Some bs ->
    Mem.load Mint32 m bs 0 = Some (Vint i) ->
    eval_funcall function_entry2 ge m (Internal f) vargs E0 m' vres ->
    rd_g (dg D) x (mem_to_cst m ts) -> vg V a (Int.signed i) ->
    exists r, rd_assign (dassign D) (dhavoc D) (Z.pos bd) [Z.pos bs] a x = Some r /\
              rd_g (dg D) r (mem_to_cst m' (taint_copy ts (Z.pos bd) (Z.pos bs))).
Proof.
  intros V D HD ge f dst src bd bs vargs m m' vres i ts x a Hv Hb Hd Hs Hld Hev Hx Ha.
  destruct (restrict_assign_sound V D HD x _ (Z.pos bd) [Z.pos bs] a _ Hx Ha) as [r [E Hr]].
  exists r. split; [exact E |].
  destruct r as [[s md]|]; simpl in *; [| exact I].
  apply (ok_ext D HD s _ _ (copy_cst_is_cassign ge f dst src bd bs vargs m m' vres i ts Hv Hb Hd Hs Hld Hev)).
  exact Hr.
Qed.

(** Mode switching across the call: [Restrict.start_call] from the caller
    mode to the mode of [copy] given by [fm], the assignment in the callee
    mode, and [Restrict.finalize_call] back to the caller mode. *)
Theorem clight_mode_switch_call_sound :
  forall (V : ValDom) (D : Dom V), DomOk D ->
  forall (ge : genv) f dst src bd bs vargs m m' vres i ts x a fm kf starting,
    fn_vars f = [] ->
    fn_body f = Ssequence (Sassign (Evar dst clight_i32) (Evar src clight_i32)) (Sreturn None) ->
    Genv.find_symbol ge dst = Some bd ->
    Genv.find_symbol ge src = Some bs ->
    Mem.load Mint32 m bs 0 = Some (Vint i) ->
    eval_funcall function_entry2 ge m (Internal f) vargs E0 m' vres ->
    rd_g (dg D) x (mem_to_cst m ts) -> vg V a (Int.signed i) ->
    (forall c0, dg D starting c0) ->
    exists r1 r2 r3,
      rd_start_call fm kf (fun s => Some s) (denter D []) starting x = Some r1 /\
      rd_assign (dassign D) (dhavoc D) (Z.pos bd) [Z.pos bs] a r1 = Some r2 /\
      rd_finalize (dfinalize D) x r2 = Some r3 /\
      rd_g (dg D) r3 (mem_to_cst m' (taint_copy ts (Z.pos bd) (Z.pos bs))).
Proof.
  intros V D HD ge f dst src bd bs vargs m m' vres i ts x a fm kf starting
    Hv Hb Hd Hs Hld Hev Hx Ha Hst.
  assert (Hun : forall s, unconstrained D [] s).
  { intros s c c' Hsc Hag. apply (ok_ext D HD s c c'); [| exact Hsc].
    intros b. exact (Hag b (fun H => H)). }
  destruct (restrict_start_call_sound V D HD fm kf (fun s => Some s) [] starting x
              (mem_to_cst m ts)) as [r1 [E1 H1]].
  - intros s c0 Hs0. exists s. split; [reflexivity | exact Hs0].
  - exact Hx.
  - exact Hst.
  - intros s pm _. apply Hun.
  - apply Hun.
  - simpl in H1.
    destruct (clight_restrict_copy_sound V D HD ge f dst src bd bs vargs m m' vres i ts r1 a
                Hv Hb Hd Hs Hld Hev H1 Ha) as [r2 [E2 H2]].
    destruct (restrict_finalize_sound V D HD x r2 _ _ Hx H2) as [r3 [E3 H3]].
    exists r1, r2, r3. split; [exact E1 | split; [exact E2 | split; [exact E3 | exact H3]]].
Qed.

(** ========================================================================= *)
(** Section 4: Product extraction against [Clight.eval_expr]                  *)
(** ========================================================================= *)

Theorem eval_expr_global_int_value :
  forall (ge : genv) le m x bx v,
    Genv.find_symbol ge x = Some bx ->
    eval_expr ge empty_env le m (Evar x clight_i32) v ->
    Mem.load Mint32 m bx 0 = Some v.
Proof.
  intros ge le m x bx v Hx Hev.
  inversion Hev; subst.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar x _) _ _ _ |- _ => inversion Hl; subst end;
    [match goal with Hn : empty_env ! x = Some _ |- _ => rewrite PTree.gempty in Hn; discriminate end |].
  assert (Hl2 : loc = bx) by congruence; subst loc.
  match goal with Hdr : deref_loc _ _ _ _ _ _ |- _ => inversion Hdr; subst end;
    try (simpl in *; discriminate).
  try (match goal with Ham : access_mode _ = By_value _ |- _ => simpl in Ham; inversion Ham; subst end).
  match goal with Hlv2 : Mem.loadv _ _ (Vptr _ _) = Some _ |- _ =>
    unfold Mem.loadv in Hlv2; rewrite Ptrofs.unsigned_zero in Hlv2; exact Hlv2 end.
Qed.

Theorem clight_product_extract_sound :
  forall (V : ValDom) (D1 D2 : Dom V), ValDomOk V -> DomOk D1 -> DomOk D2 ->
  forall (ge : genv) le m x bx i ts s,
    Genv.find_symbol ge x = Some bx ->
    eval_expr ge empty_env le m (Evar x clight_i32) (Vint i) ->
    dg (prod_dom D1 D2) s (mem_to_cst m ts) ->
    dbound (prod_dom D1 D2) s (Z.pos bx) = true ->
    exists v, fst (dextract (prod_dom D1 D2) s (Z.pos bx)) = Some v /\ vg V v (Int.signed i).
Proof.
  intros V D1 D2 HV H1 H2 ge le m x bx i ts s Hx Hev Hs Hb.
  pose proof (eval_expr_global_int_value ge le m x bx (Vint i) Hx Hev) as Hld.
  destruct (ok_extract _ (prod_dom_ok V D1 D2 HV H1 H2) s _ (Z.pos bx) Hs Hb)
    as [v [E [Hv _]]].
  exists v. split; [exact E |].
  unfold cval, mem_to_cst, mem_to_zstore in Hv. simpl in Hv. rewrite ?Pos2Z.id, Hld in Hv.
  exact Hv.
Qed.

(** The cvalue x equality product of the API on a Clight global read. *)
Theorem clight_ce_extract_sound :
  forall (ge : genv) le m x bx i ts s,
    Genv.find_symbol ge x = Some bx ->
    eval_expr ge empty_env le m (Evar x clight_i32) (Vint i) ->
    dg ce_dom s (mem_to_cst m ts) ->
    cv_bound (fst s) (Z.pos bx) = true ->
    exists v, fst (dp_drop_origin (api_ce_extract s (Z.pos bx))) = Some v /\ ival_g v (Int.signed i).
Proof.
  intros ge le m x bx i ts s Hx Hev Hs Hb.
  rewrite api_ce_extract_is_product.
  apply (clight_product_extract_sound vd_ival cvd eqd vd_ival_ok cvd_ok eqd_ok ge le m x bx i ts s
           Hx Hev Hs).
  change (cv_bound (fst s) (Z.pos bx) && true = true). rewrite Hb. reflexivity.
Qed.
