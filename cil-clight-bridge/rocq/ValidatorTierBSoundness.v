(** * ValidatorTierBSoundness: CompCert 3.18 soundness and fail-closed
      rejection theorems for Tier B C99 extensions in CilClightValidator:
      1. Indirect function-pointer calls (`Cop.classify_fun`, `Clight.eval_expr`,
         `ClightBigstep.exec_Scall`)
      2. Struct pass-by-value & return-by-value (`-fstruct-passing` `_res`
         hidden-first-pointer-parameter lowering & `By_copy` layout lockstep)
      3. Wide string literals (`wchar_t` readonly `int[N]` with NUL terminator)
      4. Structured matching labels/gotos (`Clight.find_label` agreement) &
         flexible array members (trailing non-volatile FAM on 2+-field structs)

    Directly imports upstream coq-compcert.3.18 with zero manual mirrors,
    zero Admitted, and zero custom axioms. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Errors Values AST Events Globalenvs Memory.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightValidator
  ValidatorSoundness ValidatorTierASoundness.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.

(* ========================================================================= *)
(* 1. Indirect function-pointer calls: CompCert 3.18 soundness & rejection   *)
(* ========================================================================= *)

Lemma unwrap_fn_sig_classify_fun : forall t pts ret,
  unwrap_fn_sig t = Some (pts, ret) ->
  Cop.classify_fun (to_ctype t) =
    Cop.fun_case_f (map to_ctype pts) (to_ctype ret) AST.cc_default.
Proof.
  intros t pts ret H; unfold unwrap_fn_sig in H.
  destruct t as [| | | |p v| | | |]; try discriminate.
  - destruct p, v; try discriminate; inv H; reflexivity.
  - inv H; reflexivity.
Qed.

Theorem validate_indirect_call_sig_sound : forall t1 t2,
  validate_indirect_call_sig t1 t2 = VOk tt ->
  Cop.classify_fun (to_ctype t1) = Cop.classify_fun (to_ctype t2) /\
  exists pts ret,
    Cop.classify_fun (to_ctype t1) =
      Cop.fun_case_f (map to_ctype pts) (to_ctype ret) AST.cc_default /\
    Cop.classify_fun (to_ctype t2) =
      Cop.fun_case_f (map to_ctype pts) (to_ctype ret) AST.cc_default /\
    btype_return_ok ret = true /\
    Forall (fun p => btype_complete_object p = true) pts.
Proof.
  intros t1 t2 H.
  destruct (validate_indirect_call_sig_eq t1 t2 H) as [pts [ret [U1 [U2 [Hret Hpts]]]]].
  pose proof (unwrap_fn_sig_classify_fun _ _ _ U1) as C1.
  pose proof (unwrap_fn_sig_classify_fun _ _ _ U2) as C2.
  split; [congruence | exists pts, ret; repeat split; assumption].
Qed.

Theorem validate_call_target_eval_sound : forall ge e le_cil le_cl m tm fn1 fn2 vf,
  validate_call_target tm fn1 fn2 = VOk tt ->
  temp_env_rel tm le_cil le_cl ->
  Clight.eval_expr ge e le_cil m (cil_to_clight_expr fn1) vf ->
  Clight.eval_expr ge e le_cl m (to_clight_expr fn2) vf /\
  Cop.classify_fun (Clight.typeof (cil_to_clight_expr fn1)) =
  Cop.classify_fun (Clight.typeof (to_clight_expr fn2)).
Proof.
  intros ge e le_cil le_cl m tm fn1 fn2 vf Hval Hrel Hev.
  unfold validate_call_target in Hval.
  destruct (validate_indirect_call_sig (cil_typeof fn1) (clight_typeof fn2)) as [[]|] eqn:Hsig;
    [|discriminate].
  simpl in Hval.
  destruct (validate_indirect_call_sig_sound _ _ Hsig) as [Hcf _].
  split.
  - eapply (proj1 (validate_expr_eval_sound ge e le_cil le_cl m tm _ _ Hval Hrel)); exact Hev.
  - rewrite cil_to_clight_expr_typeof, to_clight_expr_typeof; exact Hcf.
Qed.

Lemma validate_expr_list_eval_sound : forall ge e le_cil le_cl m tm args1 args2 tyargs vargs,
  validate_expr_list tm args1 args2 = VOk tt ->
  temp_env_rel tm le_cil le_cl ->
  Clight.eval_exprlist ge e le_cil m (map cil_to_clight_expr args1) tyargs vargs ->
  Clight.eval_exprlist ge e le_cl m (map to_clight_expr args2) tyargs vargs.
Proof.
  intros ge e le_cil le_cl m tm args1.
  induction args1 as [|a1 tl1 IH]; intros [|a2 tl2] tyargs vargs Hval Hrel Hel;
    simpl in *; try discriminate.
  - inv Hel; constructor.
  - destruct (validate_expr tm a1 a2) as [[]|] eqn:Ha; [|discriminate]; simpl in Hval.
    inv Hel.
    econstructor.
    + eapply (proj1 (validate_expr_eval_sound ge e le_cil le_cl m tm _ _ Ha Hrel)); eassumption.
    + rewrite to_clight_expr_typeof, <- (validate_expr_typeof tm a1 a2 Ha), <- cil_to_clight_expr_typeof.
      eassumption.
    + eapply IH; eassumption.
Qed.

Theorem validate_indirect_call_exec_sound :
  forall fe ge e le_cil le_cl m tm ret1 ret2 fn1 fn2 args1 args2 tm' tr le_cil' m' out,
  validate_call_target tm fn1 fn2 = VOk tt ->
  validate_expr_list tm args1 args2 = VOk tt ->
  (match ret1, ret2 with
   | None, None => VOk tm
   | Some cid, Some kid => tm_bind tm cid kid
   | _, _ => VErr (ControlFlowMismatch 6)
   end) = VOk tm' ->
  temp_env_rel tm le_cil le_cl ->
  ClightBigstep.exec_stmt fe ge e le_cil m (cil_to_clight_stmt (CSCall ret1 fn1 args1)) tr le_cil' m' out ->
  exists le_cl',
    ClightBigstep.exec_stmt fe ge e le_cl m (to_clight_stmt (KSCall ret2 fn2 args2)) tr le_cl' m' out /\
    temp_env_rel tm' le_cil' le_cl'.
Proof.
  intros fe ge e le_cil le_cl m tm ret1 ret2 fn1 fn2 args1 args2 tm' tr le_cil' m' out
    Hfn Hargs Hret Hrel Hexec.
  simpl in Hexec; inv Hexec.
  lazymatch goal with
  | Hcf : Cop.classify_fun _ = Cop.fun_case_f ?tyargs ?tyres ?cconv,
    Hevf : Clight.eval_expr _ _ _ _ (cil_to_clight_expr fn1) ?vf,
    Hel : Clight.eval_exprlist _ _ _ _ _ ?tyargs ?vargs,
    Hff : Genv.find_funct _ ?vf = Some ?fd,
    Htf : Clight.type_of_fundef ?fd = Ctypes.Tfunction ?tyargs ?tyres ?cconv,
    Hec : ClightBigstep.eval_funcall _ _ _ ?fd ?vargs _ m' ?vres |- _ =>
    destruct (validate_call_target_eval_sound ge e le_cil le_cl m tm fn1 fn2 vf Hfn Hrel Hevf)
      as [Hevf2 Hcf_eq];
    pose proof (validate_expr_list_eval_sound ge e le_cil le_cl m tm args1 args2 tyargs vargs Hargs Hrel Hel)
      as Hel2;
    destruct ret1 as [cid|], ret2 as [kid|]; try discriminate;
    [ exists (Clight.set_opttemp (Some (pos_of_z kid)) vres le_cl); split;
      [ cbn [to_clight_stmt]; eapply ClightBigstep.exec_Scall;
        [ rewrite <- Hcf_eq; exact Hcf | exact Hevf2 | exact Hel2 | exact Hff | exact Htf | exact Hec ]
      | simpl; eapply tm_bind_preserves_rel; [exact Hrel | exact Hret] ]
    | inv Hret; exists (Clight.set_opttemp None vres le_cl); split;
      [ cbn [to_clight_stmt]; eapply ClightBigstep.exec_Scall;
        [ rewrite <- Hcf_eq; exact Hcf | exact Hevf2 | exact Hel2 | exact Hff | exact Htf | exact Hec ]
      | exact Hrel ] ]
  end.
Qed.

Theorem validate_indirect_call_sig_rejects_volatile_l : forall pts ret t2,
  validate_indirect_call_sig (BTpointer (BTfunction pts ret) true) t2 =
    VErr (VolatileMismatch 9).
Proof. intros; reflexivity. Qed.

Theorem validate_indirect_call_sig_rejects_volatile_r : forall t1 pts ret,
  (forall p r, t1 <> BTpointer (BTfunction p r) true) ->
  validate_indirect_call_sig t1 (BTpointer (BTfunction pts ret) true) =
    VErr (VolatileMismatch 9).
Proof.
  intros t1 pts ret Hnv; destruct t1 as [| | | |p v| | | |]; try reflexivity.
  destruct p, v; try reflexivity; exfalso; apply (Hnv args res); reflexivity.
Qed.

Theorem validate_indirect_call_sig_rejects_arity_mismatch : forall pts1 pts2 ret,
  length pts1 <> length pts2 ->
  validate_indirect_call_sig (BTpointer (BTfunction pts1 ret) false)
    (BTpointer (BTfunction pts2 ret) false) <> VOk tt.
Proof.
  intros pts1 pts2 ret Hlen H.
  apply validate_indirect_call_sig_eq in H as [p [r [U1 [U2 _]]]].
  simpl in U1, U2; inv U1; inv U2; contradiction.
Qed.

Theorem validate_indirect_call_sig_rejects_param_mismatch : forall t1 t2 ret,
  t1 <> t2 ->
  validate_indirect_call_sig (BTpointer (BTfunction [t1] ret) false)
    (BTpointer (BTfunction [t2] ret) false) <> VOk tt.
Proof.
  intros t1 t2 ret Hneq H.
  apply validate_indirect_call_sig_eq in H as [p [r [U1 [U2 _]]]].
  simpl in U1, U2; inv U1; inv U2; contradiction.
Qed.

Theorem validate_indirect_call_sig_rejects_return_mismatch : forall pts r1 r2,
  r1 <> r2 ->
  validate_indirect_call_sig (BTpointer (BTfunction pts r1) false)
    (BTpointer (BTfunction pts r2) false) <> VOk tt.
Proof.
  intros pts r1 r2 Hneq H.
  apply validate_indirect_call_sig_eq in H as [p [r [U1 [U2 _]]]].
  simpl in U1, U2; inv U1; inv U2; contradiction.
Qed.

Theorem validate_indirect_call_sig_rejects_non_function : forall sz sg v t2,
  validate_indirect_call_sig (BTint sz sg v) t2 <> VOk tt.
Proof.
  intros sz sg v t2 H.
  apply validate_indirect_call_sig_eq in H as [p [r [U1 _]]]; discriminate.
Qed.

(* ========================================================================= *)
(* 2. Struct pass-by-value & return-by-value (-fstruct-passing) soundness    *)
(* ========================================================================= *)

Lemma check_fields_pair_eq : forall fs1 fs2,
  check_fields_pair fs1 fs2 = VOk tt -> fs1 = fs2.
Proof.
  induction fs1 as [|[i1 t1 o1 b1] tl1 IH]; destruct fs2 as [|[i2 t2 o2 b2] tl2];
    simpl; intro H; try reflexivity; try discriminate.
  destruct b1; [discriminate|]; destruct b2; [discriminate|].
  destruct (Z.gtb i1 0 && Z.eqb i1 i2) eqn:Ei; [|discriminate].
  destruct (Z.eqb o1 o2) eqn:Eo; [|discriminate].
  destruct (btype_eqb t1 t2) eqn:Et;
    [|simpl in H; destruct (btype_eqb (btype_strip_volatile t1) (btype_strip_volatile t2)); discriminate].
  apply andb_true_iff in Ei as [_ Ei]; apply Z.eqb_eq in Ei.
  apply Z.eqb_eq in Eo; apply btype_eqb_eq in Et; subst.
  f_equal; apply IH; exact H.
Qed.

Lemma check_composite_pair_eq : forall c1 c2,
  check_composite_pair c1 c2 = VOk tt -> c1 = c2 /\ cd_packed c1 = false.
Proof.
  intros [i1 s1 p1 sz1 al1 fs1] [i2 s2 p2 sz2 al2 fs2] H.
  unfold check_composite_pair in H; simpl in H.
  destruct p1; [discriminate|]; destruct p2; [discriminate|].
  destruct (Z.gtb i1 0 && Z.eqb i1 i2) eqn:Ei; [|discriminate].
  destruct (Bool.eqb s1 s2) eqn:Es; [|discriminate].
  destruct (Z.eqb sz1 sz2) eqn:Esz; [|discriminate].
  destruct (Z.eqb al1 al2) eqn:Eal; [|discriminate].
  apply andb_true_iff in Ei as [_ Ei]; apply Z.eqb_eq in Ei.
  apply Bool.eqb_prop in Es; apply Z.eqb_eq in Esz; apply Z.eqb_eq in Eal.
  apply check_fields_pair_eq in H; subst; split; reflexivity.
Qed.

Lemma validate_fields_complete_forall : forall fs,
  validate_fields_complete fs = VOk tt ->
  Forall (fun f => btype_complete_object (fd_type f) = true) fs.
Proof.
  induction fs as [|f tl IH]; simpl; intro H; [constructor|].
  destruct (btype_complete_object (fd_type f)) eqn:Hc; [|discriminate].
  constructor; [exact Hc | apply IH; exact H].
Qed.

Lemma lookup_comp_id : forall ce cid c,
  lookup_comp ce cid = Some c -> cd_id c = cid.
Proof.
  induction ce as [|hd tl IH]; intros cid c H; simpl in H; [discriminate|].
  destruct (Z.eqb (cd_id hd) cid) eqn:E; [inv H; apply Z.eqb_eq in E; exact E | apply IH; exact H].
Qed.

Theorem validate_struct_pass_param_sound : forall ce1 ce2 cce t1 t2,
  check_composite_env ce1 cce = VOk tt ->
  validate_struct_pass_param ce1 ce2 t1 t2 = VOk tt ->
  t1 = t2 /\
  exists cid c co,
    t1 = BTstruct cid false /\
    cid > 0 /\
    lookup_comp ce1 cid = Some c /\
    lookup_comp ce2 cid = Some c /\
    Maps.PTree.get (pos_of_z cid) cce = Some co /\
    cd_is_struct c = true /\
    cd_packed c = false /\
    cd_sizeof c > 0 /\
    cd_alignof c > 0 /\
    Ctypes.sizeof cce (to_ctype t1) = cd_sizeof c /\
    Ctypes.alignof cce (to_ctype t1) = cd_alignof c /\
    Ctypes.access_mode (to_ctype t1) = Ctypes.By_copy /\
    Ctypes.type_is_volatile (to_ctype t1) = false /\
    Forall (fun f =>
      fd_is_bitfield f = false /\
      btype_volatile (fd_type f) = false /\
      btype_complete_object (fd_type f) = true /\
      Ctypes.field_offset cce (pos_of_z (fd_id f)) (Ctypes.co_members co) =
        Errors.OK (fd_offset f, Ctypes.Full)) (cd_fields c).
Proof.
  intros ce1 ce2 cce t1 t2 Hce Hval.
  unfold validate_struct_pass_param in Hval.
  destruct t1 as [| | | | | |cid1 v1| |];
    try (destruct t2 as [| | | | | |? []| |]; try discriminate;
         simpl in Hval; destruct (validate_type _ _) as [[]|]; discriminate).
  destruct v1; [discriminate|].
  destruct t2 as [| | | | | |cid2 v2| |]; try discriminate;
    try (simpl in Hval; try discriminate; destruct (validate_type _ _) as [[]|] eqn:Et;
         [apply validate_type_eq in Et; discriminate | discriminate]).
  destruct v2; [discriminate|].
  destruct (validate_type (BTstruct cid1 false) (BTstruct cid2 false)) as [[]|] eqn:Et; [|discriminate].
  apply validate_type_eq in Et; inv Et; simpl in Hval.
  destruct (Z.gtb cid2 0) eqn:Hcid; [|discriminate].
  destruct (lookup_comp ce1 cid2) as [c1|] eqn:L1; [|discriminate].
  destruct (lookup_comp ce2 cid2) as [c2|] eqn:L2; [|discriminate].
  destruct (cd_is_struct c1 && cd_is_struct c2) eqn:His; [|discriminate].
  destruct (check_composite_pair c1 c2) as [[]|] eqn:Hpair; [|discriminate]; simpl in Hval.
  destruct (validate_fields_complete (cd_fields c1)) as [[]|] eqn:Hfc; [|discriminate]; simpl in Hval.
  destruct (Z.gtb (cd_sizeof c1) 0 && Z.gtb (cd_alignof c1) 0) eqn:Hsa; [|discriminate].
  destruct (forallb (fun f => negb (btype_volatile (fd_type f))) (cd_fields c1)) eqn:Hnv; [|discriminate].
  apply check_composite_pair_eq in Hpair as [Heqc Hpk]; subst c2.
  apply andb_true_iff in His as [Hs1 _].
  apply andb_true_iff in Hsa as [Hsz Hal]; apply Z.gtb_lt in Hsz; apply Z.gtb_lt in Hal; apply Z.gtb_lt in Hcid.
  pose proof (lookup_comp_check_ok ce1 cce cid2 c1 Hce L1) as Hone.
  apply check_one_composite_compcert_inv in Hone as [co [Hget [_ [_ [_ [Hcosz [Hcoal Hcf]]]]]]].
  pose proof (lookup_comp_id ce1 cid2 c1 L1) as Hcid_eq; rewrite Hcid_eq in Hget.
  split; [reflexivity|].
  exists cid2, c1, co; repeat split; try assumption; try lia.
  - simpl; rewrite Hget; symmetry; exact Hcosz.
  - simpl; unfold Ctypes.align_attr; simpl; rewrite Hget; symmetry; exact Hcoal.
  - apply Forall_forall; intros f Hin.
    destruct (check_fields_compcert_in cce (Ctypes.co_members co) (cd_fields c1) f Hcf Hin) as [Hbf [_ Hfo]].
    pose proof (proj1 (forallb_forall _ _) Hnv f Hin) as Hfnv; apply negb_true_iff in Hfnv.
    pose proof (proj1 (Forall_forall _ _) (validate_fields_complete_forall _ Hfc) f Hin) as Hfcomp.
    repeat split; assumption.
Qed.

Theorem validate_struct_pass_param_rejects_volatile : forall ce1 ce2 cid t2,
  validate_struct_pass_param ce1 ce2 (BTstruct cid true) t2 = VErr (VolatileMismatch 10).
Proof. intros; reflexivity. Qed.

Theorem validate_struct_pass_param_rejects_layout_swap :
  forall ce1 ce2 cid c1 c2,
  cid > 0 ->
  lookup_comp ce1 cid = Some c1 ->
  lookup_comp ce2 cid = Some c2 ->
  cd_is_struct c1 = true ->
  cd_is_struct c2 = true ->
  c1 <> c2 ->
  validate_struct_pass_param ce1 ce2 (BTstruct cid false) (BTstruct cid false) <> VOk tt.
Proof.
  intros ce1 ce2 cid c1 c2 Hcid L1 L2 Hs1 Hs2 Hneq H.
  unfold validate_struct_pass_param in H.
  rewrite validate_type_refl in H; simpl in H.
  assert (Hg : Z.gtb cid 0 = true) by (apply Z.gtb_lt; lia).
  rewrite Hg, L1, L2, Hs1, Hs2 in H; simpl in H.
  destruct (check_composite_pair c1 c2) as [[]|] eqn:Hp; [|discriminate].
  apply check_composite_pair_eq in Hp as [Heq _]; contradiction.
Qed.

Theorem validate_struct_return_assign_sound :
  forall fe ge e le_cil le_cl m m' tm res_id cid rid pty st2 e1 e2 bres bdst odst bsrc osrc,
  validate_sret_return_assign (Some (res_id, BTstruct cid false)) tm e1 rid pty st2 e2 = VOk tm ->
  temp_env_rel tm le_cil le_cl ->
  Maps.PTree.get (pos_of_z res_id) e = Some (bres, to_ctype (BTpointer (BTstruct cid false) false)) ->
  Clight.deref_loc (to_ctype (BTpointer (BTstruct cid false) false)) m bres Ptrofs.zero Full (Vptr bdst odst) ->
  Clight.eval_expr ge e le_cil m (cil_to_clight_expr e1) (Vptr bsrc osrc) ->
  cil_typeof e1 = BTstruct cid false ->
  Clight.assign_loc ge (to_ctype (BTstruct cid false)) m bdst odst Full (Vptr bsrc osrc) m' ->
  ClightBigstep.exec_stmt fe ge e le_cl m
    (to_clight_stmt (KSSeq (KSAssign (KEDeref (KEVar rid pty) st2) e2) (KSReturn None)))
    E0 le_cl m' (ClightBigstep.Out_return None).
Proof.
  intros fe ge e le_cil le_cl m m' tm res_id cid rid pty st2 e1 e2 bres bdst odst bsrc osrc
    Hval Hrel Henv Hptr Hev1 Hty1 Hass.
  unfold validate_sret_return_assign in Hval.
  destruct (Z.eqb rid res_id && btype_eqb pty (BTpointer (BTstruct cid false) false) &&
            btype_eqb st2 (BTstruct cid false)) eqn:Hg; [|discriminate].
  repeat rewrite andb_true_iff in Hg; destruct Hg as [[Hrid Hpty] Hst2].
  apply Z.eqb_eq in Hrid; apply btype_eqb_eq in Hpty; apply btype_eqb_eq in Hst2; subst.
  destruct (validate_expr tm e1 e2) as [[]|] eqn:He; [|discriminate].
  pose proof (proj1 (validate_expr_eval_sound ge e le_cil le_cl m tm _ _ He Hrel) _ Hev1) as Hev2.
  pose proof (validate_expr_typeof tm e1 e2 He) as Hty2.
  rewrite <- (E0_left E0).
  eapply ClightBigstep.exec_Sseq_1.
  - simpl; eapply ClightBigstep.exec_Sassign with (loc := bdst) (ofs := odst) (bf := Full)
      (v2 := Vptr bsrc osrc) (v := Vptr bsrc osrc).
    + eapply Clight.eval_Ederef; eapply Clight.eval_Elvalue;
        [eapply Clight.eval_Evar_local; exact Henv | exact Hptr].
    + exact Hev2.
    + rewrite to_clight_expr_typeof, <- Hty2, Hty1; unfold Cop.sem_cast, Cop.classify_cast; simpl; rewrite Coqlib.dec_eq_true; reflexivity.
    + exact Hass.
  - simpl; constructor.
Qed.

Theorem validate_sret_call_target_classify_sound :
  forall ce1 ce2 tm cid fn1 fn2,
  validate_sret_call_target ce1 ce2 tm (BTstruct cid false) fn1 fn2 = VOk tt ->
  exists pts,
    Cop.classify_fun (to_ctype (cil_typeof fn1)) =
      Cop.fun_case_f (map to_ctype pts) (to_ctype (BTstruct cid false)) AST.cc_default /\
    Cop.classify_fun (to_ctype (clight_typeof fn2)) =
      Cop.fun_case_f
        (to_ctype (BTpointer (BTstruct cid false) false) :: (map to_ctype pts))
        Ctypes.Tvoid AST.cc_default.
Proof.
  intros ce1 ce2 tm cid fn1 fn2 H.
  unfold validate_sret_call_target in H.
  destruct (Z.gtb cid 0); [|discriminate].
  destruct (validate_struct_param_opt ce1 ce2 (BTstruct cid false)) as [[]|]; [|discriminate]; simpl in H.
  destruct (cil_typeof fn1) as [| | | |p1 v1| | | |]; try (destruct p1, v1; try discriminate);
    destruct (clight_typeof fn2) as [| | | |p2 v2| | | |]; try (destruct p2, v2; try discriminate);
    simpl in H; try discriminate;
    match type of H with
    | match ?xs with nil => _ | _ :: _ => _ end = VOk tt =>
        destruct xs as [|p0 pts2]; [discriminate|]
    end;
    match type of H with
    | match ?r with BTvoid => _ | _ => _ end = VOk tt =>
        destruct r; try discriminate
    end;
    match type of H with
    | vbind (validate_type ?r1 _) (fun _ => vbind (validate_type ?p0 _) (fun _ => vbind (validate_fn_param_types ?pts1 ?pts2) _)) = VOk tt =>
        destruct (validate_type r1 (BTstruct cid false)) as [[]|] eqn:Hr1; [|discriminate];
        destruct (validate_type p0 (BTpointer (BTstruct cid false) false)) as [[]|] eqn:Hp0; [|discriminate];
        destruct (validate_fn_param_types pts1 pts2) as [[]|] eqn:Hpts; [|discriminate];
        apply validate_type_eq in Hr1; apply validate_type_eq in Hp0;
        apply validate_fn_param_types_eq in Hpts as [Hpeq _]; subst;
        eexists _; split; reflexivity
    end.
Qed.

Theorem validate_struct_return_lowering_rejects_missing_res :
  forall ce1 ce2 fid cid c params vars kvars temps cb kb,
  fid > 0 -> cid > 0 ->
  lookup_comp ce1 cid = Some c -> lookup_comp ce2 cid = Some c ->
  cd_is_struct c = true -> check_composite_pair c c = VOk tt ->
  validate_fields_complete (cd_fields c) = VOk tt ->
  cd_sizeof c > 0 -> cd_alignof c > 0 ->
  forallb (fun f => negb (btype_volatile (fd_type f))) (cd_fields c) = true ->
  validate_struct_return_lowering ce1 ce2
    (mk_cil_function fid (BTstruct cid false) params vars cb)
    (mk_clight_function fid BTvoid nil kvars temps kb) =
    VErr (TypeOrSignednessMismatch 31).
Proof.
  intros ce1 ce2 fid cid c params vars kvars temps cb kb Hfid Hcid L1 L2 Hs Hcp Hfc Hsz Hal Hnv.
  unfold validate_struct_return_lowering, validate_sret_fn_core, validate_struct_pass_param; simpl.
  assert (H1 : Z.gtb fid 0 = true) by (apply Z.gtb_lt; lia).
  assert (H2 : Z.gtb cid 0 = true) by (apply Z.gtb_lt; lia).
  assert (H3 : Z.gtb (cd_sizeof c) 0 = true) by (apply Z.gtb_lt; lia).
  assert (H4 : Z.gtb (cd_alignof c) 0 = true) by (apply Z.gtb_lt; lia).
  rewrite H1, Z.eqb_refl, validate_type_refl; simpl.
  rewrite H2, L1, L2, Hs, Hcp, Hfc, H3, H4, Hnv; reflexivity.
Qed.

Theorem validate_struct_return_lowering_rejects_nonvoid_clight :
  forall ce1 ce2 fid cid params vars kparams kvars temps cb kb,
  fid > 0 ->
  validate_struct_return_lowering ce1 ce2
    (mk_cil_function fid (BTstruct cid false) params vars cb)
    (mk_clight_function fid (BTint BI32 BSigned false) kparams kvars temps kb) =
    VErr (TypeOrSignednessMismatch 30).
Proof.
  intros; unfold validate_struct_return_lowering, validate_sret_fn_core; simpl.
  assert (H1 : Z.gtb fid 0 = true) by (apply Z.gtb_lt; lia).
  rewrite H1, Z.eqb_refl; reflexivity.
Qed.

(* ========================================================================= *)
(* 3. Wide string literals: CompCert 3.18 soundness & rejection              *)
(* ========================================================================= *)

Lemma init_list_size_map_int32 : forall ws,
  AST.init_data_list_size (map (fun w => AST.Init_int32 (Int.repr w)) ws) =
    4 * Z.of_nat (length ws).
Proof.
  induction ws as [|w tl IH]; [reflexivity|].
  change (length (w :: tl)) with (S (length tl)); rewrite Nat2Z.inj_succ.
  cbn [map AST.init_data_list_size AST.init_data_size]; rewrite IH; lia.
Qed.

Lemma wchar_in_i32s_range_signed : forall w,
  wchar_in_i32s_range w = true ->
  Int.signed (Int.repr w) = w.
Proof.
  intros w H; unfold wchar_in_i32s_range in H.
  apply andb_true_iff in H as [Hlo Hhi]; apply Z.leb_le in Hlo; apply Z.leb_le in Hhi.
  apply Int.signed_repr; change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia.
Qed.

Lemma last_byte_is_zero_nth_error_w : forall ws,
  last_byte_is_zero ws = true ->
  nth_error ws (length ws - 1) = Some 0.
Proof.
  induction ws as [|w tl IH]; simpl; intro H; [discriminate|].
  destruct tl as [|w2 tl2].
  - apply Z.eqb_eq in H; subst; reflexivity.
  - simpl in *; replace (S (length tl2) - 0)%nat with (S (length tl2)) by lia.
    replace (length tl2 - 0)%nat with (length tl2) in IH by lia.
    apply IH; exact H.
Qed.

Theorem validate_wstrlit_global_sound : forall g1 g2 cce,
  validate_wstrlit_global g1 g2 = VOk tt ->
  g1 = g2 /\
  to_globvar g1 = to_globvar g2 /\
  Genv.perm_globvar (to_globvar g1) = Readable /\
  exists len words,
    gv_type g1 = BTarray (BTint BI32 BSigned false) len false /\
    gv_readonly g1 = true /\
    gv_volatile g1 = false /\
    gv_init g1 = map IDInt32 words /\
    len = Z.of_nat (length words) /\
    len >= 1 /\
    last_byte_is_zero words = true /\
    AST.init_data_list_size (AST.gvar_init (to_globvar g1)) =
      Ctypes.sizeof cce (AST.gvar_info (to_globvar g1)) /\
    nth_error (AST.gvar_init (to_globvar g1)) (length words - 1) =
      Some (AST.Init_int32 Int.zero) /\
    Forall (fun w => Int.signed (Int.repr w) = w) words.
Proof.
  intros g1 g2 cce H.
  pose proof (validate_wstrlit_global_eq g1 g2 H) as Heq; subst g2.
  destruct g1 as [id t ro vol ini]; unfold validate_wstrlit_global in H; simpl in H.
  destruct (Z.gtb id 0 && Z.eqb id id); [|discriminate].
  destruct vol; [discriminate|]; destruct ro; [|discriminate].
  destruct (validate_type t t) as [[]|]; [|discriminate].
  destruct t as [| | | | |elem len vol_arr| | |]; try discriminate.
  destruct elem as [|sz sg vol_ch| | | | | | |]; try discriminate.
  destruct sz; try discriminate; destruct sg; try discriminate; destruct vol_ch; [discriminate|]; destruct vol_arr; [discriminate|].
  destruct (Z.geb len 1) eqn:Hlen1; [|discriminate].
  destruct (wstrlit_words_of_init ini) as [ws|] eqn:Hws; [|discriminate].
  destruct (Z.eqb (Z.of_nat (length ws)) len) eqn:Hleq; [|discriminate].
  destruct (forallb wchar_in_i32s_range ws) eqn:Hrg; [|discriminate].
  destruct (last_byte_is_zero ws) eqn:Hnul; [|discriminate].
  apply Z.geb_le in Hlen1; apply Z.eqb_eq in Hleq; apply wstrlit_words_of_init_inv in Hws; subst ini.
  split; [reflexivity|]; split; [reflexivity|].
  split; [unfold Genv.perm_globvar; reflexivity|].
  exists len, ws; repeat split; try lia; try assumption.
  - unfold to_globvar, to_init_data_list; cbn [AST.gvar_init AST.gvar_info gv_init gv_type]; rewrite map_map.
    rewrite init_list_size_map_int32, Hleq.
    change (Ctypes.sizeof cce (to_ctype (BTarray (BTint BI32 BSigned false) len false)))
      with (4 * Z.max 0 len); lia.
  - unfold to_globvar, to_init_data_list; simpl; rewrite map_map; simpl.
    change Int.zero with (Int.repr 0).
    eapply (map_nth_error_some Z AST.init_data (fun w => AST.Init_int32 (Int.repr w))).
    apply last_byte_is_zero_nth_error_w; exact Hnul.
  - apply Forall_forall; intros w Hin.
    apply wchar_in_i32s_range_signed; exact (proj1 (forallb_forall _ _) Hrg w Hin).
Qed.

Theorem validate_wstrlit_global_rejects_non_readonly : forall id ty ini,
  id > 0 ->
  validate_wstrlit_global
    (mk_global_var_desc id ty false false ini)
    (mk_global_var_desc id ty false false ini) = VErr (GlobalInitMismatch 20).
Proof.
  intros id ty ini Hid; unfold validate_wstrlit_global; simpl.
  assert (H : Z.gtb id 0 = true) by (apply Z.gtb_lt; lia).
  rewrite H, Z.eqb_refl; reflexivity.
Qed.

Theorem validate_wstrlit_global_rejects_volatile : forall id ty ro ini,
  id > 0 ->
  validate_wstrlit_global
    (mk_global_var_desc id ty ro true ini)
    (mk_global_var_desc id ty ro true ini) = VErr (VolatileMismatch 8).
Proof.
  intros id ty ro ini Hid; unfold validate_wstrlit_global; simpl.
  assert (H : Z.gtb id 0 = true) by (apply Z.gtb_lt; lia).
  rewrite H, Z.eqb_refl; reflexivity.
Qed.

(* ========================================================================= *)
(* 4. Structured Labels/Gotos (Clight.find_label) & Flexible Array Members   *)
(* ========================================================================= *)

Theorem find_label_seq_skip_equiv : forall lbl l s k,
  (lbl <> l ->
    Clight.find_label lbl (Clight.Ssequence (Clight.Slabel l Clight.Sskip) s) k =
    Clight.find_label lbl (Clight.Slabel l s) k) /\
  (lbl = l ->
    Clight.find_label lbl (Clight.Ssequence (Clight.Slabel l Clight.Sskip) s) k =
      Some (Clight.Sskip, Clight.Kseq s k) /\
    Clight.find_label lbl (Clight.Slabel l s) k = Some (s, k) /\
    forall ge f e le m,
      Clight.step1 ge (Clight.State f Clight.Sskip (Clight.Kseq s k) e le m) Events.E0
                      (Clight.State f s k e le m)).
Proof.
  intros lbl l s k; split; intro H; simpl; destruct (AST.ident_eq lbl l); try contradiction; try reflexivity.
  repeat split; intros; constructor.
Qed.

Lemma z_in_zlist_b_in : forall x l,
  z_in_zlist_b x l = true <-> In x l.
Proof.
  intros x; induction l as [|y tl IH]; simpl; [split; [discriminate | tauto]|].
  rewrite orb_true_iff, Z.eqb_eq, IH; split; intros [H|H]; [left; congruence | right; exact H | left; congruence | right; exact H].
Qed.

Lemma no_dup_z_spec : forall l,
  no_dup_z l = true -> NoDup l /\ Forall (fun x => x > 0) l.
Proof.
  induction l as [|x tl IH]; simpl; intro H; [split; constructor|].
  repeat rewrite andb_true_iff in H; destruct H as [[Hpos Hni] Htl].
  apply Z.gtb_lt in Hpos; apply negb_true_iff in Hni.
  destruct (IH Htl) as [Hnd Hfa]; split; constructor; try assumption; try lia.
  intro Hin; apply z_in_zlist_b_in in Hin; congruence.
Qed.

Lemma zlist_subset_b_incl : forall l1 l2,
  zlist_subset_b l1 l2 = true -> incl l1 l2.
Proof.
  induction l1 as [|x tl IH]; intros l2 H y Hin; [inversion Hin|].
  simpl in H; apply andb_true_iff in H as [Hx Htl].
  destruct Hin as [<-|Hin]; [apply z_in_zlist_b_in; exact Hx | apply (IH l2 Htl); exact Hin].
Qed.

Theorem check_labels_ok_sound : forall cs ks lbls,
  check_labels_ok cs ks = VOk lbls ->
  lbls = collect_cil_labels cs /\
  NoDup lbls /\
  Forall (fun l => l > 0) lbls /\
  incl (collect_cil_labels cs) (collect_clight_labels ks) /\
  incl (collect_clight_labels ks) (collect_cil_labels cs) /\
  incl (collect_cil_gotos cs) lbls /\
  incl (collect_clight_gotos ks) (collect_clight_labels ks).
Proof.
  intros cs ks lbls H; unfold check_labels_ok in H.
  destruct (no_dup_z (collect_cil_labels cs) && no_dup_z (collect_clight_labels ks)) eqn:Hnd; [|discriminate].
  destruct (zlist_subset_b (collect_cil_labels cs) (collect_clight_labels ks) &&
            zlist_subset_b (collect_clight_labels ks) (collect_cil_labels cs)) eqn:Hsub; [|discriminate].
  destruct (zlist_subset_b (collect_cil_gotos cs) (collect_cil_labels cs) &&
            zlist_subset_b (collect_clight_gotos ks) (collect_clight_labels ks)) eqn:Hgt; [|discriminate].
  inv H.
  apply andb_true_iff in Hnd as [Hndc _].
  apply andb_true_iff in Hsub as [Hck Hkc].
  apply andb_true_iff in Hgt as [Hgc Hgk].
  destruct (no_dup_z_spec _ Hndc) as [Hnd1 Hpos1].
  repeat split; try assumption; apply zlist_subset_b_incl; assumption.
Qed.

Theorem check_labels_ok_rejects_undeclared_goto : forall l,
  check_labels_ok (CSGoto l) (KSGoto l) = VErr (ControlFlowMismatch 22).
Proof. intros; reflexivity. Qed.

Theorem validate_fam_struct_complete_sound :
  forall cid pk sz al f1 f2 elem ofs1 ofs2 bf1 bf2,
  btype_complete_object elem = true ->
  validate_composites_complete
    [mk_comp_desc cid true pk sz al
       [mk_field_desc f1 (BTint BI32 BSigned false) ofs1 bf1;
        mk_field_desc f2 (BTarray elem 0 false) ofs2 bf2]] = VOk tt /\
  validate_composites_complete
    [mk_comp_desc cid false pk sz al
       [mk_field_desc f1 (BTint BI32 BSigned false) ofs1 bf1;
        mk_field_desc f2 (BTarray elem 0 false) ofs2 bf2]] = VErr (TypeOrSignednessMismatch 13) /\
  validate_composites_complete
    [mk_comp_desc cid true pk sz al
       [mk_field_desc f1 (BTint BI32 BSigned false) ofs1 bf1;
        mk_field_desc f2 (BTarray elem 0 true) ofs2 bf2]] = VErr (TypeOrSignednessMismatch 13) /\
  validate_composites_complete
    [mk_comp_desc cid true pk sz al
       [mk_field_desc f1 (BTint BI32 BSigned false) ofs1 bf1;
        mk_field_desc f2 (BTarray elem 0 false) ofs2 bf2;
        mk_field_desc (f2 + 1) (BTint BI32 BSigned false) (ofs2 + 4) false]] =
    VErr (TypeOrSignednessMismatch 13).
Proof.
  intros cid pk sz al f1 f2 elem ofs1 ofs2 bf1 bf2 Hcomp.
  repeat split; unfold validate_composites_complete, validate_comp_fields_complete; simpl; try rewrite Hcomp; reflexivity.
Qed.
