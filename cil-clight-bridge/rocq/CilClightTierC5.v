(** * CilClightTierC5: Wave 2b round-3 sound CIL normalization passes & CompCert 3.18 proofs.

    Provides formally proved normalization passes with zero Admitted and zero
    custom axioms:
    1. Struct-field constant store-load forwarding
       (`norm_tierc5_field_store_load_const_cil`): forwards `v.f = c; lv = v.f`
       when `v` is a non-volatile struct variable, `f` is a non-volatile plain
       integer field (under `cenv_no_bitfields`, enforced by
       `validate_composites_complete`), and `0 <= c <= 127`.
       Unlocks `mbedtls_mpi_div_mpi` and `mbedtls_mpi_gcd` in `mbedtls/bignum.c`.
    2. Generic output-read-indexed CIL sequence-combinator pass with `CSLoop`
       fixed-point and `CSSwitch` tail-only liveness (`norm_cil_seq_pass`),
       instantiated for:
       - `norm_tierc5_loop_nested_ternary_cil` (`try_nested_ternary_seq`)
       - `norm_tierc5_loop_ternary_assign_cil` (`try_ternary_assign_seq`)
       Unlocks `oscs_libyaml/writer.c` and `oscs_libyaml/reader.c`. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightNormalize
  CilClightShortCircuit CilClightPreInc CilClightStmtNorm
  CilClightTierCCfgInit ValidatorTierCCfgInitSound
  CilClightTierC2 CilClightTierC3.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.

(* ========================================================================= *)
(* 1. CIL struct-field constant store-load forwarding (unlocks bignum.c)     *)
(* ========================================================================= *)

Definition cenv_no_bitfields (ce : Ctypes.composite_env) : Prop :=
  forall id co, ce ! id = Some co ->
  forall m, In m (Ctypes.co_members co) ->
    match m with
    | Ctypes.Member_plain _ _ => True
    | Ctypes.Member_bitfield _ _ _ _ _ _ => False
    end.

Lemma field_offset_rec_no_bitfields : forall ce id ml pos delta bf,
  (forall m, In m ml ->
     match m with Ctypes.Member_plain _ _ => True | Ctypes.Member_bitfield _ _ _ _ _ _ => False end) ->
  Ctypes.field_offset_rec ce id ml pos = Errors.OK (delta, bf) ->
  bf = Ctypes.Full.
Proof.
  intros ce id ml; induction ml as [|m tl IH]; intros pos delta bf Hnb Hfo; simpl in Hfo.
  - discriminate.
  - pose proof (Hnb m (or_introl eq_refl)) as Hm.
    destruct m as [fid ty | fid sz sg attr w pad]; [|contradiction].
    match type of Hfo with (if ?b then _ else _) = _ => destruct b end; [inv Hfo; reflexivity|].
    eapply IH; [intros m0 Hin; apply Hnb; right; exact Hin | exact Hfo].
Qed.

Lemma field_offset_no_bitfields : forall ce id co f delta bf,
  cenv_no_bitfields ce ->
  ce ! id = Some co ->
  Ctypes.field_offset ce f (Ctypes.co_members co) = Errors.OK (delta, bf) ->
  bf = Ctypes.Full.
Proof.
  intros ce id co f delta bf Hnb Hco Hfo.
  unfold Ctypes.field_offset in Hfo.
  eapply field_offset_rec_no_bitfields; [apply (Hnb id co Hco) | exact Hfo].
Qed.

Definition is_small_const_int_field_ty (t : btype) : bool :=
  match t with
  | BTint BI8 _ false | BTint BI16 _ false | BTint BI32 _ false => true
  | _ => false
  end.

Definition is_nv_int_const_ty (t : btype) : bool :=
  match t with
  | BTint _ _ false => true
  | _ => false
  end.

Definition is_nv_struct_ty (t : btype) : bool :=
  match t with
  | BTstruct _ false => true
  | _ => false
  end.

Definition fits_small_nonneg_int (c : Z) : bool :=
  Z.leb 0 c && Z.leb c 127.

Definition rewrite_field_const_pair (s1 s2 : cil_stmt) : cil_stmt :=
  match s1 with
  | CSAssign (CLField (CLVar v2 sty2) f fty) (CEConstInt c cty) =>
      if is_nv_struct_ty sty2 && is_small_const_int_field_ty fty &&
         is_nv_int_const_ty cty && fits_small_nonneg_int c then
        match s2 with
        | CSAssign lv (CEField (CEVar v2' sty2') f' fty') =>
            if Pos.eqb (pos_of_z v2) (pos_of_z v2') &&
               btype_eqb sty2 sty2' &&
               Pos.eqb (pos_of_z f) (pos_of_z f') &&
               btype_eqb fty fty' then
              CSSeq s1 (CSAssign lv (CEConstInt c fty))
            else CSSeq s1 s2
        | CSSeq (CSAssign lv (CEField (CEVar v2' sty2') f' fty')) rest =>
            if Pos.eqb (pos_of_z v2) (pos_of_z v2') &&
               btype_eqb sty2 sty2' &&
               Pos.eqb (pos_of_z f) (pos_of_z f') &&
               btype_eqb fty fty' then
              CSSeq s1 (CSSeq (CSAssign lv (CEConstInt c fty)) rest)
            else CSSeq s1 s2
        | _ => CSSeq s1 s2
        end
      else CSSeq s1 s2
  | _ => CSSeq s1 s2
  end.

Fixpoint norm_tierc5_field_store_load_const_cil (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq a b =>
      rewrite_field_const_pair
        (norm_tierc5_field_store_load_const_cil a)
        (norm_tierc5_field_store_load_const_cil b)
  | CSIf c t f =>
      CSIf c (norm_tierc5_field_store_load_const_cil t) (norm_tierc5_field_store_load_const_cil f)
  | CSLoop b i =>
      CSLoop (norm_tierc5_field_store_load_const_cil b) (norm_tierc5_field_store_load_const_cil i)
  | CSSwitch c cs =>
      CSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierc5_field_store_load_const_cil b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierc5_field_store_load_const_cil b)
  | other => other
  end.

Lemma small_nonneg_cast_and_load : forall c cty fty m v',
  is_nv_int_const_ty cty = true ->
  is_small_const_int_field_ty fty = true ->
  fits_small_nonneg_int c = true ->
  Cop.sem_cast (Vint (Int.repr c)) (to_ctype cty) (to_ctype fty) m = Some v' ->
  v' = Vint (Int.repr c) /\
  Ctypes.type_is_volatile (to_ctype fty) = false /\
  exists ch,
    Ctypes.access_mode (to_ctype fty) = Ctypes.By_value ch /\
    Val.load_result ch (Vint (Int.repr c)) = Vint (Int.repr c).
Proof.
  intros c cty fty m v' Hct Hft Hc Hsc.
  apply andb_true_iff in Hc as [Hc0 Hc127].
  apply Z.leb_le in Hc0; apply Z.leb_le in Hc127.
  assert (Hbit : forall j, 7 <= j -> Z.testbit c j = false).
  { intros j Hj. destruct (Z.eq_dec c 0) as [->|Hnz].
    - apply Z.testbit_0_l.
    - apply Z.bits_above_log2; [lia|].
      assert (Z.log2 c < 7) by (apply Z.log2_lt_pow2; lia); lia. }
  assert (Hse8 : Int.sign_ext 8 (Int.repr c) = Int.repr c).
  { apply Int.same_bits_eq; intros i Hi.
    rewrite Int.bits_sign_ext by lia.
    destruct (zlt i 8); [reflexivity|].
    rewrite !Int.testbit_repr by lia.
    change (8 - 1) with 7; rewrite (Hbit i), (Hbit 7) by lia; reflexivity. }
  assert (Hze8 : Int.zero_ext 8 (Int.repr c) = Int.repr c).
  { apply Int.same_bits_eq; intros i Hi.
    rewrite Int.bits_zero_ext by lia.
    destruct (zlt i 8); [reflexivity|].
    rewrite Int.testbit_repr by lia.
    symmetry; apply Hbit; lia. }
  assert (Hse16 : Int.sign_ext 16 (Int.repr c) = Int.repr c).
  { apply Int.same_bits_eq; intros i Hi.
    rewrite Int.bits_sign_ext by lia.
    destruct (zlt i 16); [reflexivity|].
    rewrite !Int.testbit_repr by lia.
    change (16 - 1) with 15; rewrite (Hbit i), (Hbit 15) by lia; reflexivity. }
  assert (Hze16 : Int.zero_ext 16 (Int.repr c) = Int.repr c).
  { apply Int.same_bits_eq; intros i Hi.
    rewrite Int.bits_zero_ext by lia.
    destruct (zlt i 16); [reflexivity|].
    rewrite Int.testbit_repr by lia.
    symmetry; apply Hbit; lia. }
  destruct cty as [|[] [] []| | | | | | |]; simpl in Hct; try discriminate;
    destruct fty as [|[] [] []| | | | | | |]; simpl in Hft; try discriminate;
    unfold Cop.sem_cast in Hsc; simpl in Hsc;
    rewrite ?Hse8, ?Hze8, ?Hse16, ?Hze16 in Hsc; inv Hsc;
    (split; [reflexivity | split; [reflexivity | eexists; split; [reflexivity | simpl; rewrite ?Hse8, ?Hze8, ?Hse16, ?Hze16; reflexivity]]]).
Qed.

Lemma eval_lvalue_struct_var_field_det : forall ge e le1 le2 m1 m2 vid sid f fty loc1 ofs1 bf1 loc2 ofs2 bf2,
  Clight.eval_lvalue ge e le1 m1
    (Clight.Efield (Clight.Evar (pos_of_z vid) (Ctypes.Tstruct (pos_of_z sid) Ctypes.noattr)) (pos_of_z f) (to_ctype fty))
    loc1 ofs1 bf1 ->
  Clight.eval_lvalue ge e le2 m2
    (Clight.Efield (Clight.Evar (pos_of_z vid) (Ctypes.Tstruct (pos_of_z sid) Ctypes.noattr)) (pos_of_z f) (to_ctype fty))
    loc2 ofs2 bf2 ->
  loc1 = loc2 /\ ofs1 = ofs2 /\ bf1 = bf2.
Proof.
  intros ge e le1 le2 m1 m2 vid sid f fty loc1 ofs1 bf1 loc2 ofs2 bf2 H1 H2.
  inv H1; try discriminate; inv H2; try discriminate.
  lazymatch goal with
  | Hv1 : Clight.eval_expr _ _ _ _ (Clight.Evar _ _) (Vptr ?l1 ?o1),
    Hv2 : Clight.eval_expr _ _ _ _ (Clight.Evar _ _) (Vptr ?l2 ?o2) |- _ =>
      inv Hv1; inv Hv2; simpl in *;
      lazymatch goal with
      | Hl1 : Clight.eval_lvalue _ _ _ _ (Clight.Evar _ _) _ _ _,
        Hl2 : Clight.eval_lvalue _ _ _ _ (Clight.Evar _ _) _ _ _,
        Hd1 : Clight.deref_loc (Ctypes.Tstruct _ _) _ _ _ _ _,
        Hd2 : Clight.deref_loc (Ctypes.Tstruct _ _) _ _ _ _ _ |- _ =>
          inv Hd1; inv Hd2; simpl in *; try discriminate;
          inv Hl1; inv Hl2; try congruence;
          repeat match goal with
          | H : Ctypes.Tstruct _ _ = Ctypes.Tstruct _ _ |- _ => inv H
          | Ha : ?x = Some ?a, Hb : ?x = Some ?b |- _ =>
              rewrite Ha in Hb; inv Hb
          | Ha : ?x = Errors.OK ?a, Hb : ?x = Errors.OK ?b |- _ =>
              rewrite Ha in Hb; inv Hb
          end;
          repeat split; reflexivity
      end
  end.
Qed.

Lemma field_const_store_load_val : forall ge e le m m1 vid sid f fty c cty lv_loc lv_ofs lv_bf v1 v2,
  cenv_no_bitfields (Clight.genv_cenv ge) ->
  is_small_const_int_field_ty fty = true ->
  is_nv_int_const_ty cty = true ->
  fits_small_nonneg_int c = true ->
  Clight.eval_lvalue ge e le m
    (Clight.Efield (Clight.Evar (pos_of_z vid) (Ctypes.Tstruct (pos_of_z sid) Ctypes.noattr)) (pos_of_z f) (to_ctype fty))
    lv_loc lv_ofs lv_bf ->
  Cop.sem_cast (Vint (Int.repr c)) (to_ctype cty) (to_ctype fty) m = Some v1 ->
  Clight.assign_loc ge (to_ctype fty) m lv_loc lv_ofs lv_bf v1 m1 ->
  Clight.eval_expr ge e le m1
    (Clight.Efield (Clight.Evar (pos_of_z vid) (Ctypes.Tstruct (pos_of_z sid) Ctypes.noattr)) (pos_of_z f) (to_ctype fty))
    v2 ->
  v2 = Vint (Int.repr c).
Proof.
  intros ge e le m m1 vid sid f fty c cty lv_loc lv_ofs lv_bf v1 v2 Hnb Hft Hct Hc Hlv1 Hsc Has Hev2.
  assert (Hbf : lv_bf = Ctypes.Full).
  { inv Hlv1; try discriminate.
    lazymatch goal with Hco : (Clight.genv_cenv ge) ! _ = Some ?co,
                        Hfo : Ctypes.field_offset _ _ _ = Errors.OK _ |- _ =>
      eapply field_offset_no_bitfields; [exact Hnb | exact Hco | exact Hfo] end. }
  subst lv_bf.
  destruct (small_nonneg_cast_and_load c cty fty m v1 Hct Hft Hc Hsc) as [-> [Hnv [ch [Ham Hlr]]]].
  inv Hev2.
  lazymatch goal with Hlv2 : Clight.eval_lvalue _ _ _ m1 _ ?l2 ?o2 ?b2,
                      Hdr  : Clight.deref_loc _ m1 ?l2 ?o2 ?b2 v2 |- _ =>
    destruct (eval_lvalue_struct_var_field_det ge e le le m m1 vid sid f fty lv_loc lv_ofs Ctypes.Full l2 o2 b2 Hlv1 Hlv2)
      as [<- [<- <-]];
    inv Has; try congruence;
    lazymatch goal with H : Ctypes.access_mode (to_ctype fty) = Ctypes.By_value _ |- _ => rewrite Ham in H; inv H end;
    simpl in Hdr; inv Hdr; try congruence;
    lazymatch goal with H : Ctypes.access_mode (to_ctype fty) = Ctypes.By_value _ |- _ => rewrite Ham in H; inv H end;
    lazymatch goal with Hst : Mem.storev ?ch0 m (Vptr lv_loc lv_ofs) _ = Some m1,
                        Hld : Mem.loadv ?ch0 m1 (Vptr lv_loc lv_ofs) = Some v2 |- _ =>
      unfold Mem.storev in Hst; unfold Mem.loadv in Hld;
      destruct (zle (Ptrofs.unsigned lv_ofs + size_chunk ch0) Ptrofs.modulus); [|discriminate];
      pose proof (Mem.load_store_same ch0 m lv_loc (Ptrofs.unsigned lv_ofs) (Vint (Int.repr c)) m1 Hst) as Hls;
      rewrite Hld in Hls; inv Hls; exact Hlr end end.
Qed.

Lemma rewrite_field_const_pair_sound : forall fe ge e s1 s2 le m tr le' m' out,
  cenv_no_bitfields (Clight.genv_cenv ge) ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (CSSeq s1 s2)) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (rewrite_field_const_pair s1 s2)) tr le' m' out.
Proof.
  intros fe ge e s1 s2 le m tr le' m' out Hnb Hx; unfold rewrite_field_const_pair.
  destruct s1 as [|lv1 rv1| | | | | | | | | | | | | | |]; try exact Hx.
  destruct lv1 as [| |base1 f fty|]; try exact Hx.
  destruct base1 as [v2 sty2| | |]; try exact Hx.
  destruct rv1 as [c cty| | | | | | | | | | | | | | | |]; try exact Hx.
  destruct (is_nv_struct_ty sty2 && is_small_const_int_field_ty fty &&
            is_nv_int_const_ty cty && fits_small_nonneg_int c) eqn:Eg1; [|exact Hx].
  repeat rewrite andb_true_iff in Eg1; destruct Eg1 as [[[Hst Hft] Hct] Hc].
  destruct sty2 as [| | | | | |sid []| |]; simpl in Hst; try discriminate.
  destruct s2 as [|lv rv| | | | |s2a rest| | | | | | | | | |]; try exact Hx.
  - destruct rv as [| | | | | | | | | | |base2 f' fty'| | | | |]; try exact Hx.
    destruct base2 as [| | | |v2' sty2'| | | | | | | | | | | |]; try exact Hx.
    destruct (Pos.eqb (pos_of_z v2) (pos_of_z v2') && btype_eqb (BTstruct sid false) sty2' &&
              Pos.eqb (pos_of_z f) (pos_of_z f') && btype_eqb fty fty') eqn:Eg2; [|exact Hx].
    repeat rewrite andb_true_iff in Eg2; destruct Eg2 as [[[Hv Hsy] Hf] Hfy].
    apply Pos.eqb_eq in Hv; apply btype_eqb_eq in Hsy; apply Pos.eqb_eq in Hf; apply btype_eqb_eq in Hfy; subst sty2' fty'.
    simpl in Hx |- *; inv Hx; [|eapply ClightBigstep.exec_Sseq_2; eassumption].
    lazymatch goal with Ha1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) _ ?le1 ?m1 ClightBigstep.Out_normal,
                        Ha2 : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Sassign _ _) _ le' m' out |- _ =>
      inv Ha1; inv Ha2;
      lazymatch goal with Hlv1 : Clight.eval_lvalue _ _ ?le0 m _ ?loc1 ?ofs1 ?bf1,
                          Hrv1 : Clight.eval_expr _ _ ?le0 m (Clight.Econst_int _ _) ?vr1,
                          Hsc1 : Cop.sem_cast ?vr1 _ _ m = Some ?vc1,
                          Has1 : Clight.assign_loc _ _ m ?loc1 ?ofs1 ?bf1 ?vc1 m1,
                          Hlv2 : Clight.eval_lvalue _ _ ?le0 m1 _ ?loc2 ?ofs2 ?bf2,
                          Hrv2 : Clight.eval_expr _ _ ?le0 m1 (Clight.Efield _ _ _) ?vr2,
                          Hsc2 : Cop.sem_cast ?vr2 _ _ m1 = Some ?vc2,
                          Has2 : Clight.assign_loc _ _ m1 ?loc2 ?ofs2 ?bf2 ?vc2 m' |- _ =>
        inv Hrv1; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Econst_int _ _) _ _ _ |- _ => inv H end];
        simpl in Hsc1, Has1, Hsc2;
        rewrite <- Hv, <- Hf in Hrv2;
        pose proof (field_const_store_load_val ge e le0 m m1 v2 sid f fty c cty loc1 ofs1 bf1 vc1 vr2 Hnb Hft Hct Hc Hlv1 Hsc1 Has1 Hrv2) as Hvr2;
        subst vr2;
        eapply ClightBigstep.exec_Sseq_1;
        [ eapply ClightBigstep.exec_Sassign; [exact Hlv1 | apply Clight.eval_Econst_int | exact Hsc1 | exact Has1]
        | eapply ClightBigstep.exec_Sassign; [exact Hlv2 | apply Clight.eval_Econst_int | exact Hsc2 | exact Has2] ] end end.
  - destruct s2a as [|lv rv| | | | | | | | | | | | | | |]; try exact Hx.
    destruct rv as [| | | | | | | | | | |base2 f' fty'| | | | |]; try exact Hx.
    destruct base2 as [| | | |v2' sty2'| | | | | | | | | | | |]; try exact Hx.
    destruct (Pos.eqb (pos_of_z v2) (pos_of_z v2') && btype_eqb (BTstruct sid false) sty2' &&
              Pos.eqb (pos_of_z f) (pos_of_z f') && btype_eqb fty fty') eqn:Eg2; [|exact Hx].
    repeat rewrite andb_true_iff in Eg2; destruct Eg2 as [[[Hv Hsy] Hf] Hfy].
    apply Pos.eqb_eq in Hv; apply btype_eqb_eq in Hsy; apply Pos.eqb_eq in Hf; apply btype_eqb_eq in Hfy; subst sty2' fty'.
    simpl in Hx |- *; inv Hx; [|eapply ClightBigstep.exec_Sseq_2; eassumption].
    lazymatch goal with Ha1 : ClightBigstep.exec_stmt _ _ _ le m (Clight.Sassign _ _) _ ?le1 ?m1 ClightBigstep.Out_normal,
                        Hsq : ClightBigstep.exec_stmt _ _ _ ?le1 ?m1 (Clight.Ssequence _ _) _ le' m' out |- _ =>
      inv Ha1; inv Hsq;
      [ lazymatch goal with Ha2 : ClightBigstep.exec_stmt _ _ _ ?le0 m1 (Clight.Sassign _ _) _ ?le2 ?m2 ClightBigstep.Out_normal,
                            Hrt : ClightBigstep.exec_stmt _ _ _ ?le2 ?m2 (cil_to_clight_stmt rest) _ le' m' out |- _ =>
          inv Ha2;
          lazymatch goal with Hlv1 : Clight.eval_lvalue _ _ ?le0 m _ ?loc1 ?ofs1 ?bf1,
                              Hrv1 : Clight.eval_expr _ _ ?le0 m (Clight.Econst_int _ _) ?vr1,
                              Hsc1 : Cop.sem_cast ?vr1 _ _ m = Some ?vc1,
                              Has1 : Clight.assign_loc _ _ m ?loc1 ?ofs1 ?bf1 ?vc1 m1,
                              Hlv2 : Clight.eval_lvalue _ _ ?le0 m1 _ ?loc2 ?ofs2 ?bf2,
                              Hrv2 : Clight.eval_expr _ _ ?le0 m1 (Clight.Efield _ _ _) ?vr2,
                              Hsc2 : Cop.sem_cast ?vr2 _ _ m1 = Some ?vc2,
                              Has2 : Clight.assign_loc _ _ m1 ?loc2 ?ofs2 ?bf2 ?vc2 m2 |- _ =>
            inv Hrv1; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Econst_int _ _) _ _ _ |- _ => inv H end];
            simpl in Hsc1, Has1, Hsc2;
            rewrite <- Hv, <- Hf in Hrv2;
            pose proof (field_const_store_load_val ge e le0 m m1 v2 sid f fty c cty loc1 ofs1 bf1 vc1 vr2 Hnb Hft Hct Hc Hlv1 Hsc1 Has1 Hrv2) as Hvr2;
            subst vr2;
            eapply ClightBigstep.exec_Sseq_1;
            [ eapply ClightBigstep.exec_Sassign; [exact Hlv1 | apply Clight.eval_Econst_int | exact Hsc1 | exact Has1]
            | eapply ClightBigstep.exec_Sseq_1;
              [ eapply ClightBigstep.exec_Sassign; [exact Hlv2 | apply Clight.eval_Econst_int | exact Hsc2 | exact Has2]
              | exact Hrt ] ] end end
      | lazymatch goal with Ha2 : ClightBigstep.exec_stmt _ _ _ _ m1 (Clight.Sassign _ _) _ _ _ _ |- _ =>
          inv Ha2; contradiction end ] end.
Qed.

Lemma norm_tierc5_field_store_load_const_cil_sound : forall fe ge e s le m tr le' m' out,
  cenv_no_bitfields (Clight.genv_cenv ge) ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc5_field_store_load_const_cil s)) tr le' m' out.
Proof.
  intros fe ge e s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hnb Hx; cbn [norm_tierc5_field_store_load_const_cil] in *; try exact Hx.
  - apply rewrite_field_const_pair_sound; [exact Hnb|].
    simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; destruct b; eapply ClightBigstep.exec_Sifthenelse;
      [eassumption | eassumption | apply IHs1; eassumption
      |eassumption | eassumption | apply IHs2; eassumption].
  - eapply exec_Sloop_exact_sim;
      [intros; apply IHs1; eassumption | intros; apply IHs2; eassumption | exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption];
      match goal with Hca : cil_cases_all _ ?cs |- _ =>
        clear - Hca Hnb; induction cs as [|[k b] tl IHc]; simpl in *; [exact I|];
        destruct Hca as [Hb Htl]; repeat split; [intros; apply Hb; eassumption | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

(* ========================================================================= *)
(* 2. CIL decidable equality & generic loop/switch-aware sequence pass       *)
(* ========================================================================= *)

Fixpoint cil_expr_eqb (e1 e2 : cil_expr) : bool :=
  match e1, e2 with
  | CEConstInt v1 t1, CEConstInt v2 t2 => Z.eqb v1 v2 && btype_eqb t1 t2
  | CEConstLong v1 t1, CEConstLong v2 t2 => Z.eqb v1 v2 && btype_eqb t1 t2
  | CEConstFloat32 v1 t1, CEConstFloat32 v2 t2 => Z.eqb v1 v2 && btype_eqb t1 t2
  | CEConstFloat64 v1 t1, CEConstFloat64 v2 t2 => Z.eqb v1 v2 && btype_eqb t1 t2
  | CEVar id1 t1, CEVar id2 t2 => Z.eqb id1 id2 && btype_eqb t1 t2
  | CETemp id1 t1, CETemp id2 t2 => Z.eqb id1 id2 && btype_eqb t1 t2
  | CEDeref a1 t1, CEDeref a2 t2 => cil_expr_eqb a1 a2 && btype_eqb t1 t2
  | CEAddrof a1 t1, CEAddrof a2 t2 => cil_expr_eqb a1 a2 && btype_eqb t1 t2
  | CEUnop o1 a1 t1, CEUnop o2 a2 t2 => bunop_eqb o1 o2 && cil_expr_eqb a1 a2 && btype_eqb t1 t2
  | CEBinop o1 a1 b1 t1, CEBinop o2 a2 b2 t2 => bbinop_eqb o1 o2 && cil_expr_eqb a1 a2 && cil_expr_eqb b1 b2 && btype_eqb t1 t2
  | CECast a1 t1, CECast a2 t2 => cil_expr_eqb a1 a2 && btype_eqb t1 t2
  | CEField a1 f1 t1, CEField a2 f2 t2 => cil_expr_eqb a1 a2 && Z.eqb f1 f2 && btype_eqb t1 t2
  | CESizeof a1 t1, CESizeof a2 t2 => btype_eqb a1 a2 && btype_eqb t1 t2
  | CEAlignof a1 t1, CEAlignof a2 t2 => btype_eqb a1 a2 && btype_eqb t1 t2
  | CECond c1 a1 b1 t1, CECond c2 a2 b2 t2 => cil_expr_eqb c1 c2 && cil_expr_eqb a1 a2 && cil_expr_eqb b1 b2 && btype_eqb t1 t2
  | CEBitfield a1 f1 t1, CEBitfield a2 f2 t2 => cil_expr_eqb a1 a2 && Z.eqb f1 f2 && btype_eqb t1 t2
  | CESideEffectHazard n1 t1, CESideEffectHazard n2 t2 => Z.eqb n1 n2 && btype_eqb t1 t2
  | _, _ => false
  end.

Fixpoint cil_lval_eqb (l1 l2 : cil_lval) : bool :=
  match l1, l2 with
  | CLVar id1 t1, CLVar id2 t2 => Z.eqb id1 id2 && btype_eqb t1 t2
  | CLDeref a1 t1, CLDeref a2 t2 => cil_expr_eqb a1 a2 && btype_eqb t1 t2
  | CLField b1 f1 t1, CLField b2 f2 t2 => cil_lval_eqb b1 b2 && Z.eqb f1 f2 && btype_eqb t1 t2
  | CLBitfield b1 f1 t1, CLBitfield b2 f2 t2 => cil_lval_eqb b1 b2 && Z.eqb f1 f2 && btype_eqb t1 t2
  | _, _ => false
  end.

Definition opt_z_eqb_c5 (o1 o2 : option Z) : bool :=
  match o1, o2 with
  | None, None => true
  | Some a, Some b => Z.eqb a b
  | _, _ => false
  end.

Fixpoint cil_expr_list_eqb (l1 l2 : list cil_expr) : bool :=
  match l1, l2 with
  | nil, nil => true
  | a :: t1, b :: t2 => cil_expr_eqb a b && cil_expr_list_eqb t1 t2
  | _, _ => false
  end.

Fixpoint cil_stmt_eqb (s1 s2 : cil_stmt) : bool :=
  match s1, s2 with
  | CSSkip, CSSkip => true
  | CSAssign l1 r1, CSAssign l2 r2 => cil_lval_eqb l1 l2 && cil_expr_eqb r1 r2
  | CSSetTemp t1 r1, CSSetTemp t2 r2 => Z.eqb t1 t2 && cil_expr_eqb r1 r2
  | CSCall o1 f1 a1, CSCall o2 f2 a2 => opt_z_eqb_c5 o1 o2 && cil_expr_eqb f1 f2 && cil_expr_list_eqb a1 a2
  | CSVolatileLoad r1 a1 t1, CSVolatileLoad r2 a2 t2 => Z.eqb r1 r2 && cil_expr_eqb a1 a2 && btype_eqb t1 t2
  | CSVolatileStore a1 r1 t1, CSVolatileStore a2 r2 t2 => cil_expr_eqb a1 a2 && cil_expr_eqb r1 r2 && btype_eqb t1 t2
  | CSSeq a1 b1, CSSeq a2 b2 => cil_stmt_eqb a1 a2 && cil_stmt_eqb b1 b2
  | CSIf c1 t1 f1, CSIf c2 t2 f2 => cil_expr_eqb c1 c2 && cil_stmt_eqb t1 t2 && cil_stmt_eqb f1 f2
  | CSLoop b1 i1, CSLoop b2 i2 => cil_stmt_eqb b1 b2 && cil_stmt_eqb i1 i2
  | CSSwitch c1 cs1, CSSwitch c2 cs2 =>
      cil_expr_eqb c1 c2 &&
      (fix go l1 l2 :=
         match l1, l2 with
         | nil, nil => true
         | (k1, b1) :: t1, (k2, b2) :: t2 => opt_z_eqb_c5 k1 k2 && cil_stmt_eqb b1 b2 && go t1 t2
         | _, _ => false
         end) cs1 cs2
  | CSBreak, CSBreak => true
  | CSContinue, CSContinue => true
  | CSReturn None, CSReturn None => true
  | CSReturn (Some e1), CSReturn (Some e2) => cil_expr_eqb e1 e2
  | CSAsm c1, CSAsm c2 => Z.eqb c1 c2
  | CSGoto l1, CSGoto l2 => Z.eqb l1 l2
  | CSGnuExt c1, CSGnuExt c2 => Z.eqb c1 c2
  | CSLabel l1 b1, CSLabel l2 b2 => Z.eqb l1 l2 && cil_stmt_eqb b1 b2
  | _, _ => false
  end.

Lemma cil_expr_eqb_eq : forall e1 e2, cil_expr_eqb e1 e2 = true -> e1 = e2.
Proof.
  induction e1; destruct e2; simpl; intro H; try discriminate;
    repeat rewrite andb_true_iff in H;
    repeat match goal with H0 : _ /\ _ |- _ => destruct H0 end;
    repeat match goal with
    | H0 : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H0; subst
    | H0 : btype_eqb _ _ = true |- _ => apply btype_eqb_eq in H0; subst
    | H0 : bunop_eqb _ _ = true |- _ => destruct op, op0; try discriminate
    | H0 : bbinop_eqb _ _ = true |- _ => destruct op, op0; try discriminate
    | H0 : cil_expr_eqb ?a _ = true |- _ =>
        match goal with IH : forall _, cil_expr_eqb a _ = true -> _ |- _ => apply IH in H0; subst end
    end; reflexivity.
Qed.

Lemma cil_lval_eqb_eq : forall l1 l2, cil_lval_eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1; destruct l2; simpl; intro H; try discriminate;
    repeat rewrite andb_true_iff in H;
    repeat match goal with H0 : _ /\ _ |- _ => destruct H0 end;
    repeat match goal with
    | H0 : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H0; subst
    | H0 : btype_eqb _ _ = true |- _ => apply btype_eqb_eq in H0; subst
    | H0 : cil_expr_eqb _ _ = true |- _ => apply cil_expr_eqb_eq in H0; subst
    | H0 : cil_lval_eqb ?a _ = true |- _ =>
        match goal with IH : forall _, cil_lval_eqb a _ = true -> _ |- _ => apply IH in H0; subst end
    end; reflexivity.
Qed.

Lemma cil_expr_list_eqb_eq : forall l1 l2, cil_expr_list_eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|a t1 IH]; destruct l2 as [|b t2]; simpl; intro H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as [Hab Htl]; rewrite (cil_expr_eqb_eq _ _ Hab), (IH _ Htl); reflexivity.
Qed.

Lemma opt_z_eqb_c5_eq : forall o1 o2, opt_z_eqb_c5 o1 o2 = true -> o1 = o2.
Proof.
  intros [a|] [b|] H; simpl in H; try discriminate; [apply Z.eqb_eq in H; subst |]; reflexivity.
Qed.

Lemma cil_stmt_eqb_eq : forall s1 s2, cil_stmt_eqb s1 s2 = true -> s1 = s2.
Proof.
  intro s1; induction s1 using cil_stmt_ind_full; destruct s2;
    try (match goal with oe : option cil_expr |- _ => destruct oe end);
    simpl; intro Heq; try discriminate; try reflexivity;
    try (match goal with oe : option cil_expr |- _ => destruct oe; simpl in Heq; try discriminate; try reflexivity end);
    repeat rewrite andb_true_iff in Heq;
    repeat match goal with H0 : _ /\ _ |- _ => destruct H0 end;
    repeat match goal with
    | H0 : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H0; subst
    | H0 : btype_eqb _ _ = true |- _ => apply btype_eqb_eq in H0; subst
    | H0 : opt_z_eqb_c5 _ _ = true |- _ => apply opt_z_eqb_c5_eq in H0; subst
    | H0 : cil_expr_eqb _ _ = true |- _ => apply cil_expr_eqb_eq in H0; subst
    | H0 : cil_lval_eqb _ _ = true |- _ => apply cil_lval_eqb_eq in H0; subst
    | H0 : cil_expr_list_eqb _ _ = true |- _ => apply cil_expr_list_eqb_eq in H0; subst
    end;
    try solve [f_equal; match goal with IH : forall _, cil_stmt_eqb ?a _ = true -> _ |- ?a = _ => apply IH; eassumption end].
  - f_equal; lazymatch goal with Hca : cil_cases_all _ ?cs1, Hgo : _ = true |- _ =>
      clear - Hca Hgo; revert cases0 Hgo; induction cs1 as [|[k1 b1] t1 IHc]; destruct cases0 as [|[k2 b2] t2];
        simpl; intro Hgo; try discriminate; [reflexivity|];
      destruct Hca as [Hb Htl]; repeat rewrite andb_true_iff in Hgo; destruct Hgo as [[Hk Hb'] Hrest];
      rewrite (opt_z_eqb_c5_eq _ _ Hk), (Hb _ Hb'), (IHc Htl _ Hrest); reflexivity end.
Qed.

Definition cil_te_sim_rhs (fe : Clight.genv -> Clight.function -> list val -> mem -> Clight.env -> Clight.temp_env -> mem -> Prop)
  (ge : Clight.genv) (e : Clight.env) (s1 s2 : cil_stmt) (P : ident -> Prop) : Prop :=
  forall le1 le2 m tr le1' m' out,
    ClightBigstep.exec_stmt fe ge e le1 m (cil_to_clight_stmt s1) tr le1' m' out ->
    te_agree_on (fun id => cil_stmt_reads_id id s2 = true \/ P id) le1 le2 ->
    exists le2',
      ClightBigstep.exec_stmt fe ge e le2 m (cil_to_clight_stmt s2) tr le2' m' out /\
      te_agree_on P le1' le2'.

Lemma cil_te_sim_rhs_id : forall fe ge e s P, cil_te_sim_rhs fe ge e s s P.
Proof.
  intros fe ge e s P le1 le2 m tr le1' m' out Hx Hag.
  destruct (cil_exec_stmt_te_agree fe ge e s le1 le2 m tr le1' m' out Hx
              (fun id => cil_stmt_reads_id id s = true \/ P id) (fun _ H => or_introl H) Hag)
    as [le2' [H2 Hag']].
  exists le2'; split; [exact H2 | eapply te_agree_on_mono; [|exact Hag']; intros id Hp; right; exact Hp].
Qed.

Lemma cil_te_sim_rhs_trans_simple : forall fe ge e s1 s2 s3 P,
  cil_te_sim_rhs fe ge e s1 s2 P ->
  cil_te_sim_rhs fe ge e s2 s3 P ->
  cil_te_sim_rhs fe ge e s1 s3 P.
Proof.
  intros fe ge e s1 s2 s3 P H12 H23 le1 le2 m tr le1' m' out Hx Hag.
  destruct (H12 le1 le1 m tr le1' m' out Hx (te_agree_on_refl _ _)) as [le_mid [Hmid Hag1]].
  destruct (H23 le1 le2 m tr le_mid m' out Hmid Hag) as [le2' [H3 Hag2]].
  exists le2'; split; [exact H3 | eapply te_agree_on_trans; [exact Hag1 | exact Hag2]].
Qed.

Lemma cil_te_sim_rhs_seq : forall fe ge e a1 a2 b1 b2 P,
  cil_te_sim_rhs fe ge e a1 a2 (fun id => cil_stmt_reads_id id b2 = true \/ P id) ->
  cil_te_sim_rhs fe ge e b1 b2 P ->
  cil_te_sim_rhs fe ge e (CSSeq a1 b1) (CSSeq a2 b2) P.
Proof.
  intros fe ge e a1 a2 b1 b2 P Ha Hb le1 le2 m tr le1' m' out Hx Hag.
  assert (HagA : te_agree_on (fun id => cil_stmt_reads_id id a2 = true \/ (cil_stmt_reads_id id b2 = true \/ P id)) le1 le2)
    by (eapply te_agree_on_mono; [|exact Hag]; intros id [Hr|[Hr|Hp]]; [left; simpl; rewrite Hr; reflexivity | left; simpl; rewrite Hr, orb_true_r; reflexivity | right; exact Hp]).
  simpl in Hx; inv Hx.
  - destruct (Ha le1 le2 m _ _ _ _ ltac:(eassumption) HagA) as [le2a [Ha2 HagM]].
    destruct (Hb _ le2a _ _ _ _ _ ltac:(eassumption) HagM) as [le2' [Hb2 Hag']].
    exists le2'; split; [simpl; eapply ClightBigstep.exec_Sseq_1; [exact Ha2 | exact Hb2] | exact Hag'].
  - destruct (Ha le1 le2 m tr le1' m' out ltac:(eassumption) HagA) as [le2' [Ha2 Hag']].
    exists le2'; split;
      [simpl; eapply ClightBigstep.exec_Sseq_2; [exact Ha2 | assumption]
      |eapply te_agree_on_mono; [|exact Hag']; intros id Hp; right; exact Hp].
Qed.

Lemma cil_te_sim_rhs_if : forall fe ge e c t1 t2 f1 f2 P,
  cil_te_sim_rhs fe ge e t1 t2 P ->
  cil_te_sim_rhs fe ge e f1 f2 P ->
  cil_te_sim_rhs fe ge e (CSIf c t1 f1) (CSIf c t2 f2) P.
Proof.
  intros fe ge e c t1 t2 f1 f2 P Ht Hf le1 le2 m tr le1' m' out Hx Hag.
  simpl in Hx; inv Hx.
  assert (Hc2 : Clight.eval_expr ge e le2 m (cil_to_clight_expr c) v1)
    by (eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [eassumption | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]).
  destruct b.
  - destruct (Ht le1 le2 m tr le1' m' out ltac:(eassumption)
                (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_l _ _ (orb_r _ _ Hr)) | or_intror Hp => or_intror Hp end) Hag))
      as [le2' [Ht2 Hag']].
    exists le2'; split; [simpl; eapply ClightBigstep.exec_Sifthenelse with (b := true); [exact Hc2 | eassumption | exact Ht2] | exact Hag'].
  - destruct (Hf le1 le2 m tr le1' m' out ltac:(eassumption)
                (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl (orb_r _ _ Hr) | or_intror Hp => or_intror Hp end) Hag))
      as [le2' [Hf2 Hag']].
    exists le2'; split; [simpl; eapply ClightBigstep.exec_Sifthenelse with (b := false); [exact Hc2 | eassumption | exact Hf2] | exact Hag'].
Qed.

Lemma cil_te_sim_rhs_loop : forall fe ge e b1 b2 i1 i2 P,
  let Ploop := fun id => cil_stmt_reads_id id b2 = true \/ cil_stmt_reads_id id i2 = true \/ P id in
  cil_te_sim_rhs fe ge e b1 b2 Ploop ->
  cil_te_sim_rhs fe ge e i1 i2 Ploop ->
  cil_te_sim_rhs fe ge e (CSLoop b1 i1) (CSLoop b2 i2) P.
Proof.
  intros fe ge e b1 b2 i1 i2 P Ploop Hb Hi le1 le2 m tr le1' m' out Hx Hag.
  assert (HagP : te_agree_on Ploop le1 le2)
    by (eapply te_agree_on_mono; [|exact Hag]; intros id [H1|[H2|Hp]]; [left; simpl; rewrite H1; reflexivity | left; simpl; rewrite H2, orb_true_r; reflexivity | right; exact Hp]).
  destruct (exec_Sloop_te_sim fe ge e Ploop (cil_to_clight_stmt b1) (cil_to_clight_stmt b2) (cil_to_clight_stmt i1) (cil_to_clight_stmt i2)
              (fun l1 l2 m0 t l1' m0' o0 H0 Hg => Hb l1 l2 m0 t l1' m0' o0 H0 (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_introl Hr | or_intror Hp => Hp end) Hg))
              (fun l1 l2 m0 t l1' m0' o0 H0 Hg => Hi l1 l2 m0 t l1' m0' o0 H0 (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl Hr => or_intror (or_introl Hr) | or_intror Hp => Hp end) Hg))
              le1 le2 m tr le1' m' out Hx HagP) as [le2' [Hl Hag']].
  exists le2'; split; [exact Hl | eapply te_agree_on_mono; [|exact Hag']; intros id Hp; right; right; exact Hp].
Qed.

Lemma cil_cases_seq_te_sim_rhs : forall fe ge e cs1 cs2 P,
  (fix all_ok (l1 l2 : list (option Z * cil_stmt)) : Prop :=
     match l1, l2 with
     | nil, nil => True
     | (k1, b1) :: t1, (k2, b2) :: t2 =>
         k1 = k2 /\
         cil_te_sim_rhs fe ge e b1 b2 (fun id => cil_cases_reads_id id t2 = true \/ P id) /\
         all_ok t1 t2
     | _, _ => False
     end) cs1 cs2 ->
  forall le1 le2 m tr le1' m' out,
    ClightBigstep.exec_stmt fe ge e le1 m
      (Clight.seq_of_labeled_statement ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) cs1))
      tr le1' m' out ->
    te_agree_on (fun id => cil_cases_reads_id id cs2 = true \/ P id) le1 le2 ->
    exists le2',
      ClightBigstep.exec_stmt fe ge e le2 m
        (Clight.seq_of_labeled_statement ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) cs2))
        tr le2' m' out /\
      te_agree_on P le1' le2'.
Proof.
  intros fe ge e cs1; induction cs1 as [|[k1 b1] t1 IH]; intros [|[k2 b2] t2] P Hall le1 le2 m tr le1' m' out Hx Hag;
    simpl in Hall; try contradiction.
  - simpl in Hx |- *; inv Hx; exists le2; split; [constructor | eapply te_agree_on_mono; [|exact Hag]; intros id Hp; right; exact Hp].
  - destruct Hall as [-> [Hb Htl]].
    assert (HagB : te_agree_on (fun id => cil_stmt_reads_id id b2 = true \/ (cil_cases_reads_id id t2 = true \/ P id)) le1 le2)
      by (eapply te_agree_on_mono; [|exact Hag]; intros id [H1|[H2|Hp]]; [left; simpl; rewrite H1; reflexivity | left; simpl; rewrite H2, orb_true_r; reflexivity | right; exact Hp]).
    simpl in Hx |- *; inv Hx.
    + destruct (Hb le1 le2 m _ _ _ _ ltac:(eassumption) HagB) as [le2a [Hb2 HagM]].
      destruct (IH t2 P Htl _ le2a _ _ _ _ _ ltac:(eassumption) HagM) as [le2' [Ht2 Hag']].
      exists le2'; split; [eapply ClightBigstep.exec_Sseq_1; [exact Hb2 | exact Ht2] | exact Hag'].
    + destruct (Hb le1 le2 m tr le1' m' out ltac:(eassumption) HagB) as [le2' [Hb2 Hag']].
      exists le2'; split;
        [eapply ClightBigstep.exec_Sseq_2; [exact Hb2 | assumption]
        |eapply te_agree_on_mono; [|exact Hag']; intros id Hp; right; exact Hp].
Qed.

Lemma cil_te_sim_rhs_switch_tail : forall fe ge e c cs1 cs2 P,
  (fix all_ok (l1 l2 : list (option Z * cil_stmt)) : Prop :=
     match l1, l2 with
     | nil, nil => True
     | (k1, b1) :: t1, (k2, b2) :: t2 =>
         k1 = k2 /\
         cil_te_sim_rhs fe ge e b1 b2 (fun id => cil_cases_reads_id id t2 = true \/ P id) /\
         all_ok t1 t2
     | _, _ => False
     end) cs1 cs2 ->
  cil_te_sim_rhs fe ge e (CSSwitch c cs1) (CSSwitch c cs2) P.
Proof.
  intros fe ge e c cs1 cs2 P Hall le1 le2 m tr le1' m' out Hx Hag.
  simpl in Hx; inv Hx.
  lazymatch goal with Hec : Clight.eval_expr _ _ le1 m (cil_to_clight_expr c) ?v,
                      Hsa : Cop.sem_switch_arg ?v _ = Some ?n,
                      Hsw : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.seq_of_labeled_statement _) tr le1' m' ?out0 |- _ =>
    assert (Hc2 : Clight.eval_expr ge e le2 m (cil_to_clight_expr c) v)
      by (eapply (proj1 (cil_eval_expr_te_agree ge e m le1 le2)); [exact Hec | reflexivity | intros id Hid; apply Hag; left; simpl; rewrite Hid; reflexivity]);
    assert (Hsel : forall l1 l2,
      (fix all_ok (a b : list (option Z * cil_stmt)) : Prop :=
         match a, b with
         | nil, nil => True
         | (k1, b1) :: t1, (k2, b2) :: t2 =>
             k1 = k2 /\ cil_te_sim_rhs fe ge e b1 b2 (fun id => cil_cases_reads_id id t2 = true \/ P id) /\ all_ok t1 t2
         | _, _ => False
         end) l1 l2 ->
      forall le1_0 le2_0,
        te_agree_on (fun id => cil_cases_reads_id id l2 = true \/ P id) le1_0 le2_0 ->
        forall sl1,
          Clight.select_switch_case n ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) l1) = Some sl1 ->
          exists sl2,
            Clight.select_switch_case n ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) l2) = Some sl2 /\
            (forall m0 t0 l1' m0' o0,
               ClightBigstep.exec_stmt fe ge e le1_0 m0 (Clight.seq_of_labeled_statement sl1) t0 l1' m0' o0 ->
               exists l2', ClightBigstep.exec_stmt fe ge e le2_0 m0 (Clight.seq_of_labeled_statement sl2) t0 l2' m0' o0 /\ te_agree_on P l1' l2'));
    [ intros l1; induction l1 as [|[k1 b1] t1 IHl]; intros [|[k2 b2] t2] Ha l1_0 l2_0 Hg sl1 Hs; simpl in Ha, Hs; try contradiction; try discriminate;
      destruct Ha as [-> [Hb Htl]];
      destruct k2 as [z2|];
      [ destruct (zeq z2 n);
        [ inv Hs; eexists; split; [simpl; rewrite zeq_true; reflexivity|];
          intros m0 t0 l1' m0' o0 Hs0;
          eapply (cil_cases_seq_te_sim_rhs fe ge e ((Some n, b1) :: t1) ((Some n, b2) :: t2) P);
          [simpl; repeat split; assumption | exact Hs0 | exact Hg]
        | simpl; rewrite zeq_false by assumption; eapply IHl; [exact Htl | eapply te_agree_on_mono; [|exact Hg]; intros id [Hr|Hp]; [left; simpl; rewrite Hr, orb_true_r; reflexivity | right; exact Hp] | exact Hs]]
      | eapply IHl; [exact Htl | eapply te_agree_on_mono; [|exact Hg]; intros id [Hr|Hp]; [left; simpl; rewrite Hr, orb_true_r; reflexivity | right; exact Hp] | exact Hs]]
    |];
    assert (Hdef : forall l1 l2,
      (fix all_ok (a b : list (option Z * cil_stmt)) : Prop :=
         match a, b with
         | nil, nil => True
         | (k1, b1) :: t1, (k2, b2) :: t2 =>
             k1 = k2 /\ cil_te_sim_rhs fe ge e b1 b2 (fun id => cil_cases_reads_id id t2 = true \/ P id) /\ all_ok t1 t2
         | _, _ => False
         end) l1 l2 ->
      forall le1_0 le2_0,
        te_agree_on (fun id => cil_cases_reads_id id l2 = true \/ P id) le1_0 le2_0 ->
        forall m0 t0 l1' m0' o0,
          ClightBigstep.exec_stmt fe ge e le1_0 m0
            (Clight.seq_of_labeled_statement (Clight.select_switch_default ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) l1)))
            t0 l1' m0' o0 ->
          exists l2',
            ClightBigstep.exec_stmt fe ge e le2_0 m0
              (Clight.seq_of_labeled_statement (Clight.select_switch_default ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) l2)))
              t0 l2' m0' o0 /\ te_agree_on P l1' l2');
    [ intros l1; induction l1 as [|[k1 b1] t1 IHl]; intros [|[k2 b2] t2] Ha l1_0 l2_0 Hg m0 t0 l1' m0' o0 Hs; simpl in Ha, Hs; try contradiction;
      [ inv Hs; exists l2_0; split; [simpl; apply ClightBigstep.exec_Sskip | eapply te_agree_on_mono; [|exact Hg]; intros id Hp; right; exact Hp]
      | destruct Ha as [-> [Hb Htl]]; destruct k2 as [z2|];
        [ eapply IHl; [exact Htl | eapply te_agree_on_mono; [|exact Hg]; intros id [Hr|Hp]; [left; simpl; rewrite Hr, orb_true_r; reflexivity | right; exact Hp] | exact Hs]
        | eapply (cil_cases_seq_te_sim_rhs fe ge e ((None, b1) :: t1) ((None, b2) :: t2) P);
          [simpl; repeat split; assumption | exact Hs | exact Hg]]]
    |];
    assert (Hnone : forall l1 l2,
      (fix all_ok (a b : list (option Z * cil_stmt)) : Prop :=
         match a, b with
         | nil, nil => True
         | (k1, b1) :: t1, (k2, b2) :: t2 =>
             k1 = k2 /\ cil_te_sim_rhs fe ge e b1 b2 (fun id => cil_cases_reads_id id t2 = true \/ P id) /\ all_ok t1 t2
         | _, _ => False
         end) l1 l2 ->
      Clight.select_switch_case n ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) l1) = None ->
      Clight.select_switch_case n ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) l2) = None);
    [ intros l1; induction l1 as [|[k1 b1] t1 IHl]; intros [|[k2 b2] t2] Ha Hs; simpl in Ha, Hs |- *; try contradiction; [reflexivity|];
      destruct Ha as [-> [_ Htl]]; destruct k2 as [z2|]; [destruct (zeq z2 n); [discriminate | eapply IHl; eassumption] | eapply IHl; eassumption]
    |];
    assert (HagCs : te_agree_on (fun id => cil_cases_reads_id id cs2 = true \/ P id) le1 le2)
      by (eapply te_agree_on_mono; [|exact Hag]; intros id [Hr|Hp]; [left; simpl; assert (Hgo : (fix go l := match l with nil => false | (_, b) :: tl => cil_stmt_reads_id id b || go tl end) cs2 = cil_cases_reads_id id cs2) by (clear; induction cs2 as [|[? ?] ? IH]; simpl; [reflexivity | rewrite IH; reflexivity]); rewrite Hgo, Hr, orb_true_r; reflexivity | right; exact Hp]);
    unfold Clight.select_switch in Hsw;
    destruct (Clight.select_switch_case n ((fix to_ls l := match l with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (cil_to_clight_stmt b) (to_ls tl) end) cs1)) as [sl1|] eqn:Es1;
    [ destruct (Hsel cs1 cs2 Hall le1 le2 HagCs sl1 Es1) as [sl2 [Es2 Hrun]];
      destruct (Hrun m tr le1' m' out0 Hsw) as [le2' [Hsw2 Hag']];
      exists le2'; split; [simpl; econstructor; [exact Hc2 | exact Hsa | unfold Clight.select_switch; rewrite Es2; exact Hsw2] | exact Hag']
    | pose proof (Hnone cs1 cs2 Hall Es1) as Es2;
      destruct (Hdef cs1 cs2 Hall le1 le2 HagCs m tr le1' m' out0 Hsw) as [le2' [Hsw2 Hag']];
      exists le2'; split; [simpl; econstructor; [exact Hc2 | exact Hsa | unfold Clight.select_switch; rewrite Es2; exact Hsw2] | exact Hag'] ] end.
Qed.

Fixpoint norm_cil_seq_pass_aux
  (step : (ident -> bool) -> cil_stmt -> cil_stmt -> cil_stmt)
  (after : ident -> bool) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSSeq a b =>
      let b' := norm_cil_seq_pass_aux step after b in
      let la := fun id => cil_stmt_reads_id id b' || after id in
      let a' := norm_cil_seq_pass_aux step la a in
      step after a' b'
  | CSIf c t f => CSIf c (norm_cil_seq_pass_aux step after t) (norm_cil_seq_pass_aux step after f)
  | CSLoop b i =>
      let b0 := norm_cil_seq_pass_aux step after b in
      let i0 := norm_cil_seq_pass_aux step after i in
      let la0 := fun id => cil_stmt_reads_id id b0 || cil_stmt_reads_id id i0 || after id in
      let b1 := norm_cil_seq_pass_aux step la0 b in
      let i1 := norm_cil_seq_pass_aux step la0 i in
      if cil_stmt_eqb b1 b0 && cil_stmt_eqb i1 i0 then
        CSLoop b1 i1
      else
        let la := fun id => cil_stmt_reads_id id b || cil_stmt_reads_id id i || after id in
        CSLoop (norm_cil_seq_pass_aux step la b) (norm_cil_seq_pass_aux step la i)
  | CSSwitch c cs =>
      CSSwitch c
        ((fix go l :=
            match l with
            | nil => nil
            | (k, b) :: tl =>
                let tl' := go tl in
                let la := fun id => cil_cases_reads_id id tl' || after id in
                (k, norm_cil_seq_pass_aux step la b) :: tl'
            end) cs)
  | CSLabel l b => CSLabel l (norm_cil_seq_pass_aux step after b)
  | other => other
  end.

Lemma norm_cil_seq_pass_reads_sub :
  forall (step : (ident -> bool) -> cil_stmt -> cil_stmt -> cil_stmt),
  (forall after a b id,
     cil_stmt_reads_id id (step after a b) = true ->
     cil_stmt_reads_id id (CSSeq a b) = true) ->
  forall s after id,
    cil_stmt_reads_id id (norm_cil_seq_pass_aux step after s) = true ->
    cil_stmt_reads_id id s = true.
Proof.
  intros step step_reads_sub s; induction s using cil_stmt_ind_full; intros after id Hr;
    cbn [norm_cil_seq_pass_aux] in Hr; try exact Hr.
  - apply step_reads_sub in Hr; simpl in Hr |- *.
    apply orb_true_iff in Hr as [H1|H2];
      [rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity].
  - simpl in Hr |- *; repeat rewrite orb_true_iff in Hr |- *.
    destruct Hr as [[Hc|Ht]|Hf];
      [left; left; exact Hc | left; right; apply IHs1 in Ht; exact Ht | right; apply IHs2 in Hf; exact Hf].
  - cbv zeta in Hr;
    destruct (cil_stmt_eqb (norm_cil_seq_pass_aux step (fun id0 => cil_stmt_reads_id id0 (norm_cil_seq_pass_aux step after s1) || cil_stmt_reads_id id0 (norm_cil_seq_pass_aux step after s2) || after id0) s1) (norm_cil_seq_pass_aux step after s1) &&
              cil_stmt_eqb (norm_cil_seq_pass_aux step (fun id0 => cil_stmt_reads_id id0 (norm_cil_seq_pass_aux step after s1) || cil_stmt_reads_id id0 (norm_cil_seq_pass_aux step after s2) || after id0) s2) (norm_cil_seq_pass_aux step after s2));
    simpl in Hr |- *; apply orb_true_iff in Hr as [H1|H2];
      [rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity
      |rewrite (IHs1 _ _ H1); reflexivity | rewrite (IHs2 _ _ H2), orb_true_r; reflexivity].
  - cbn [cil_stmt_reads_id] in Hr |- *; apply orb_true_iff in Hr as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    rewrite orb_true_iff; right;
    lazymatch goal with Hca : cil_cases_all _ cases |- _ =>
      clear - Hca Hcs; induction cases as [|[k b0] tl IHc]; simpl in Hcs |- *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [H1|H2];
      [rewrite (Hb _ id H1); reflexivity | rewrite (IHc Htl H2), orb_true_r; reflexivity] end.
  - apply IHs in Hr; exact Hr.
Qed.

Lemma norm_cil_seq_pass_aux_sound :
  forall (step : (ident -> bool) -> cil_stmt -> cil_stmt -> cil_stmt),
  (forall after a b id,
     cil_stmt_reads_id id (step after a b) = true ->
     cil_stmt_reads_id id (CSSeq a b) = true) ->
  (forall fe ge e after a b P,
     (forall id, after id = false -> ~ P id) ->
     cil_te_sim_rhs fe ge e (CSSeq a b) (step after a b) P) ->
  forall fe ge e s after P,
    (forall id, after id = false -> ~ P id) ->
    cil_te_sim_rhs fe ge e s (norm_cil_seq_pass_aux step after s) P.
Proof.
  intros step step_reads_sub step_sound fe ge e s; induction s using cil_stmt_ind_full; intros after P Hna;
    cbn [norm_cil_seq_pass_aux]; try apply cil_te_sim_rhs_id.
  - cbv zeta.
    eapply cil_te_sim_rhs_trans_simple; [|apply step_sound; exact Hna].
    apply cil_te_sim_rhs_seq.
    + apply IHs1; intros id Hf [Hr|Hp]; apply orb_false_iff in Hf as [Hb Ha]; [congruence | exact (Hna id Ha Hp)].
    + apply IHs2; exact Hna.
  - apply cil_te_sim_rhs_if; [apply IHs1 | apply IHs2]; exact Hna.
  - cbv zeta.
    set (b0 := norm_cil_seq_pass_aux step after s1);
    set (i0 := norm_cil_seq_pass_aux step after s2);
    set (la0 := fun id : ident => cil_stmt_reads_id id b0 || cil_stmt_reads_id id i0 || after id);
    set (b1 := norm_cil_seq_pass_aux step la0 s1);
    set (i1 := norm_cil_seq_pass_aux step la0 s2);
    destruct (cil_stmt_eqb b1 b0 && cil_stmt_eqb i1 i0) eqn:Efp.
    + apply andb_true_iff in Efp as [Eb Ei]; apply cil_stmt_eqb_eq in Eb; apply cil_stmt_eqb_eq in Ei.
      assert (Hna_la0 : forall id, la0 id = false -> ~ (cil_stmt_reads_id id b1 = true \/ cil_stmt_reads_id id i1 = true \/ P id))
        by (intros id Hf [H1|[H2|Hp]]; unfold la0 in Hf; apply orb_false_iff in Hf as [H12 Ha]; apply orb_false_iff in H12 as [Hb0 Hi0];
            [rewrite Eb in H1; congruence | rewrite Ei in H2; congruence | exact (Hna id Ha Hp)]).
      apply cil_te_sim_rhs_loop; [apply IHs1 | apply IHs2]; exact Hna_la0.
    + set (la := fun id : ident => cil_stmt_reads_id id s1 || cil_stmt_reads_id id s2 || after id);
      assert (Hna_la : forall id, la id = false -> ~ (cil_stmt_reads_id id (norm_cil_seq_pass_aux step la s1) = true \/ cil_stmt_reads_id id (norm_cil_seq_pass_aux step la s2) = true \/ P id))
        by (intros id Hf [H1|[H2|Hp]]; unfold la in Hf; apply orb_false_iff in Hf as [H12 Ha]; apply orb_false_iff in H12 as [Hs1 Hs2];
            [pose proof (norm_cil_seq_pass_reads_sub step step_reads_sub s1 la id H1); congruence
            |pose proof (norm_cil_seq_pass_reads_sub step step_reads_sub s2 la id H2); congruence
            |exact (Hna id Ha Hp)]);
      apply cil_te_sim_rhs_loop; [apply IHs1 | apply IHs2]; exact Hna_la.
  - eapply cil_te_sim_rhs_switch_tail.
    lazymatch goal with Hca : cil_cases_all _ cases |- _ =>
      clear - Hca Hna; induction cases as [|[k b0] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split;
      [ apply Hb; intros id Hf [Hr|Hp]; apply orb_false_iff in Hf as [Htlr Ha]; [congruence | exact (Hna id Ha Hp)]
      | apply IHc; exact Htl ] end.
  - intros le1 le2 m tr le1' m' out Hx Hag; simpl in Hx; inv Hx.
Qed.

Definition norm_cil_seq_pass
  (step : (ident -> bool) -> cil_stmt -> cil_stmt -> cil_stmt) (s : cil_stmt) : cil_stmt :=
  norm_cil_seq_pass_aux step (fun _ => false) s.

Lemma norm_cil_seq_pass_sound :
  forall (step : (ident -> bool) -> cil_stmt -> cil_stmt -> cil_stmt),
  (forall after a b id,
     cil_stmt_reads_id id (step after a b) = true ->
     cil_stmt_reads_id id (CSSeq a b) = true) ->
  (forall fe ge e after a b P,
     (forall id, after id = false -> ~ P id) ->
     cil_te_sim_rhs fe ge e (CSSeq a b) (step after a b) P) ->
  forall fe ge e s le m tr le' m' out,
    ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
    exists le2', ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_cil_seq_pass step s)) tr le2' m' out.
Proof.
  intros step Hsub Hsnd fe ge e s le m tr le' m' out Hx.
  destruct (norm_cil_seq_pass_aux_sound step Hsub Hsnd fe ge e s (fun _ => false) (fun _ => False) (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _))
    as [le2' [H2 _]]; exists le2'; exact H2.
Qed.

(* ========================================================================= *)
(* 3. Instantiation A: loop/switch-aware nested ternary temp-to-temp lifting *)
(* ========================================================================= *)

Definition try_nested_ternary_seq (after : ident -> bool) (a b : cil_stmt) : cil_stmt :=
  match a, b with
  | CSIf c t f, CSSetTemp dst (CETemp tid ty1) =>
      if Z.gtb tid 0 && Z.gtb dst 0 && negb (Pos.eqb (pos_of_z dst) (pos_of_z tid)) &&
         negb (after (pos_of_z tid)) then
        match push_temp_set_cil tid ty1 dst (CSIf c t f) with
        | Some pushed => pushed
        | None => CSSeq a b
        end
      else CSSeq a b
  | CSIf c t f, CSSeq (CSSetTemp dst (CETemp tid ty1)) rest =>
      if Z.gtb tid 0 && Z.gtb dst 0 && negb (Pos.eqb (pos_of_z dst) (pos_of_z tid)) &&
         negb (cil_stmt_reads_id (pos_of_z tid) rest) &&
         negb (after (pos_of_z tid)) then
        match push_temp_set_cil tid ty1 dst (CSIf c t f) with
        | Some pushed => CSSeq pushed rest
        | None => CSSeq a b
        end
      else CSSeq a b
  | _, _ => CSSeq a b
  end.

Lemma push_temp_set_cil_reads_sub : forall tid ty1 dst s pushed id,
  push_temp_set_cil tid ty1 dst s = Some pushed ->
  cil_stmt_reads_id id s = true ->
  id <> pos_of_z tid ->
  cil_stmt_reads_id id pushed = true.
Proof.
  intros tid ty1 dst s; induction s; intros pushed id Hp Hr Hne; simpl in Hp; try discriminate.
  - match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    inv Hp; exact Hr.
  - destruct s1 as [| |t rhs| | | | | | | | | | | | | |]; try discriminate.
    match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    destruct (push_temp_set_cil tid ty1 dst s2) as [r'|] eqn:Er; [|discriminate]; inv Hp.
    simpl in Hr |- *; apply orb_true_iff in Hr as [H1|H2];
      [rewrite H1; reflexivity | rewrite (IHs2 r' id eq_refl H2 Hne), orb_true_r; reflexivity].
  - match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    destruct (push_temp_set_cil tid ty1 dst s1) as [t'|] eqn:Et; [|discriminate].
    destruct (push_temp_set_cil tid ty1 dst s2) as [f'|] eqn:Ef; [|discriminate]; inv Hp.
    simpl in Hr |- *; repeat rewrite orb_true_iff in Hr |- *; destruct Hr as [[Hc|Ht]|Hf];
      [left; left; exact Hc | left; right; exact (IHs1 t' id eq_refl Ht Hne) | right; exact (IHs2 f' id eq_refl Hf Hne)].
Qed.

Lemma push_temp_set_cil_reads_sup : forall tid ty1 dst s pushed id,
  push_temp_set_cil tid ty1 dst s = Some pushed ->
  cil_stmt_reads_id id pushed = true ->
  cil_stmt_reads_id id s = true.
Proof.
  intros tid ty1 dst s; induction s; intros pushed id Hp Hr; simpl in Hp; try discriminate.
  - match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    inv Hp; exact Hr.
  - destruct s1 as [| |t rhs| | | | | | | | | | | | | |]; try discriminate.
    match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    destruct (push_temp_set_cil tid ty1 dst s2) as [r'|] eqn:Er; [|discriminate]; inv Hp.
    simpl in Hr |- *; apply orb_true_iff in Hr as [H1|H2];
      [rewrite H1; reflexivity | rewrite (IHs2 r' id eq_refl H2), orb_true_r; reflexivity].
  - match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    destruct (push_temp_set_cil tid ty1 dst s1) as [t'|] eqn:Et; [|discriminate].
    destruct (push_temp_set_cil tid ty1 dst s2) as [f'|] eqn:Ef; [|discriminate]; inv Hp.
    simpl in Hr |- *; repeat rewrite orb_true_iff in Hr |- *; destruct Hr as [[Hc|Ht]|Hf];
      [left; left; exact Hc | left; right; exact (IHs1 t' id eq_refl Ht) | right; exact (IHs2 f' id eq_refl Hf)].
Qed.

Lemma push_temp_set_cil_no_tid : forall tid ty1 dst s pushed,
  push_temp_set_cil tid ty1 dst s = Some pushed ->
  cil_stmt_reads_id (pos_of_z tid) pushed = false.
Proof.
  intros tid ty1 dst s; induction s; intros pushed Hp; simpl in Hp; try discriminate.
  - match type of Hp with (if ?b then _ else _) = _ => destruct b eqn:E0; [|discriminate] end.
    repeat rewrite andb_true_iff in E0; destruct E0 as [[_ _] Hn]; apply negb_true_iff in Hn; inv Hp; exact Hn.
  - destruct s1 as [| |t0 r0| | | | | | | | | | | | | |]; try discriminate.
    match type of Hp with (if ?b then _ else _) = _ => destruct b eqn:E0; [|discriminate] end.
    repeat rewrite andb_true_iff in E0; destruct E0 as [[_ _] Hn]; apply negb_true_iff in Hn.
    destruct (push_temp_set_cil tid ty1 dst s2) as [r'|] eqn:Er; [|discriminate]; inv Hp.
    simpl; rewrite Hn, (IHs2 _ eq_refl); reflexivity.
  - match type of Hp with (if ?b then _ else _) = _ => destruct b eqn:Ec; [|discriminate] end; apply negb_true_iff in Ec.
    destruct (push_temp_set_cil tid ty1 dst s1) as [t'|] eqn:Et; [|discriminate].
    destruct (push_temp_set_cil tid ty1 dst s2) as [f'|] eqn:Ef; [|discriminate]; inv Hp.
    simpl; rewrite Ec, (IHs1 _ eq_refl), (IHs2 _ eq_refl); reflexivity.
Qed.

Lemma try_nested_ternary_seq_reads_sub : forall after a b id,
  cil_stmt_reads_id id (try_nested_ternary_seq after a b) = true ->
  cil_stmt_reads_id id (CSSeq a b) = true.
Proof.
  intros after a b id Hr; unfold try_nested_ternary_seq in Hr.
  destruct a as [| | | | | | |c t f| | | | | | | | |]; try exact Hr.
  destruct b as [| |dst rhs| | | |s2a rest| | | | | | | | | |]; try exact Hr.
  - destruct rhs as [| | | | |tid ty1| | | | | | | | | | |]; try exact Hr.
    destruct (Z.gtb tid 0 && Z.gtb dst 0 && negb (Pos.eqb (pos_of_z dst) (pos_of_z tid)) && negb (after (pos_of_z tid))); [|exact Hr].
    destruct (push_temp_set_cil tid ty1 dst (CSIf c t f)) as [pu|] eqn:Ep; [|exact Hr].
    apply (push_temp_set_cil_reads_sup _ _ _ _ _ _ Ep) in Hr; exact (orb_l _ _ Hr).
  - destruct s2a as [| |dst rhs| | | | | | | | | | | | | |]; try exact Hr.
    destruct rhs as [| | | | |tid ty1| | | | | | | | | | |]; try exact Hr.
    destruct (Z.gtb tid 0 && Z.gtb dst 0 && negb (Pos.eqb (pos_of_z dst) (pos_of_z tid)) && negb (cil_stmt_reads_id (pos_of_z tid) rest) && negb (after (pos_of_z tid))); [|exact Hr].
    destruct (push_temp_set_cil tid ty1 dst (CSIf c t f)) as [pu|] eqn:Ep; [|exact Hr].
    apply orb_true_iff in Hr as [Hp|Hrst];
      [exact (orb_l _ _ (push_temp_set_cil_reads_sup _ _ _ _ _ _ Ep Hp))
      |exact (orb_r _ _ (orb_r _ _ Hrst))].
Qed.

Lemma try_nested_ternary_seq_sound : forall fe ge e after a b P,
  (forall id, after id = false -> ~ P id) ->
  cil_te_sim_rhs fe ge e (CSSeq a b) (try_nested_ternary_seq after a b) P.
Proof.
  intros fe ge e after a b P Hna; unfold try_nested_ternary_seq.
  destruct a as [| | | | | | |c t f| | | | | | | | |]; try apply cil_te_sim_rhs_id.
  destruct b as [| |dst rhs| | | |s2a rest| | | | | | | | | |]; try apply cil_te_sim_rhs_id.
  - destruct rhs as [| | | | |tid ty1| | | | | | | | | | |]; try apply cil_te_sim_rhs_id.
    destruct (Z.gtb tid 0 && Z.gtb dst 0 && negb (Pos.eqb (pos_of_z dst) (pos_of_z tid)) && negb (after (pos_of_z tid))) eqn:Eg; [|apply cil_te_sim_rhs_id].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[[_ _] Hnd] Hna_t]; apply negb_true_iff in Hnd; apply Pos.eqb_neq in Hnd; apply negb_true_iff in Hna_t.
    destruct (push_temp_set_cil tid ty1 dst (CSIf c t f)) as [pu|] eqn:Ep; [|apply cil_te_sim_rhs_id].
    pose proof (push_temp_set_cil_no_tid _ _ _ _ _ Ep) as Hpu_nr.
    intros le1 le2 m tr le1' m' out Hx Hag.
    destruct (push_temp_set_cil_sound tid ty1 dst (CSIf c t f) pu fe ge e le1 le2 m tr le1' m' out
                (fun id => cil_stmt_reads_id id pu = true \/ P id) Ep Hnd
                (fun H => match H with or_introl Hr => ltac:(congruence) | or_intror Hp => Hna _ Hna_t Hp end)
                (fun id Hid Hne => or_introl (push_temp_set_cil_reads_sub _ _ _ _ _ _ Ep Hid Hne)) Hag Hx)
      as [le2' [Hpu Hag']].
    exists le2'; split; [exact Hpu | eapply te_agree_on_mono; [|exact Hag']; intros id Hp; right; exact Hp].
  - destruct s2a as [| |dst rhs| | | | | | | | | | | | | |]; try apply cil_te_sim_rhs_id.
    destruct rhs as [| | | | |tid ty1| | | | | | | | | | |]; try apply cil_te_sim_rhs_id.
    destruct (Z.gtb tid 0 && Z.gtb dst 0 && negb (Pos.eqb (pos_of_z dst) (pos_of_z tid)) &&
              negb (cil_stmt_reads_id (pos_of_z tid) rest) && negb (after (pos_of_z tid))) eqn:Eg; [|apply cil_te_sim_rhs_id].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[_ _] Hnd] Hnr] Hna_t];
      apply negb_true_iff in Hnd; apply Pos.eqb_neq in Hnd; apply negb_true_iff in Hnr; apply negb_true_iff in Hna_t.
    destruct (push_temp_set_cil tid ty1 dst (CSIf c t f)) as [pu|] eqn:Ep; [|apply cil_te_sim_rhs_id].
    pose proof (push_temp_set_cil_no_tid _ _ _ _ _ Ep) as Hpu_nr.
    intros le1 le2 m tr le1' m' out Hx Hag.
    simpl in Hx; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
          pose proof (push_temp_set_cil_always_normal tid ty1 dst (CSIf c t f) pu fe ge e le1 m tr le1' m' out Ep H); contradiction end].
    lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sifthenelse _ _ _) ?t1 ?le0 ?m1 ClightBigstep.Out_normal,
                        Hsq : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1 (Clight.Ssequence _ _) _ le1' m' out |- _ =>
      inv Hsq; [|lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv Ha; contradiction end];
      lazymatch goal with Hst : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1 (Clight.Sset _ _) ?t2 ?le3 ?m2 ClightBigstep.Out_normal,
                          Hrt : ClightBigstep.exec_stmt _ _ _ ?le3 ?m2 (cil_to_clight_stmt rest) ?t3 le1' m' out |- _ =>
        assert (Hta : t2 = E0) by (inv Hst; reflexivity); subst t2;
        assert (Hseq_ia : ClightBigstep.exec_stmt fe ge e le1 m
          (cil_to_clight_stmt (CSSeq (CSIf c t f) (CSSetTemp dst (CETemp tid ty1)))) (t1 ** E0) le3 m2 ClightBigstep.Out_normal)
          by (simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hif | exact Hst]);
        destruct (push_temp_set_cil_sound tid ty1 dst (CSIf c t f) pu fe ge e le1 le2 m (t1 ** E0) le3 m2 ClightBigstep.Out_normal
                    (fun id => cil_stmt_reads_id id pu = true \/ cil_stmt_reads_id id rest = true \/ P id) Ep Hnd
                    (fun H => match H with or_introl H1 => ltac:(congruence) | or_intror (or_introl H2) => ltac:(congruence) | or_intror (or_intror Hp) => Hna _ Hna_t Hp end)
                    (fun id Hid Hne => or_introl (push_temp_set_cil_reads_sub _ _ _ _ _ _ Ep Hid Hne))
                    (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H1 => or_introl (orb_l _ _ H1) | or_intror (or_introl H2) => or_introl (orb_r _ _ H2) | or_intror (or_intror Hp) => or_intror Hp end) Hag)
                    Hseq_ia) as [le2p [Hpu Hagp]];
        destruct (cil_exec_stmt_te_agree fe ge e rest le3 le2p m2 t3 le1' m' out Hrt
                    (fun id => cil_stmt_reads_id id rest = true \/ P id)
                    (fun _ H => or_introl H)
                    (te_agree_on_mono _ _ _ _ (fun id H => or_intror H) Hagp)) as [le2' [Hrst Hag2]];
        exists le2'; split;
        [ rewrite E0_left; rewrite E0_right in Hpu; cbn [cil_to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1; [exact Hpu | exact Hrst]
        | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp ] end end.
Qed.

Definition norm_tierc5_loop_nested_ternary_cil (s : cil_stmt) : cil_stmt :=
  norm_cil_seq_pass try_nested_ternary_seq s.

Lemma norm_tierc5_loop_nested_ternary_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le2', ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc5_loop_nested_ternary_cil s)) tr le2' m' out.
Proof.
  exact (norm_cil_seq_pass_sound try_nested_ternary_seq try_nested_ternary_seq_reads_sub try_nested_ternary_seq_sound).
Qed.

(* ========================================================================= *)
(* 4. Instantiation B: loop/switch-aware ternary-to-assign lifting           *)
(* ========================================================================= *)

Definition try_ternary_assign_seq (after : ident -> bool) (a b : cil_stmt) : cil_stmt :=
  match a, b with
  | CSIf c t f, CSAssign (CLVar vid ty) (CETemp tid ty1) =>
      if Z.gtb tid 0 && negb (btype_volatile ty) && negb (after (pos_of_z tid)) then
        match push_temp_assign_cil tid ty1 (CLVar vid ty) (CSIf c t f) with
        | Some pushed =>
            if negb (cil_stmt_reads_id (pos_of_z tid) pushed) then pushed else CSSeq a b
        | None => CSSeq a b
        end
      else CSSeq a b
  | CSIf c t f, CSSeq (CSAssign (CLVar vid ty) (CETemp tid ty1)) rest =>
      if Z.gtb tid 0 && negb (btype_volatile ty) &&
         negb (cil_stmt_reads_id (pos_of_z tid) rest) &&
         negb (after (pos_of_z tid)) then
        match push_temp_assign_cil tid ty1 (CLVar vid ty) (CSIf c t f) with
        | Some pushed =>
            if negb (cil_stmt_reads_id (pos_of_z tid) pushed) then CSSeq pushed rest else CSSeq a b
        | None => CSSeq a b
        end
      else CSSeq a b
  | _, _ => CSSeq a b
  end.

Lemma push_temp_assign_cil_reads_sub : forall tid ty1 vid ty s pushed id,
  push_temp_assign_cil tid ty1 (CLVar vid ty) s = Some pushed ->
  cil_stmt_reads_id id s = true ->
  id <> pos_of_z tid ->
  cil_stmt_reads_id id pushed = true.
Proof.
  intros tid ty1 vid ty s; induction s; intros pushed id Hp Hr Hne; simpl in Hp; try discriminate.
  - match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    inv Hp; exact Hr.
  - match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    inv Hp; simpl in Hr |- *; rewrite Hr; reflexivity.
  - destruct s1 as [| |t rhs| |r a0 t0| | | | | | | | | | | |]; try discriminate;
      (match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end;
       destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s2) as [r'|] eqn:Er; [|discriminate]; inv Hp;
       simpl in Hr |- *; apply orb_true_iff in Hr as [H1|H2];
         [rewrite H1; reflexivity | rewrite (IHs2 r' id eq_refl H2 Hne), orb_true_r; reflexivity]).
  - match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s1) as [t'|] eqn:Et; [|discriminate].
    destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s2) as [f'|] eqn:Ef; [|discriminate]; inv Hp.
    simpl in Hr |- *; repeat rewrite orb_true_iff in Hr |- *; destruct Hr as [[Hc|Ht]|Hf];
      [left; left; exact Hc | left; right; exact (IHs1 t' id eq_refl Ht Hne) | right; exact (IHs2 f' id eq_refl Hf Hne)].
Qed.

Lemma push_temp_assign_cil_reads_sup : forall tid ty1 vid ty s pushed id,
  push_temp_assign_cil tid ty1 (CLVar vid ty) s = Some pushed ->
  cil_stmt_reads_id id pushed = true ->
  id <> pos_of_z tid ->
  cil_stmt_reads_id id s = true.
Proof.
  intros tid ty1 vid ty s; induction s; intros pushed id Hp Hr Hne; simpl in Hp; try discriminate.
  - match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    inv Hp; exact Hr.
  - match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    inv Hp; simpl in Hr |- *; apply orb_true_iff in Hr as [H1|H2]; [exact H1|].
    apply Pos.eqb_eq in H2; exfalso; exact (Hne (eq_sym H2)).
  - destruct s1 as [| |t rhs| |r a0 t0| | | | | | | | | | | |]; try discriminate;
      (match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end;
       destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s2) as [r'|] eqn:Er; [|discriminate]; inv Hp;
       simpl in Hr |- *; apply orb_true_iff in Hr as [H1|H2];
         [rewrite H1; reflexivity | rewrite (IHs2 r' id eq_refl H2 Hne), orb_true_r; reflexivity]).
  - match type of Hp with (if ?b then _ else _) = _ => destruct b; [|discriminate] end.
    destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s1) as [t'|] eqn:Et; [|discriminate].
    destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) s2) as [f'|] eqn:Ef; [|discriminate]; inv Hp.
    simpl in Hr |- *; repeat rewrite orb_true_iff in Hr |- *; destruct Hr as [[Hc|Ht]|Hf];
      [left; left; exact Hc | left; right; exact (IHs1 t' id eq_refl Ht Hne) | right; exact (IHs2 f' id eq_refl Hf Hne)].
Qed.

Lemma try_ternary_assign_seq_reads_sub : forall after a b id,
  cil_stmt_reads_id id (try_ternary_assign_seq after a b) = true ->
  cil_stmt_reads_id id (CSSeq a b) = true.
Proof.
  intros after a b id Hr; unfold try_ternary_assign_seq in Hr.
  destruct a as [| | | | | | |c t f| | | | | | | | |]; try exact Hr.
  destruct b as [|lv rv| | | | |s2a rest| | | | | | | | | |]; try exact Hr.
  - destruct lv as [vid ty| | |]; try exact Hr.
    destruct rv as [| | | | |tid ty1| | | | | | | | | | |]; try exact Hr.
    destruct (Z.gtb tid 0 && negb (btype_volatile ty) && negb (after (pos_of_z tid))); [|exact Hr].
    destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) (CSIf c t f)) as [pu|] eqn:Ep; [|exact Hr].
    destruct (negb (cil_stmt_reads_id (pos_of_z tid) pu)) eqn:Hnp; [|exact Hr]; apply negb_true_iff in Hnp.
    assert (Hne : id <> pos_of_z tid) by (intro Heq; subst; congruence).
    exact (orb_l _ _ (push_temp_assign_cil_reads_sup _ _ _ _ _ _ _ Ep Hr Hne)).
  - destruct s2a as [|lv rv| | | | | | | | | | | | | | |]; try exact Hr.
    destruct lv as [vid ty| | |]; try exact Hr.
    destruct rv as [| | | | |tid ty1| | | | | | | | | | |]; try exact Hr.
    destruct (Z.gtb tid 0 && negb (btype_volatile ty) && negb (cil_stmt_reads_id (pos_of_z tid) rest) && negb (after (pos_of_z tid))); [|exact Hr].
    destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) (CSIf c t f)) as [pu|] eqn:Ep; [|exact Hr].
    destruct (negb (cil_stmt_reads_id (pos_of_z tid) pu)) eqn:Hnp; [|exact Hr]; apply negb_true_iff in Hnp.
    simpl in Hr; apply orb_true_iff in Hr as [Hp|Hrst];
      [ assert (Hne : id <> pos_of_z tid) by (intro Heq; subst; rewrite Hnp in Hp; discriminate);
        exact (orb_l _ _ (push_temp_assign_cil_reads_sup _ _ _ _ _ _ _ Ep Hp Hne))
      | exact (orb_r _ _ (orb_r _ _ Hrst))].
Qed.

Lemma try_ternary_assign_seq_sound : forall fe ge e after a b P,
  (forall id, after id = false -> ~ P id) ->
  cil_te_sim_rhs fe ge e (CSSeq a b) (try_ternary_assign_seq after a b) P.
Proof.
  intros fe ge e after a b P Hna; unfold try_ternary_assign_seq.
  destruct a as [| | | | | | |c t f| | | | | | | | |]; try apply cil_te_sim_rhs_id.
  destruct b as [|lv rv| | | | |s2a rest| | | | | | | | | |]; try apply cil_te_sim_rhs_id.
  - destruct lv as [vid ty| | |]; try apply cil_te_sim_rhs_id.
    destruct rv as [| | | | |tid ty1| | | | | | | | | | |]; try apply cil_te_sim_rhs_id.
    destruct (Z.gtb tid 0 && negb (btype_volatile ty) && negb (after (pos_of_z tid))) eqn:Eg; [|apply cil_te_sim_rhs_id].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[_ _] Hna_t]; apply negb_true_iff in Hna_t.
    destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) (CSIf c t f)) as [pu|] eqn:Ep; [|apply cil_te_sim_rhs_id].
    destruct (negb (cil_stmt_reads_id (pos_of_z tid) pu)) eqn:Hpu_nr; [|apply cil_te_sim_rhs_id]; apply negb_true_iff in Hpu_nr.
    intros le1 le2 m tr le1' m' out Hx Hag.
    destruct (push_temp_assign_cil_sound tid ty1 vid ty (CSIf c t f) pu fe ge e le1 le2 m tr le1' m' out
                (fun id => cil_stmt_reads_id id pu = true \/ P id) Ep
                (fun H => match H with or_introl Hr => ltac:(congruence) | or_intror Hp => Hna _ Hna_t Hp end)
                (fun id Hid Hne => or_introl (push_temp_assign_cil_reads_sub _ _ _ _ _ _ _ Ep Hid Hne)) Hag Hx)
      as [le2' [Hpu Hag']].
    exists le2'; split; [exact Hpu | eapply te_agree_on_mono; [|exact Hag']; intros id Hp; right; exact Hp].
  - destruct s2a as [|lv rv| | | | | | | | | | | | | | |]; try apply cil_te_sim_rhs_id.
    destruct lv as [vid ty| | |]; try apply cil_te_sim_rhs_id.
    destruct rv as [| | | | |tid ty1| | | | | | | | | | |]; try apply cil_te_sim_rhs_id.
    destruct (Z.gtb tid 0 && negb (btype_volatile ty) &&
              negb (cil_stmt_reads_id (pos_of_z tid) rest) && negb (after (pos_of_z tid))) eqn:Eg; [|apply cil_te_sim_rhs_id].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[[_ _] Hnr] Hna_t];
      apply negb_true_iff in Hnr; apply negb_true_iff in Hna_t.
    destruct (push_temp_assign_cil tid ty1 (CLVar vid ty) (CSIf c t f)) as [pu|] eqn:Ep; [|apply cil_te_sim_rhs_id].
    destruct (negb (cil_stmt_reads_id (pos_of_z tid) pu)) eqn:Hpu_nr; [|apply cil_te_sim_rhs_id]; apply negb_true_iff in Hpu_nr.
    intros le1 le2 m tr le1' m' out Hx Hag.
    simpl in Hx; inv Hx;
      [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sifthenelse _ _ _) _ _ _ _ |- _ =>
          pose proof (push_temp_assign_cil_always_normal tid ty1 vid ty (CSIf c t f) pu fe ge e le1 m tr le1' m' out Ep H); contradiction end].
    lazymatch goal with Hif : ClightBigstep.exec_stmt _ _ _ le1 m (Clight.Sifthenelse _ _ _) ?t1 ?le0 ?m1 ClightBigstep.Out_normal,
                        Hsq : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1 (Clight.Ssequence _ _) _ le1' m' out |- _ =>
      inv Hsq; [|lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sassign _ _) _ _ _ _ |- _ => inv Ha; contradiction end];
      lazymatch goal with Has : ClightBigstep.exec_stmt _ _ _ ?le0 ?m1 (Clight.Sassign _ _) ?t2 ?le3 ?m2 ClightBigstep.Out_normal,
                          Hrt : ClightBigstep.exec_stmt _ _ _ ?le3 ?m2 (cil_to_clight_stmt rest) ?t3 le1' m' out |- _ =>
        assert (Hta : t2 = E0) by (inv Has; reflexivity); subst t2;
        assert (Hseq_ia : ClightBigstep.exec_stmt fe ge e le1 m
          (cil_to_clight_stmt (CSSeq (CSIf c t f) (CSAssign (CLVar vid ty) (CETemp tid ty1)))) (t1 ** E0) le3 m2 ClightBigstep.Out_normal)
          by (simpl; eapply ClightBigstep.exec_Sseq_1; [exact Hif | exact Has]);
        destruct (push_temp_assign_cil_sound tid ty1 vid ty (CSIf c t f) pu fe ge e le1 le2 m (t1 ** E0) le3 m2 ClightBigstep.Out_normal
                    (fun id => cil_stmt_reads_id id pu = true \/ cil_stmt_reads_id id rest = true \/ P id) Ep
                    (fun H => match H with or_introl H1 => ltac:(congruence) | or_intror (or_introl H2) => ltac:(congruence) | or_intror (or_intror Hp) => Hna _ Hna_t Hp end)
                    (fun id Hid Hne => or_introl (push_temp_assign_cil_reads_sub _ _ _ _ _ _ _ Ep Hid Hne))
                    (te_agree_on_mono _ _ _ _ (fun id H => match H with or_introl H1 => or_introl (orb_l _ _ H1) | or_intror (or_introl H2) => or_introl (orb_r _ _ H2) | or_intror (or_intror Hp) => or_intror Hp end) Hag)
                    Hseq_ia) as [le2p [Hpu Hagp]];
        destruct (cil_exec_stmt_te_agree fe ge e rest le3 le2p m2 t3 le1' m' out Hrt
                    (fun id => cil_stmt_reads_id id rest = true \/ P id)
                    (fun _ H => or_introl H)
                    (te_agree_on_mono _ _ _ _ (fun id H => or_intror H) Hagp)) as [le2' [Hrst Hag2]];
        exists le2'; split;
        [ rewrite E0_left; rewrite E0_right in Hpu; cbn [cil_to_clight_stmt]; eapply ClightBigstep.exec_Sseq_1; [exact Hpu | exact Hrst]
        | eapply te_agree_on_mono; [|exact Hag2]; intros id Hp; right; exact Hp ] end end.
Qed.

Definition norm_tierc5_loop_ternary_assign_cil (s : cil_stmt) : cil_stmt :=
  norm_cil_seq_pass try_ternary_assign_seq s.

Lemma norm_tierc5_loop_ternary_assign_cil_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  exists le2', ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierc5_loop_ternary_assign_cil s)) tr le2' m' out.
Proof.
  exact (norm_cil_seq_pass_sound try_ternary_assign_seq try_ternary_assign_seq_reads_sub try_ternary_assign_seq_sound).
Qed.
