(** * ValidatorTierDBfVaSound: Direct CompCert 3.18 Ctypes / Clight / ClightBigstep /
      Linking soundness proofs for Tier D bitfields (D1 / D-BF-A) and audited
      external variadic call sites (D2 / AST.cc_vararg).

    Directly imports upstream coq-compcert.3.18 with zero manual mirrors,
    no admitted proofs, and zero custom axioms. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Errors Values AST Events Globalenvs Memory Linking.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightValidator
  ValidatorSoundness MultiTuIdExtern MultiTuLink CilClightBitfieldVararg.

Import ListNotations.
Open Scope Z_scope.

Local Ltac inv H := inversion H; clear H; subst.

(* ========================================================================= *)
(* 1. Direct CompCert 3.18 Ctypes.composite_env Bitfield Layout Checker      *)
(* ========================================================================= *)

Definition intsize_eqb_cc (s1 s2 : Ctypes.intsize) : bool :=
  match s1, s2 with
  | Ctypes.I8, Ctypes.I8 => true
  | Ctypes.I16, Ctypes.I16 => true
  | Ctypes.I32, Ctypes.I32 => true
  | Ctypes.IBool, Ctypes.IBool => true
  | _, _ => false
  end.

Definition signedness_eqb_cc (s1 s2 : Ctypes.signedness) : bool :=
  match s1, s2 with
  | Ctypes.Signed, Ctypes.Signed => true
  | Ctypes.Unsigned, Ctypes.Unsigned => true
  | _, _ => false
  end.

Definition bitfield_eqb_cc (b1 b2 : Ctypes.bitfield) : bool :=
  match b1, b2 with
  | Ctypes.Full, Ctypes.Full => true
  | Ctypes.Bits sz1 sg1 p1 w1, Ctypes.Bits sz2 sg2 p2 w2 =>
      intsize_eqb_cc sz1 sz2 && signedness_eqb_cc sg1 sg2 &&
      Z.eqb p1 p2 && Z.eqb w1 w2
  | _, _ => false
  end.

Lemma bitfield_eqb_cc_eq : forall b1 b2,
  bitfield_eqb_cc b1 b2 = true -> b1 = b2.
Proof.
  intros [|sz1 sg1 p1 w1] [|sz2 sg2 p2 w2] H; simpl in H; try reflexivity; try discriminate.
  repeat match goal with
  | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
  end.
  destruct sz1, sz2; try discriminate.
  all: destruct sg1, sg2; try discriminate.
  all: apply Z.eqb_eq in H1; apply Z.eqb_eq in H0; subst; reflexivity.
Qed.

Fixpoint check_bf_members_against_compcert (cce : Ctypes.composite_env)
  (is_struct : bool) (ms : Ctypes.members) (ds : list bf_member_desc)
  : validation_result unit :=
  match ds with
  | nil => VOk tt
  | d :: tl =>
      vbind (check_bf_member_wf d) (fun _ =>
        match bm_member d with
        | BMember_plain fid _ =>
            let fo :=
              if is_struct then Ctypes.field_offset cce (pos_of_z fid) ms
              else Ctypes.union_field_offset cce (pos_of_z fid) ms in
            match fo with
            | Errors.OK (ofs, Ctypes.Full) =>
                if Z.eqb ofs (bm_byte_ofs d) then
                  check_bf_members_against_compcert cce is_struct ms tl
                else
                  VErr (MachdepMismatch 70)
            | _ => VErr (MachdepMismatch 71)
            end
        | BMember_bitfield fid sz sg a w false =>
            let fo :=
              if is_struct then Ctypes.field_offset cce (pos_of_z fid) ms
              else Ctypes.union_field_offset cce (pos_of_z fid) ms in
            let expected_bf :=
              Ctypes.Bits (to_intsize sz) (to_signedness sg) (bm_bit_ofs d) w in
            let expected_ty :=
              Ctypes.type_member (to_cmember (bm_member d)) in
            match fo, Ctypes.field_type (pos_of_z fid) ms with
            | Errors.OK (ofs, bf), Errors.OK fty =>
                if Z.eqb ofs (bm_byte_ofs d) && bitfield_eqb_cc bf expected_bf &&
                   proj_sumbool (Ctypes.type_eq fty expected_ty) then
                  check_bf_members_against_compcert cce is_struct ms tl
                else
                  VErr (BitfieldUnsupported fid)
            | _, _ => VErr (BitfieldUnsupported fid)
            end
        | BMember_bitfield _ _ _ _ _ true =>
            check_bf_members_against_compcert cce is_struct ms tl
        end)
  end.

Definition check_one_bf_composite_compcert (cce : Ctypes.composite_env)
  (c : bf_comp_desc) : validation_result unit :=
  if bcd_packed c then
    VErr (BitfieldUnsupported (bcd_id c))
  else if negb (Z.gtb (bcd_id c) 0) then
    VErr (MachdepMismatch 72)
  else
    match Maps.PTree.get (pos_of_z (bcd_id c)) cce with
    | None => VErr (MachdepMismatch 73)
    | Some co =>
        if negb (su_eqb (bcd_is_struct c) (Ctypes.co_su co)) then
          VErr (MachdepMismatch 74)
        else if negb (Z.eqb (bcd_sizeof c) (Ctypes.co_sizeof co)) then
          VErr (MachdepMismatch 75)
        else if negb (Z.eqb (bcd_alignof c) (Ctypes.co_alignof co)) then
          VErr (MachdepMismatch 76)
        else
          check_bf_members_against_compcert cce (bcd_is_struct c)
            (Ctypes.co_members co) (bcd_members c)
    end.

Fixpoint check_bf_composite_env_compcert (ce : list bf_comp_desc)
  (cce : Ctypes.composite_env) : validation_result unit :=
  match ce with
  | nil => VOk tt
  | c :: tl =>
      vbind (check_one_bf_composite_compcert cce c)
        (fun _ => check_bf_composite_env_compcert tl cce)
  end.

Lemma lookup_bf_comp_in : forall ce cid c,
  lookup_bf_comp ce cid = Some c -> In c ce /\ bcd_id c = cid.
Proof.
  induction ce as [|hd tl IH]; intros cid c H; simpl in H; [discriminate|].
  destruct (Z.eqb (bcd_id hd) cid) eqn:E.
  - inv H; apply Z.eqb_eq in E; split; [left; reflexivity | exact E].
  - apply IH in H; destruct H as [Hin Hid]; split; [right; exact Hin | exact Hid].
Qed.

Lemma lookup_bf_member_in : forall ms fid d,
  lookup_bf_member ms fid = Some d -> In d ms /\ bmember_name (bm_member d) = fid.
Proof.
  induction ms as [|hd tl IH]; intros fid d H; simpl in H; [discriminate|].
  destruct (Z.eqb (bmember_name (bm_member hd)) fid) eqn:E.
  - inv H; apply Z.eqb_eq in E; split; [left; reflexivity | exact E].
  - apply IH in H; destruct H as [Hin Hid]; split; [right; exact Hin | exact Hid].
Qed.

Lemma check_bf_composite_env_compcert_in : forall ce cce c,
  check_bf_composite_env_compcert ce cce = VOk tt ->
  In c ce ->
  check_one_bf_composite_compcert cce c = VOk tt.
Proof.
  induction ce as [|hd tl IH]; intros cce c H Hin; [inversion Hin|].
  simpl in H; unfold vbind in H.
  destruct (check_one_bf_composite_compcert cce hd) as [[]|] eqn:Ehd; [|discriminate].
  destruct Hin as [Heq | Htl]; [subst; exact Ehd | eapply IH; eassumption].
Qed.

Lemma check_bf_members_against_compcert_in : forall cce is_struct ms ds d,
  check_bf_members_against_compcert cce is_struct ms ds = VOk tt ->
  In d ds ->
  check_bf_member_wf d = VOk tt /\
  match bm_member d with
  | BMember_plain fid _ =>
      (if is_struct then Ctypes.field_offset cce (pos_of_z fid) ms
       else Ctypes.union_field_offset cce (pos_of_z fid) ms) =
        Errors.OK (bm_byte_ofs d, Ctypes.Full)
  | BMember_bitfield fid sz sg a w false =>
      (if is_struct then Ctypes.field_offset cce (pos_of_z fid) ms
       else Ctypes.union_field_offset cce (pos_of_z fid) ms) =
        Errors.OK (bm_byte_ofs d, Ctypes.Bits (to_intsize sz) (to_signedness sg) (bm_bit_ofs d) w) /\
      Ctypes.field_type (pos_of_z fid) ms =
        Errors.OK (Ctypes.type_member (to_cmember (bm_member d)))
  | _ => True
  end.
Proof.
  intros cce is_struct ms.
  induction ds as [|hd tl IH]; intros d H Hin; [inversion Hin|].
  simpl in H; unfold vbind in H.
  destruct (check_bf_member_wf hd) as [[]|] eqn:Hwf; [|discriminate].
  destruct (bm_member hd) as [fid ty | fid sz sg a w [|]] eqn:Emb.
  - destruct (if is_struct then Ctypes.field_offset cce (pos_of_z fid) ms
              else Ctypes.union_field_offset cce (pos_of_z fid) ms)
      as [[ofs [|]]|] eqn:Efo; try discriminate.
    destruct (Z.eqb ofs (bm_byte_ofs hd)) eqn:Eofs; [|discriminate].
    destruct Hin as [Heq | Htl].
    + subst hd. apply Z.eqb_eq in Eofs; subst ofs.
      rewrite Emb; split; [exact Hwf | exact Efo].
    + apply IH; assumption.
  - destruct Hin as [Heq | Htl]; [subst; rewrite Emb; split; [exact Hwf | exact I] | apply IH; assumption].
  - destruct (if is_struct then Ctypes.field_offset cce (pos_of_z fid) ms
              else Ctypes.union_field_offset cce (pos_of_z fid) ms)
      as [[ofs bf]|] eqn:Efo; [|discriminate].
    destruct (Ctypes.field_type (pos_of_z fid) ms) as [fty|] eqn:Eft; [|discriminate].
    destruct (Z.eqb ofs (bm_byte_ofs hd) &&
              bitfield_eqb_cc bf (Ctypes.Bits (to_intsize sz) (to_signedness sg) (bm_bit_ofs hd) w) &&
              proj_sumbool (Ctypes.type_eq fty (Ctypes.type_member (to_cmember (BMember_bitfield fid sz sg a w false)))))
      eqn:Eok; [|discriminate].
    destruct Hin as [Heq | Htl]; [|apply IH; assumption].
    subst hd.
    repeat match goal with
    | H' : (_ && _) = true |- _ => apply andb_true_iff in H'; destruct H'
    end.
    apply Z.eqb_eq in H0; apply bitfield_eqb_cc_eq in H2.
    destruct (Ctypes.type_eq fty (Ctypes.type_member (to_cmember (BMember_bitfield fid sz sg a w false)))) as [Heqt|];
      [|simpl in H1; discriminate].
    subst ofs bf fty.
    split; [exact Hwf|].
    rewrite Emb; split; [exact Efo | exact Eft].
Qed.

Theorem check_bf_composite_env_compcert_struct_field :
  forall ce cce cid c fid sz sg a w bo bi,
  check_bf_composite_env_compcert ce cce = VOk tt ->
  lookup_bf_comp ce cid = Some c ->
  bcd_is_struct c = true ->
  lookup_bf_member (bcd_members c) fid =
    Some (mk_bf_member_desc (BMember_bitfield fid sz sg a w false) bo bi) ->
  exists co,
    Maps.PTree.get (pos_of_z cid) cce = Some co /\
    Ctypes.co_su co = Ctypes.Struct /\
    Ctypes.co_sizeof co = bcd_sizeof c /\
    Ctypes.co_alignof co = bcd_alignof c /\
    Ctypes.field_offset cce (pos_of_z fid) (Ctypes.co_members co) =
      Errors.OK (bo, Ctypes.Bits (to_intsize sz) (to_signedness sg) bi w) /\
    Ctypes.field_type (pos_of_z fid) (Ctypes.co_members co) =
      Errors.OK (Ctypes.Tint (to_intsize sz)
                  (to_signedness (if Z.ltb w (bitsize_bintsize sz) then BSigned else sg))
                  (to_cattr a)) /\
    0 <= bi /\
    0 < w <= Ctypes.bitsize_intsize (to_intsize sz) /\
    bi + w <= Cop.bitsize_carrier (to_intsize sz).
Proof.
  intros ce cce cid c fid sz sg a w bo bi Hce Hc Hst Hm.
  apply lookup_bf_comp_in in Hc; destruct Hc as [Hcin Hcid].
  apply lookup_bf_member_in in Hm; destruct Hm as [Hmin _].
  pose proof (check_bf_composite_env_compcert_in ce cce c Hce Hcin) as Hone.
  unfold check_one_bf_composite_compcert in Hone.
  destruct (bcd_packed c); [discriminate|].
  destruct (Z.gtb (bcd_id c) 0); [|discriminate].
  destruct (Maps.PTree.get (pos_of_z (bcd_id c)) cce) as [co|] eqn:Eget; [|discriminate].
  rewrite Hst in Hone; destruct (Ctypes.co_su co) eqn:Esu; [|discriminate].
  destruct (Z.eqb (bcd_sizeof c) (Ctypes.co_sizeof co)) eqn:Esz; [|discriminate].
  destruct (Z.eqb (bcd_alignof c) (Ctypes.co_alignof co)) eqn:Eal; [|discriminate].
  apply Z.eqb_eq in Esz; apply Z.eqb_eq in Eal.
  pose proof (check_bf_members_against_compcert_in cce true (Ctypes.co_members co)
                (bcd_members c) _ Hone Hmin) as [Hwf [Hfo Hft]].
  apply check_bf_member_wf_bitfield_inv in Hwf.
  destruct Hwf as [_ [Hw [_ [Hbi [Hcar Hnp]]]]].
  destruct (Hnp eq_refl) as [_ Hwgt].
  rewrite Hcid in Eget.
  cbn [bm_member] in Hft; rewrite to_cmember_bitfield_type in Hft.
  rewrite <- to_bitsize_intsize, <- to_bitsize_carrier.
  exists co; repeat split; try assumption; try congruence; lia.
Qed.

Theorem check_bf_composite_env_compcert_union_field :
  forall ce cce cid c fid sz sg a w bo bi,
  check_bf_composite_env_compcert ce cce = VOk tt ->
  lookup_bf_comp ce cid = Some c ->
  bcd_is_struct c = false ->
  lookup_bf_member (bcd_members c) fid =
    Some (mk_bf_member_desc (BMember_bitfield fid sz sg a w false) bo bi) ->
  exists co,
    Maps.PTree.get (pos_of_z cid) cce = Some co /\
    Ctypes.co_su co = Ctypes.Union /\
    Ctypes.co_sizeof co = bcd_sizeof c /\
    Ctypes.co_alignof co = bcd_alignof c /\
    Ctypes.union_field_offset cce (pos_of_z fid) (Ctypes.co_members co) =
      Errors.OK (bo, Ctypes.Bits (to_intsize sz) (to_signedness sg) bi w) /\
    Ctypes.field_type (pos_of_z fid) (Ctypes.co_members co) =
      Errors.OK (Ctypes.Tint (to_intsize sz)
                  (to_signedness (if Z.ltb w (bitsize_bintsize sz) then BSigned else sg))
                  (to_cattr a)) /\
    0 <= bi /\
    0 < w <= Ctypes.bitsize_intsize (to_intsize sz) /\
    bi + w <= Cop.bitsize_carrier (to_intsize sz).
Proof.
  intros ce cce cid c fid sz sg a w bo bi Hce Hc Hst Hm.
  apply lookup_bf_comp_in in Hc; destruct Hc as [Hcin Hcid].
  apply lookup_bf_member_in in Hm; destruct Hm as [Hmin _].
  pose proof (check_bf_composite_env_compcert_in ce cce c Hce Hcin) as Hone.
  unfold check_one_bf_composite_compcert in Hone.
  destruct (bcd_packed c); [discriminate|].
  destruct (Z.gtb (bcd_id c) 0); [|discriminate].
  destruct (Maps.PTree.get (pos_of_z (bcd_id c)) cce) as [co|] eqn:Eget; [|discriminate].
  rewrite Hst in Hone; destruct (Ctypes.co_su co) eqn:Esu; [discriminate|].
  destruct (Z.eqb (bcd_sizeof c) (Ctypes.co_sizeof co)) eqn:Esz; [|discriminate].
  destruct (Z.eqb (bcd_alignof c) (Ctypes.co_alignof co)) eqn:Eal; [|discriminate].
  apply Z.eqb_eq in Esz; apply Z.eqb_eq in Eal.
  pose proof (check_bf_members_against_compcert_in cce false (Ctypes.co_members co)
                (bcd_members c) _ Hone Hmin) as [Hwf [Hfo Hft]].
  apply check_bf_member_wf_bitfield_inv in Hwf.
  destruct Hwf as [_ [Hw [_ [Hbi [Hcar Hnp]]]]].
  destruct (Hnp eq_refl) as [_ Hwgt].
  rewrite Hcid in Eget.
  cbn [bm_member] in Hft; rewrite to_cmember_bitfield_type in Hft.
  rewrite <- to_bitsize_intsize, <- to_bitsize_carrier.
  exists co; repeat split; try assumption; try congruence; lia.
Qed.

(* ========================================================================= *)
(* 2. D1: Bitfield Expression, Lvalue, deref_loc_bitfield & assign_loc Sound *)
(* ========================================================================= *)

Theorem validate_expr_bf_eval_sound :
  forall ge e le_cil le_cl m ce1 ce2 tm ce ke,
  validate_expr_bf ce1 ce2 tm ce ke = VOk tt ->
  temp_env_rel tm le_cil le_cl ->
  (forall v,
     Clight.eval_expr ge e le_cil m (cil_to_clight_expr_bf ce) v ->
     Clight.eval_expr ge e le_cl m (to_clight_expr ke) v) /\
  (forall loc ofs bf,
     Clight.eval_lvalue ge e le_cil m (cil_to_clight_expr_bf ce) loc ofs bf ->
     Clight.eval_lvalue ge e le_cl m (to_clight_expr ke) loc ofs bf).
Proof.
  intros ge e le_cil le_cl m bfce1 bfce2 tm ce.
  induction ce; intros ke Hval Hrel; destruct ke; simpl in Hval; try discriminate.
  - (* CEConstInt *)
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    destruct (Z.eqb v v0) eqn:Ev; [|discriminate].
    apply validate_type_eq in Et; apply Z.eqb_eq in Ev; subst.
    split; intros; [inv H; [constructor | inv H0] | inv H].
  - (* CEConstLong *)
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    destruct (Z.eqb v v0) eqn:Ev; [|discriminate].
    apply validate_type_eq in Et; apply Z.eqb_eq in Ev; subst.
    split; intros; [inv H; [constructor | inv H0] | inv H].
  - (* CEConstFloat32 *)
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    destruct (Z.eqb bits bits0) eqn:Eb; [|discriminate].
    apply validate_type_eq in Et; apply Z.eqb_eq in Eb; subst.
    split; intros; [inv H; [constructor | inv H0] | inv H].
  - (* CEConstFloat64 *)
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    destruct (Z.eqb bits bits0) eqn:Eb; [|discriminate].
    apply validate_type_eq in Et; apply Z.eqb_eq in Eb; subst.
    split; intros; [inv H; [constructor | inv H0] | inv H].
  - (* CEVar *)
    destruct (Z.gtb id 0 && Z.eqb id id0) eqn:Eid; [|discriminate].
    apply andb_true_iff in Eid; destruct Eid as [_ Eid]; apply Z.eqb_eq in Eid.
    apply validate_type_eq in Hval; subst.
    split; intros; [inv H; eapply eval_Elvalue; [|eassumption]; inv H0; [eapply eval_Evar_local; eauto | eapply eval_Evar_global; eauto]
                  | inv H; [eapply eval_Evar_local; eauto | eapply eval_Evar_global; eauto]].
  - (* CETemp *)
    destruct (tm_match tm tid tid0) eqn:Hm; [|discriminate].
    apply validate_type_eq in Hval; subst.
    destruct Hrel as [_ Hget]; specialize (Hget tid tid0 Hm).
    split; intros; [inv H; [constructor; rewrite <- Hget; eassumption | inv H0] | inv H].
  - (* CEDeref *)
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply validate_type_eq in Et; subst.
    destruct (IHce ke Hval Hrel) as [IHe _].
    split; intros.
    + inv H; eapply eval_Elvalue; [|eassumption]; inv H0; constructor; apply IHe; eassumption.
    + inv H; constructor; apply IHe; eassumption.
  - (* CEAddrof *)
    destruct ce; try discriminate;
      (destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate];
       apply validate_type_eq in Et; subst;
       destruct (IHce ke Hval Hrel) as [_ IHlv];
       split; intros; [inv H; [constructor; apply IHlv; eassumption | inv H0] | inv H]).
  - (* CEUnop *)
    destruct (bunop_eqb op op0) eqn:Eop; [|discriminate].
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply bunop_eqb_eq in Eop; apply validate_type_eq in Et; subst.
    destruct (IHce ke Hval Hrel) as [IHe _].
    pose proof (validate_expr_bf_typeof bfce1 bfce2 tm ce ke Hval) as Hty.
    split; intros; [inv H; [eapply eval_Eunop; [apply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_bf_typeof; eassumption] | inv H0] | inv H].
  - (* CEBinop *)
    destruct (bbinop_eqb op op0) eqn:Eop; [|discriminate].
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    destruct (validate_expr_bf bfce1 bfce2 tm ce1 ke1) as [[]|] eqn:H1; [|discriminate].
    apply bbinop_eqb_eq in Eop; apply validate_type_eq in Et; subst.
    destruct (IHce1 ke1 H1 Hrel) as [IH1 _].
    destruct (IHce2 ke2 Hval Hrel) as [IH2 _].
    pose proof (validate_expr_bf_typeof bfce1 bfce2 tm ce1 ke1 H1) as Ht1.
    pose proof (validate_expr_bf_typeof bfce1 bfce2 tm ce2 ke2 Hval) as Ht2.
    split; intros;
      [inv H; [eapply eval_Ebinop; [apply IH1; eassumption | apply IH2; eassumption | rewrite !to_clight_expr_typeof, <- Ht1, <- Ht2, <- !cil_to_clight_expr_bf_typeof; eassumption] | inv H0] | inv H].
  - (* CECast *)
    destruct (validate_cast_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply validate_cast_type_eq in Et; subst.
    destruct (IHce ke Hval Hrel) as [IHe _].
    pose proof (validate_expr_bf_typeof bfce1 bfce2 tm ce ke Hval) as Hty.
    split; intros;
      [inv H; [eapply eval_Ecast; [apply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_bf_typeof; eassumption] | inv H0] | inv H].
  - (* CEField *)
    destruct (Z.gtb fid 0 && Z.eqb fid fid0) eqn:Ef; [|discriminate].
    destruct (validate_type ty ty0) as [[]|] eqn:Et; [|discriminate].
    apply andb_true_iff in Ef; destruct Ef as [_ Ef]; apply Z.eqb_eq in Ef.
    apply validate_type_eq in Et; subst.
    destruct (IHce ke Hval Hrel) as [IHe _].
    pose proof (validate_expr_bf_typeof bfce1 bfce2 tm ce ke Hval) as Hty.
    split; intros.
    + inv H; eapply eval_Elvalue; [|eassumption]; inv H0.
      * eapply eval_Efield_struct; [apply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_bf_typeof; eassumption | eassumption | eassumption].
      * eapply eval_Efield_union; [apply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_bf_typeof; eassumption | eassumption | eassumption].
    + inv H.
      * eapply eval_Efield_struct; [apply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_bf_typeof; eassumption | eassumption | eassumption].
      * eapply eval_Efield_union; [apply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_bf_typeof; eassumption | eassumption | eassumption].
  - (* CESizeof *)
    destruct (validate_type arg_ty arg_ty0) as [[]|] eqn:Ea; [|discriminate].
    apply validate_type_eq in Ea; apply validate_type_eq in Hval; subst.
    split; intros; [inv H; [constructor | inv H0] | inv H].
  - (* CEAlignof *)
    destruct (validate_type arg_ty arg_ty0) as [[]|] eqn:Ea; [|discriminate].
    apply validate_type_eq in Ea; apply validate_type_eq in Hval; subst.
    split; intros; [inv H; [constructor | inv H0] | inv H].
  - (* CEBitfield vs KEField *)
    destruct (validate_expr_bf bfce1 bfce2 tm ce ke) as [[]|] eqn:He; [|discriminate].
    apply validate_bf_access_inv in Hval; destruct Hval as [_ [Hfeq [Hteq _]]]; subst.
    destruct (IHce ke He Hrel) as [IHe _].
    pose proof (validate_expr_bf_typeof bfce1 bfce2 tm ce ke He) as Hty.
    split; intros.
    + inv H; eapply eval_Elvalue; [|eassumption]; inv H0.
      * eapply eval_Efield_struct; [apply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_bf_typeof; eassumption | eassumption | eassumption].
      * eapply eval_Efield_union; [apply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_bf_typeof; eassumption | eassumption | eassumption].
    + inv H.
      * eapply eval_Efield_struct; [apply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_bf_typeof; eassumption | eassumption | eassumption].
      * eapply eval_Efield_union; [apply IHe; eassumption | rewrite to_clight_expr_typeof, <- Hty, <- cil_to_clight_expr_bf_typeof; eassumption | eassumption | eassumption].
Qed.

Theorem validate_bf_read_deref_sound :
  forall ge e le_cil le_cl m ce1 ce2 tm e1 fid1 ty1 e2 fid2 ty2 v,
  check_bf_composite_env_compcert ce1 (Clight.genv_cenv ge) = VOk tt ->
  validate_expr_bf ce1 ce2 tm (CEBitfield e1 fid1 ty1) (KEField e2 fid2 ty2) = VOk tt ->
  temp_env_rel tm le_cil le_cl ->
  Clight.eval_expr ge e le_cil m (cil_to_clight_expr_bf (CEBitfield e1 fid1 ty1)) v ->
  Clight.eval_expr ge e le_cl m (to_clight_expr (KEField e2 fid2 ty2)) v /\
  exists loc ofs sz sg bo bi w,
    Clight.eval_lvalue ge e le_cl m (to_clight_expr (KEField e2 fid2 ty2))
      loc (Ptrofs.add ofs (Ptrofs.repr bo))
      (Ctypes.Bits (to_intsize sz) (to_signedness sg) bi w) /\
    Clight.deref_loc (to_ctype ty2) m loc (Ptrofs.add ofs (Ptrofs.repr bo))
      (Ctypes.Bits (to_intsize sz) (to_signedness sg) bi w) v /\
    Cop.load_bitfield (to_ctype ty2) (to_intsize sz) (to_signedness sg) bi w m
      (Vptr loc (Ptrofs.add ofs (Ptrofs.repr bo))) v.
Proof.
  intros ge e le_cil le_cl m ce1 ce2 tm e1 fid1 ty1 e2 fid2 ty2 v Hcc Hval Hrel Hev.
  pose proof (proj1 (validate_expr_bf_eval_sound ge e le_cil le_cl m ce1 ce2 tm
                       (CEBitfield e1 fid1 ty1) (KEField e2 fid2 ty2) Hval Hrel) v Hev)
    as Hev2.
  split; [exact Hev2|].
  simpl in Hval.
  destruct (validate_expr_bf ce1 ce2 tm e1 e2) as [[]|] eqn:He12; [|discriminate].
  apply validate_bf_access_inv in Hval.
  destruct Hval as [Hfpos [Hfeq [Hteq [is_s [cid [c1 [c2 [sz [sg [a [w [bo [bi
    [Hek [Hc1 [_ [_ [_ [His1 [_ [Hm1 [_ [_ _]]]]]]]]]]]]]]]]]]]]]]]; subst.
  pose proof (validate_expr_bf_typeof ce1 ce2 tm e1 e2 He12) as Hty12.
  inv Hev2.
  lazymatch goal with
  | Hlv : Clight.eval_lvalue _ _ _ _ _ ?loc ?ofs ?bf,
    Hdl : Clight.deref_loc _ _ ?loc ?ofs ?bf v |- _ =>
    inv Hlv;
    [ lazymatch goal with
      | Hea : Clight.eval_expr _ _ _ _ (to_clight_expr e2) (Vptr loc ?ofs0),
        Hta : Clight.typeof (to_clight_expr e2) = Ctypes.Tstruct ?id ?att,
        Hco : Maps.PTree.get ?id (Clight.genv_cenv ge) = Some ?co,
        Hfo_ev : Ctypes.field_offset (Clight.genv_cenv ge) (pos_of_z fid2) (Ctypes.co_members ?co) = Errors.OK (?delta, ?bf0) |- _ =>
        destruct (cil_typeof e1) as [| | | | | | cid' vol | cid' vol |]; try discriminate;
        destruct (bcd_is_struct c1) eqn:His1; simpl in Hek; inv Hek;
        rewrite to_clight_expr_typeof, <- Hty12 in Hta; simpl in Hta; inv Hta;
        pose proof (check_bf_composite_env_compcert_struct_field ce1 (Clight.genv_cenv ge)
                      cid c1 fid2 sz sg a w bo bi Hcc Hc1 His1 Hm1)
          as [co' [Hget [_ [_ [_ [Hfo _]]]]]];
        rewrite Hco in Hget; inv Hget;
        rewrite Hfo_ev in Hfo; inv Hfo;
        inv Hdl;
        lazymatch goal with
        | Hlb : Cop.load_bitfield _ _ _ _ _ _ _ v |- _ =>
          exists loc, ofs0, sz, sg, bo, bi, w;
          split; [eapply eval_Efield_struct; [exact Hea | rewrite to_clight_expr_typeof, <- Hty12; reflexivity | exact Hco | exact Hfo_ev]|];
          split; [constructor; exact Hlb | exact Hlb]
        end
      end
    | lazymatch goal with
      | Hea : Clight.eval_expr _ _ _ _ (to_clight_expr e2) (Vptr loc ?ofs0),
        Hta : Clight.typeof (to_clight_expr e2) = Ctypes.Tunion ?id ?att,
        Hco : Maps.PTree.get ?id (Clight.genv_cenv ge) = Some ?co,
        Hfo_ev : Ctypes.union_field_offset (Clight.genv_cenv ge) (pos_of_z fid2) (Ctypes.co_members ?co) = Errors.OK (?delta, ?bf0) |- _ =>
        destruct (cil_typeof e1) as [| | | | | | cid' vol | cid' vol |]; try discriminate;
        destruct (bcd_is_struct c1) eqn:His1; simpl in Hek; inv Hek;
        rewrite to_clight_expr_typeof, <- Hty12 in Hta; simpl in Hta; inv Hta;
        pose proof (check_bf_composite_env_compcert_union_field ce1 (Clight.genv_cenv ge)
                      cid c1 fid2 sz sg a w bo bi Hcc Hc1 His1 Hm1)
          as [co' [Hget [_ [_ [_ [Hfo _]]]]]];
        rewrite Hco in Hget; inv Hget;
        rewrite Hfo_ev in Hfo; inv Hfo;
        inv Hdl;
        lazymatch goal with
        | Hlb : Cop.load_bitfield _ _ _ _ _ _ _ v |- _ =>
          exists loc, ofs0, sz, sg, bo, bi, w;
          split; [eapply eval_Efield_union; [exact Hea | rewrite to_clight_expr_typeof, <- Hty12; reflexivity | exact Hco | exact Hfo_ev]|];
          split; [constructor; exact Hlb | exact Hlb]
        end
      end ]
  end.
Qed.

Theorem validate_bf_assign_sound :
  forall fe ge e le_cil le_cl m ce1 ce2 tm base fid1 ty1 rhs1 lhs2 fid2 ty2 rhs2 tr le_cil' m' out,
  check_bf_composite_env_compcert ce1 (Clight.genv_cenv ge) = VOk tt ->
  validate_lval_bf ce1 ce2 tm (CLBitfield base fid1 ty1) (KEField lhs2 fid2 ty2) = VOk tt ->
  validate_expr_bf ce1 ce2 tm rhs1 rhs2 = VOk tt ->
  temp_env_rel tm le_cil le_cl ->
  ClightBigstep.exec_stmt fe ge e le_cil m
    (cil_to_clight_stmt_bf (CSAssign (CLBitfield base fid1 ty1) rhs1)) tr le_cil' m' out ->
  ClightBigstep.exec_stmt fe ge e le_cl m
    (to_clight_stmt (KSAssign (KEField lhs2 fid2 ty2) rhs2)) tr le_cl m' out /\
  le_cil' = le_cil /\ tr = Events.E0 /\ out = Out_normal /\
  exists loc ofs sz sg bo bi w v v',
    Clight.eval_lvalue ge e le_cl m (to_clight_expr (KEField lhs2 fid2 ty2))
      loc (Ptrofs.add ofs (Ptrofs.repr bo))
      (Ctypes.Bits (to_intsize sz) (to_signedness sg) bi w) /\
    Clight.assign_loc ge (to_ctype ty2) m loc (Ptrofs.add ofs (Ptrofs.repr bo))
      (Ctypes.Bits (to_intsize sz) (to_signedness sg) bi w) v m' /\
    Cop.store_bitfield (to_ctype ty2) (to_intsize sz) (to_signedness sg) bi w m
      (Vptr loc (Ptrofs.add ofs (Ptrofs.repr bo))) v m' v'.
Proof.
  intros fe ge e le_cil le_cl m ce1 ce2 tm base fid1 ty1 rhs1 lhs2 fid2 ty2 rhs2 tr le_cil' m' out
    Hcc Hlv Hrhs Hrel Hexec.
  unfold validate_lval_bf in Hlv; simpl in Hlv.
  destruct (validate_expr_bf ce1 ce2 tm (cil_lval_to_expr base) lhs2) as [[]|] eqn:Hb;
    [|discriminate].
  pose proof (validate_bf_access_inv _ _ _ _ _ _ _ Hlv) as Hacc.
  destruct Hacc as [Hfpos [Hfeq [Hteq [is_s [cid [c1 [c2 [sz [sg [a [w [bo [bi
    [Hek [Hc1 [_ [_ [_ [His1 [_ [Hm1 [_ [_ _]]]]]]]]]]]]]]]]]]]]]]]; subst.
  assert (Hlv_full : validate_expr_bf ce1 ce2 tm
                       (CEBitfield (cil_lval_to_expr base) fid2 ty2)
                       (KEField lhs2 fid2 ty2) = VOk tt).
  { simpl; rewrite Hb; exact Hlv. }
  pose proof (proj2 (validate_expr_bf_eval_sound ge e le_cil le_cl m ce1 ce2 tm _ _ Hlv_full Hrel))
    as Hlv_ev.
  pose proof (proj1 (validate_expr_bf_eval_sound ge e le_cil le_cl m ce1 ce2 tm _ _ Hrhs Hrel))
    as Hrhs_ev.
  pose proof (validate_expr_bf_typeof ce1 ce2 tm rhs1 rhs2 Hrhs) as Hrty.
  pose proof (validate_expr_bf_typeof ce1 ce2 tm (cil_lval_to_expr base) lhs2 Hb) as Hbty.
  simpl in Hexec; inv Hexec.
  lazymatch goal with
  | Helv : Clight.eval_lvalue _ _ _ _ _ ?loc ?ofs ?bf,
    Herhs : Clight.eval_expr _ _ _ _ (cil_to_clight_expr_bf rhs1) ?v2,
    Hcast : Cop.sem_cast ?v2 _ _ m = Some ?v,
    Hass : Clight.assign_loc _ _ m ?loc ?ofs ?bf ?v m' |- _ =>
    pose proof (Hlv_ev _ _ _ Helv) as Hlv2;
    pose proof (Hrhs_ev _ Herhs) as Hrhs2;
    assert (Hexec2 : ClightBigstep.exec_stmt fe ge e le_cl m
                       (to_clight_stmt (KSAssign (KEField lhs2 fid2 ty2) rhs2))
                       Events.E0 le_cl m' Out_normal)
      by (simpl; eapply exec_Sassign;
          [exact Hlv2 | exact Hrhs2
          | rewrite to_clight_expr_typeof, <- Hrty, <- cil_to_clight_expr_bf_typeof; exact Hcast
          | exact Hass]);
    repeat split; try exact Hexec2; try reflexivity;
    inv Hlv2;
    [ lazymatch goal with
      | Hea : Clight.eval_expr _ _ _ _ (to_clight_expr lhs2) (Vptr loc ?ofs0),
        Hta : Clight.typeof (to_clight_expr lhs2) = Ctypes.Tstruct ?id ?att,
        Hco : Maps.PTree.get ?id (Clight.genv_cenv ge) = Some ?co,
        Hfo_ev : Ctypes.field_offset (Clight.genv_cenv ge) (pos_of_z fid2) (Ctypes.co_members ?co) = Errors.OK (?delta, ?bf0) |- _ =>
        destruct (cil_typeof (cil_lval_to_expr base)) as [| | | | | | cid' vol | cid' vol |];
          try discriminate;
        destruct (bcd_is_struct c1) eqn:His1; simpl in Hek; inv Hek;
        rewrite to_clight_expr_typeof, <- Hbty in Hta; simpl in Hta; inv Hta;
        pose proof (check_bf_composite_env_compcert_struct_field ce1 (Clight.genv_cenv ge)
                      cid c1 fid2 sz sg a w bo bi Hcc Hc1 His1 Hm1)
          as [co' [Hget [_ [_ [_ [Hfo _]]]]]];
        rewrite Hco in Hget; inv Hget;
        rewrite Hfo_ev in Hfo; inv Hfo;
        simpl in Hass; inv Hass;
        lazymatch goal with
        | Hsb : Cop.store_bitfield _ _ _ _ _ _ _ v m' ?v' |- _ =>
          exists loc, ofs0, sz, sg, bo, bi, w, v, v';
          split; [eapply eval_Efield_struct; [exact Hea | rewrite to_clight_expr_typeof, <- Hbty; reflexivity | exact Hco | exact Hfo_ev]|];
          split; [eapply assign_loc_bitfield; exact Hsb | exact Hsb]
        end
      end
    | lazymatch goal with
      | Hea : Clight.eval_expr _ _ _ _ (to_clight_expr lhs2) (Vptr loc ?ofs0),
        Hta : Clight.typeof (to_clight_expr lhs2) = Ctypes.Tunion ?id ?att,
        Hco : Maps.PTree.get ?id (Clight.genv_cenv ge) = Some ?co,
        Hfo_ev : Ctypes.union_field_offset (Clight.genv_cenv ge) (pos_of_z fid2) (Ctypes.co_members ?co) = Errors.OK (?delta, ?bf0) |- _ =>
        destruct (cil_typeof (cil_lval_to_expr base)) as [| | | | | | cid' vol | cid' vol |];
          try discriminate;
        destruct (bcd_is_struct c1) eqn:His1; simpl in Hek; inv Hek;
        rewrite to_clight_expr_typeof, <- Hbty in Hta; simpl in Hta; inv Hta;
        pose proof (check_bf_composite_env_compcert_union_field ce1 (Clight.genv_cenv ge)
                      cid c1 fid2 sz sg a w bo bi Hcc Hc1 His1 Hm1)
          as [co' [Hget [_ [_ [_ [Hfo _]]]]]];
        rewrite Hco in Hget; inv Hget;
        rewrite Hfo_ev in Hfo; inv Hfo;
        simpl in Hass; inv Hass;
        lazymatch goal with
        | Hsb : Cop.store_bitfield _ _ _ _ _ _ _ v m' ?v' |- _ =>
          exists loc, ofs0, sz, sg, bo, bi, w, v, v';
          split; [eapply eval_Efield_union; [exact Hea | rewrite to_clight_expr_typeof, <- Hbty; reflexivity | exact Hco | exact Hfo_ev]|];
          split; [eapply assign_loc_bitfield; exact Hsb | exact Hsb]
        end
      end ]
  end.
Qed.

(* ========================================================================= *)
(* 3. D2: External Variadic Call-Site AST.cc_vararg & exec_Scall Soundness   *)
(* ========================================================================= *)

Lemma validate_expr_list_bf_eval_sound :
  forall ge e le_cil le_cl m ce1 ce2 tm args1 args2 tyargs vargs,
  validate_expr_list_bf ce1 ce2 tm args1 args2 = VOk tt ->
  temp_env_rel tm le_cil le_cl ->
  Clight.eval_exprlist ge e le_cil m (map cil_to_clight_expr_bf args1) tyargs vargs ->
  Clight.eval_exprlist ge e le_cl m (map to_clight_expr args2) tyargs vargs.
Proof.
  intros ge e le_cil le_cl m ce1 ce2 tm args1.
  induction args1 as [|a1 tl1 IH]; intros [|a2 tl2] tyargs vargs Hval Hrel Hel;
    simpl in *; try discriminate.
  - inv Hel; constructor.
  - destruct (validate_expr_bf ce1 ce2 tm a1 a2) as [[]|] eqn:Ha; [|discriminate];
      simpl in Hval.
    inv Hel.
    econstructor.
    + eapply (proj1 (validate_expr_bf_eval_sound ge e le_cil le_cl m ce1 ce2 tm _ _ Ha Hrel));
        eassumption.
    + rewrite to_clight_expr_typeof, <- (validate_expr_bf_typeof ce1 ce2 tm a1 a2 Ha),
              <- cil_to_clight_expr_bf_typeof.
      eassumption.
    + simpl in Hval; eapply IH; eassumption.
Qed.

Lemma sem_cast_default_arg_promotion_idem : forall t_narrow t_prom v0 v1 v2 m,
  is_c99_default_arg_promotion t_narrow t_prom = true ->
  Cop.sem_cast v0 (to_ctype t_narrow) (to_ctype t_prom) m = Some v1 ->
  Cop.sem_cast v1 (to_ctype t_prom) (to_ctype t_prom) m = Some v2 ->
  Cop.sem_cast v0 (to_ctype t_narrow) (to_ctype t_prom) m = Some v2.
Proof.
  intros t_narrow t_prom v0 v1 v2 m Hpr Hc1 Hc2.
  destruct t_narrow as [| [] [] [] | | [] [] | | | | |];
    destruct t_prom as [| [] [] [] | | [] [] | | | | |];
    simpl in Hpr; try discriminate;
    unfold Cop.sem_cast in Hc1, Hc2; simpl in Hc1, Hc2;
    destruct v0; try discriminate; inv Hc1; simpl in Hc2; inv Hc2; reflexivity.
Qed.

Lemma validate_vararg_tail_eval_sound :
  forall ge e le_cil le_cl m ce1 ce2 tm args1 args2 tyargs vargs,
  validate_vararg_tail_bf ce1 ce2 tm args1 args2 = VOk tt ->
  Forall2 (fun a ty => ty = to_ctype (cil_typeof a)) args1 tyargs ->
  temp_env_rel tm le_cil le_cl ->
  Clight.eval_exprlist ge e le_cil m (map cil_to_clight_expr_bf args1) tyargs vargs ->
  Clight.eval_exprlist ge e le_cl m (map to_clight_expr args2) tyargs vargs.
Proof.
  intros ge e le_cil le_cl m ce1 ce2 tm args1.
  induction args1 as [|a1 tl1 IH]; intros [|a2 tl2] tyargs vargs Hval Htya Hrel Hel;
    simpl in *; try discriminate.
  - inv Hel; constructor.
  - destruct (validate_vararg_tail_arg_bf ce1 ce2 tm a1 a2) as [[]|] eqn:Ha; [|discriminate].
    inv Htya; inv Hel.
    assert (Hhead : exists v0,
      Clight.eval_expr ge e le_cl m (to_clight_expr a2) v0 /\
      Cop.sem_cast v0 (Clight.typeof (to_clight_expr a2)) (to_ctype (cil_typeof a1)) m = Some v2).
    { unfold validate_vararg_tail_arg_bf, vbind in Ha.
      destruct a1 as [| | | | | | | | | | e1 ty | | | | | |];
        try (match type of Ha with
             | match validate_expr_bf _ _ _ ?ce0 _ with _ => _ end = _ =>
                 destruct (validate_expr_bf ce1 ce2 tm ce0 a2) as [[]|] eqn:He; [|discriminate];
                 exists v1; split;
                 [ eapply (proj1 (validate_expr_bf_eval_sound ge e le_cil le_cl m ce1 ce2 tm _ _ He Hrel)); eassumption
                 | rewrite to_clight_expr_typeof, <- (validate_expr_bf_typeof ce1 ce2 tm _ a2 He), <- cil_to_clight_expr_bf_typeof; eassumption ]
             end).
      destruct (is_c99_default_arg_promotion (clight_typeof a2) ty) eqn:Hpr.
      - destruct (validate_expr_bf ce1 ce2 tm e1 a2) as [[]|] eqn:He.
        + lazymatch goal with
          | Hevc : Clight.eval_expr _ _ _ _ (cil_to_clight_expr_bf (CECast e1 ty)) v1,
            Hsc2 : Cop.sem_cast v1 _ _ m = Some v2 |- _ =>
            simpl in Hevc; inv Hevc;
            [ lazymatch goal with
              | Hev0 : Clight.eval_expr _ _ _ _ (cil_to_clight_expr_bf e1) ?v0,
                Hsc1 : Cop.sem_cast ?v0 _ _ m = Some v1 |- _ =>
                exists v0; split;
                [ eapply (proj1 (validate_expr_bf_eval_sound ge e le_cil le_cl m ce1 ce2 tm _ _ He Hrel)); exact Hev0
                | rewrite to_clight_expr_typeof;
                  rewrite cil_to_clight_expr_bf_typeof in Hsc1, Hsc2;
                  cbn [cil_typeof] in Hsc2 |- *;
                  rewrite (validate_expr_bf_typeof ce1 ce2 tm e1 a2 He) in Hsc1;
                  eapply sem_cast_default_arg_promotion_idem; [exact Hpr | exact Hsc1 | exact Hsc2] ]
              end
            | lazymatch goal with
              | Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv
              end ]
          end.
        + destruct (validate_expr_bf ce1 ce2 tm (CECast e1 ty) a2) as [[]|] eqn:He2; [|discriminate].
          exists v1; split;
            [ eapply (proj1 (validate_expr_bf_eval_sound ge e le_cil le_cl m ce1 ce2 tm _ _ He2 Hrel)); eassumption
            | rewrite to_clight_expr_typeof, <- (validate_expr_bf_typeof ce1 ce2 tm _ a2 He2), <- cil_to_clight_expr_bf_typeof; eassumption ].
      - destruct (validate_expr_bf ce1 ce2 tm (CECast e1 ty) a2) as [[]|] eqn:He2; [|discriminate].
        exists v1; split;
          [ eapply (proj1 (validate_expr_bf_eval_sound ge e le_cil le_cl m ce1 ce2 tm _ _ He2 Hrel)); eassumption
          | rewrite to_clight_expr_typeof, <- (validate_expr_bf_typeof ce1 ce2 tm _ a2 He2), <- cil_to_clight_expr_bf_typeof; eassumption ]. }
    destruct Hhead as [v0 [Hev0 Hc0]].
    econstructor; [exact Hev0 | exact Hc0 | eapply IH; eassumption].
Qed.

Lemma validate_vararg_call_args_eval_sound :
  forall ge e le_cil le_cl m ce1 ce2 tm fixed_tys args1 args2 tyargs vargs,
  validate_vararg_call_args_bf ce1 ce2 tm fixed_tys args1 args2 = VOk tt ->
  Forall2 (fun a ty => ty = to_ctype (cil_typeof a))
    (skipn (length fixed_tys) args1) (skipn (length fixed_tys) tyargs) ->
  temp_env_rel tm le_cil le_cl ->
  Clight.eval_exprlist ge e le_cil m (map cil_to_clight_expr_bf args1) tyargs vargs ->
  Clight.eval_exprlist ge e le_cl m (map to_clight_expr args2) tyargs vargs.
Proof.
  intros ge e le_cil le_cl m ce1 ce2 tm fixed_tys.
  induction fixed_tys as [|fty ftl IH]; intros args1 args2 tyargs vargs Hval Htya Hrel Hel;
    simpl in *.
  - eapply validate_vararg_tail_eval_sound; eassumption.
  - destruct args1 as [|a1 tl1]; [discriminate|].
    destruct args2 as [|a2 tl2]; [discriminate|].
    destruct (validate_expr_bf ce1 ce2 tm a1 a2) as [[]|] eqn:Ea; [|discriminate].
    destruct (vararg_fixed_arg_compat (cil_typeof a1) fty); [|discriminate].
    inv Hel; simpl in Htya.
    econstructor.
    + eapply (proj1 (validate_expr_bf_eval_sound ge e le_cil le_cl m ce1 ce2 tm _ _ Ea Hrel)); eassumption.
    + rewrite to_clight_expr_typeof, <- (validate_expr_bf_typeof ce1 ce2 tm a1 a2 Ea), <- cil_to_clight_expr_bf_typeof; eassumption.
    + simpl in Hval; eapply IH; eassumption.
Qed.

Theorem validate_vararg_call_cc_sound :
  forall ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 tm',
  validate_vararg_call_bf ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 = VOk tm' ->
  exists fid s n,
    callee_direct_id fn1 = Some fid /\
    lookup_bfunsig va1 fid = Some s /\
    lookup_bfunsig va2 fid = Some s /\
    AST.cc_vararg (to_callconv (bfs_vararg_fixed_arity s)) = Some n /\
    n = Z.of_nat (length (bfs_args s)) /\
    n > 0 /\
    Cop.classify_fun (to_ctype_funsig s) =
      Cop.fun_case_f (map to_ctype (bfs_args s)) (to_ctype (bfs_res s))
        (AST.mkcallconv (Some n) false false) /\
    length args1 = length args2 /\
    (length (bfs_args s) <= length args1)%nat /\
    Forall2 (fun a fty => vararg_fixed_arg_compat (cil_typeof a) fty = true)
            (firstn (length (bfs_args s)) args1) (bfs_args s) /\
    Forall (fun a => is_c99_default_promoted_type (cil_typeof a) = true)
           (skipn (length (bfs_args s)) args1).
Proof.
  intros ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 tm' H.
  apply validate_vararg_call_bf_inv in H.
  destruct H as [fid [s [n [Hid [Hs1 [Hs2 [_ [Hfa [Hnlen [Hnpos [_ [_ [_ Hargs]]]]]]]]]]]]].
  apply validate_vararg_call_args_bf_inv in Hargs.
  destruct Hargs as [Hlen [Hge [_ [_ [Hfix Hva]]]]].
  exists fid, s, n.
  repeat split; try assumption.
  - rewrite Hfa; reflexivity.
  - unfold to_ctype_funsig; rewrite Hfa; reflexivity.
Qed.

Theorem validate_vararg_call_exec_sound :
  forall fe ge e le_cil le_cl m ce1 ce2 va1 va2 tm
         ret1 fn1 args1 ret2 fn2 args2 tm' tr le_cil' m' out,
  validate_vararg_call_bf ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 = VOk tm' ->
  (forall fid s tyargs tyres cconv,
     callee_direct_id fn1 = Some fid ->
     lookup_bfunsig va1 fid = Some s ->
     Cop.classify_fun (Clight.typeof (cil_to_clight_expr_bf fn1)) =
       Cop.fun_case_f tyargs tyres cconv ->
     Forall2 (fun a ty => ty = to_ctype (cil_typeof a))
       (skipn (length (bfs_args s)) args1) (skipn (length (bfs_args s)) tyargs)) ->
  temp_env_rel tm le_cil le_cl ->
  ClightBigstep.exec_stmt fe ge e le_cil m
    (cil_to_clight_stmt_bf (CSCall ret1 fn1 args1)) tr le_cil' m' out ->
  exists le_cl',
    ClightBigstep.exec_stmt fe ge e le_cl m
      (to_clight_stmt (KSCall ret2 fn2 args2)) tr le_cl' m' out /\
    temp_env_rel tm' le_cil' le_cl'.
Proof.
  intros fe ge e le_cil le_cl m ce1 ce2 va1 va2 tm
    ret1 fn1 args1 ret2 fn2 args2 tm' tr le_cil' m' out Hval Htail_ty Hrel Hexec.
  unfold validate_vararg_call_bf in Hval.
  destruct (callee_direct_id fn1) as [fid|] eqn:Efid; [|discriminate].
  destruct (lookup_bfunsig va1 fid) as [s1|] eqn:Es1; [|discriminate].
  destruct (lookup_bfunsig va2 fid) as [s2|]; [|discriminate].
  destruct (check_vararg_sig_pair s1 s2) as [[]|]; [|discriminate]; simpl in Hval.
  destruct (validate_expr_bf ce1 ce2 tm fn1 fn2) as [[]|] eqn:Hfn; [|discriminate]; simpl in Hval.
  destruct (unwrap_fn_sig (cil_typeof fn1)) as [[pts res]|]; [|discriminate].
  destruct (btype_list_eqb pts (bfs_args s1) && btype_eqb res (bfs_res s1)); [|discriminate].
  destruct (bfs_vararg_fixed_arity s1) as [n|]; [|discriminate].
  destruct (Z.geb (Z.of_nat (length args1)) n); [|discriminate].
  destruct (validate_vararg_call_args_bf ce1 ce2 tm (bfs_args s1) args1 args2)
    as [[]|] eqn:Hargs; [|discriminate]; simpl in Hval.
  pose proof (validate_expr_bf_typeof ce1 ce2 tm fn1 fn2 Hfn) as Hfty.
  simpl in Hexec; inv Hexec.
  lazymatch goal with
  | Hcf : Cop.classify_fun _ = Cop.fun_case_f ?tyargs ?tyres ?cconv,
    Hevf : Clight.eval_expr _ _ _ _ (cil_to_clight_expr_bf fn1) ?vf,
    Hel_ev : Clight.eval_exprlist _ _ _ _ _ ?tyargs ?vargs,
    Hff : Genv.find_funct _ ?vf = Some ?fd,
    Htf : Clight.type_of_fundef ?fd = Ctypes.Tfunction ?tyargs ?tyres ?cconv,
    Hec : ClightBigstep.eval_funcall _ _ _ ?fd ?vargs _ m' ?vres |- _ =>
    pose proof (proj1 (validate_expr_bf_eval_sound ge e le_cil le_cl m ce1 ce2 tm _ _ Hfn Hrel) _ Hevf)
      as Hevf2;
    pose proof (Htail_ty fid s1 tyargs tyres cconv eq_refl Es1 Hcf) as Htya;
    pose proof (validate_vararg_call_args_eval_sound ge e le_cil le_cl m ce1 ce2 tm
                  (bfs_args s1) args1 args2 tyargs vargs Hargs Htya Hrel Hel_ev)
      as Hel2;
    assert (Hcf2 : Cop.classify_fun (Clight.typeof (to_clight_expr fn2)) =
                     Cop.fun_case_f tyargs tyres cconv)
      by (rewrite to_clight_expr_typeof, <- Hfty, <- cil_to_clight_expr_bf_typeof; exact Hcf);
    destruct ret1 as [cid|], ret2 as [kid|]; try discriminate;
    [ exists (Clight.set_opttemp (Some (pos_of_z kid)) vres le_cl); split;
      [ cbn [to_clight_stmt]; eapply ClightBigstep.exec_Scall;
        [ exact Hcf2 | exact Hevf2 | exact Hel2 | exact Hff | exact Htf | exact Hec ]
      | simpl; eapply tm_bind_preserves_rel; [exact Hrel | exact Hval] ]
    | inv Hval; exists (Clight.set_opttemp None vres le_cl); split;
      [ cbn [to_clight_stmt]; eapply ClightBigstep.exec_Scall;
        [ exact Hcf2 | exact Hevf2 | exact Hel2 | exact Hff | exact Htf | exact Hec ]
      | exact Hrel ] ]
  end.
Qed.

Lemma eval_exprlist_length : forall ge e le m al tyl vl,
  Clight.eval_exprlist ge e le m al tyl vl ->
  length al = length tyl.
Proof.
  intros ge e le m al tyl vl H; induction H; simpl; [reflexivity | f_equal; exact IHeval_exprlist].
Qed.

Theorem validate_vararg_call_external_cc_sound :
  forall fe ge e le_cil le_cl m ce1 ce2 va1 va2 tm
         ret1 fn1 args1 ret2 fn2 args2 tm' fid s n ef vf vargs tr m' vres,
  validate_vararg_call_bf ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 = VOk tm' ->
  callee_direct_id fn1 = Some fid ->
  lookup_bfunsig va1 fid = Some s ->
  bfs_vararg_fixed_arity s = Some n ->
  temp_env_rel tm le_cil le_cl ->
  Clight.eval_expr ge e le_cil m (cil_to_clight_expr_bf fn1) vf ->
  Clight.eval_exprlist ge e le_cil m (map cil_to_clight_expr_bf args1)
    (map to_ctype (bfs_args s)) vargs ->
  Genv.find_funct ge vf =
    Some (Ctypes.External ef (map to_ctype (bfs_args s)) (to_ctype (bfs_res s))
            (AST.mkcallconv (Some n) false false)) ->
  Events.external_call ef (Genv.to_senv ge) vargs m tr vres m' ->
  Clight.eval_expr ge e le_cl m (to_clight_expr fn2) vf /\
  Clight.eval_exprlist ge e le_cl m (map to_clight_expr args2)
    (map to_ctype (bfs_args s)) vargs /\
  ClightBigstep.eval_funcall fe ge m
    (Ctypes.External ef (map to_ctype (bfs_args s)) (to_ctype (bfs_res s))
       (to_callconv (bfs_vararg_fixed_arity s)))
    vargs tr m' vres.
Proof.
  intros fe ge e le_cil le_cl m ce1 ce2 va1 va2 tm
    ret1 fn1 args1 ret2 fn2 args2 tm' fid s n ef vf vargs tr m' vres
    Hval Hid Hs Hfa Hrel Hevf Hel Hff Hext.
  apply validate_vararg_call_bf_inv in Hval.
  destruct Hval as [fid' [s' [n' [Hid' [Hs' [_ [_ [_ [_ [_ [_ [Hfn [_ Hargs]]]]]]]]]]]]].
  rewrite Hid in Hid'; inv Hid'.
  rewrite Hs in Hs'; inv Hs'.
  pose proof (eval_exprlist_length _ _ _ _ _ _ _ Hel) as Hlen_eq.
  rewrite !length_map in Hlen_eq.
  assert (Htail_nil : Forall2 (fun a ty => ty = to_ctype (cil_typeof a))
                        (skipn (length (bfs_args s')) args1)
                        (skipn (length (bfs_args s')) (map to_ctype (bfs_args s')))).
  { rewrite !skipn_all2 by (rewrite ?length_map; lia); constructor. }
  split.
  - eapply (proj1 (validate_expr_bf_eval_sound ge e le_cil le_cl m ce1 ce2 tm _ _ Hfn Hrel));
      exact Hevf.
  - split.
    + eapply validate_vararg_call_args_eval_sound; eassumption.
    + rewrite Hfa; simpl.
      eapply ClightBigstep.eval_funcall_external; exact Hext.
Qed.

Theorem validate_vararg_call_rejects_under_arity :
  forall ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 fid s n,
  callee_direct_id fn1 = Some fid ->
  lookup_bfunsig va1 fid = Some s ->
  bfs_vararg_fixed_arity s = Some n ->
  Z.of_nat (length args1) < n ->
  validate_vararg_call_bf ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 <> VOk tm /\
  (forall tm', validate_vararg_call_bf ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 <> VOk tm').
Proof.
  intros ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 fid s n Hid Hs Hfa Hlt.
  assert (Hgen : forall tm',
    validate_vararg_call_bf ce1 ce2 va1 va2 tm ret1 fn1 args1 ret2 fn2 args2 <> VOk tm').
  { intros tm' H.
    apply validate_vararg_call_bf_inv in H.
    destruct H as [fid' [s' [n' [Hid' [Hs' [_ [_ [Hfa' [_ [_ [Hge _]]]]]]]]]]].
    rewrite Hid in Hid'; inv Hid'; rewrite Hs in Hs'; inv Hs'; rewrite Hfa in Hfa'; inv Hfa'.
    lia. }
  split; [apply Hgen | exact Hgen].
Qed.

Theorem validate_vararg_call_rejects_unpromoted_tail :
  forall ce1 ce2 tm fixed_tys args1 args2 a_bad,
  In a_bad (skipn (length fixed_tys) args1) ->
  is_c99_default_promoted_type (cil_typeof a_bad) = false ->
  validate_vararg_call_args_bf ce1 ce2 tm fixed_tys args1 args2 <> VOk tt.
Proof.
  intros ce1 ce2 tm fixed_tys args1 args2 a_bad Hin Hbad H.
  apply validate_vararg_call_args_bf_inv in H; destruct H as [_ [_ [_ [_ [_ Hfa]]]]].
  rewrite Forall_forall in Hfa; specialize (Hfa a_bad Hin); congruence.
Qed.

Theorem validate_vararg_call_rejects_fixed_prefix_mismatch :
  forall ce1 ce2 tm fty ftl a1 tl1 a2 tl2,
  vararg_fixed_arg_compat (cil_typeof a1) fty = false ->
  validate_vararg_call_args_bf ce1 ce2 tm (fty :: ftl) (a1 :: tl1) (a2 :: tl2) <> VOk tt.
Proof.
  intros ce1 ce2 tm fty ftl a1 tl1 a2 tl2 Hbad H.
  apply validate_vararg_call_args_bf_inv in H; destruct H as [_ [_ [_ [_ [Hfix _]]]]].
  simpl in Hfix; inv Hfix; congruence.
Qed.

(* ========================================================================= *)
(* 4. Multi-TU Checked Variadic Linking Soundness                            *)
(* ========================================================================= *)

Theorem validate_multi_tu_checked_vararg_sound :
  forall ptr64 char_signed file_cid ext_name ext_sig
         global_syms global_comps tu_sym_tbls tu_comp_tbls
         extern_specs vararg_specs tus ps va_sigs,
  validate_multi_tu_checked_vararg ptr64 char_signed file_cid
    global_syms global_comps tu_sym_tbls tu_comp_tbls
    extern_specs vararg_specs tus = VOk va_sigs ->
  nlist_tu_align ext_name ext_sig tus ps ->
  va_sigs = map ves_sig vararg_specs /\
  (forall e, In e vararg_specs ->
     ves_is_vararg_def e = false /\
     ves_audited e = true /\
     bfs_id (ves_sig e) > 0 /\
     vararg_funsig_wf (ves_sig e) = true /\
     In (mk_id_binding (ves_name e) (bfs_id (ves_sig e))) global_syms /\
     exists tpl,
       In tpl (tierd_audited_vararg_libc_catalogue ptr64 char_signed file_cid) /\
       avt_name tpl = ves_name e /\
       bfunsig_proto_eqb (ves_sig e) (avt_sig tpl) = true /\
       avt_effect tpl = ves_effect e) /\
  (forall u imp,
     In u tus -> In imp (tu_imports u) ->
     (exists u_def exp, In u_def tus /\ In exp (tu_exports u_def) /\
                        sym_sig_import_matches_export imp exp = true) \/
     (exists e, In e extern_specs /\ es_sig e = imp /\ es_audited e = true) \/
     (exists ve, In ve vararg_specs /\ vararg_spec_to_sym_sig ve = imp /\
                 ves_audited ve = true /\ ves_is_vararg_def ve = false)) /\
  (exists p_linked typs_linked,
     Linking.link_list (map_nlist (fun p => erase_gvar_info (Ctypes.program_of_program p)) ps) = Some p_linked /\
     Linking.link_list (map_nlist (@Ctypes.prog_types Clight.function) ps) = Some typs_linked /\
     (forall p, nIn p ps -> Linking.linkorder (erase_gvar_info (Ctypes.program_of_program p)) p_linked) /\
     (forall p, nIn p ps -> List.incl (Ctypes.prog_types p) typs_linked)).
Proof.
  intros ptr64 char_signed file_cid ext_name ext_sig
    global_syms global_comps tu_sym_tbls tu_comp_tbls
    extern_specs vararg_specs tus ps va_sigs Hchk Halign.
  unfold validate_multi_tu_checked_vararg, vbind in Hchk.
  destruct (check_id_bijection CrossTuInterfaceMismatch global_syms) as [[]|]; [|discriminate].
  destruct (check_id_bijection CrossTuCompositeMismatch global_comps) as [[]|]; [|discriminate].
  destruct (check_tu_id_tables CrossTuInterfaceMismatch global_syms tu_sym_tbls tus) as [[]|]; [|discriminate].
  destruct (check_tu_id_tables CrossTuCompositeMismatch global_comps tu_comp_tbls tus) as [[]|]; [|discriminate].
  destruct (check_tu_ids_covered global_syms global_comps tus) as [[]|]; [|discriminate].
  destruct (validate_extern_spec_table global_syms extern_specs) as [wl|] eqn:Hext; [|discriminate].
  destruct (validate_vararg_extern_table_audited ptr64 char_signed file_cid global_syms vararg_specs)
    as [va0|] eqn:Hva; [|discriminate].
  destruct (validate_multi_tu (wl ++ map vararg_spec_to_sym_sig vararg_specs) tus)
    as [[]|] eqn:Hmtu; [|discriminate].
  inv Hchk.
  pose proof (validate_extern_spec_table_sound global_syms extern_specs wl Hext)
    as [Hwl [Hext_ok _]].
  pose proof (validate_vararg_extern_table_audited_sound ptr64 char_signed file_cid
                global_syms vararg_specs va_sigs Hva)
    as [Hva_map [Hva_ok _]].
  pose proof (validate_multi_tu_compcert_link_list_sound ext_name ext_sig _ tus ps Hmtu Halign)
    as Hlink.
  split; [exact Hva_map|].
  split; [exact Hva_ok|].
  split; [|exact Hlink].
  intros u imp Hu Himp.
  destruct (validate_multi_tu_resolves_imports _ tus u imp Hmtu Hu Himp)
    as [Hdef | Hin_wl].
  - left; exact Hdef.
  - apply in_app_iff in Hin_wl; destruct Hin_wl as [Hin_e | Hin_v].
    + right; left. rewrite Hwl in Hin_e; apply in_map_iff in Hin_e.
      destruct Hin_e as [e [Hsig Hein]].
      destruct (Hext_ok e Hein) as [Haud _].
      exists e; repeat split; assumption.
    + right; right. apply in_map_iff in Hin_v.
      destruct Hin_v as [ve [Hsig Hvin]].
      destruct (Hva_ok ve Hvin) as [Hnd [Haud _]].
      exists ve; repeat split; assumption.
Qed.
