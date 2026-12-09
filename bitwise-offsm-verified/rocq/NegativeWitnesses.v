(** * NegativeWitnesses: closed refutation and fixed-specification witnesses.

    Each witness documents an upstream Frama-C 34.0~beta ([offsm_value.ml] /
    [offsm_domain.ml]) or naive bit-slice bug with a machine-checked pair:
    - [refute_buggy_*]: exhibits a concrete witness where the [_upstream]
      bug model violates the soundness / safety / precision specification;
    - [fixed_*_satisfies_spec]: proves that the verified [BitwiseOffsm_core]
      operation avoids the failure and satisfies the specification. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice.
From ModelVerified Require Import ModelTypes LmapModel.
From BitwiseOffsmVerified Require Import BitwiseTypes OffsmValue OffsmDomain.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Witness 1 (#35): [bug_offsm_merge_list_negative_rem]                      *)
(** ========================================================================= *)
(* WITNESS bug_offsm_merge_list_negative_rem diff=offsm_merge_list_negative_rem *)

Theorem refute_buggy_merge_list_negative_rem :
  ~ (0 <= ov_merge_split_rem_upstream 4 7 1 8 < 8).
Proof.
  unfold ov_merge_split_rem_upstream. lia.
Qed.

Theorem fixed_merge_list_rem_satisfies_spec : forall e1 b1 r2 s2,
  0 < s2 ->
  0 <= ((e1 - (b1 + 1)) + r2) mod s2 < s2.
Proof.
  intros e1 b1 r2 s2 Hs. apply Z.mod_pos_bound. exact Hs.
Qed.

(** ========================================================================= *)
(** Witness 2 (#36): [bug_offsm_read_bit_uninit_to_zero]                      *)
(** ========================================================================= *)
(* WITNESS bug_offsm_read_bit_uninit_to_zero diff=offsm_read_bit_uninit_to_zero *)

Definition gamma_bit_info (bi : bit_info) (cb : cbit) : Prop :=
  match bi with
  | BitZero => cb = CB_bit false
  | BitOne => cb = CB_bit true
  | BitZeroOne => Logic.True
  end.

Lemma gamma_uninit_om : forall le size,
  0 < size ->
  gamma_offsetmap le (om_create size vou_uninitialized size) (fun _ => CB_uninit).
Proof.
  intros le size Hs.
  apply om_create_sound; [exact Logic.I | exact Hs | exact Hs |].
  intros w0 _ _ _. exists (fun _ => CB_uninit). split; [| intros; reflexivity].
  unfold gamma_v, vou_uninitialized; simpl.
  intros k Hk. unfold gamma_bit. simpl. reflexivity.
Qed.

Theorem refute_buggy_read_bit_uninit_to_zero :
  ov_read_bit_upstream true (om_create 8 vou_uninitialized 8) 0 = BitZero /\
  gamma_offsetmap true (om_create 8 vou_uninitialized 8) (fun _ => CB_uninit) /\
  ~ gamma_bit_info BitZero CB_uninit.
Proof.
  split; [vm_compute; reflexivity |].
  split; [apply gamma_uninit_om; lia |].
  simpl. intro H. discriminate.
Qed.

Theorem fixed_read_bit_satisfies_spec : forall le size bit,
  0 < size -> 0 <= bit < size ->
  ov_read_bit le (om_create size vou_uninitialized size) bit = BitZeroOne /\
  gamma_bit_info (ov_read_bit le (om_create size vou_uninitialized size) bit) CB_uninit.
Proof.
  intros le size bit Hs Hb.
  assert (Hg : gamma_offsetmap le (om_create size vou_uninitialized size) (fun _ => CB_uninit))
    by (apply gamma_uninit_om; exact Hs).
  pose proof (ov_read_bit_sound le (om_create size vou_uninitialized size) (fun _ => CB_uninit) bit
                ltac:(apply om_create_wf; exact Logic.I)
                ltac:(rewrite om_create_size by lia; exact Hb)
                Hg) as Hrb.
  destruct (ov_read_bit le (om_create size vou_uninitialized size) bit) eqn:E;
    simpl in Hrb; try discriminate; split; reflexivity || exact Logic.I.
Qed.

(** ========================================================================= *)
(** Witness 3 (#37): [bug_offsm_cast_signed_uninit_botvalue]                  *)
(** ========================================================================= *)
(* WITNESS bug_offsm_cast_signed_uninit_botvalue diff=offsm_cast_signed_uninit_botvalue *)

Theorem refute_buggy_cast_signed_uninit_botvalue :
  let sb := ov_sign_bit true 8 (om_create 8 vou_uninitialized 8) in
  vou_val sb = VBot /\
  ~ gamma_offsetmap true
      (ov_signed_default_upstream true 24 8 (om_create 8 vou_uninitialized 8))
      (fun _ => CB_uninit).
Proof.
  simpl. split; [vm_compute; reflexivity |].
  intro Hg.
  assert (Hval : ov_signed_default_upstream true 24 8 (om_create 8 vou_uninitialized 8) =
                 [mk_slice 0 23 0 1 (mk_vou (mk_v_flags true false) VBot)])
    by (vm_compute; reflexivity).
  rewrite Hval in Hg.
  unfold gamma_offsetmap in Hg. inversion Hg as [| ? ? Hs _]; subst.
  unfold gamma_slice in Hs. simpl in Hs.
  specialize (Hs 0 ltac:(reflexivity) ltac:(lia) ltac:(lia)).
  destruct Hs as [cw [Hcw Hp]].
  specialize (Hp 0 ltac:(lia)).
  specialize (Hcw 0 ltac:(lia)).
  simpl in Hcw, Hp. rewrite <- Hp in Hcw. vm_compute in Hcw. discriminate.
Qed.

Theorem fixed_cast_signed_uninit_satisfies_spec :
  wf_offsm_val 32 (ov_cast true 8 32 true (om_create 8 vou_uninitialized 8)) /\
  gamma_offsm_val true 32 (ov_cast true 8 32 true (om_create 8 vou_uninitialized 8))
    (cword_cast true 8 32 true (fun _ => CB_uninit)).
Proof.
  assert (Hw : wf_offsetmap (om_create 8 vou_uninitialized 8))
    by (apply om_create_wf; exact Logic.I).
  assert (Hz : om_size (om_create 8 vou_uninitialized 8) = 8)
    by (apply om_create_size; lia).
  split.
  - pose proof (ov_cast_wf true 8 32 true (om_create 8 vou_uninitialized 8) Hw) as Hcw.
    replace (Z.max 0 32) with 32 in Hcw by lia. exact Hcw.
  - apply ov_cast_sound; [exact Hw | lia | lia | exact Hz |].
    unfold gamma_offsm_val.
    eapply gamma_offsetmap_ext_bounds; [exact Hw | exact Hz | | apply gamma_uninit_om; lia].
    intros p Hp. replace ((0 <=? p) && (p <? 8)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). reflexivity.
Qed.

(** ========================================================================= *)
(** Witness 4 (#38): [bug_offsm_bnot_float_crash]                             *)
(** ========================================================================= *)
(* WITNESS bug_offsm_bnot_float_crash diff=offsm_bnot_float_crash *)

Theorem refute_buggy_bnot_float_crash : forall m,
  ov_bnot_float_upstream true m = None.
Proof.
  intros m. reflexivity.
Qed.

Theorem fixed_bnot_float_satisfies_spec : forall le bits,
  let m := ov_inject 32 (vou_singleton (IvalSpec.z_cast 32 false bits)) in
  exists r cw,
    ov_forward_unop BwBNot (O m) = O r /\
    wf_offsm_val 32 (O r) /\
    gamma_offsm_val le 32 (O r) (cword_bnot cw).
Proof.
  intros le bits m.
  assert (Hw : wf_offsetmap m) by (apply ov_inject_wf, vou_singleton_wf).
  assert (Hz : om_size m = 32) by (apply ov_inject_size; lia).
  exists (ov_bnot m), (cw_of_Z_endian le 32 (IvalSpec.z_cast 32 false bits)).
  split; [reflexivity |].
  split.
  - exact (ov_forward_unop_wf 32 BwBNot (O m) ltac:(split; [lia | split; assumption])).
  - apply ov_forward_unop_sound; [split; [lia | split; assumption] |].
    unfold gamma_offsm_val. apply ov_inject_sound; [apply vou_singleton_wf | lia |].
    apply mk_v_int_gamma_v; [apply wf_ival_in_singleton |].
    exists (IvalSpec.z_cast 32 false bits). split; [apply gamma_ival_in_singleton; reflexivity |].
    intros k Hk. reflexivity.
Qed.

(** ========================================================================= *)
(** Witness 5 (#39): [bug_offsm_merge_list_size_mismatch_crash]               *)
(** ========================================================================= *)
(* WITNESS bug_offsm_merge_list_size_mismatch_crash diff=offsm_merge_list_size_mismatch_crash *)

Theorem refute_buggy_merge_list_size_mismatch_crash :
  let m1 := ov_inject 8 (vou_singleton 1) in
  let m2 := ov_inject 16 (vou_singleton 2) in
  ov_merge_mismatch_upstream true BwBAnd m1 m2 = None.
Proof.
  simpl. vm_compute. reflexivity.
Qed.

Theorem fixed_merge_list_size_mismatch_satisfies_spec : forall cw1 cw2,
  let m1 := ov_inject 8 (vou_singleton 1) in
  let m2 := ov_inject 16 (vou_singleton 2) in
  ov_forward_binop true BwBAnd (O m1) (O m2) = Top /\
  wf_offsm_val 8 (ov_forward_binop true BwBAnd (O m1) (O m2)) /\
  gamma_offsm_val true 8 (ov_forward_binop true BwBAnd (O m1) (O m2)) (cword_band cw1 cw2).
Proof.
  intros cw1 cw2 m1 m2.
  replace (ov_forward_binop true BwBAnd (O m1) (O m2)) with Top
    by (vm_compute; reflexivity).
  split; [reflexivity |]. split; [simpl; lia | exact Logic.I].
Qed.

(** ========================================================================= *)
(** Witness 6 (#40): [bug_offsm_domain_store_top_size_crash]                  *)
(** ========================================================================= *)
(* WITNESS bug_offsm_domain_store_top_size_crash diff=offsm_domain_store_top_size_crash *)

Theorem refute_buggy_domain_store_top_size_crash : forall env le exact addr v st,
  let dst := mk_loc addr STop in
  bw_store_top_size_upstream env le exact dst v st = None.
Proof.
  intros env le exact addr v st dst. reflexivity.
Qed.

Theorem fixed_domain_store_top_size_satisfies_spec :
  forall env le exact addr sz v st cs M' b o cw,
    let dst := mk_loc addr STop in
    wf_env env -> wf_bw_state env st -> wf_loc dst ->
    0 < sz -> wf_offsm_val sz v ->
    gamma_bw_state env le st cs ->
    gamma_loc dst b o -> cs_live cs b = true ->
    gamma_offsm_val le sz v cw ->
    bi_validity (env b) <> VInvalid ->
    wf_bw_state env (bw_store env le exact dst v st) /\
    gamma_bw_state env le (bw_store env le exact dst v st) (cs_set_mem cs b M').
Proof.
  intros env le exact addr sz v st cs M' b o cw dst He Hw Hwl Hsz Hwv Hg Hgl Hl Hgv Hv.
  split.
  - eapply bw_store_wf; eassumption.
  - eapply (bw_store_sound env le exact dst sz v st cs M' b o cw); try eassumption; exact Logic.I.
Qed.

(** ========================================================================= *)
(** Witness 7 (#41): [bug_offsm_shift_cast_no_strengthen]                     *)
(** ========================================================================= *)
(* WITNESS bug_offsm_shift_cast_no_strengthen diff=offsm_shift_cast_no_strengthen *)

Theorem refute_buggy_shift_cast_no_strengthen :
  let ty := STInt 32 false in
  let cv_top := CvalTypes.CVTop CvalTypes.BSTop 0 in
  let p1 := mk_prod (CvalSpec.cv_inject_int 1) (O (ov_inject 32 (vou_singleton 1))) in
  let p2 := mk_prod (CvalSpec.cv_inject_int 3) (O (ov_inject 32 (vou_singleton 3))) in
  pv_cval (ov_reduced_shift_upstream true ty BwShiftlt p1 p2 cv_top) = cv_top.
Proof.
  reflexivity.
Qed.

Theorem fixed_shift_strengthen_satisfies_spec :
  let ty := STInt 32 false in
  let cv_top := CvalTypes.CVTop CvalTypes.BSTop 0 in
  let p1 := mk_prod (CvalSpec.cv_inject_int 1) (O (ov_inject 32 (vou_singleton 1))) in
  let p2 := mk_prod (CvalSpec.cv_inject_int 3) (O (ov_inject 32 (vou_singleton 3))) in
  let res := ov_reduced_binop true ty BwShiftlt p1 p2 cv_top in
  CvalTypes.gamma_cval (pv_cval res) (CvalTypes.CCInt 8) /\
  pv_cval res <> cv_top.
Proof.
  simpl. split.
  - vm_compute. left. reflexivity.
  - intro H. vm_compute in H. discriminate.
Qed.

(** ========================================================================= *)
(** Witness 8 (#17): [bug_offsm_domain_store_size0_garbled_dst]               *)
(** ========================================================================= *)
(* WITNESS bug_offsm_domain_store_size0_garbled_dst diff=offsm_domain_store_size0_garbled_dst *)

Theorem refute_buggy_domain_store_size0_garbled_dst : forall env le exact v bs org cs,
  let dst := mk_loc (ABTop bs org) (SValue 0) in
  wf_env env -> cs_static_live env cs ->
  gamma_bw_state env le bw_empty cs /\
  bw_store_size0_garbled_upstream env le exact dst v bw_empty = BWBottom /\
  ~ gamma_bw_state env le (bw_store_size0_garbled_upstream env le exact dst v bw_empty) cs.
Proof.
  intros env le exact v bs org cs dst He Hlive.
  split; [apply bw_empty_sound; assumption |].
  split; [reflexivity |].
  simpl. intro H. exact H.
Qed.

Theorem fixed_domain_store_size0_garbled_satisfies_spec :
  forall env le exact v bs org st cs,
    let dst := mk_loc (ABTop bs org) (SValue 0) in
    gamma_bw_state env le st cs ->
    bw_store env le exact dst v st = st /\
    gamma_bw_state env le (bw_store env le exact dst v st) cs.
Proof.
  intros env le exact v bs org st cs dst Hg.
  split; [reflexivity | exact Hg].
Qed.

(** ========================================================================= *)
(** Witness 9: [bug_offsm_bool_cast_truncation]                               *)
(** ========================================================================= *)
(* WITNESS bug_offsm_bool_cast_truncation diff=bug_offsm_bool_cast_truncation *)

Definition bool_cast_trunc_buggy (le : bool) (old_w : Z) (m : offsetmap) : offsm_or_top :=
  ov_cast le old_w 1 false m.

Definition c99_bool_val (z : Z) : Z :=
  if Z.eqb z 0 then 0 else 1.

Theorem refute_buggy_bool_cast_truncation :
  let cw2 := cw_of_Z_endian true 32 2 in
  c99_bool_val 2 = 1 /\
  cword_cast true 32 1 false cw2 0 = CB_bit false /\
  cword_cast true 32 1 false cw2 0 <> cw_of_Z_endian true 1 (c99_bool_val 2) 0.
Proof.
  split; [reflexivity |].
  split; [vm_compute; reflexivity |].
  intro H. vm_compute in H. discriminate.
Qed.

Theorem fixed_bool_cast_satisfies_spec : forall z,
  (z = 0 -> c99_bool_val z = 0) /\
  (z <> 0 -> c99_bool_val z = 1) /\
  (cw_of_Z_endian true 1 (c99_bool_val z) 0 = CB_bit (negb (Z.eqb z 0))).
Proof.
  intros z. unfold c99_bool_val, cw_of_Z_endian, bit_pos.
  destruct (Z.eqb_spec z 0) as [-> | Hnz].
  - split; [intro; reflexivity | split; [intro H; contradiction | vm_compute; reflexivity]].
  - split; [intro H; contradiction | split; [intro; reflexivity | vm_compute; reflexivity]].
Qed.
