(** * BitwiseCompCertBridge: direct bridge to upstream CompCert 3.18.

    Anchors [BitwiseOffsm_core] directly to upstream [coq-compcert.3.18]:
    - [compcert.lib.{Coqlib,Maps,Integers,Floats,Zbits}]
    - [compcert.common.{AST,Values,Memdata,Memory,Events,Globalenvs}]
    - [compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}]
    - [OffsetmapVerified.OffsetmapCompCertBridge]
    - [ModelVerified.ModelCompCertBridge]

    Zero manual CompCert mirrors. Proves end-to-end soundness for:
    1. Bit-width casts ([ov_cast]: zero-ext, sign-ext, truncation, LE & BE)
       and [Cop.sem_cast].
    2. Bitwise [BNot], [BAnd], [BOr], [BXor], and [Shiftlt] / [Shiftrt]
       against CompCert [Int.not], [Int.and], [Int.or], [Int.xor],
       [Int.shl], [Int.shru], [Int.shr] (LE & BE).
    3. IEEE-754 float32 and float64 bit-punning ([+0.0], [-0.0], [NaN]).
    4. Byte-level [Mem.store] / [Mem.load] union/type-punning (LE & BE).
    5. Clight big-step statement execution ([ClightBigstep.exec_stmt]). *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Maps Integers Floats Zbits.
From compcert.common Require Import AST Values Memdata Memory Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From compcert.x86_64 Require Archi.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice
  OffsetmapCompCertBridge.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes LmapModel ModelCompCertBridge.
From BitwiseOffsmVerified Require Import BitwiseTypes OffsmValue OffsmDomain.

Import ListNotations.
Open Scope Z_scope.
Local Transparent Mem.alloc Mem.load Mem.loadbytes Mem.store
  Float32.to_bits Float32.of_bits Float.to_bits Float.of_bits.

(** ========================================================================= *)
(** Section 1: Endian bit-vector helpers                                      *)
(** ========================================================================= *)

Lemma cw_of_Z_endian_eq_cword : forall le w z p,
  cw_of_Z_endian le w z p = cword_of_Z le w z p.
Proof. intros le w z p. reflexivity. Qed.

Lemma z_testbit_mod_pow2_low : forall z w i,
  0 <= w -> 0 <= i < w ->
  Z.testbit (z mod Z.pow 2 w) i = Z.testbit z i.
Proof.
  intros z w i Hw Hi. apply Z.mod_pow2_bits_low; lia.
Qed.

Lemma z_testbit_mod_pow2_high : forall z w i,
  0 <= w <= i ->
  Z.testbit (z mod Z.pow 2 w) i = false.
Proof.
  intros z w i [Hw Hi]. apply Z.mod_pow2_bits_high; lia.
Qed.

(** ========================================================================= *)
(** Section 2: Upstream [ov_cast] vs CompCert [Int] & [Cop.sem_cast] (LE/BE)  *)
(** ========================================================================= *)

Lemma cword_cast_int_zero_ext : forall le old_w new_w x p,
  0 < old_w <= 32 -> 0 < new_w <= 32 ->
  (0 <= p < new_w) ->
  cword_cast le old_w new_w false (cw_of_Z_endian le old_w (Int.unsigned x)) p =
  cw_of_Z_endian le new_w (Int.unsigned (Int.zero_ext (Z.min old_w new_w) x)) p.
Proof.
  intros le old_w new_w x p Ho Hn Hp.
  unfold cword_cast, cw_of_Z_endian, bit_pos.
  replace ((0 <=? p) && (p <? new_w)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  assert (Hrng : forall n k, 0 <= k < 32 ->
    Z.testbit (Int.unsigned (Int.zero_ext n x)) k = Int.testbit (Int.zero_ext n x) k)
    by (intros; reflexivity).
  destruct (Z.leb_spec new_w old_w) as [Hle | Hgt].
  - replace (Z.min old_w new_w) with new_w by lia.
    rewrite Hrng by (destruct le; lia).
    rewrite Int.bits_zero_ext by (change Int.zwordsize with 32; destruct le; lia).
    destruct (zlt _ new_w) as [_ | Hbad]; [| destruct le; lia].
    destruct le; [reflexivity | unfold Int.testbit; f_equal; f_equal; lia].
  - replace (Z.min old_w new_w) with old_w by lia.
    rewrite Hrng by (destruct le; lia).
    rewrite Int.bits_zero_ext by (change Int.zwordsize with 32; destruct le; lia).
    destruct le.
    + destruct (Z.ltb_spec p old_w), (zlt p old_w); try lia; reflexivity.
    + set (pad := new_w - old_w).
      destruct (Z.ltb_spec p pad), (zlt (new_w - 1 - p) old_w); try lia;
        reflexivity || (unfold Int.testbit; f_equal; f_equal; lia).
Qed.

Theorem bridge_ov_cast_unsigned_sound : forall le old_w new_w m x,
  0 < old_w <= 32 -> 0 < new_w <= 32 ->
  wf_offsetmap m -> om_size m = old_w ->
  gamma_offsm_val le old_w (O m) (cw_of_Z_endian le old_w (Int.unsigned x)) ->
  gamma_offsm_val le new_w (ov_cast le old_w new_w false m)
    (cw_of_Z_endian le new_w (Int.unsigned (Int.zero_ext (Z.min old_w new_w) x))).
Proof.
  intros le old_w new_w m x Ho Hn Hwf Hsz Hg.
  pose proof (ov_cast_sound le old_w new_w false m (cw_of_Z_endian le old_w (Int.unsigned x))
                Hwf ltac:(lia) ltac:(lia) Hsz Hg) as Hc.
  eapply gamma_offsm_val_ext; [| exact Hc].
  intros p Hp. apply cword_cast_int_zero_ext; assumption.
Qed.

Lemma cword_cast_int_sign_ext : forall le old_w new_w x p,
  0 < old_w <= 32 -> old_w <= new_w <= 32 ->
  0 <= p < new_w ->
  cword_cast le old_w new_w true (cw_of_Z_endian le old_w (Int.unsigned x)) p =
  cw_of_Z_endian le new_w (Int.unsigned (Int.sign_ext old_w x)) p.
Proof.
  intros le old_w new_w x p Ho Hn Hp.
  unfold cword_cast, cw_of_Z_endian, bit_pos.
  replace ((0 <=? p) && (p <? new_w)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  assert (Hrng32 : forall k, 0 <= k < 32 -> Z.testbit (Int.unsigned (Int.sign_ext old_w x)) k = Int.testbit (Int.sign_ext old_w x) k)
    by (intros; reflexivity).
  destruct (Z.leb_spec new_w old_w) as [Hle | Hgt].
  - assert (Heq : new_w = old_w) by lia. subst new_w.
    assert (Hpos : 0 <= (if le then p else old_w - 1 - p) < 32) by (destruct le; lia).
    rewrite Hrng32 by (destruct le; lia).
    rewrite Int.bits_sign_ext by (change Int.zwordsize with 32; destruct le; lia).
    destruct (zlt _ old_w) as [_ | Hbad]; [| destruct le; lia].
    destruct le; reflexivity || (unfold Int.testbit; f_equal; f_equal; lia).
  - destruct le.
    + rewrite Hrng32 by lia.
      rewrite Int.bits_sign_ext by (change Int.zwordsize with 32; lia).
      destruct (Z.ltb_spec p old_w) as [Hlt | Hge], (zlt p old_w) as [Hlt' | Hge']; try lia; reflexivity.
    + set (pad := new_w - old_w).
      rewrite Hrng32 by lia.
      rewrite Int.bits_sign_ext by (change Int.zwordsize with 32; lia).
      destruct (Z.ltb_spec p pad) as [Hplt | Hpge], (zlt (new_w - 1 - p) old_w) as [Hlt' | Hge']; try lia;
        unfold Int.testbit; f_equal; f_equal; lia.
Qed.

Theorem bridge_ov_cast_signed_widen_sound : forall le old_w new_w m x,
  0 < old_w <= 32 -> old_w <= new_w <= 32 ->
  wf_offsetmap m -> om_size m = old_w ->
  gamma_offsm_val le old_w (O m) (cw_of_Z_endian le old_w (Int.unsigned x)) ->
  gamma_offsm_val le new_w (ov_cast le old_w new_w true m)
    (cw_of_Z_endian le new_w (Int.unsigned (Int.sign_ext old_w x))).
Proof.
  intros le old_w new_w m x Ho Hn Hwf Hsz Hg.
  pose proof (ov_cast_sound le old_w new_w true m (cw_of_Z_endian le old_w (Int.unsigned x))
                Hwf ltac:(lia) ltac:(lia) Hsz Hg) as Hc.
  eapply gamma_offsm_val_ext; [| exact Hc].
  intros p Hp. apply cword_cast_int_sign_ext; assumption.
Qed.

Theorem bridge_sem_cast_i8_i32_unsigned : forall le m x v',
  wf_offsetmap m -> om_size m = 8 ->
  gamma_offsm_val le 8 (O m) (cw_of_Z_endian le 8 (Int.unsigned (Int.zero_ext 8 x))) ->
  Cop.sem_cast (Vint (Int.zero_ext 8 x)) (Tint I8 Unsigned noattr) (Tint I32 Unsigned noattr) Mem.empty = Some (Vint v') ->
  gamma_offsm_val le 32 (ov_cast le 8 32 false m) (cw_of_Z_endian le 32 (Int.unsigned v')).
Proof.
  intros le m x v' Hwf Hsz Hg Hcast.
  simpl in Hcast. inversion Hcast; subst v'.
  pose proof (bridge_ov_cast_unsigned_sound le 8 32 m (Int.zero_ext 8 x)
                ltac:(lia) ltac:(lia) Hwf Hsz Hg) as Hres.
  replace (Z.min 8 32) with 8 in Hres by lia.
  rewrite Int.zero_ext_idem in Hres by (change Int.zwordsize with 32; lia).
  exact Hres.
Qed.

(** ========================================================================= *)
(** Section 3: Bitwise ops & shifts vs CompCert [Int] (LE & BE)               *)
(** ========================================================================= *)

Theorem bridge_ov_bnot_int32_sound : forall le m x,
  wf_offsetmap m -> om_size m = 32 ->
  gamma_offsm_val le 32 (O m) (cw_of_Z_endian le 32 (Int.unsigned x)) ->
  gamma_offsm_val le 32 (ov_forward_unop BwBNot (O m))
    (cw_of_Z_endian le 32 (Int.unsigned (Int.not x))).
Proof.
  intros le m x Hwf Hsz Hg.
  pose proof (ov_forward_unop_sound le 32 m (cw_of_Z_endian le 32 (Int.unsigned x))
                ltac:(split; [lia | split; assumption]) Hg) as Hu.
  eapply gamma_offsm_val_ext; [| exact Hu].
  intros p Hp. unfold cword_bnot, cw_of_Z_endian, bit_pos.
  assert (Hb : 0 <= (if le then p else 32 - 1 - p) < 32) by (destruct le; lia).
  change (Z.testbit (Int.unsigned (Int.not x)) (if le then p else 32 - 1 - p))
    with (Int.testbit (Int.not x) (if le then p else 32 - 1 - p)).
  rewrite Int.bits_not by (change Int.zwordsize with 32; exact Hb).
  reflexivity.
Qed.

Theorem bridge_ov_bitwise_int32_sound : forall le op m1 m2 x1 x2,
  (op = BwBAnd \/ op = BwBOr \/ op = BwBXor) ->
  wf_offsetmap m1 -> om_size m1 = 32 ->
  wf_offsetmap m2 -> om_size m2 = 32 ->
  gamma_offsm_val le 32 (O m1) (cw_of_Z_endian le 32 (Int.unsigned x1)) ->
  gamma_offsm_val le 32 (O m2) (cw_of_Z_endian le 32 (Int.unsigned x2)) ->
  gamma_offsm_val le 32 (ov_forward_binop le op (O m1) (O m2))
    (cw_of_Z_endian le 32 (Int.unsigned
       (match op with BwBAnd => Int.and x1 x2 | BwBOr => Int.or x1 x2 | _ => Int.xor x1 x2 end))).
Proof.
  intros le op m1 m2 x1 x2 Hop Hw1 Hz1 Hw2 Hz2 Hg1 Hg2.
  pose proof (ov_forward_binop_sound le 32 op (O m1) (O m2)
                (cw_of_Z_endian le 32 (Int.unsigned x1))
                (cw_of_Z_endian le 32 (Int.unsigned x2))
                ltac:(split; [lia | split; assumption])
                ltac:(split; [lia | split; assumption])
                Hop Hg1 Hg2) as Hb.
  eapply gamma_offsm_val_ext; [| exact Hb].
  intros p Hp. unfold cw_of_Z_endian, bit_pos, cword_band, cword_bor, cword_bxor, cbit_band, cbit_bor, cbit_bxor.
  assert (Hpos : 0 <= (if le then p else 32 - 1 - p) < 32) by (destruct le; lia).
  destruct Hop as [-> | [-> | ->]].
  - change (Z.testbit (Int.unsigned (Int.and x1 x2)) _)
      with (Int.testbit (Int.and x1 x2) (if le then p else 32 - 1 - p)).
    rewrite Int.bits_and by (change Int.zwordsize with 32; exact Hpos).
    unfold Int.testbit.
    destruct (Z.testbit (Int.unsigned x1) (if le then p else 32 - 1 - p));
      destruct (Z.testbit (Int.unsigned x2) (if le then p else 32 - 1 - p)); reflexivity.
  - change (Z.testbit (Int.unsigned (Int.or x1 x2)) _)
      with (Int.testbit (Int.or x1 x2) (if le then p else 32 - 1 - p)).
    rewrite Int.bits_or by (change Int.zwordsize with 32; exact Hpos).
    unfold Int.testbit.
    destruct (Z.testbit (Int.unsigned x1) (if le then p else 32 - 1 - p));
      destruct (Z.testbit (Int.unsigned x2) (if le then p else 32 - 1 - p)); reflexivity.
  - change (Z.testbit (Int.unsigned (Int.xor x1 x2)) _)
      with (Int.testbit (Int.xor x1 x2) (if le then p else 32 - 1 - p)).
    rewrite Int.bits_xor by (change Int.zwordsize with 32; exact Hpos).
    unfold Int.testbit.
    destruct (Z.testbit (Int.unsigned x1) (if le then p else 32 - 1 - p));
      destruct (Z.testbit (Int.unsigned x2) (if le then p else 32 - 1 - p)); reflexivity.
Qed.

Theorem bridge_ov_shift_int32_sound : forall le sg m dir x sh,
  wf_offsetmap m -> om_size m = 32 ->
  0 <= Int.unsigned sh < 32 ->
  gamma_offsm_val le 32 (O m) (cw_of_Z_endian le 32 (Int.unsigned x)) ->
  gamma_offsm_val le 32 (O (ov_shift le 32 sg m dir (Int.unsigned sh)))
    (cw_of_Z_endian le 32 (Int.unsigned
       (match dir, sg with
        | SLeft, _ => Int.shl x sh
        | SRight, false => Int.shru x sh
        | SRight, true => Int.shr x sh
        end))).
Proof.
  intros le sg m dir x sh Hw Hz Hsh Hg.
  pose proof (ov_shift_sound le 32 sg m dir (Int.unsigned sh) (cw_of_Z_endian le 32 (Int.unsigned x))
                Hw ltac:(lia) Hz Hsh Hg) as Hs.
  eapply gamma_offsm_val_ext; [| exact Hs].
  intros p Hp. unfold cword_shift, cw_of_Z_endian, bit_pos.
  replace ((0 <=? p) && (p <? 32)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  assert (Hpos : 0 <= (if le then p else 32 - 1 - p) < 32) by (destruct le; lia).
  destruct dir, sg.
  - change (Z.testbit (Int.unsigned (Int.shl x sh)) _)
      with (Int.testbit (Int.shl x sh) (if le then p else 32 - 1 - p)).
    rewrite Int.bits_shl by (change Int.zwordsize with 32; exact Hpos).
    destruct le;
      [destruct (Z.ltb_spec p (Int.unsigned sh)), (zlt p (Int.unsigned sh)); try lia; reflexivity
      | destruct (Z.ltb_spec p (32 - Int.unsigned sh)), (zlt (32 - 1 - p) (Int.unsigned sh));
        try lia; (reflexivity || (unfold Int.testbit; f_equal; f_equal; lia))].
  - change (Z.testbit (Int.unsigned (Int.shl x sh)) _)
      with (Int.testbit (Int.shl x sh) (if le then p else 32 - 1 - p)).
    rewrite Int.bits_shl by (change Int.zwordsize with 32; exact Hpos).
    destruct le;
      [destruct (Z.ltb_spec p (Int.unsigned sh)), (zlt p (Int.unsigned sh)); try lia; reflexivity
      | destruct (Z.ltb_spec p (32 - Int.unsigned sh)), (zlt (32 - 1 - p) (Int.unsigned sh));
        try lia; (reflexivity || (unfold Int.testbit; f_equal; f_equal; lia))].
  - change (Z.testbit (Int.unsigned (Int.shr x sh)) _)
      with (Int.testbit (Int.shr x sh) (if le then p else 32 - 1 - p)).
    rewrite Int.bits_shr by (change Int.zwordsize with 32; exact Hpos).
    change Int.zwordsize with 32.
    destruct le.
    + destruct (Z.ltb_spec p (32 - Int.unsigned sh)), (zlt (p + Int.unsigned sh) 32); try lia;
        (reflexivity || (unfold Int.testbit; f_equal; f_equal; lia)).
    + destruct (Z.ltb_spec p (Int.unsigned sh)), (zlt (32 - 1 - p + Int.unsigned sh) 32); try lia;
        (reflexivity || (unfold Int.testbit; f_equal; f_equal; lia)).
  - change (Z.testbit (Int.unsigned (Int.shru x sh)) _)
      with (Int.testbit (Int.shru x sh) (if le then p else 32 - 1 - p)).
    rewrite Int.bits_shru by (change Int.zwordsize with 32; exact Hpos).
    change Int.zwordsize with 32.
    destruct le.
    + destruct (Z.ltb_spec p (32 - Int.unsigned sh)), (zlt (p + Int.unsigned sh) 32); try lia; reflexivity.
    + destruct (Z.ltb_spec p (Int.unsigned sh)), (zlt (32 - 1 - p + Int.unsigned sh) 32); try lia;
        (reflexivity || (unfold Int.testbit; f_equal; f_equal; lia)).
Qed.

(** ========================================================================= *)
(** Section 4: IEEE-754 Float32/64 bit-punning (+0.0, -0.0, NaN)              *)
(** ========================================================================= *)

Theorem bridge_float32_bits_sound : forall le (f : float32),
  gamma_offsm_val le 32
    (ov_float32_bits_to_offsm (Int.unsigned (Float32.to_bits f)))
    (cw_of_Z_endian le 32 (Int.unsigned (Float32.to_bits f))).
Proof.
  intros le f. unfold ov_float32_bits_to_offsm.
  pose proof (Int.unsigned_range (Float32.to_bits f)) as Hrng.
  change Int.modulus with (Z.pow 2 32) in Hrng.
  replace (IvalSpec.z_cast 32 false (Int.unsigned (Float32.to_bits f)))
    with (Int.unsigned (Float32.to_bits f))
    by (unfold IvalSpec.z_cast; symmetry; apply Z.mod_small; lia).
  unfold gamma_offsm_val.
  apply ov_inject_sound; [apply vou_singleton_wf | lia |].
  apply mk_v_int_gamma_v; [apply wf_ival_in_singleton |].
  exists (Int.unsigned (Float32.to_bits f)). split; [apply gamma_ival_in_singleton; reflexivity |].
  intros p Hp. unfold cw_of_Z_endian.
  replace ((0 <=? p) && (p <? 32)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity.
Qed.

Theorem bridge_float64_bits_sound : forall le (f : float),
  gamma_offsm_val le 64
    (ov_float64_bits_to_offsm (Int64.unsigned (Float.to_bits f)))
    (cw_of_Z_endian le 64 (Int64.unsigned (Float.to_bits f))).
Proof.
  intros le f. unfold ov_float64_bits_to_offsm.
  pose proof (Int64.unsigned_range (Float.to_bits f)) as Hrng.
  change Int64.modulus with (Z.pow 2 64) in Hrng.
  replace (IvalSpec.z_cast 64 false (Int64.unsigned (Float.to_bits f)))
    with (Int64.unsigned (Float.to_bits f))
    by (unfold IvalSpec.z_cast; symmetry; apply Z.mod_small; lia).
  unfold gamma_offsm_val.
  apply ov_inject_sound; [apply vou_singleton_wf | lia |].
  apply mk_v_int_gamma_v; [apply wf_ival_in_singleton |].
  exists (Int64.unsigned (Float.to_bits f)). split; [apply gamma_ival_in_singleton; reflexivity |].
  intros p Hp. unfold cw_of_Z_endian.
  replace ((0 <=? p) && (p <? 64)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity.
Qed.

Theorem bridge_float32_neg_zero_distinguished :
  Int.unsigned (Float32.to_bits Float32.zero) = 0 /\
  Int.unsigned (Float32.to_bits (Float32.neg Float32.zero)) = Z.pow 2 31 /\
  ov_float32_bits_to_offsm (Int.unsigned (Float32.to_bits Float32.zero)) <>
  ov_float32_bits_to_offsm (Int.unsigned (Float32.to_bits (Float32.neg Float32.zero))).
Proof.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  intro H. vm_compute in H. discriminate.
Qed.

Theorem bridge_float64_neg_zero_distinguished :
  Int64.unsigned (Float.to_bits Float.zero) = 0 /\
  Int64.unsigned (Float.to_bits (Float.neg Float.zero)) = Z.pow 2 63 /\
  ov_float64_bits_to_offsm (Int64.unsigned (Float.to_bits Float.zero)) <>
  ov_float64_bits_to_offsm (Int64.unsigned (Float.to_bits (Float.neg Float.zero))).
Proof.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  intro H. vm_compute in H. discriminate.
Qed.

Theorem bridge_float32_qnan_bits_sound : forall le,
  gamma_offsm_val le 32
    (ov_float32_bits_to_offsm (Int.unsigned (Float32.to_bits (Float32.of_bits (Int.repr 2143289344)))))
    (cw_of_Z_endian le 32 2143289344).
Proof.
  intros le.
  replace (Int.unsigned (Float32.to_bits (Float32.of_bits (Int.repr 2143289344)))) with 2143289344.
  - pose proof (bridge_float32_bits_sound le (Float32.of_bits (Int.repr 2143289344))) as H.
    replace (Int.unsigned (Float32.to_bits (Float32.of_bits (Int.repr 2143289344)))) with 2143289344 in H;
      [exact H | vm_compute; reflexivity].
  - vm_compute; reflexivity.
Qed.

(** ========================================================================= *)
(** Section 5: CompCert [Mem.store] / [Mem.load] union/type-punning (LE & BE) *)
(** ========================================================================= *)

Theorem bridge_mem_store_bw_sound :
  forall env exact st dst src cs M M' b ofs chunk i,
    (chunk = Mbool \/ chunk = Mint8signed \/ chunk = Mint8unsigned \/
     chunk = Mint16signed \/ chunk = Mint16unsigned \/ chunk = Mint32) ->
    wf_env env -> wf_bw_state env st -> wf_loc dst -> wf_offsetmap src ->
    om_size src = size_chunk_bits chunk ->
    gamma_bw_state env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
    0 < b -> cs_live cs b = true ->
    gamma_loc dst b (8 * ofs) -> loc_size dst = SValue (size_chunk_bits chunk) ->
    gamma_offsm_val cc_le (size_chunk_bits chunk) (O src)
      (cw_of_Z_endian cc_le (size_chunk_bits chunk) (Int.unsigned i)) ->
    Mem.store chunk M (Z.to_pos b) ofs (Vint i) = Some M' ->
    let cs' := cs_write cs b (8 * ofs) (size_chunk_bits chunk)
                 (cw_of_Z_endian cc_le (size_chunk_bits chunk) (Int.unsigned i)) in
    LmapModel.cs_agree_except cs cs' b /\
    match_cstate M' cs' /\ match_env env M' cs' /\
    gamma_bw_state env cc_le (bw_store env cc_le exact dst (O src) st) cs'.
Proof.
  intros env exact st dst src cs M M' b ofs chunk i Hchunk
    He Hw Hwl Hws Hsz Hg Hm Hme Hb Hl Hgl Hszd Hgv Hst cs'.
  destruct (store_write_facts _ _ _ _ _ _ Hst) as (Hperm & Hval & Hpm & Hcont).
  rewrite (encode_val_int_chunk chunk i Hchunk) in Hcont.
  rewrite size_chunk_conv in Hperm.
  assert (Hpos : (0 < size_chunk_nat chunk)%nat)
    by (destruct (size_chunk_nat_pos chunk) as [k Hk]; lia).
  assert (Hva : valid_access (env_validity env b) (8 * ofs) (size_chunk_bits chunk)).
  { rewrite size_chunk_bits_nat.
    apply (range_perm_valid_access env M cs b ofs (Z.of_nat (size_chunk_nat chunk)) Hme Hb Hl ltac:(lia)).
    apply range_perm_w_r. exact Hperm. }
  split.
  - intros b' Hne. unfold cs', cs_write, cs_set_mem; simpl.
    split; [reflexivity |]. intros p. destruct (Z.eqb_spec b' b); [contradiction | reflexivity].
  - split.
    + unfold cs', cs_write. rewrite size_chunk_bits_nat.
      apply (match_setN cc_le M M' cs b ofs _ _ Hm Hb Hval Hcont).
      intros p. rewrite mem_of_contents_setN_encode_int. unfold mem_write_slice.
      rewrite (proj2 Hm b Hb p). reflexivity.
    + split.
      * intros b' Hb' Hl' q. unfold cs', cs_write, cs_set_mem in Hl'; simpl in Hl'.
        specialize (Hme b' Hb' Hl' q). rewrite !Hpm. exact Hme.
      * unfold cs', cs_write.
        eapply (bw_store_sound env cc_le exact dst (size_chunk_bits chunk) (O src) st cs
                  (mem_write_slice (cs_mem cs b) (8 * ofs) (size_chunk_bits chunk)
                     (cw_of_Z_endian cc_le (size_chunk_bits chunk) (Int.unsigned i)))
                  b (8 * ofs) (cw_of_Z_endian cc_le (size_chunk_bits chunk) (Int.unsigned i))
                  He Hw Hwl (size_chunk_bits_pos chunk)
                  ltac:(split; [apply size_chunk_bits_pos | split; assumption])
                  Hg Hgl Hl Hgv);
          rewrite Hszd; simpl;
          [right; split; [reflexivity | exact Hva]
          | replace (size_chunk_bits chunk <=? 0) with false
              by (symmetry; apply Z.leb_gt; apply size_chunk_bits_pos); reflexivity].
Qed.

Theorem bridge_mem_store_le_be_union_sound : forall le n ofs x c p,
  0 <= p < 8 * Z.of_nat n ->
  mem_of_contents le (Mem.setN (inj_bytes (encode_int_le le n x)) ofs c) (8 * ofs + p) =
  cw_of_Z_endian le (8 * Z.of_nat n) x p.
Proof.
  intros le n ofs x c p Hp.
  rewrite mem_of_contents_setN_encode_int.
  unfold mem_write_slice.
  replace ((8 * ofs <=? 8 * ofs + p) && (8 * ofs + p <? 8 * ofs + 8 * Z.of_nat n)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  unfold cword_of_Z, cw_of_Z_endian. f_equal. f_equal. f_equal. lia.
Qed.

Theorem bridge_bw_find_loc_load_le_be : forall env le st loc cs c b ofs chunk bl,
  (chunk = Mbool \/ chunk = Mint8signed \/ chunk = Mint8unsigned \/
   chunk = Mint16signed \/ chunk = Mint16unsigned \/ chunk = Mint32 \/ chunk = Mint64) ->
  wf_env env -> wf_bw_state env st -> wf_loc loc ->
  loc_size loc = SValue (size_chunk_bits chunk) ->
  gamma_bw_state env le st cs ->
  0 < b -> cs_live cs b = true ->
  gamma_loc loc b (8 * ofs) ->
  valid_access (env_validity env b) (8 * ofs) (size_chunk_bits chunk) ->
  (forall p, cs_mem cs b p = mem_of_contents le c p) ->
  proj_bytes (Mem.getN (size_chunk_nat chunk) ofs c) = Some bl ->
  gamma_offsm_val le (size_chunk_bits chunk) (bw_find_loc env le st loc)
    (cw_of_Z_endian le (size_chunk_bits chunk) (decode_int_le le bl)).
Proof.
  intros env le st loc cs c b ofs chunk bl _ He Hw Hwl Hsz Hg Hb Hl Hgl Hva Hmem Hproj.
  pose proof (bw_find_loc_sound env le st loc (size_chunk_bits chunk) cs b (8 * ofs)
                He Hw Hwl Hsz (size_chunk_bits_pos chunk) Hg Hgl Hl Hva) as Hfl.
  pose proof (mem_of_contents_getN_decode_int le (size_chunk_nat chunk) ofs c bl Hproj) as Hget.
  rewrite <- size_chunk_conv in Hget. unfold size_chunk_bits in *.
  eapply gamma_offsm_val_ext; [| exact Hfl].
  intros p Hp. cbv beta. rewrite Hmem.
  change (mem_of_contents le c (8 * ofs + p))
    with (mem_read_slice (mem_of_contents le c) (8 * ofs) p).
  rewrite Hget by exact Hp. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 6: Clight Bigstep Fragment ([ClightBigstep.exec_stmt])            *)
(** ========================================================================= *)

Theorem bridge_clight_bitwise_and_assign_sound :
  forall fe (ge : Clight.genv) e le_env M M' t le_env'
         env exact st dst xid vid m1 m2 vx mask,
    let ty := Tint I32 Unsigned noattr in
    let stmt := Sassign (Evar vid ty) (Ebinop Oand (Etempvar xid ty) (Econst_int mask ty) ty) in
    exec_stmt fe ge e le_env M stmt t le_env' M' Out_normal ->
    forall cs b ofs,
      e ! vid = Some (Z.to_pos b, ty) ->
      le_env ! xid = Some (Vint vx) ->
      wf_env env -> wf_bw_state env st -> wf_loc dst ->
      wf_offsetmap m1 -> om_size m1 = 32 ->
      wf_offsetmap m2 -> om_size m2 = 32 ->
      gamma_offsm_val cc_le 32 (O m1) (cw_of_Z_endian cc_le 32 (Int.unsigned vx)) ->
      gamma_offsm_val cc_le 32 (O m2) (cw_of_Z_endian cc_le 32 (Int.unsigned mask)) ->
      gamma_bw_state env cc_le st cs -> match_cstate M cs -> match_env env M cs ->
      0 < b -> cs_live cs b = true ->
      gamma_loc dst b (8 * ofs) -> loc_size dst = SValue 32 ->
      ofs = 0 ->
      match ov_forward_binop cc_le BwBAnd (O m1) (O m2) with
      | Top => True
      | O om_res =>
          exists cs',
            match_cstate M' cs' /\ match_env env M' cs' /\
            gamma_bw_state env cc_le (bw_assign env cc_le exact dst (O om_res) st) cs'
      end.
Proof.
  intros fe ge e le_env M M' t le_env' env exact st dst xid vid m1 m2 vx mask
         ty stmt Hex cs b ofs Hev Hlx He Hw Hwl Hm1 Hz1 Hm2 Hz2 Hg1 Hg2 Hg Hm Hme Hb Hl Hgl Hszd Hofs.
  subst ofs.
  inversion Hex as [ | e0 le0 m0 a1 a2 loc0 ofs0 bf0 v20 v0 m'0 Hlv Hrhs Hcast Hassign
                     | | | | | | | | | | | | | | ]; subst.
  inversion Hlv; subst; try congruence.
  assert (Hloc_eq : loc0 = Z.to_pos b) by congruence; subst loc0.
  inversion Hrhs; subst; try solve [match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end].
  match goal with
  | H1 : eval_expr _ _ _ _ (Etempvar xid _) ?vx0,
    H2 : eval_expr _ _ _ _ (Econst_int mask _) _ |- _ =>
      inversion H1; subst; try solve [match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end];
      assert (Hvx0 : vx0 = Vint vx) by congruence; subst vx0;
      inversion H2; subst; try solve [match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion H end]
  end.
  match goal with
  | Hb : Cop.sem_binary_operation _ Oand _ _ _ _ _ = Some _ |- _ =>
      unfold Cop.sem_binary_operation, Cop.sem_and, Cop.sem_binarith,
             Cop.binarith_type, Cop.classify_binarith, Cop.classify_cast, Cop.sem_cast in Hb, Hcast;
      cbn in Hb; inversion Hb; subst; cbn in Hcast; inversion Hcast; subst
  end.
  inversion Hassign; subst;
    try solve [match goal with H : access_mode _ = _ |- _ => simpl in H; discriminate end].
  match goal with
  | Hchk : access_mode _ = By_value ?ch, Hst0 : Mem.storev ?ch _ _ _ = Some M' |- _ =>
      simpl in Hchk; inversion Hchk; subst ch; unfold Mem.storev in Hst0;
      cbn -[Mem.store Ptrofs.unsigned Int.and] in Hst0;
      destruct (zle (Ptrofs.unsigned Ptrofs.zero + 4) Ptrofs.modulus); [| discriminate]
  end.
  pose proof (bridge_ov_bitwise_int32_sound cc_le BwBAnd m1 m2 vx mask
                ltac:(left; reflexivity) Hm1 Hz1 Hm2 Hz2 Hg1 Hg2) as Hbres.
  pose proof (ov_forward_binop_wf cc_le 32 BwBAnd (O m1) (O m2)
                ltac:(split; [lia | split; assumption])
                ltac:(split; [lia | split; assumption])) as Hbwf.
  destruct (ov_forward_binop cc_le BwBAnd (O m1) (O m2)) as [om_res |]; [| exact Logic.I].
  destruct Hbwf as (_ & Hwres & Hzres).
  destruct (bridge_mem_store_bw_sound env exact st dst om_res cs M M' b (Ptrofs.unsigned Ptrofs.zero) Mint32
              (Int.and vx mask) ltac:(right; right; right; right; right; reflexivity)
              He Hw Hwl Hwres Hzres Hg Hm Hme Hb Hl)
    as (_ & Hm' & Hme' & Hg').
  - rewrite Ptrofs.unsigned_zero. replace (8 * 0) with 0 by lia. exact Hgl.
  - exact Hszd.
  - exact Hbres.
  - match goal with H : Mem.store Mint32 _ _ _ _ = Some M' |- _ => exact H end.
  - eexists. split; [exact Hm' | split; [exact Hme' | exact Hg']].
Qed.
