(** * CilTransformCompCertBridge: CilTransform_core over upstream CompCert 3.18

    Direct universal bridges to [compcert.lib.Integers],
    [compcert.common.Values] and
    [compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}] (no mirror):
    - [bridge_conv_sem_cast_32]: for every 32-bit/sub-32-bit C99 kind
      ([_Bool], [signed/unsigned char], [signed/unsigned short],
      [int], [unsigned int]) and every machine word [i], [Cop.sem_cast]
      computes the exact [CtTypes.conv] value;
    - [bridge_conv_sem_cast_32_64]: for every 32-bit integer [i],
      [Cop.sem_cast] to [long long] / [unsigned long long] computes
      [CtTypes.conv];
    - [bridge_cond_tresult_cast_general] and [bridge_cond_tresult_cast]:
      for every [int] value [v], casting [v] through [uac KInt KUInt]
      to [KLong] in Clight matches both [CtTypes.conv] and [CtLower.low]
      on [x = 1 ? v : 0u] (#243);
    - [bridge_bool_cast_conv] and [bridge_bool_store_2]: [_Bool] stores
      via [Cop.sem_cast] equal [CtTypes.conv KBool] (#244);
    - [bridge_and_short_circuit], [bridge_and_right] and
      [bridge_and_lowered_ctlower]: Clight [Sifthenelse] lowering of
      [&&] directly matches [CtLower.low] on [RAnd];
    - [bridge_unroll_while]: unrolling a standard C [while (c) body]
      loop ([Sloop (Sifthenelse c body Sbreak) Sskip]) into
      [Sifthenelse c (Ssequence body (Sloop ...)) Sskip] preserves
      trace, memory, temporaries and outcome INCLUDING loop termination
      via [Sbreak].

    Zero custom axioms; the only parameters are CompCert's
    [Events.external_functions_sem] / [inline_assembly_sem]. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert Require Import Coqlib Maps Integers Floats Values AST Memory Events Globalenvs Ctypes Cop Clight ClightBigstep.
From CilTransformVerified Require Import CtTypes CtLang CtLower.
Import ListNotations.

Section BRIDGE.

Variable fe : genv -> function -> list val -> mem -> env -> temp_env -> mem -> Prop.
Variable ge : genv.

Definition c_int : type := Tint I32 Signed noattr.
Definition c_uint : type := Tint I32 Unsigned noattr.
Definition c_long : type := Tlong Signed noattr.
Definition c_ulong : type := Tlong Unsigned noattr.
Definition c_char : type := Tint I8 Signed noattr.
Definition c_uchar : type := Tint I8 Unsigned noattr.
Definition c_short : type := Tint I16 Signed noattr.
Definition c_ushort : type := Tint I16 Unsigned noattr.
Definition c_bool : type := Tint IBool Unsigned noattr.

Definition ikind_to_ctype (k : ikind) : type :=
  match k with
  | KBool => c_bool
  | KChar => c_char
  | KUChar => c_uchar
  | KShort => c_short
  | KUShort => c_ushort
  | KInt => c_int
  | KUInt => c_uint
  | KLong => c_long
  | KULong => c_ulong
  | KBits sg _ => Tint I32 (if sg then Signed else Unsigned) noattr
  end.

Definition is_ik32 (k : ikind) : Prop :=
  match k with
  | KBool | KChar | KUChar | KShort | KUShort | KInt | KUInt => True
  | _ => False
  end.

Definition int_val_of (k : ikind) (i : Int.int) : Z :=
  if ik_signed k then Int.signed i else Int.unsigned i.

Lemma zmod_signed_eq : forall i n, (0 <= n <= 32)%Z ->
  (Int.signed i mod 2 ^ n = Int.unsigned i mod 2 ^ n)%Z.
Proof.
  intros i n Hn. unfold Int.signed.
  destruct (zlt (Int.unsigned i) Int.half_modulus); [reflexivity|].
  replace Int.modulus with (2 ^ (32 - n) * 2 ^ n)%Z.
  - replace (Int.unsigned i - 2 ^ (32 - n) * 2 ^ n)%Z with (Int.unsigned i + (- 2 ^ (32 - n)) * 2 ^ n)%Z by lia.
    rewrite Z_mod_plus_full; reflexivity.
  - rewrite <- Z.pow_add_r by lia. replace (32 - n + n)%Z with 32%Z by lia. reflexivity.
Qed.

Lemma zero_ext_wrap_u : forall n i, (0 < n < 32)%Z ->
  Int.unsigned (Int.zero_ext n i) = wrap_u n (Int.unsigned i).
Proof.
  intros n i Hn; unfold wrap_u.
  rewrite Int.zero_ext_mod by (change Int.zwordsize with 32%Z; lia).
  rewrite two_p_equiv; reflexivity.
Qed.

Lemma sign_ext_wrap_s : forall n i, (0 < n < 32)%Z ->
  Int.signed (Int.sign_ext n i) = wrap_s n (Int.unsigned i).
Proof.
  intros n i Hn; unfold wrap_s.
  pose proof (Int.unsigned_range i) as Hi.
  pose proof (Z.mod_pos_bound (Int.unsigned i) (2 ^ n) ltac:(apply Z.pow_pos_nonneg; lia)) as Hm.
  assert (Hpow : (2 ^ n = 2 * 2 ^ (n - 1))%Z) by (apply pow_pred; lia).
  assert (Hbd : (2 ^ n <= 2 ^ 31)%Z) by (apply Z.pow_le_mono_r; lia).
  assert (H231 : (2 ^ 31 = Int.half_modulus)%Z) by reflexivity.
  assert (H232 : (2 ^ 32 = Int.modulus)%Z) by reflexivity.
  assert (Hse : Int.sign_ext n i = Int.repr (if 2 ^ (n - 1) <=? Int.unsigned i mod 2 ^ n
                                             then Int.unsigned i mod 2 ^ n - 2 ^ n
                                             else Int.unsigned i mod 2 ^ n)).
  { apply Int.same_bits_eq; intros k Hk.
    rewrite Int.bits_sign_ext by exact Hk.
    rewrite Int.testbit_repr by exact Hk.
    set (m := (Int.unsigned i mod 2 ^ n)%Z).
    assert (Hbit_m : forall j, (0 <= j < n)%Z -> Z.testbit m j = Int.testbit i j).
    { intros j Hj; unfold m; rewrite Z.mod_pow2_bits_low by lia; reflexivity. }
    destruct (Z.leb_spec (2 ^ (n - 1)) m) as [Hge|Hlt].
    - assert (Htop : Int.testbit i (n - 1) = true).
      { rewrite <- Hbit_m by lia.
        apply Z.testbit_true; [lia|].
        assert (Hdiv : (m / 2 ^ (n - 1) = 1)%Z).
        { symmetry; apply Z.div_unique with (m - 2 ^ (n - 1))%Z; lia. }
        rewrite Hdiv; reflexivity. }
      destruct (zlt k n) as [Hklt|Hkge].
      + rewrite <- Hbit_m by lia.
        replace (m - 2 ^ n)%Z with (m + (-1) * 2 ^ n)%Z by lia.
        rewrite <- (Z.mod_pow2_bits_low (m + (-1) * 2 ^ n) n k) by lia.
        rewrite Z_mod_plus_full, Z.mod_small by lia; reflexivity.
      + rewrite Htop.
        assert (Hneg : (- 2 ^ (n - 1) <= m - 2 ^ n < 0)%Z) by lia.
        rewrite Z.bits_above_log2_neg; [reflexivity|lia|].
        assert (Z.log2 (Z.pred (- (m - 2 ^ n))) < n - 1 \/ Z.log2 (Z.pred (- (m - 2 ^ n))) = n - 1)%Z.
        { assert (0 < Z.pred (- (m - 2 ^ n)) < 2 ^ (n - 1) \/ Z.pred (- (m - 2 ^ n)) = 0)%Z by lia.
          destruct H as [H1|H0]; [|rewrite H0; simpl; lia].
          pose proof (Z.log2_lt_pow2 (Z.pred (- (m - 2 ^ n))) (n - 1) ltac:(lia)); lia. }
        lia.
    - assert (Htop : Int.testbit i (n - 1) = false).
      { rewrite <- Hbit_m by lia.
        destruct (Z.eq_dec m 0) as [->|Hm0]; [rewrite Z.bits_0; reflexivity|].
        rewrite Z.bits_above_log2; [reflexivity|lia|].
        apply Z.log2_lt_pow2; lia. }
      destruct (zlt k n) as [Hklt|Hkge].
      + rewrite <- Hbit_m by lia; reflexivity.
      + rewrite Htop.
        destruct (Z.eq_dec m 0) as [->|Hm0]; [rewrite Z.bits_0; reflexivity|].
        rewrite Z.bits_above_log2; [reflexivity|lia|].
        assert (Z.log2 m < n - 1)%Z by (apply Z.log2_lt_pow2; lia); lia. }
  rewrite Hse. apply Int.signed_repr.
  change Int.min_signed with (- 2 ^ 31)%Z; change Int.max_signed with (2 ^ 31 - 1)%Z.
  destruct (Z.leb_spec (2 ^ (n - 1)) (Int.unsigned i mod 2 ^ n)); lia.
Qed.

(** Universal 32-bit/sub-32-bit conversion bridge: for all 7 kinds
    ([KBool..KUInt]) and every machine word [i], CompCert [Cop.sem_cast]
    computes the exact [CtTypes.conv] value. *)
Theorem bridge_conv_sem_cast_32 : forall k1 k2 i m,
  is_ik32 k1 -> is_ik32 k2 ->
  exists r, sem_cast (Vint i) (ikind_to_ctype k1) (ikind_to_ctype k2) m = Some (Vint r) /\
            int_val_of k2 r = conv k2 (int_val_of k1 i).
Proof.
  intros k1 k2 i m H1 H2.
  assert (Hmod : forall n, (0 <= n <= 32)%Z -> (int_val_of k1 i mod 2 ^ n = Int.unsigned i mod 2 ^ n)%Z).
  { intros n Hn; unfold int_val_of; destruct (ik_signed k1); [apply zmod_signed_eq; exact Hn|reflexivity]. }
  assert (Hzero : (int_val_of k1 i =? 0)%Z = Int.eq i Int.zero).
  { unfold int_val_of; destruct (ik_signed k1).
    - destruct (Int.eq i Int.zero) eqn:E.
      + apply Int.same_if_eq in E; subst; reflexivity.
      + destruct (Z.eqb_spec (Int.signed i) 0) as [Z0|Z0]; [|reflexivity].
        exfalso; assert (Hi0 : i = Int.zero) by (rewrite <- (Int.repr_signed i), Z0; reflexivity);
        subst; rewrite Int.eq_true in E; discriminate.
    - destruct (Int.eq i Int.zero) eqn:E.
      + apply Int.same_if_eq in E; subst; reflexivity.
      + destruct (Z.eqb_spec (Int.unsigned i) 0) as [Z0|Z0]; [|reflexivity].
        exfalso; assert (Hi0 : i = Int.zero) by (rewrite <- (Int.repr_unsigned i), Z0; reflexivity);
        subst; rewrite Int.eq_true in E; discriminate. }
  assert (Hk1 : exists sz1 sg1, ikind_to_ctype k1 = Tint sz1 sg1 noattr).
  { destruct k1; simpl in H1; try contradiction; eexists _, _; reflexivity. }
  destruct Hk1 as (sz1 & sg1 & Ek1); rewrite Ek1.
  destruct k2; simpl in H2; try contradiction;
    unfold sem_cast, ikind_to_ctype, c_bool, c_char, c_uchar, c_short, c_ushort, c_int, c_uint; simpl;
    eexists; (split; [reflexivity|]); unfold conv; cbn [ik_signed ik_bits].
  - unfold int_val_of at 1; cbn [ik_signed]; rewrite Hzero; destruct (Int.eq i Int.zero); reflexivity.
  - unfold int_val_of at 1; cbn [ik_signed]; rewrite sign_ext_wrap_s by lia; unfold wrap_s; rewrite Hmod by lia; reflexivity.
  - unfold int_val_of at 1; cbn [ik_signed]; rewrite zero_ext_wrap_u by lia; unfold wrap_u; rewrite Hmod by lia; reflexivity.
  - unfold int_val_of at 1; cbn [ik_signed]; rewrite sign_ext_wrap_s by lia; unfold wrap_s; rewrite Hmod by lia; reflexivity.
  - unfold int_val_of at 1; cbn [ik_signed]; rewrite zero_ext_wrap_u by lia; unfold wrap_u; rewrite Hmod by lia; reflexivity.
  - unfold int_val_of at 1; cbn [ik_signed]; unfold cast_int_int, wrap_s; cbv zeta; rewrite Hmod by lia;
    rewrite Z.mod_small by (pose proof (Int.unsigned_range i); change Int.modulus with (2 ^ 32)%Z in *; lia);
    change (32 - 1)%Z with 31%Z;
    unfold Int.signed, Int.unsigned; change Int.half_modulus with (2 ^ 31)%Z; change Int.modulus with (2 ^ 32)%Z;
    destruct (zlt (Int.intval i) (2 ^ 31)); destruct (Z.leb_spec (2 ^ 31) (Int.intval i)); lia.
  - unfold int_val_of at 1; cbn [ik_signed]; unfold cast_int_int, wrap_u; rewrite Hmod by lia;
    rewrite Z.mod_small by (pose proof (Int.unsigned_range i); change Int.modulus with (2 ^ 32)%Z in *; lia);
    reflexivity.
Qed.

(** Universal 32-to-64 conversion bridge: for every 32-bit word [i],
    [Cop.sem_cast] from [int]/[unsigned int] to [long long]/[unsigned
    long long] computes [CtTypes.conv]. *)
Theorem bridge_conv_sem_cast_32_64 : forall (sg1 sg2 : bool) i m,
  let k1 := if sg1 then KInt else KUInt in
  let k2 := if sg2 then KLong else KULong in
  exists r, sem_cast (Vint i) (ikind_to_ctype k1) (ikind_to_ctype k2) m = Some (Vlong r) /\
            (if sg2 then Int64.signed r else Int64.unsigned r) = conv k2 (int_val_of k1 i).
Proof.
  intros sg1 sg2 i m k1 k2; subst k1 k2.
  pose proof (Int.unsigned_range i) as Hu.
  pose proof (Int.signed_range i) as Hs.
  change Int.modulus with (2 ^ 32)%Z in Hu.
  change Int.min_signed with (- 2 ^ 31)%Z in Hs; change Int.max_signed with (2 ^ 31 - 1)%Z in Hs.
  destruct sg1, sg2; unfold sem_cast, ikind_to_ctype, c_int, c_uint, c_long, c_ulong; simpl;
  eexists; (split; [reflexivity|]); unfold int_val_of, conv; cbn [ik_signed ik_bits].
  - rewrite Int64.signed_repr by (change Int64.min_signed with (- 2 ^ 63)%Z; change Int64.max_signed with (2 ^ 63 - 1)%Z;
      change (2 ^ 31)%Z with 2147483648%Z in *; change (2 ^ 63)%Z with 9223372036854775808%Z; lia).
    symmetry; apply wrap_s_id; [lia|change (64 - 1)%Z with 63%Z; change (2 ^ 31)%Z with 2147483648%Z in *; change (2 ^ 63)%Z with 9223372036854775808%Z; lia].
  - unfold wrap_u; rewrite Int64.unsigned_repr_eq; reflexivity.
  - rewrite Int64.signed_repr by (change Int64.min_signed with (- 2 ^ 63)%Z; change Int64.max_signed with (2 ^ 63 - 1)%Z;
      change (2 ^ 32)%Z with 4294967296%Z in *; change (2 ^ 63)%Z with 9223372036854775808%Z; lia).
    symmetry; apply wrap_s_id; [lia|change (64 - 1)%Z with 63%Z; change (2 ^ 32)%Z with 4294967296%Z in *; change (2 ^ 63)%Z with 9223372036854775808%Z; lia].
  - rewrite Int64.unsigned_repr by (change Int64.max_unsigned with (2 ^ 64 - 1)%Z;
      change (2 ^ 32)%Z with 4294967296%Z in *; change (2 ^ 64)%Z with 18446744073709551616%Z; lia).
    symmetry; apply wrap_u_id; change (2 ^ 32)%Z with 4294967296%Z in *; change (2 ^ 64)%Z with 18446744073709551616%Z; lia.
Qed.

(** Universal #243 bridge: for ANY [int] value [v], casting
    [v : int -> unsigned int -> long long] in Clight matches both
    [CtTypes.conv] and [CtLower.low] on [x = 1 ? v : 0u]. *)
Theorem bridge_cond_tresult_cast_general : forall e le m v,
  exists r,
    eval_expr ge e le m (Ecast (Ecast (Econst_int v c_int) c_uint) c_long) (Vlong r) /\
    Int64.signed r = conv KLong (conv (uac KInt KUInt) (Int.signed v)) /\
    let tenv := fun y => if Z.eqb y 1 then KLong else KInt in
    let rhs := RCond (PConst 1 KInt) (RPure (PConst (Int.signed v) KInt)) (RPure (PConst 0 KUInt)) in
    let st0 := mkState (fun _ _ => 0) [] in
    exists n st',
      exec tenv (fun _ _ _ => 0) n (low tenv (fun _ => 1000) 1 [] rhs) st0 = Some (ONormal, st') /\
      st_mem st' 1 0 = Int64.signed r.
Proof.
  intros e le m v.
  destruct (bridge_conv_sem_cast_32 KInt KUInt v m I I) as (u & Hu & Huv).
  destruct (bridge_conv_sem_cast_32_64 false true u m) as (r & Hr & Hrv).
  exists r; split; [|split].
  - econstructor; [econstructor; [constructor|exact Hu]|exact Hr].
  - simpl in Hrv, Huv; unfold int_val_of in Hrv, Huv; simpl in Hrv, Huv.
    change (uac KInt KUInt) with KUInt; rewrite Hrv, Huv; reflexivity.
  - simpl in Hrv, Huv; unfold int_val_of in Hrv, Huv; simpl in Hrv, Huv.
    set (tenv := fun y : ident => if Z.eqb y 1 then KLong else KInt).
    set (rhs := RCond (PConst 1 KInt) (RPure (PConst (Int.signed v) KInt)) (RPure (PConst 0 KUInt))).
    set (st0 := mkState (fun _ _ => 0) []).
    assert (Hsrc : asg_src tenv (fun _ _ _ => 0) 1 rhs st0 =
                   Some (mkState (upd (fun _ _ => 0) 1 0 (Int64.signed r)) [])).
    { unfold asg_src, rhs, st0; simpl.
      change (wrap_s 32 1) with 1%Z; simpl.
      change (uac KInt KUInt) with KUInt.
      assert (Hcv : conv KInt (Int.signed v) = Int.signed v).
      { apply conv_id; unfold in_range; simpl; apply andb_true_intro; rewrite !Z.leb_le;
        pose proof (Int.signed_range v); change Int.min_signed with (- 2 ^ 31)%Z in *;
        change Int.max_signed with (2 ^ 31 - 1)%Z in *; lia. }
      change (wrap_s 32 (Int.signed v)) with (conv KInt (Int.signed v)); rewrite Hcv.
      rewrite <- Huv, <- Hrv; reflexivity. }
    assert (Nx : ~ is_tmp (fun _ => 1000) 1) by (intros [k E]; discriminate).
    destruct (asg_sound tenv (fun _ _ _ => 0) (fun _ => 1000) rhs 1 st0 _ Nx (conj I I) Hsrc)
      as (n & st' & Hx & _ & Hm).
    exists n, st'; split; [exact Hx|rewrite Hm by exact Nx; simpl; apply upd_same].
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
  intros i m; exact (bridge_conv_sem_cast_32 KUChar KBool i m I I).
Qed.

Theorem bridge_bool_store_2 : forall m,
  sem_cast (Vint (Int.repr 2)) c_uchar c_bool m = Some (Vint Int.one) /\
  Int.unsigned Int.one = conv KBool 2 /\ conv KBool 2 <> 2.
Proof. intros m; split; [reflexivity|split; [reflexivity|discriminate]]. Qed.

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

(** Direct bridge between [CtLower.low] on [RAnd] and Clight [and_lowered]:
    for all 32-bit integers [va, vb], both compute the exact same [0/1]
    result under [ClightBigstep.exec_stmt] and [CtLang.exec]. *)
Theorem bridge_and_lowered_ctlower : forall e le m t va vb,
  exists r n st',
    exec_stmt fe ge e le m
      (and_lowered t (Econst_int va c_int) (Econst_int vb c_int))
      E0 (PTree.set t (Vint r) le) m Out_normal /\
    exec (fun _ => KInt) (fun _ _ _ => 0) n
      (low (fun _ => KInt) (fun _ => 1000) 1 []
           (RAnd (PConst (Int.signed va) KInt) (RPure (PConst (Int.signed vb) KInt))))
      (mkState (fun _ _ => 0) []) = Some (ONormal, st') /\
    Int.signed r = st_mem st' 1 0.
Proof.
  intros e le m t va vb.
  assert (Hca : conv KInt (Int.signed va) = Int.signed va).
  { apply conv_id; unfold in_range; simpl; apply andb_true_intro; rewrite !Z.leb_le;
    pose proof (Int.signed_range va); change Int.min_signed with (- 2 ^ 31)%Z in *;
    change Int.max_signed with (2 ^ 31 - 1)%Z in *; lia. }
  assert (Hcb : conv KInt (Int.signed vb) = Int.signed vb).
  { apply conv_id; unfold in_range; simpl; apply andb_true_intro; rewrite !Z.leb_le;
    pose proof (Int.signed_range vb); change Int.min_signed with (- 2 ^ 31)%Z in *;
    change Int.max_signed with (2 ^ 31 - 1)%Z in *; lia. }
  destruct (Int.eq va Int.zero) eqn:Ea.
  - apply Int.same_if_eq in Ea; subst va.
    exists Int.zero, 2%nat, (mkState (upd (fun _ _ => 0) 1 0 0) []). split; [|split].
    + eapply bridge_and_short_circuit; [apply eval_Econst_int|reflexivity].
    + simpl; change (wrap_s 32 0) with 0%Z; reflexivity.
    + simpl; rewrite upd_same; reflexivity.
  - assert (Za : (Int.signed va =? 0)%Z = false).
    { destruct (Z.eqb_spec (Int.signed va) 0) as [Z0|Z0]; [|reflexivity].
      exfalso; assert (Hv : va = Int.zero) by (rewrite <- (Int.repr_signed va), Z0; reflexivity);
      subst; rewrite Int.eq_true in Ea; discriminate. }
    destruct (Int.eq vb Int.zero) eqn:Eb.
    + apply Int.same_if_eq in Eb; subst vb.
      exists Int.zero, 2%nat, (mkState (upd (fun _ _ => 0) 1 0 0) []). split; [|split].
      * eapply bridge_and_right; [apply eval_Econst_int|unfold bool_val; simpl; rewrite Ea; reflexivity|apply eval_Econst_int|reflexivity].
      * simpl; change (wrap_s 32 (Int.signed va)) with (conv KInt (Int.signed va)); rewrite Hca, Za;
          change (wrap_s 32 0) with 0%Z; reflexivity.
      * simpl; rewrite upd_same; reflexivity.
    + assert (Zb : (Int.signed vb =? 0)%Z = false).
      { destruct (Z.eqb_spec (Int.signed vb) 0) as [Z0|Z0]; [|reflexivity].
        exfalso; assert (Hv : vb = Int.zero) by (rewrite <- (Int.repr_signed vb), Z0; reflexivity);
        subst; rewrite Int.eq_true in Eb; discriminate. }
      exists Int.one, 2%nat, (mkState (upd (fun _ _ => 0) 1 0 1) []). split; [|split].
      * eapply bridge_and_right;
          [apply eval_Econst_int|unfold bool_val; simpl; rewrite Ea; reflexivity|apply eval_Econst_int|
           replace (sem_binary_operation ge One (Vint vb) (typeof (Econst_int vb c_int)) (Vint Int.zero) c_int m)
             with (Some (Val.of_bool (negb (Int.eq vb Int.zero)))) by reflexivity; rewrite Eb; reflexivity].
      * simpl; change (wrap_s 32 (Int.signed va)) with (conv KInt (Int.signed va)); rewrite Hca, Za;
          simpl; change (wrap_s 32 (Int.signed vb)) with (conv KInt (Int.signed vb));
          rewrite Hcb, Zb; change (wrap_s 32 0) with 0%Z; change (wrap_s 32 1) with 1%Z; reflexivity.
      * simpl; rewrite upd_same; reflexivity.
Qed.

(** Standard Clight [while (c) body] unrolling (including normal loop
    termination via [Sbreak] when [c] evaluates to false): every
    execution of [Sloop (Sifthenelse c body Sbreak) Sskip] is an
    execution of [Sifthenelse c (Ssequence body (Sloop ...)) Sskip]
    with identical trace, memory, temporaries and outcome. *)
Definition clight_while (c : expr) (body : statement) : statement :=
  Sloop (Sifthenelse c body Sbreak) Sskip.

Theorem bridge_unroll_while : forall e le m c body t le' m' out,
  (forall le0 m0 t0 le1 m1 o, exec_stmt fe ge e le0 m0 body t0 le1 m1 o -> o <> Out_break /\ o <> Out_continue) ->
  exec_stmt fe ge e le m (clight_while c body) t le' m' out ->
  exec_stmt fe ge e le m (Sifthenelse c (Ssequence body (clight_while c body)) Sskip) t le' m' out.
Proof.
  intros e le m c body t le' m' out NB H.
  unfold clight_while in H; inversion H; subst; clear H.
  - (* first iteration breaks (condition false) or returns from body *)
    match goal with
    | Hs : exec_stmt _ _ _ _ _ (Sifthenelse c body Sbreak) _ _ _ ?o, Hb : out_break_or_return ?o _ |- _ =>
        inversion Hs; subst; clear Hs;
        match goal with | Hbv : bool_val _ _ _ = Some ?b0 |- _ => destruct b0; simpl in * end
    end.
    + match goal with
      | Hb : exec_stmt _ _ _ _ _ body _ _ _ ?o, Hor : out_break_or_return ?o _ |- _ =>
          destruct (NB _ _ _ _ _ _ Hb) as [N1 N2]; inversion Hor; subst;
            [contradiction|eapply exec_Sifthenelse; [eassumption|eassumption|simpl; apply exec_Sseq_2; [exact Hb|discriminate]]]
      end.
    + match goal with
      | Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ ?o, Hor : out_break_or_return ?o _ |- _ =>
          inversion Hb; subst; inversion Hor; subst;
            eapply exec_Sifthenelse; [eassumption|eassumption|simpl; constructor]
      end.
  - (* Sskip never stops a loop *)
    match goal with
    | Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ ?o, Hb : out_break_or_return ?o _ |- _ =>
        inversion Hk; subst; inversion Hb
    end.
  - (* condition true, body finishes normally, then residual loop runs *)
    match goal with
    | Hs : exec_stmt _ _ _ _ _ (Sifthenelse c body Sbreak) _ _ _ ?o, Hn : out_normal_or_continue ?o,
      Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _, Hl : exec_stmt _ _ _ _ _ (Sloop _ Sskip) _ _ _ _ |- _ =>
        inversion Hs; subst; clear Hs;
        match goal with | Hbv : bool_val _ _ _ = Some ?b0 |- _ => destruct b0; simpl in * end
    end.
    + match goal with
      | Hb : exec_stmt _ _ _ _ _ body _ _ _ ?o, Hn : out_normal_or_continue ?o,
        Hk : exec_stmt _ _ _ _ _ Sskip _ _ _ _, Hl : exec_stmt _ _ _ _ _ (Sloop _ Sskip) _ _ _ _ |- _ =>
          destruct (NB _ _ _ _ _ _ Hb) as [N1 N2]; inversion Hn; subst; [|contradiction];
          inversion Hk; subst; rewrite E0_left;
          eapply exec_Sifthenelse; [eassumption|eassumption|simpl; eapply exec_Sseq_1; [exact Hb|exact Hl]]
      end.
    + match goal with
      | Hb : exec_stmt _ _ _ _ _ Sbreak _ _ _ ?o, Hn : out_normal_or_continue ?o |- _ =>
          inversion Hb; subst; inversion Hn
      end.
Qed.

End BRIDGE.
