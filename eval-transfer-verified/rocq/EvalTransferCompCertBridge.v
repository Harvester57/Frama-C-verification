(** * EvalTransferCompCertBridge: the concrete semantics of [EvalTransfer_core]
    against upstream CompCert 3.18.

    Every statement links a definition of [ValuationTypes] / [TransferStmt]
    to the corresponding upstream CompCert definition (zero manual mirror):
    - conversions ([wrap]) are [Int.signed (Int.repr _)] /
      [Int.unsigned (Int.repr _)] (through [IvalVerified]'s
      [IvalCompCertBridge]);
    - a defined signed addition and a defined signed division are
      [Int.add] / [Int.divs], comparisons are [Cop.sem_cmp]; additions,
      comparisons and casts to [unsigned char] are the values of the
      corresponding [Clight.eval_expr] judgments;
    - the case conversion of [switch] agrees with [Cop.sem_switch_arg] and
      with [Clight.select_switch_case] on the unsigned case labels;
    - the truncation of a bitfield store ([bf_trunc]) is the value
      [Cop.store_bitfield] returns ([bitfield_normalize]): storing [9] into
      a 3-bit unsigned field yields [1], the fact the equality domain
      ignores (issue #111);
    - a copy between partially overlapping objects has no
      [Clight.assign_loc] transition (the overlap alarm of [check_overlap]
      and [TransferStmt.overlap_alarm]);
    - [Clight.deref_loc] is deterministic: in Clight, volatile accesses are
      external calls ([__builtin_volatile_read]), so a memory read is a
      function of the memory, which is what the [Valuation] cache relies on
      for non-volatile expressions. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Integers Zbits.
From compcert.common Require Import AST Values Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From IvalVerified Require IvalSpec IvalCompCertBridge.
From EvalTransferVerified Require ValuationTypes TransferStmt.
Open Scope Z_scope.

Definition s32 : ValuationTypes.ikind := ValuationTypes.mk_ik 32 true.
Definition u32 : ValuationTypes.ikind := ValuationTypes.mk_ik 32 false.

Lemma min_signed_eq : Int.min_signed = - 2 ^ 31.
Proof. unfold Int.min_signed. rewrite IvalCompCertBridge.int_half_modulus_eq. reflexivity. Qed.

Lemma max_signed_eq : Int.max_signed = 2 ^ 31 - 1.
Proof. unfold Int.max_signed. rewrite IvalCompCertBridge.int_half_modulus_eq. reflexivity. Qed.

Lemma in_range_s32 : forall z,
  ValuationTypes.in_range s32 z -> Int.min_signed <= z <= Int.max_signed.
Proof.
  intros z H. unfold ValuationTypes.in_range, ValuationTypes.ik_min, ValuationTypes.ik_max in H.
  simpl in H. rewrite min_signed_eq, max_signed_eq. lia.
Qed.

(** ========================================================================= *)
(** Conversions                                                               *)
(** ========================================================================= *)

Theorem bridge_wrap_int_signed : forall z,
  ValuationTypes.wrap s32 z = Int.signed (Int.repr z).
Proof.
  intros z. rewrite IvalCompCertBridge.compcert_int_signed_repr_eq_z_cast. reflexivity.
Qed.

Theorem bridge_wrap_int_unsigned : forall z,
  ValuationTypes.wrap u32 z = Int.unsigned (Int.repr z).
Proof.
  intros z. rewrite IvalCompCertBridge.compcert_int_unsigned_repr_eq_z_cast. reflexivity.
Qed.

(** ========================================================================= *)
(** Arithmetic and comparisons                                                *)
(** ========================================================================= *)

Theorem bridge_signed_add : forall z1 z2 r,
  ValuationTypes.arith s32 (z1 + z2) = ValuationTypes.RVal r ->
  Int.add (Int.repr z1) (Int.repr z2) = Int.repr r /\ Int.signed (Int.repr r) = r.
Proof.
  intros z1 z2 r H. unfold ValuationTypes.arith in H. simpl in H.
  destruct (ValuationTypes.in_rangeb s32 (z1 + z2)) eqn:Hin; [| discriminate].
  inversion H; subst r. apply ValuationTypes.in_rangeb_spec in Hin.
  split.
  - unfold Int.add. apply Int.eqm_samerepr. apply Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr.
  - apply Int.signed_repr. apply in_range_s32; exact Hin.
Qed.

Theorem bridge_signed_div : forall z1 z2 r,
  ValuationTypes.in_range s32 z1 -> ValuationTypes.in_range s32 z2 ->
  ValuationTypes.sem_binop ValuationTypes.BDiv s32 z1 z2 = ValuationTypes.RVal r ->
  Int.divs (Int.repr z1) (Int.repr z2) = Int.repr r /\ z2 <> 0.
Proof.
  intros z1 z2 r H1 H2 H. simpl in H.
  destruct (Z.eqb_spec z2 0) as [-> | Hnz]; [discriminate |].
  unfold ValuationTypes.arith in H. simpl in H.
  destruct (ValuationTypes.in_rangeb s32 (Z.quot z1 z2)); [| discriminate].
  inversion H; subst r. split; [| exact Hnz].
  unfold Int.divs. rewrite !Int.signed_repr by (apply in_range_s32; assumption). reflexivity.
Qed.

Theorem bridge_cmp_lt : forall z1 z2 m,
  ValuationTypes.in_range s32 z1 -> ValuationTypes.in_range s32 z2 ->
  Cop.sem_cmp Clt (Vint (Int.repr z1)) (Tint I32 Signed noattr) (Vint (Int.repr z2)) (Tint I32 Signed noattr) m =
  Some (Val.of_bool (ValuationTypes.eval_relb IvalSpec.Lt z1 z2)).
Proof.
  intros z1 z2 m H1 H2. unfold Cop.sem_cmp, Cop.sem_binarith. simpl.
  assert (C : forall i, sem_cast (Vint i) (Tint I32 Signed noattr) (Tint I32 Signed noattr) m = Some (Vint i))
    by (intros; reflexivity).
  rewrite !C.
  unfold Int.lt. rewrite !Int.signed_repr by (apply in_range_s32; assumption).
  destruct (zlt z1 z2) as [Hl | Hl]; destruct (Z.ltb_spec z1 z2); try lia; reflexivity.
Qed.

Theorem bridge_cmp_eq : forall z1 z2 m,
  ValuationTypes.in_range s32 z1 -> ValuationTypes.in_range s32 z2 ->
  Cop.sem_cmp Ceq (Vint (Int.repr z1)) (Tint I32 Signed noattr) (Vint (Int.repr z2)) (Tint I32 Signed noattr) m =
  Some (Val.of_bool (ValuationTypes.eval_relb IvalSpec.Eq z1 z2)).
Proof.
  intros z1 z2 m H1 H2. unfold Cop.sem_cmp, Cop.sem_binarith. simpl.
  assert (C : forall i, sem_cast (Vint i) (Tint I32 Signed noattr) (Tint I32 Signed noattr) m = Some (Vint i))
    by (intros; reflexivity).
  rewrite !C.
  destruct (Z.eqb_spec z1 z2) as [-> | Hne]; [rewrite Int.eq_true; reflexivity |].
  rewrite Int.eq_false; [reflexivity |].
  intros He. apply Hne.
  rewrite <- (Int.signed_repr z1), <- (Int.signed_repr z2) by (apply in_range_s32; assumption).
  rewrite He. reflexivity.
Qed.

(** ========================================================================= *)
(** Clight expressions                                                        *)
(** ========================================================================= *)

Definition tint32 : type := Tint I32 Signed noattr.

Lemma sem_cast_int32 : forall i m, sem_cast (Vint i) tint32 tint32 m = Some (Vint i).
Proof. intros i m. reflexivity. Qed.

(** A defined signed addition of [EvalTransfer_core] is the value of the
    Clight expression [z1 + z2] on [int] constants. *)
Theorem bridge_clight_add : forall (ge : genv) e le m z1 z2 r,
  ValuationTypes.sem_binop ValuationTypes.BAdd s32 z1 z2 = ValuationTypes.RVal r ->
  Clight.eval_expr ge e le m
    (Ebinop Oadd (Econst_int (Int.repr z1) tint32) (Econst_int (Int.repr z2) tint32) tint32)
    (Vint (Int.repr r)).
Proof.
  intros ge e le m z1 z2 r H. simpl in H.
  destruct (bridge_signed_add z1 z2 r H) as [Hadd _]. rewrite <- Hadd.
  econstructor; [constructor | constructor |].
  simpl. unfold sem_add, sem_binarith. simpl. rewrite !sem_cast_int32. reflexivity.
Qed.

(** A comparison of [EvalTransfer_core] is the value of the Clight
    expression [z1 < z2] on [int] constants. *)
Theorem bridge_clight_lt : forall (ge : genv) e le m z1 z2,
  ValuationTypes.in_range s32 z1 -> ValuationTypes.in_range s32 z2 ->
  Clight.eval_expr ge e le m
    (Ebinop Olt (Econst_int (Int.repr z1) tint32) (Econst_int (Int.repr z2) tint32) tint32)
    (Val.of_bool (ValuationTypes.eval_relb IvalSpec.Lt z1 z2)).
Proof.
  intros ge e le m z1 z2 H1 H2.
  econstructor; [constructor | constructor |].
  exact (bridge_cmp_lt z1 z2 m H1 H2).
Qed.

(** A cast to [unsigned char] of [EvalTransfer_core] ([wrap]) is the value
    of the Clight cast expression. *)
Theorem bridge_clight_cast_uchar : forall (ge : genv) e le m z,
  exists i, Clight.eval_expr ge e le m (Ecast (Econst_int (Int.repr z) tint32) (Tint I8 Unsigned noattr))
              (Vint i) /\
            Int.unsigned i = ValuationTypes.wrap (ValuationTypes.mk_ik 8 false) z.
Proof.
  intros ge e le m z. exists (Int.zero_ext 8 (Int.repr z)). split.
  - econstructor; [constructor | reflexivity].
  - destruct (IvalCompCertBridge.compcert_int_zero_ext_eq_z_cast 8 (Int.repr z) ltac:(lia)) as [H _].
    rewrite H, IvalCompCertBridge.compcert_int_unsigned_repr_eq_z_cast.
    unfold ValuationTypes.wrap, IvalSpec.z_cast. simpl.
    change (Z.pow_pos 2 32) with (2 ^ 32). change (Z.pow_pos 2 8) with (2 ^ 8).
    apply Z.mod_mod_divide. exists (2 ^ 24). reflexivity.
Qed.

(** ========================================================================= *)
(** switch                                                                    *)
(** ========================================================================= *)


Lemma repr_unsigned_inj : forall x y, Int.unsigned (Int.repr x) = Int.unsigned (Int.repr y) ->
  Int.repr x = Int.repr y.
Proof.
  intros x y H. rewrite <- (Int.repr_unsigned (Int.repr x)), <- (Int.repr_unsigned (Int.repr y)).
  rewrite H. reflexivity.
Qed.

(** A signed [int] controlling expression: the converted case label
    matches exactly when the [Clight] switch argument equals the unsigned
    representation of the label. *)
Theorem bridge_switch_signed : forall z c,
  ValuationTypes.in_range s32 z ->
  Cop.sem_switch_arg (Vint (Int.repr z)) (Tint I32 Signed noattr) = Some (Int.unsigned (Int.repr z)) /\
  (z = TransferStmt.case_conv s32 c <-> Int.unsigned (Int.repr z) = Int.unsigned (Int.repr c)).
Proof.
  intros z c Hz. split; [reflexivity |].
  unfold TransferStmt.case_conv. rewrite bridge_wrap_int_signed.
  split.
  - intros ->. rewrite Int.repr_signed. reflexivity.
  - intros H. apply repr_unsigned_inj in H. rewrite <- H.
    rewrite Int.signed_repr by (apply in_range_s32; exact Hz). reflexivity.
Qed.

(** An [unsigned int] controlling expression: [case -1] is selected for
    [UINT_MAX] (the run the unconverted guard of [trap_unconverted_case]
    drops). *)
Theorem bridge_switch_unsigned : forall z c,
  0 <= z <= Int.max_unsigned ->
  Cop.sem_switch_arg (Vint (Int.repr z)) (Tint I32 Unsigned noattr) = Some z /\
  (z = TransferStmt.case_conv u32 c <-> z = Int.unsigned (Int.repr c)).
Proof.
  intros z c Hz. split.
  - change (Some (Int.unsigned (Int.repr z)) = Some z). rewrite Int.unsigned_repr by exact Hz. reflexivity.
  - unfold TransferStmt.case_conv. rewrite bridge_wrap_int_unsigned. tauto.
Qed.

(** [Clight.select_switch_case] selects the case whose (unsigned) label is
    the switch argument exactly when [TransferStmt.case_conv] matches. *)
Theorem bridge_select_switch_case : forall z c s,
  ValuationTypes.in_range s32 z ->
  (z = TransferStmt.case_conv s32 c <->
   select_switch_case (Int.unsigned (Int.repr z)) (LScons (Some (Int.unsigned (Int.repr c))) s LSnil)
   = Some (LScons (Some (Int.unsigned (Int.repr c))) s LSnil)).
Proof.
  intros z c s Hz. simpl.
  destruct (bridge_switch_signed z c Hz) as [_ Hiff].
  destruct (zeq (Int.unsigned (Int.repr c)) (Int.unsigned (Int.repr z))) as [Heq | Hne].
  - split; [reflexivity |]. intros _. apply Hiff. symmetry; exact Heq.
  - split.
    + intros Hc. exfalso. apply Hne. symmetry. apply Hiff. exact Hc.
    + intros Hs. discriminate.
Qed.

(** ========================================================================= *)
(** Bitfields                                                                 *)
(** ========================================================================= *)

Theorem bridge_bitfield_normalize_unsigned : forall w z h off,
  1 <= w < 32 ->
  Int.unsigned (bitfield_normalize I32 Unsigned w (Int.repr z)) =
  TransferStmt.bf_trunc (TransferStmt.mk_lv h off u32 (Some w)) z.
Proof.
  intros w z h off Hw.
  change (bitfield_normalize I32 Unsigned w (Int.repr z)) with (Int.zero_ext w (Int.repr z)).
  destruct (IvalCompCertBridge.compcert_int_zero_ext_eq_z_cast w (Int.repr z) ltac:(lia)) as [H _].
  rewrite H, IvalCompCertBridge.compcert_int_unsigned_repr_eq_z_cast.
  unfold TransferStmt.bf_trunc. simpl. unfold IvalSpec.z_cast. simpl.
  change (Z.pow_pos 2 32) with (2 ^ 32).
  apply Z.mod_mod_divide.
  exists (2 ^ (32 - w)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

(** The value of [s.u3 = 9] (a 3-bit unsigned field) is [1] in CompCert, as
    in [TransferStmt.assign]. *)
Theorem bridge_bitfield_store_u3 : forall ty pos m addr m' v',
  store_bitfield ty I32 Unsigned pos 3 m addr (Vint (Int.repr 9)) m' v' ->
  v' = Vint (Int.repr 1).
Proof.
  intros ty pos m addr m' v' H. inversion H; subst. f_equal.
Qed.

(** ========================================================================= *)
(** Copies and reads                                                          *)
(** ========================================================================= *)

(** A struct copy between partially overlapping objects of the same block
    has no [assign_loc] transition: it is undefined in CompCert C, which is
    the [Alarms.Overlap] of [check_overlap]. *)
Theorem bridge_assign_loc_partial_overlap : forall ce ty m b ofs ofs' m',
  access_mode ty = By_copy ->
  Ptrofs.unsigned ofs <> Ptrofs.unsigned ofs' ->
  Z.abs (Ptrofs.unsigned ofs - Ptrofs.unsigned ofs') < sizeof ce ty ->
  ~ assign_loc ce ty m b ofs Full (Vptr b ofs') m'.
Proof.
  intros ce ty m b ofs ofs' m' Hacc Hne Hlt H.
  inversion H as [v chunk m1 Hval _ | b2 ofs2 bytes m1 _ _ _ Hdisj _ _ |]; subst.
  - congruence.
  - destruct Hdisj as [Hb | [Heq | [Hle | Hle]]]; [congruence | lia | lia | lia].
Qed.

Theorem bridge_deref_loc_det : forall ty m b ofs bf v1 v2,
  deref_loc ty m b ofs bf v1 -> deref_loc ty m b ofs bf v2 -> v1 = v2.
Proof.
  intros ty m b ofs bf v1 v2 H1 H2.
  inversion H1; subst; inversion H2; subst; try congruence.
  match goal with
  | L1 : load_bitfield _ _ _ _ _ _ _ _, L2 : load_bitfield _ _ _ _ _ _ _ _ |- _ =>
    inversion L1; subst; inversion L2; subst; congruence
  end.
Qed.
