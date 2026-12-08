(** * EacslCompCertBridge: Eacsl_core against upstream CompCert 3.18

    Direct imports of [coq-compcert.3.18] ([Integers], [Floats], [Values],
    [Memdata], [Memory], [Cop], [Clight], [ClightBigstep]); no mirror.
    - Section 1: number typing -> [Int.signed] / [Int64.signed], exact
      32-bit and 64-bit arithmetic, [Cop.sem_div] / [Cop.sem_mod] undefined
      exactly on [c_div_overflow] (C99 6.5.5p6), and [machine_eval] /
      [type_of_term] bridged to [Cop.sem_binary_operation] for [int] and [long].
    - Section 2: [EacslFloat] -> [Floats.Float]: real comparison, bit-level
      literals, and the CompCert value of the upstream literal check.
    - Section 3: explicit memory refinement [mem_refines] linking CompCert
      [Mem.mem] permissions and byte contents to [EacslMemory.mem], with
      query soundness and preservation across [alloc], [free], and [store]/[load].
    - Section 4: [ClightBigstep.exec_stmt] worked examples: guarded division
      and dereference execute normally where the unguarded forms (the upstream
      registration of #184) have no execution, plus empty and non-empty
      bounded quantifier loops. *)

From Stdlib Require Import ZArith Reals Lia Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.BinarySingleNaN IEEE754.Bits.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Values Memdata Memory AST Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From EacslVerified Require Import EacslTypes EacslTyping EacslMemory EacslFloat.

Import ListNotations.
Open Scope Z_scope.

Local Definition tint : type := Tint I32 Signed noattr.
Local Definition tlong : type := Tlong Signed noattr.
Local Definition tptr : type := Tpointer tint noattr.

(* ========================================================================= *)
(* Section 1: Integer typing -> CompCert Integers / Cop                       *)
(* ========================================================================= *)

Lemma int_bounds : Int.min_signed = -2147483648 /\ Int.max_signed = 2147483647.
Proof. split; reflexivity. Qed.

Lemma int64_bounds : Int64.min_signed = -9223372036854775808 /\ Int64.max_signed = 9223372036854775807.
Proof. split; reflexivity. Qed.

Lemma in_int32 : forall v, in_cint 32 true v = true -> Int.min_signed <= v <= Int.max_signed.
Proof.
  intros v H. destruct int_bounds as [-> ->]. unfold in_cint, cint_min, cint_max in H.
  apply andb_prop in H as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2. simpl in *. lia.
Qed.

Lemma in_int64 : forall v, in_cint 64 true v = true -> Int64.min_signed <= v <= Int64.max_signed.
Proof.
  intros v H. destruct int64_bounds as [-> ->]. unfold in_cint, cint_min, cint_max in H.
  apply andb_prop in H as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2. simpl in *. lia.
Qed.

Theorem bridge_in_cint_int32 : forall v, in_cint 32 true v = true -> Int.signed (Int.repr v) = v.
Proof. intros v H; apply Int.signed_repr, in_int32, H. Qed.

Theorem bridge_in_cint_int64 : forall v, in_cint 64 true v = true -> Int64.signed (Int64.repr v) = v.
Proof. intros v H; apply Int64.signed_repr, in_int64, H. Qed.

Theorem bridge_wrap_uint32 : forall v, wrap 32 false v = Int.unsigned (Int.repr v).
Proof. intros v. rewrite Int.unsigned_repr_eq. reflexivity. Qed.

Theorem bridge_wrap_sint32 : forall v, wrap 32 true v = Int.signed (Int.repr v).
Proof.
  intros v. rewrite Int.signed_repr_eq. unfold wrap.
  change Int.modulus with 4294967296. change Int.half_modulus with 2147483648.
  change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296.
  rewrite Zplus_mod. change (2147483648 mod 4294967296) with 2147483648.
  pose proof (Z.mod_pos_bound v 4294967296 ltac:(lia)) as Hr.
  destruct (zlt (v mod 4294967296) 2147483648) as [Hlt|Hge].
  - rewrite Z.mod_small by lia. lia.
  - assert (E : (v mod 4294967296 + 2147483648) mod 4294967296
                 = v mod 4294967296 + 2147483648 - 4294967296).
    { symmetry. apply Z.mod_unique with 1; lia. }
    rewrite E. lia.
Qed.

Theorem bridge_add_exact : forall a b,
  in_cint 32 true a = true -> in_cint 32 true b = true -> in_cint 32 true (a + b) = true ->
  Int.signed (Int.add (Int.repr a) (Int.repr b)) = a + b.
Proof.
  intros a b Ha Hb Hab. rewrite Int.add_signed, (bridge_in_cint_int32 a Ha), (bridge_in_cint_int32 b Hb).
  apply bridge_in_cint_int32, Hab.
Qed.

Theorem bridge_sub_exact : forall a b,
  in_cint 32 true a = true -> in_cint 32 true b = true -> in_cint 32 true (a - b) = true ->
  Int.signed (Int.sub (Int.repr a) (Int.repr b)) = a - b.
Proof.
  intros a b Ha Hb Hab. rewrite Int.sub_signed, (bridge_in_cint_int32 a Ha), (bridge_in_cint_int32 b Hb).
  apply bridge_in_cint_int32, Hab.
Qed.

Theorem bridge_mul_exact : forall a b,
  in_cint 32 true a = true -> in_cint 32 true b = true -> in_cint 32 true (a * b) = true ->
  Int.signed (Int.mul (Int.repr a) (Int.repr b)) = a * b.
Proof.
  intros a b Ha Hb Hab. rewrite Int.mul_signed, (bridge_in_cint_int32 a Ha), (bridge_in_cint_int32 b Hb).
  apply bridge_in_cint_int32, Hab.
Qed.

Theorem bridge_divs_mods_exact : forall a b,
  in_cint 32 true a = true -> in_cint 32 true b = true ->
  in_cint 32 true (Z.quot a b) = true -> in_cint 32 true (Z.rem a b) = true ->
  Int.signed (Int.divs (Int.repr a) (Int.repr b)) = Z.quot a b /\
  Int.signed (Int.mods (Int.repr a) (Int.repr b)) = Z.rem a b.
Proof.
  intros a b Ha Hb Hq Hr. unfold Int.divs, Int.mods.
  rewrite (bridge_in_cint_int32 a Ha), (bridge_in_cint_int32 b Hb). split; apply bridge_in_cint_int32; assumption.
Qed.

Theorem bridge_machine_add_int32 : forall a b,
  in_cint 32 true a = true -> in_cint 32 true b = true -> in_cint 32 true (a + b) = true ->
  wrap 32 true (a + b) = Int.signed (Int.add (Int.repr a) (Int.repr b)).
Proof.
  intros a b Ha Hb Hab. rewrite bridge_add_exact by assumption.
  apply wrap_in_range; [lia | exact Hab].
Qed.

Lemma repr_eq_int32 : forall a b,
  in_cint 32 true a = true -> in_cint 32 true b = true ->
  Int.eq (Int.repr a) (Int.repr b) = Z.eqb a b.
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|Hne]; [apply Int.eq_true|].
  apply Int.eq_false. intro E. apply Hne.
  rewrite <- (bridge_in_cint_int32 a Ha), <- (bridge_in_cint_int32 b Hb), E. reflexivity.
Qed.

(** CompCert gives no value to [MIN / -1] and [MIN % -1]: exactly the
    condition [c_div_overflow] of [EacslTyping.machine_eval]. *)
Theorem bridge_sem_div_mod_overflow_undefined : forall a b m,
  in_cint 32 true a = true -> in_cint 32 true b = true ->
  c_div_overflow 32 true ODiv a b = true ->
  Cop.sem_div (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m = None /\
  Cop.sem_mod (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m = None.
Proof.
  intros a b m Ha Hb H. unfold c_div_overflow in H; simpl in H.
  apply andb_prop in H as [H1 H2]; apply Z.eqb_eq in H1; apply Z.eqb_eq in H2. subst.
  split; reflexivity.
Qed.

Lemma sem_cast_int32 : forall i m,
  sem_cast (Vint i) (Tint I32 Signed noattr) (Tint I32 Signed noattr) m = Some (Vint i).
Proof. intros; reflexivity. Qed.

Theorem bridge_sem_div_mod_defined : forall a b m,
  in_cint 32 true a = true -> in_cint 32 true b = true -> b <> 0 ->
  c_div_overflow 32 true ODiv a b = false ->
  Cop.sem_div (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m =
    Some (Vint (Int.divs (Int.repr a) (Int.repr b))) /\
  Cop.sem_mod (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m =
    Some (Vint (Int.mods (Int.repr a) (Int.repr b))).
Proof.
  intros a b m Ha Hb Hb0 Hov.
  assert (Hz : in_cint 32 true 0 = true) by reflexivity.
  assert (Hmin : in_cint 32 true (-2147483648) = true) by reflexivity.
  assert (Hm1 : in_cint 32 true (-1) = true) by reflexivity.
  assert (E0 : Int.eq (Int.repr b) Int.zero = false).
  { change Int.zero with (Int.repr 0). rewrite repr_eq_int32 by assumption.
    apply Z.eqb_neq; exact Hb0. }
  assert (E1 : Int.eq (Int.repr a) (Int.repr Int.min_signed) && Int.eq (Int.repr b) Int.mone = false).
  { change Int.min_signed with (-2147483648). change Int.mone with (Int.repr (-1)).
    rewrite !repr_eq_int32 by assumption. unfold c_div_overflow in Hov; simpl in Hov. exact Hov. }
  unfold Cop.sem_div, Cop.sem_mod, sem_binarith, tint; simpl.
  rewrite !sem_cast_int32. cbv beta iota. rewrite E0, E1. split; reflexivity.
Qed.

(** Verified [%] typing makes the CompCert remainder defined. *)
Theorem bridge_rem_type_sem_mod_defined : forall ia ib a b m,
  in_itv ia a -> in_itv ib b -> b <> 0 -> rem_type ia ib = c_int ->
  in_cint 32 true a = true -> in_cint 32 true b = true ->
  Cop.sem_mod (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m =
    Some (Vint (Int.mods (Int.repr a) (Int.repr b))).
Proof.
  intros ia ib a b m Ha Hb Hb0 Hty Hia Hib.
  pose proof (rem_type_no_div_overflow ia ib a b 32 true Ha Hty) as Hov.
  apply (bridge_sem_div_mod_defined a b m Hia Hib Hb0). exact Hov.
Qed.

(** Shifts: defined for a count in [0, 31], undefined beyond. *)
Theorem bridge_sem_shl_in_range : forall x n,
  0 <= n < 32 ->
  Cop.sem_shl (Vint x) tint (Vint (Int.repr n)) tint = Some (Vint (Int.shl x (Int.repr n))).
Proof.
  intros x n Hn. unfold Cop.sem_shl, Cop.sem_shift; simpl.
  unfold Int.ltu. rewrite Int.unsigned_repr by (unfold Int.max_unsigned; simpl; lia).
  change (Int.unsigned Int.iwordsize) with 32.
  destruct (zlt n 32); [reflexivity | lia].
Qed.

Theorem bridge_sem_shl_out_of_range : forall x n,
  32 <= n <= Int.max_unsigned ->
  Cop.sem_shl (Vint x) tint (Vint (Int.repr n)) tint = None.
Proof.
  intros x n Hn. unfold Cop.sem_shl, Cop.sem_shift; simpl.
  unfold Int.ltu. rewrite Int.unsigned_repr by lia.
  change (Int.unsigned Int.iwordsize) with 32.
  destruct (zlt n 32); [lia | reflexivity].
Qed.

(** 64-bit signed/unsigned integer bridges to CompCert [Int64] and [Cop]. *)
Theorem bridge_wrap_uint64 : forall v, wrap 64 false v = Int64.unsigned (Int64.repr v).
Proof. intros v. rewrite Int64.unsigned_repr_eq. reflexivity. Qed.

Theorem bridge_wrap_sint64 : forall v, wrap 64 true v = Int64.signed (Int64.repr v).
Proof.
  intros v. rewrite Int64.signed_repr_eq. unfold wrap.
  change Int64.modulus with 18446744073709551616.
  change Int64.half_modulus with 9223372036854775808.
  change (2 ^ (64 - 1)) with 9223372036854775808.
  change (2 ^ 64) with 18446744073709551616.
  rewrite Zplus_mod. change (9223372036854775808 mod 18446744073709551616) with 9223372036854775808.
  pose proof (Z.mod_pos_bound v 18446744073709551616 ltac:(lia)) as Hr.
  destruct (zlt (v mod 18446744073709551616) 9223372036854775808) as [Hlt|Hge].
  - rewrite Z.mod_small by lia. lia.
  - assert (E : (v mod 18446744073709551616 + 9223372036854775808) mod 18446744073709551616
                 = v mod 18446744073709551616 + 9223372036854775808 - 18446744073709551616)
      by (symmetry; apply Z.mod_unique with 1; lia).
    rewrite E. lia.
Qed.

Lemma repr_eq_int64 : forall a b,
  in_cint 64 true a = true -> in_cint 64 true b = true ->
  Int64.eq (Int64.repr a) (Int64.repr b) = Z.eqb a b.
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|Hne]; [apply Int64.eq_true|].
  apply Int64.eq_false. intro E. apply Hne.
  rewrite <- (bridge_in_cint_int64 a Ha), <- (bridge_in_cint_int64 b Hb), E. reflexivity.
Qed.

Lemma sem_cast_int64 : forall i m,
  sem_cast (Vlong i) (Tlong Signed noattr) (Tlong Signed noattr) m = Some (Vlong i).
Proof. intros; reflexivity. Qed.

Theorem bridge_int64_arith_exact : forall a b,
  in_cint 64 true a = true -> in_cint 64 true b = true ->
  (in_cint 64 true (a + b) = true -> Int64.signed (Int64.add (Int64.repr a) (Int64.repr b)) = a + b) /\
  (in_cint 64 true (a - b) = true -> Int64.signed (Int64.sub (Int64.repr a) (Int64.repr b)) = a - b) /\
  (in_cint 64 true (a * b) = true -> Int64.signed (Int64.mul (Int64.repr a) (Int64.repr b)) = a * b) /\
  (in_cint 64 true (Z.quot a b) = true -> Int64.signed (Int64.divs (Int64.repr a) (Int64.repr b)) = Z.quot a b) /\
  (in_cint 64 true (Z.rem a b) = true -> Int64.signed (Int64.mods (Int64.repr a) (Int64.repr b)) = Z.rem a b).
Proof.
  intros a b Ha Hb; repeat split; intros H.
  - rewrite Int64.add_signed, (bridge_in_cint_int64 a Ha), (bridge_in_cint_int64 b Hb); apply bridge_in_cint_int64, H.
  - rewrite Int64.sub_signed, (bridge_in_cint_int64 a Ha), (bridge_in_cint_int64 b Hb); apply bridge_in_cint_int64, H.
  - rewrite Int64.mul_signed, (bridge_in_cint_int64 a Ha), (bridge_in_cint_int64 b Hb); apply bridge_in_cint_int64, H.
  - unfold Int64.divs; rewrite (bridge_in_cint_int64 a Ha), (bridge_in_cint_int64 b Hb); apply bridge_in_cint_int64, H.
  - unfold Int64.mods; rewrite (bridge_in_cint_int64 a Ha), (bridge_in_cint_int64 b Hb); apply bridge_in_cint_int64, H.
Qed.

Theorem bridge_sem_div_mod64_overflow_undefined : forall a b m,
  in_cint 64 true a = true -> in_cint 64 true b = true ->
  c_div_overflow 64 true ODiv a b = true ->
  Cop.sem_div (Vlong (Int64.repr a)) tlong (Vlong (Int64.repr b)) tlong m = None /\
  Cop.sem_mod (Vlong (Int64.repr a)) tlong (Vlong (Int64.repr b)) tlong m = None.
Proof.
  intros a b m Ha Hb H. unfold c_div_overflow in H; simpl in H.
  apply andb_prop in H as [H1 H2]; apply Z.eqb_eq in H1; apply Z.eqb_eq in H2; subst.
  split; reflexivity.
Qed.

Theorem bridge_sem_div_mod64_defined : forall a b m,
  in_cint 64 true a = true -> in_cint 64 true b = true -> b <> 0 ->
  c_div_overflow 64 true ODiv a b = false ->
  Cop.sem_div (Vlong (Int64.repr a)) tlong (Vlong (Int64.repr b)) tlong m =
    Some (Vlong (Int64.divs (Int64.repr a) (Int64.repr b))) /\
  Cop.sem_mod (Vlong (Int64.repr a)) tlong (Vlong (Int64.repr b)) tlong m =
    Some (Vlong (Int64.mods (Int64.repr a) (Int64.repr b))).
Proof.
  intros a b m Ha Hb Hb0 Hov.
  assert (Hz : in_cint 64 true 0 = true) by reflexivity.
  assert (Hmin : in_cint 64 true (-9223372036854775808) = true) by reflexivity.
  assert (Hm1 : in_cint 64 true (-1) = true) by reflexivity.
  assert (E0 : Int64.eq (Int64.repr b) Int64.zero = false).
  { change Int64.zero with (Int64.repr 0); rewrite repr_eq_int64 by assumption; apply Z.eqb_neq, Hb0. }
  assert (E1 : Int64.eq (Int64.repr a) (Int64.repr Int64.min_signed) && Int64.eq (Int64.repr b) Int64.mone = false).
  { change Int64.min_signed with (-9223372036854775808); change Int64.mone with (Int64.repr (-1));
    rewrite !repr_eq_int64 by assumption; unfold c_div_overflow in Hov; simpl in Hov; exact Hov. }
  unfold Cop.sem_div, Cop.sem_mod, sem_binarith, tlong; simpl.
  rewrite !sem_cast_int64; cbv beta iota; rewrite E0, E1; split; reflexivity.
Qed.

(** Mapping arithmetic binary operators to CompCert [Cop.binary_operation]. *)
Definition cop_arith_op (op : binop) : option Cop.binary_operation :=
  match op with
  | OAdd => Some Cop.Oadd
  | OSub => Some Cop.Osub
  | OMul => Some Cop.Omul
  | ODiv => Some Cop.Odiv
  | OMod => Some Cop.Omod
  | _ => None
  end.

Lemma wrap_in_cint : forall bits signed v, 1 <= bits -> in_cint bits signed (wrap bits signed v) = true.
Proof.
  intros bits signed v Hb.
  assert (Hp : 0 < 2 ^ (bits - 1)) by (apply Z.pow_pos_nonneg; lia).
  assert (Hpow : 2 ^ bits = 2 * 2 ^ (bits - 1))
    by (replace bits with (Z.succ (bits - 1)) at 1 by lia; rewrite Z.pow_succ_r by lia; lia).
  unfold wrap, in_cint, cint_min, cint_max; destruct signed;
    [pose proof (Z.mod_pos_bound (v + 2 ^ (bits - 1)) (2 ^ bits) ltac:(lia))
    |pose proof (Z.mod_pos_bound v (2 ^ bits) ltac:(lia))];
    apply andb_true_intro; split; apply Z.leb_le; lia.
Qed.

Lemma machine_eval_in_cint : forall bits signed s env t v,
  1 <= bits -> machine_eval bits signed s env t = Some v -> in_cint bits signed v = true.
Proof.
  intros bits signed s env t; revert env; induction t; intros env v Hb H; simpl in H.
  - inversion H; subst; apply wrap_in_cint; exact Hb.
  - inversion H; subst; apply wrap_in_cint; exact Hb.
  - destruct (nth_error env i); [inversion H; subst; apply wrap_in_cint; exact Hb | discriminate].
  - destruct (machine_eval bits signed s env t); [inversion H; subst; apply wrap_in_cint; exact Hb | discriminate].
  - destruct (machine_eval bits signed s env t1); [|discriminate]; simpl in H.
    destruct (machine_eval bits signed s env t2); [|discriminate]; simpl in H.
    destruct (c_div_overflow bits signed op z z0); [discriminate|].
    destruct (eval_binop op z z0); [inversion H; subst; apply wrap_in_cint; exact Hb | discriminate].
  - destruct (sem_valid_read (st_mem s) (st_ptr s x) esz && (0 <? esz));
      [inversion H; subst; apply wrap_in_cint; exact Hb | discriminate].
  - destruct (eval_pred s env c) as [[|]|]; [eapply IHt1 | eapply IHt2 | discriminate]; eauto.
  - destruct (machine_eval bits signed s env t1); [simpl in H; eapply IHt2; eauto | discriminate].
Qed.

Lemma repr_wrap_int32 : forall v, Int.repr (wrap 32 true v) = Int.repr v.
Proof. intros v; rewrite bridge_wrap_sint32, Int.repr_signed; reflexivity. Qed.

Lemma repr_wrap_int64 : forall v, Int64.repr (wrap 64 true v) = Int64.repr v.
Proof. intros v; rewrite bridge_wrap_sint64, Int64.repr_signed; reflexivity. Qed.

Lemma machine_eval_bin : forall bits sg s env op t1 t2 a b,
  machine_eval bits sg s env t1 = Some a -> machine_eval bits sg s env t2 = Some b ->
  machine_eval bits sg s env (TBin op t1 t2) =
  if c_div_overflow bits sg op a b then None else Datatypes.option_map (wrap bits sg) (eval_binop op a b).
Proof. intros bits sg s env op t1 t2 a b Ha Hb; simpl; rewrite Ha, Hb; reflexivity. Qed.

(** Direct bridge from [EacslTyping.machine_eval] to [Cop.sem_binary_operation]
    for 32-bit [int] arithmetic (+, -, *, /, %). *)
Theorem bridge_machine_eval_cop_int32 : forall cenv op cop_op s env t1 t2 a b r m,
  cop_arith_op op = Some cop_op ->
  machine_eval 32 true s env t1 = Some a ->
  machine_eval 32 true s env t2 = Some b ->
  machine_eval 32 true s env (TBin op t1 t2) = Some r ->
  Cop.sem_binary_operation cenv cop_op (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m =
    Some (Vint (Int.repr r)).
Proof.
  intros cenv op cop_op s env t1 t2 a b r m Hcop Ha Hb Hr.
  pose proof (machine_eval_in_cint 32 true s env t1 a ltac:(lia) Ha) as Hia.
  pose proof (machine_eval_in_cint 32 true s env t2 b ltac:(lia) Hb) as Hib.
  rewrite (machine_eval_bin 32 true s env op t1 t2 a b Ha Hb) in Hr.
  destruct (c_div_overflow 32 true op a b) eqn:Hov; [discriminate|].
  destruct (eval_binop op a b) as [v|] eqn:Hev; [|discriminate].
  assert (Er : r = wrap 32 true v) by (change (Some (wrap 32 true v) = Some r) in Hr; congruence).
  rewrite Er, repr_wrap_int32.
  destruct op; simpl in Hcop, Hev; try discriminate; inversion Hcop; subst.
  - injection Hev as <-; unfold Cop.sem_binary_operation, Cop.sem_add, sem_binarith, tint; simpl.
    rewrite !sem_cast_int32; cbv beta iota; rewrite Int.add_signed, (bridge_in_cint_int32 a Hia), (bridge_in_cint_int32 b Hib); reflexivity.
  - injection Hev as <-; unfold Cop.sem_binary_operation, Cop.sem_sub, sem_binarith, tint; simpl.
    rewrite !sem_cast_int32; cbv beta iota; rewrite Int.sub_signed, (bridge_in_cint_int32 a Hia), (bridge_in_cint_int32 b Hib); reflexivity.
  - injection Hev as <-; unfold Cop.sem_binary_operation, Cop.sem_mul, sem_binarith, tint; simpl.
    rewrite !sem_cast_int32; cbv beta iota; rewrite Int.mul_signed, (bridge_in_cint_int32 a Hia), (bridge_in_cint_int32 b Hib); reflexivity.
  - destruct (Z.eqb_spec b 0); [discriminate|]; injection Hev as <-.
    cbn [Cop.sem_binary_operation]; rewrite (proj1 (bridge_sem_div_mod_defined a b m Hia Hib n Hov)).
    unfold Int.divs; rewrite (bridge_in_cint_int32 a Hia), (bridge_in_cint_int32 b Hib); reflexivity.
  - destruct (Z.eqb_spec b 0); [discriminate|]; injection Hev as <-.
    cbn [Cop.sem_binary_operation]; rewrite (proj2 (bridge_sem_div_mod_defined a b m Hia Hib n Hov)).
    unfold Int.mods; rewrite (bridge_in_cint_int32 a Hia), (bridge_in_cint_int32 b Hib); reflexivity.
Qed.

(** Direct bridge from [EacslTyping.machine_eval] to [Cop.sem_binary_operation]
    for 64-bit [long] arithmetic (+, -, *, /, %). *)
Theorem bridge_machine_eval_cop_int64 : forall cenv op cop_op s env t1 t2 a b r m,
  cop_arith_op op = Some cop_op ->
  machine_eval 64 true s env t1 = Some a ->
  machine_eval 64 true s env t2 = Some b ->
  machine_eval 64 true s env (TBin op t1 t2) = Some r ->
  Cop.sem_binary_operation cenv cop_op (Vlong (Int64.repr a)) tlong (Vlong (Int64.repr b)) tlong m =
    Some (Vlong (Int64.repr r)).
Proof.
  intros cenv op cop_op s env t1 t2 a b r m Hcop Ha Hb Hr.
  pose proof (machine_eval_in_cint 64 true s env t1 a ltac:(lia) Ha) as Hia.
  pose proof (machine_eval_in_cint 64 true s env t2 b ltac:(lia) Hb) as Hib.
  rewrite (machine_eval_bin 64 true s env op t1 t2 a b Ha Hb) in Hr.
  destruct (c_div_overflow 64 true op a b) eqn:Hov; [discriminate|].
  destruct (eval_binop op a b) as [v|] eqn:Hev; [|discriminate].
  assert (Er : r = wrap 64 true v) by (change (Some (wrap 64 true v) = Some r) in Hr; congruence).
  rewrite Er, repr_wrap_int64.
  destruct op; simpl in Hcop, Hev; try discriminate; inversion Hcop; subst.
  - injection Hev as <-; unfold Cop.sem_binary_operation, Cop.sem_add, sem_binarith, tlong; simpl.
    rewrite !sem_cast_int64; cbv beta iota; rewrite Int64.add_signed, (bridge_in_cint_int64 a Hia), (bridge_in_cint_int64 b Hib); reflexivity.
  - injection Hev as <-; unfold Cop.sem_binary_operation, Cop.sem_sub, sem_binarith, tlong; simpl.
    rewrite !sem_cast_int64; cbv beta iota; rewrite Int64.sub_signed, (bridge_in_cint_int64 a Hia), (bridge_in_cint_int64 b Hib); reflexivity.
  - injection Hev as <-; unfold Cop.sem_binary_operation, Cop.sem_mul, sem_binarith, tlong; simpl.
    rewrite !sem_cast_int64; cbv beta iota; rewrite Int64.mul_signed, (bridge_in_cint_int64 a Hia), (bridge_in_cint_int64 b Hib); reflexivity.
  - destruct (Z.eqb_spec b 0); [discriminate|]; injection Hev as <-.
    cbn [Cop.sem_binary_operation]; rewrite (proj1 (bridge_sem_div_mod64_defined a b m Hia Hib n Hov)).
    unfold Int64.divs; rewrite (bridge_in_cint_int64 a Hia), (bridge_in_cint_int64 b Hib); reflexivity.
  - destruct (Z.eqb_spec b 0); [discriminate|]; injection Hev as <-.
    cbn [Cop.sem_binary_operation]; rewrite (proj2 (bridge_sem_div_mod64_defined a b m Hia Hib n Hov)).
    unfold Int64.mods; rewrite (bridge_in_cint_int64 a Hia), (bridge_in_cint_int64 b Hib); reflexivity.
Qed.

(** End-to-end typing-to-CompCert theorem: when [type_of_term] selects [c_int]
    or [c_long], [Cop.sem_binary_operation] computes the exact ACSL value
    without overflow or division UB. *)
Theorem bridge_type_of_term_cop : forall cenv te s benv env op cop_op t1 t2 a b v m,
  state_typed te s -> env_typed benv env ->
  cop_arith_op op = Some cop_op ->
  eval_term s env t1 = Some a -> eval_term s env t2 = Some b ->
  eval_term s env (TBin op t1 t2) = Some v ->
  (type_of_term te benv (TBin op t1 t2) = c_int ->
     Cop.sem_binary_operation cenv cop_op (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m =
       Some (Vint (Int.repr v)) /\ Int.signed (Int.repr v) = v) /\
  (type_of_term te benv (TBin op t1 t2) = c_long ->
     Cop.sem_binary_operation cenv cop_op (Vlong (Int64.repr a)) tlong (Vlong (Int64.repr b)) tlong m =
       Some (Vlong (Int64.repr v)) /\ Int64.signed (Int64.repr v) = v).
Proof.
  intros cenv te s benv env op cop_op t1 t2 a b v m Hs He Hcop Ha Hb Hv; split; intros Hty.
  - destruct (type_of_term_no_overflow te s (TBin op t1 t2) benv env 32 true v Hs He Hty Hv) as [Hiv Hmv].
    unfold type_of_term in Hty; destruct (fits_all te benv 32 true (TBin op t1 t2)) eqn:Hf;
      [|destruct (fits_all te benv 64 true (TBin op t1 t2)); discriminate].
    destruct (fits_all_interval _ _ _ _ _ Hf) as [i [Hi _]]; cbn [fits_all] in Hf; rewrite Hi in Hf;
      apply andb_prop in Hf as [_ Hf12]; apply andb_prop in Hf12 as [Hf1 Hf2].
    pose proof (machine_eval_exact te s 32 true t1 benv env a ltac:(lia) Hs He Hf1 Ha) as Hma.
    pose proof (machine_eval_exact te s 32 true t2 benv env b ltac:(lia) Hs He Hf2 Hb) as Hmb.
    split; [eapply bridge_machine_eval_cop_int32; eauto | apply bridge_in_cint_int32, Hiv].
  - destruct (type_of_term_no_overflow te s (TBin op t1 t2) benv env 64 true v Hs He Hty Hv) as [Hiv Hmv].
    unfold type_of_term in Hty; destruct (fits_all te benv 32 true (TBin op t1 t2)) eqn:Hf32; [discriminate|].
    destruct (fits_all te benv 64 true (TBin op t1 t2)) eqn:Hf; [|discriminate].
    destruct (fits_all_interval _ _ _ _ _ Hf) as [i [Hi _]]; cbn [fits_all] in Hf; rewrite Hi in Hf;
      apply andb_prop in Hf as [_ Hf12]; apply andb_prop in Hf12 as [Hf1 Hf2].
    pose proof (machine_eval_exact te s 64 true t1 benv env a ltac:(lia) Hs He Hf1 Ha) as Hma.
    pose proof (machine_eval_exact te s 64 true t2 benv env b ltac:(lia) Hs He Hf2 Hb) as Hmb.
    split; [eapply bridge_machine_eval_cop_int64; eauto | apply bridge_in_cint_int64, Hiv].
Qed.

(* ========================================================================= *)
(* Section 2: Floats -> CompCert Floats                                       *)
(* ========================================================================= *)

Local Transparent Float.cmp Float.compare Float.of_bits.

Theorem bridge_c_feq_float_cmp : forall x y : float,
  c_feq (Binary.B2BSN 53 1024 x) (Binary.B2BSN 53 1024 y) = Float.cmp Ceq x y.
Proof.
  intros x y. unfold c_feq, Float.cmp, cmp_of_comparison, Float.compare.
  unfold Binary.Bcompare. destruct (BinarySingleNaN.Bcompare _ _) as [[| |]|]; reflexivity.
Qed.

Theorem bridge_b2r_f64 : forall x : float,
  BinarySingleNaN.B2R (Binary.B2BSN 53 1024 x) = Binary.B2R 53 1024 x.
Proof. intros x; apply Binary.B2R_B2BSN. Qed.

(** The upstream literal for [0.1f] is the double with bits
    [4591870180174323537] (C's reading of "0.10000000149"); CompCert's
    [Float.cmp Cne] on the generated operands is [true]: the check
    [f != 0.1f] passes although [f == 0.1f] in ACSL. *)
Theorem bridge_float_literal_upstream_bits :
  bits_of_f64 (emit_literal_upstream f64_0_1f) = 4591870180174323537.
Proof. vm_compute. reflexivity. Qed.

Theorem bridge_float_literal_upstream_cmp :
  Float.cmp Cne (Float.of_bits (Int64.repr 4591870180174331904))
                (Float.of_bits (Int64.repr 4591870180174323537)) = true /\
  Float.cmp Ceq (Float.of_bits (Int64.repr 4591870180174331904))
                (Float.of_bits (Int64.repr 4591870180174331904)) = true.
Proof. split; vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* Section 3: Explicit memory refinement (CompCert Mem.mem <-> EacslMemory)   *)
(* ========================================================================= *)

(** Per-block refinement connecting a CompCert block [cb] in [m] with an
    E-ACSL observation block [eb]:
    - live blocks are valid in CompCert, have [Readable] (and [Writable] if
      not read-only) permissions on [[0, b_size eb)), and every byte marked
      initialized in [b_init eb] holds a non-[Undef] CompCert [memval];
    - freed blocks ([b_alive eb = false]) have no [Cur] permissions on
      [[0, b_size eb)) in CompCert. *)
Definition blk_refines (m : Mem.mem) (cb : Values.block) (eb : EacslTypes.block) : Prop :=
  (b_alive eb = true ->
     Mem.valid_block m cb /\
     (forall ofs, 0 <= ofs < b_size eb ->
        Mem.perm m cb ofs Cur Readable /\
        (b_readonly eb = false -> Mem.perm m cb ofs Cur Writable) /\
        (b_init eb ofs = true -> ZMap.get ofs (Mem.mem_contents m) !! cb <> Undef))) /\
  (b_alive eb = false ->
     forall ofs p, 0 <= ofs < b_size eb -> ~ Mem.perm m cb ofs Cur p).

(** Memory refinement parameterized by an injective block-to-base-address map
    [amap : Values.block -> option Z]. *)
Definition mem_refines (amap : Values.block -> option Z) (m : Mem.mem) (mm : EacslTypes.mem) : Prop :=
  wf_mem mm /\
  (forall eb, In eb mm -> exists cb, amap cb = Some (b_base eb) /\ blk_refines m cb eb) /\
  (forall cb1 cb2 base, amap cb1 = Some base -> amap cb2 = Some base -> cb1 = cb2) /\
  (forall cb base, amap cb = Some base -> Mem.valid_block m cb).

Theorem bridge_mem_refines_empty : mem_refines (fun _ => None) Mem.empty [].
Proof. repeat split; [constructor | intros ? [] | intros ? ? ? H; discriminate | intros ? ? H; discriminate]. Qed.

Lemma wf_mem_pos_size : forall mm eb, wf_mem mm -> In eb mm -> 0 < b_size eb.
Proof. intros mm eb Hwf; induction Hwf; intros Hin; [destruct Hin | destruct Hin as [<-|Hin]; auto]. Qed.

Lemma wf_mem_unique_base : forall mm eb1 eb2,
  wf_mem mm -> In eb1 mm -> In eb2 mm -> b_base eb1 = b_base eb2 -> eb1 = eb2.
Proof.
  intros mm eb1 eb2 Hwf; induction Hwf as [|b m Hsz Hdis Hwf IH]; intros H1 H2 Hbase.
  - destruct H1.
  - destruct H1 as [<-|H1]; destruct H2 as [<-|H2]; [reflexivity| | | apply IH; assumption].
    + rewrite Forall_forall in Hdis; specialize (Hdis eb2 H2); pose proof (wf_mem_pos_size m eb2 Hwf H2).
      unfold disjoint, end_of in Hdis; lia.
    + rewrite Forall_forall in Hdis; specialize (Hdis eb1 H1); pose proof (wf_mem_pos_size m eb1 Hwf H1).
      unfold disjoint, end_of in Hdis; lia.
Qed.

Lemma find_block_unique_wf : forall mm eb a,
  wf_mem mm -> In eb mm -> b_alive eb = true -> in_block eb a = true ->
  find_block mm a = Some eb.
Proof.
  intros mm eb a Hwf; induction Hwf as [|b m Hsz Hdis Hwf IH]; intros Hin Hal Hina; [destruct Hin|].
  simpl. destruct Hin as [<-|Hin].
  - rewrite Hal, Hina; reflexivity.
  - destruct (b_alive b && in_block b a) eqn:E; [|apply IH; assumption].
    exfalso; apply andb_prop in E as [_ Hb].
    rewrite Forall_forall in Hdis; specialize (Hdis eb Hin).
    unfold in_block in Hb, Hina; apply andb_prop in Hb as [Hb1 Hb2]; apply andb_prop in Hina as [He1 He2];
      apply Z.leb_le in Hb1; apply Z.ltb_lt in Hb2; apply Z.leb_le in He1; apply Z.ltb_lt in He2.
    unfold disjoint, end_of in Hdis; lia.
Qed.

Lemma range_in_block_props : forall mm a n eb,
  range_in_block mm a n = Some eb ->
  In eb mm /\ b_alive eb = true /\ b_base eb <= a /\ a + n <= b_base eb + b_size eb.
Proof.
  intros mm a n eb H; unfold range_in_block in H.
  destruct (find_block mm a) as [b|] eqn:Hf; [|discriminate].
  destruct (a + n <=? b_base b + b_size b) eqn:Hle; [|discriminate]; inversion H; subst.
  destruct (find_block_in mm a eb Hf) as [Hin [Hal Hina]].
  unfold in_block in Hina; apply andb_prop in Hina as [H1 _]; apply Z.leb_le in H1; apply Z.leb_le in Hle.
  repeat split; assumption.
Qed.

Lemma find_block_same_base : forall mm eb1 eb2 a,
  wf_mem mm -> In eb1 mm -> b_alive eb1 = true -> in_block eb1 a = true ->
  find_block mm a = Some eb2 -> eb1 = eb2.
Proof.
  intros mm eb1 eb2 a Hwf Hin Hal Hina Hf.
  rewrite (find_block_unique_wf mm eb1 a Hwf Hin Hal Hina) in Hf; congruence.
Qed.

(** Query soundness: under [mem_refines], E-ACSL [\valid_read], [\valid], and
    [\initialized] entail CompCert [Mem.range_perm] (Readable / Writable) and
    defined (non-[Undef]) byte contents. *)
Theorem bridge_mem_refines_queries : forall amap m mm cb eb base ofs n,
  mem_refines amap m mm -> amap cb = Some base ->
  In eb mm -> b_base eb = base -> b_alive eb = true ->
  0 <= ofs -> 0 < n -> ofs + n <= b_size eb ->
  (sem_valid_read mm (base + ofs) n = true -> Mem.range_perm m cb ofs (ofs + n) Cur Readable) /\
  (sem_valid mm (base + ofs) n = true -> Mem.range_perm m cb ofs (ofs + n) Cur Writable) /\
  (sem_initialized mm (base + ofs) n = true ->
     forall o, ofs <= o < ofs + n -> ZMap.get o (Mem.mem_contents m) !! cb <> Undef).
Proof.
  intros amap m mm cb eb base ofs n [Hwf [Hblk [Hinj _]]] Hcb Hin Hbase Hal Hofs Hn Hbound.
  destruct (Hblk eb Hin) as [cb0 [Hcb0 [Hlive _]]]; rewrite Hbase in Hcb0.
  assert (cb0 = cb) by (eapply Hinj; eauto); subst cb0.
  destruct (Hlive Hal) as [_ Hperm].
  assert (Hinb : in_block eb (base + ofs) = true).
  { unfold in_block; rewrite Hbase; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
  assert (Hfb : find_block mm (base + ofs) = Some eb) by (eapply find_block_unique_wf; eauto).
  repeat split.
  - intros _ o Ho; destruct (Hperm o ltac:(lia)) as [Hr _]; exact Hr.
  - intros Hv o Ho; unfold sem_valid, range_in_block in Hv; rewrite Hfb in Hv.
    destruct (Z.leb_spec n 0); [lia|]; simpl in Hv.
    destruct (Z.leb_spec (base + ofs + n) (b_base eb + b_size eb)); [|discriminate].
    destruct (b_readonly eb) eqn:Hro; [discriminate|].
    destruct (Hperm o ltac:(lia)) as [_ [Hw _]]; exact (Hw eq_refl).
  - intros Hinit o Ho; unfold sem_initialized, range_in_block in Hinit; rewrite Hfb in Hinit.
    destruct (Z.leb_spec n 0); [lia|]; simpl in Hinit.
    destruct (Z.leb_spec (base + ofs + n) (b_base eb + b_size eb)); [|discriminate].
    pose proof (all_init_from_spec _ _ _ Hinit o) as Hbi.
    assert (Ho' : base + ofs - b_base eb <= o < base + ofs - b_base eb + Z.of_nat (Z.to_nat n))
      by (rewrite Z2Nat.id by lia; lia).
    specialize (Hbi Ho'); destruct (Hperm o ltac:(lia)) as [_ [_ Hdef]]; exact (Hdef Hbi).
Qed.

(** Alignment + [\valid_read] under [mem_refines] entails CompCert
    [Mem.valid_access] and a successful [Mem.load]. *)
Theorem bridge_mem_refines_load_valid : forall amap m mm cb eb base chunk ofs,
  mem_refines amap m mm -> amap cb = Some base ->
  In eb mm -> b_base eb = base -> b_alive eb = true ->
  0 <= ofs -> ofs + size_chunk chunk <= b_size eb -> (align_chunk chunk | ofs) ->
  sem_valid_read mm (base + ofs) (size_chunk chunk) = true ->
  Mem.valid_access m chunk cb ofs Readable /\ exists v, Mem.load chunk m cb ofs = Some v.
Proof.
  intros amap m mm cb eb base chunk ofs Href Hcb Hin Hbase Hal Hofs Hbd Halign Hvr.
  pose proof (size_chunk_pos chunk) as Hpos.
  destruct (bridge_mem_refines_queries amap m mm cb eb base ofs (size_chunk chunk)
              Href Hcb Hin Hbase Hal Hofs ltac:(lia) Hbd) as [Hrp _].
  assert (Hva : Mem.valid_access m chunk cb ofs Readable) by (split; [exact (Hrp Hvr) | exact Halign]).
  split; [exact Hva | apply Mem.valid_access_load; exact Hva].
Qed.

(** Preservation across [Mem.alloc] + [rt_alloc]. *)
Theorem bridge_mem_refines_alloc : forall amap m mm sz m' cb_new base heap,
  mem_refines amap m mm ->
  Mem.alloc m 0 sz = (m', cb_new) -> 0 < sz ->
  Forall (disjoint (new_block base sz heap false)) mm ->
  (forall cb, amap cb <> Some base) ->
  let amap' := fun cb => if peq cb cb_new then Some base else amap cb in
  let mm' := rt_alloc mm base sz heap false in
  mem_refines amap' m' mm' /\ sem_valid mm' base sz = true.
Proof.
  intros amap m mm sz m' cb_new base heap [Hwf [Hblk [Hinj Hval]]] Halloc Hsz Hdis Hfresh amap' mm'.
  split; [|apply alloc_valid; exact Hsz].
  pose proof (Mem.fresh_block_alloc m 0 sz m' cb_new Halloc) as Hnb.
  pose proof (Mem.alloc_unchanged_on (fun _ _ => True) m 0 sz m' cb_new Halloc) as Hunc.
  repeat split.
  - constructor; assumption.
  - intros eb [<-|Hin].
    + exists cb_new; split; [unfold amap'; rewrite peq_true; reflexivity|].
      split; [intros _|intros H; discriminate].
      split; [eapply Mem.valid_new_block; eauto|].
      intros ofs Hofs; pose proof (Mem.perm_alloc_2 m 0 sz m' cb_new Halloc ofs Cur Hofs) as Hpf.
      repeat split; [eapply Mem.perm_implies; [exact Hpf | constructor]
                    |intros _; eapply Mem.perm_implies; [exact Hpf | constructor]
                    |simpl; discriminate].
    + destruct (Hblk eb Hin) as [cb [Hcb [Hlive Hdead]]].
      assert (Hne : cb <> cb_new) by (intro E; subst cb; exact (Hnb (Hval cb_new _ Hcb))).
      exists cb; split; [unfold amap'; rewrite peq_false by exact Hne; exact Hcb|].
      split.
      * intros Hal; destruct (Hlive Hal) as [Hv Hperm]; split; [eapply Mem.valid_block_alloc; eauto|].
        intros ofs Hofs; destruct (Hperm ofs Hofs) as [Hr [Hw Hdef]]; repeat split.
        -- eapply Mem.perm_alloc_1; eauto.
        -- intros Hro; eapply Mem.perm_alloc_1; [exact Halloc | exact (Hw Hro)].
        -- intros Hbi; rewrite (Mem.unchanged_on_contents _ _ _ Hunc cb ofs I Hr); exact (Hdef Hbi).
      * intros Hda ofs p Hofs Hp; eapply Hdead; [exact Hda | exact Hofs | eapply Mem.perm_alloc_4; eauto].
  - intros cb1 cb2 b0 H1 H2; unfold amap' in H1, H2.
    destruct (peq cb1 cb_new) as [->|Hne1]; destruct (peq cb2 cb_new) as [->|Hne2]; try reflexivity.
    + inversion H1; subst; exfalso; exact (Hfresh cb2 H2).
    + inversion H2; subst; exfalso; exact (Hfresh cb1 H1).
    + eapply Hinj; eauto.
  - intros cb b0 Hcb; unfold amap' in Hcb; destruct (peq cb cb_new) as [->|Hne];
      [eapply Mem.valid_new_block | eapply Mem.valid_block_alloc; [exact Halloc | eapply Hval]]; eauto.
Qed.

Lemma wf_mem_rt_free : forall mm base, wf_mem mm -> wf_mem (rt_free mm base).
Proof.
  intros mm base Hwf; induction Hwf as [|b m Hsz Hdis Hwf IH]; simpl; [constructor|].
  assert (Hdis_free : forall b0 m0, Forall (disjoint b0) m0 -> Forall (disjoint b0) (rt_free m0 base)).
  { intros b0 m0 Hf; induction Hf as [|b1 m1 Hd1 Hrest IHf]; simpl; [constructor|].
    destruct (Z.eqb (b_base b1) base); constructor; try assumption; unfold disjoint, end_of, kill in *; simpl; exact Hd1. }
  destruct (Z.eqb (b_base b) base); constructor; simpl; try assumption; apply Hdis_free; exact Hdis.
Qed.

Lemma in_rt_free_wf : forall mm base eb',
  wf_mem mm -> In eb' (rt_free mm base) ->
  (exists eb, In eb mm /\ b_base eb = base /\ eb' = kill eb) \/ (In eb' mm /\ b_base eb' <> base).
Proof.
  intros mm base eb' Hwf; induction Hwf as [|b m Hsz Hdis Hwf IH]; intros Hin; simpl in Hin; [contradiction|].
  destruct (Z.eqb_spec (b_base b) base) as [Heq|Hne]; simpl in Hin.
  - destruct Hin as [<-|Hin].
    + left; exists b; repeat split; [left; reflexivity | exact Heq].
    + right; split; [right; exact Hin|].
      intro E; pose proof (wf_mem_unique_base (b :: m) b eb' (wf_cons b m Hsz Hdis Hwf)
                             (or_introl eq_refl) (or_intror Hin) (eq_trans Heq (eq_sym E))) as Hu; subst eb'.
      rewrite Forall_forall in Hdis; specialize (Hdis b Hin); unfold disjoint, end_of in Hdis; lia.
  - destruct Hin as [<-|Hin]; [right; split; [left; reflexivity | exact Hne]|].
    destruct (IH Hin) as [[eb [Hin0 [Hb0 Heq0]]]|[Hin0 Hne0]];
      [left; exists eb; split; [right; exact Hin0 | auto] | right; split; [right; exact Hin0 | exact Hne0]].
Qed.

(** Preservation across [Mem.free] + [rt_free]. *)
Theorem bridge_mem_refines_free : forall amap m mm cb eb base m',
  mem_refines amap m mm -> amap cb = Some base ->
  In eb mm -> b_base eb = base -> b_alive eb = true ->
  Mem.free m cb 0 (b_size eb) = Some m' ->
  let mm' := rt_free mm base in
  mem_refines amap m' mm' /\
  sem_valid mm' base (b_size eb) = false /\
  (forall ofs p, 0 <= ofs < b_size eb -> ~ Mem.perm m' cb ofs Cur p).
Proof.
  intros amap m mm cb eb base m' [Hwf [Hblk [Hinj Hval]]] Hcb Hin Hbase Hal Hfree mm'.
  assert (Hsz : 0 < b_size eb) by (eapply wf_mem_pos_size; eauto).
  assert (Hfb : find_block mm base = Some eb).
  { apply find_block_unique_wf; try assumption. unfold in_block; rewrite Hbase; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
  pose proof (Mem.free_unchanged_on (fun b' _ => b' <> cb) m cb 0 (b_size eb) m' Hfree (fun _ _ H => H eq_refl)) as Hunc.
  repeat split.
  - apply wf_mem_rt_free; exact Hwf.
  - intros eb' Hin'; destruct (in_rt_free_wf mm base eb' Hwf Hin') as [[eb0 [Hin0 [Hb0 ->]]]|[Hin0 Hne0]].
    + assert (eb0 = eb) by (eapply wf_mem_unique_base; eauto; congruence); subst eb0.
      exists cb; split; [simpl; rewrite Hbase; exact Hcb|].
      split; [simpl; discriminate | intros _ ofs p Hofs; eapply Mem.perm_free_2; eauto].
    + destruct (Hblk eb' Hin0) as [cb' [Hcb' [Hlive Hdead]]].
      assert (Hnecb : cb' <> cb) by (intro E; subst; congruence).
      exists cb'; split; [exact Hcb'|].
      split.
      * intros Hal'; destruct (Hlive Hal') as [Hv Hperm]; split; [eapply Mem.valid_block_free_1; eauto|].
        intros ofs Hofs; destruct (Hperm ofs Hofs) as [Hr [Hw Hdef]]; repeat split.
        -- eapply Mem.perm_free_1; [exact Hfree | left; exact Hnecb | exact Hr].
        -- intros Hro; eapply Mem.perm_free_1; [exact Hfree | left; exact Hnecb | exact (Hw Hro)].
        -- intros Hbi; rewrite (Mem.unchanged_on_contents _ _ _ Hunc cb' ofs Hnecb Hr); exact (Hdef Hbi).
      * intros Hda ofs p Hofs Hp; eapply Hdead; [exact Hda | exact Hofs | eapply Mem.perm_free_3; eauto].
  - exact Hinj.
  - intros cb' b0 Hcb'; eapply Mem.valid_block_free_1; [exact Hfree | eapply Hval; eauto].
  - exact (proj1 (free_invalidates mm base base (b_size eb) eb Hwf Hfb Hbase Hsz)).
  - intros ofs p Hofs; eapply Mem.perm_free_2; eauto.
Qed.

Lemma wf_mem_rt_initialize : forall mm a n, wf_mem mm -> wf_mem (rt_initialize mm a n).
Proof.
  intros mm a n Hwf; induction Hwf as [|b m Hsz Hdis Hwf IH]; simpl; [constructor|].
  assert (Hdis_i : forall b0 m0, Forall (disjoint b0) m0 -> Forall (disjoint b0) (rt_initialize m0 a n)).
  { intros b0 m0 Hf; induction Hf as [|b1 m1 Hd1 Hrest IHf]; simpl; [constructor|].
    destruct (b_alive b1 && in_block b1 a); constructor; try assumption; unfold disjoint, end_of, set_init in *; simpl; exact Hd1. }
  destruct (b_alive b && in_block b a); constructor; simpl; try assumption; apply Hdis_i; exact Hdis.
Qed.

Lemma in_rt_initialize_wf : forall mm a n eb',
  wf_mem mm -> In eb' (rt_initialize mm a n) ->
  (exists eb, In eb mm /\ b_alive eb = true /\ in_block eb a = true /\ eb' = set_init eb (a - b_base eb) n) \/
  (In eb' mm /\ (b_alive eb' = false \/ in_block eb' a = false)).
Proof.
  intros mm a n eb' Hwf; induction Hwf as [|b m Hsz Hdis Hwf IH]; intros Hin; simpl in Hin; [contradiction|].
  destruct (b_alive b && in_block b a) eqn:E; simpl in Hin.
  - apply andb_prop in E as [Ha Hi]. destruct Hin as [<-|Hin].
    + left; exists b; repeat split; [left; reflexivity | exact Ha | exact Hi].
    + right; split; [right; exact Hin|]. right.
      rewrite Forall_forall in Hdis; specialize (Hdis eb' Hin).
      unfold in_block in Hi; apply andb_prop in Hi as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2.
      unfold in_block, disjoint, end_of in *; destruct (Z.leb_spec (b_base eb') a); destruct (Z.ltb_spec a (b_base eb' + b_size eb')); simpl; try reflexivity; lia.
  - destruct Hin as [<-|Hin].
    + right; split; [left; reflexivity|]; destruct (b_alive b); [right; exact E | left; reflexivity].
    + destruct (IH Hin) as [[eb [Hin0 [Ha0 [Hi0 ->]]]]|[Hin0 Hno]];
        [left; exists eb; split; [right; exact Hin0 | auto] | right; split; [right; exact Hin0 | exact Hno]].
Qed.

(** Preservation across [Mem.store] + [rt_initialize] and [Mem.load] consistency. *)
Theorem bridge_mem_refines_store_load : forall amap m mm cb eb base chunk ofs v m',
  mem_refines amap m mm -> amap cb = Some base ->
  In eb mm -> b_base eb = base -> b_alive eb = true ->
  0 <= ofs -> ofs + size_chunk chunk <= b_size eb ->
  Mem.store chunk m cb ofs v = Some m' ->
  Forall (fun mv => mv <> Undef) (encode_val chunk v) ->
  let mm' := rt_initialize mm (base + ofs) (size_chunk chunk) in
  mem_refines amap m' mm' /\
  sem_initialized mm' (base + ofs) (size_chunk chunk) = true /\
  Mem.load chunk m' cb ofs = Some (Val.load_result chunk v).
Proof.
  intros amap m mm cb eb base chunk ofs v m' [Hwf [Hblk [Hinj Hval]]] Hcb Hin Hbase Hal Hofs Hbd Hstore Hdefv mm'.
  pose proof (size_chunk_pos chunk) as Hpos.
  pose proof (Mem.store_mem_contents chunk m cb ofs v m' Hstore) as Hcont.
  assert (Hina : in_block eb (base + ofs) = true)
    by (unfold in_block; rewrite Hbase; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  assert (Hmem' : mem_refines amap m' mm').
  { repeat split.
    - apply wf_mem_rt_initialize; exact Hwf.
    - intros eb' Hin'; destruct (in_rt_initialize_wf mm (base + ofs) (size_chunk chunk) eb' Hwf Hin')
        as [[eb0 [Hin0 [Ha0 [Hi0 ->]]]]|[Hin0 Hno]].
      + assert (eb0 = eb) by (eapply find_block_same_base; eauto; eapply find_block_unique_wf; eauto); subst eb0.
        destruct (Hblk eb Hin) as [cb0 [Hcb0 [Hlive _]]]; rewrite Hbase in Hcb0.
        assert (cb0 = cb) by (eapply Hinj; eauto); subst cb0.
        destruct (Hlive Hal) as [Hv Hperm].
        exists cb; split; [simpl; rewrite Hbase; exact Hcb|].
        split; [intros _|simpl; rewrite Hal; discriminate].
        split; [eapply Mem.store_valid_block_1; eauto|].
        intros o Ho; destruct (Hperm o Ho) as [Hr [Hw Hdef]]; repeat split.
        * eapply Mem.perm_store_1; eauto.
        * intros Hro; eapply Mem.perm_store_1; [exact Hstore | exact (Hw Hro)].
        * simpl; rewrite Hbase; replace (base + ofs - base) with ofs by lia.
          rewrite Hcont, PMap.gss.
          destruct ((ofs <=? o) && (o <? ofs + size_chunk chunk)) eqn:Hrng.
          -- intros _; apply andb_prop in Hrng as [Hr1 Hr2]; apply Z.leb_le in Hr1; apply Z.ltb_lt in Hr2.
             assert (Hinmv : In (ZMap.get o (Mem.setN (encode_val chunk v) ofs (Mem.mem_contents m) !! cb))
                                (encode_val chunk v)).
             { apply Mem.setN_in; rewrite encode_val_length, <- size_chunk_conv; lia. }
             rewrite Forall_forall in Hdefv; exact (Hdefv _ Hinmv).
          -- intros Hbi; rewrite Mem.setN_outside; [exact (Hdef Hbi)|].
             rewrite encode_val_length, <- size_chunk_conv.
             destruct (Z.leb_spec ofs o); destruct (Z.ltb_spec o (ofs + size_chunk chunk)); simpl in Hrng; try discriminate; lia.
      + destruct (Hblk eb' Hin0) as [cb' [Hcb' [Hlive Hdead]]].
        assert (Hne : cb' <> cb).
        { intro E; subst cb'; assert (b_base eb' = base) by congruence.
          assert (eb' = eb) by (eapply wf_mem_unique_base; eauto; congruence); subst eb'.
          destruct Hno; congruence. }
        exists cb'; split; [exact Hcb'|].
        split.
        * intros Hal'; destruct (Hlive Hal') as [Hv Hperm]; split; [eapply Mem.store_valid_block_1; eauto|].
          intros o Ho; destruct (Hperm o Ho) as [Hr [Hw Hdef]]; repeat split.
          -- eapply Mem.perm_store_1; eauto.
          -- intros Hro; eapply Mem.perm_store_1; [exact Hstore | exact (Hw Hro)].
          -- intros Hbi; rewrite Hcont, PMap.gso by exact Hne; exact (Hdef Hbi).
        * intros Hda o p Ho Hp; eapply Hdead; [exact Hda | exact Ho | eapply Mem.perm_store_2; eauto].
    - exact Hinj.
    - intros cb' b0 Hcb'; eapply Mem.store_valid_block_1; [exact Hstore | eapply Hval; eauto]. }
  split; [exact Hmem' | split; [|eapply Mem.load_store_same; exact Hstore]].
  (* sem_initialized on mm' *)
  assert (Hinit_in : In (set_init eb (base + ofs - b_base eb) (size_chunk chunk)) mm').
  { unfold mm'; clear Hmem' Hcont Hstore Hdefv Hblk Hinj Hval Hcb.
    induction Hwf as [|b m0 Hsz0 Hdis0 Hwf0 IH]; [destruct Hin|]; simpl.
    destruct Hin as [<-|Hin].
    - rewrite Hal, Hina; left; reflexivity.
    - destruct (b_alive b && in_block b (base + ofs)) eqn:E.
      + exfalso; apply andb_prop in E as [_ Hb].
        rewrite Forall_forall in Hdis0; specialize (Hdis0 eb Hin).
        unfold in_block in Hb, Hina; apply andb_prop in Hb as [Hb1 Hb2]; apply andb_prop in Hina as [He1 He2];
          apply Z.leb_le in Hb1; apply Z.ltb_lt in Hb2; apply Z.leb_le in He1; apply Z.ltb_lt in He2;
          unfold disjoint, end_of in Hdis0; lia.
      + right; exact (IH Hin). }
  set (eb1 := set_init eb (base + ofs - b_base eb) (size_chunk chunk)) in *.
  assert (Hfb1 : find_block mm' (base + ofs) = Some eb1).
  { apply find_block_unique_wf; [exact (proj1 Hmem') | exact Hinit_in | exact Hal | exact Hina]. }
  unfold sem_initialized, range_in_block; rewrite Hfb1.
  destruct (Z.leb_spec (size_chunk chunk) 0); [lia|]; simpl.
  destruct (Z.leb_spec (base + ofs + size_chunk chunk) (b_base eb + b_size eb)); [|lia].
  apply all_init_from_true; intros o Ho; unfold eb1, set_init in *; simpl in *; rewrite Z2Nat.id in Ho by lia.
  destruct (Z.leb_spec (base + ofs - b_base eb) o); [|lia]; destruct (Z.ltb_spec o (base + ofs - b_base eb + size_chunk chunk)); [reflexivity | lia].
Qed.

(** Defined integer values have no [Undef] bytes when encoded by CompCert. *)
Theorem bridge_encode_val_int32_defined : forall i,
  Forall (fun mv => mv <> Undef) (encode_val Mint32 (Vint i)).
Proof.
  intros i; unfold encode_val; destruct Archi.ptr64;
    repeat constructor; discriminate.
Qed.

(** CompCert's permission predicate holds vacuously on an empty range, like
    [sem_initialized] and the verified runtime; the upstream runtime does not. *)
Theorem bridge_empty_range_vacuous : forall m b lo mm a,
  Mem.range_perm m b lo lo Cur Readable /\
  sem_initialized mm a 0 = true /\ rac_initialized mm a 0 = true.
Proof.
  intros m b lo mm a. split; [intros ofs Hofs; lia | split; reflexivity].
Qed.

Theorem bridge_empty_range_upstream_disagrees :
  ~ (forall mm a, rac_initialized_upstream mm a 0 = true).
Proof. intros H. specialize (H [] 0). vm_compute in H. discriminate. Qed.

(** Word accesses require alignment in CompCert's memory model: an 8-byte
    access at an odd offset is not a valid access (#190). *)
Theorem bridge_misaligned_word_access : forall m b p,
  ~ Mem.valid_access m Mint64 b 1 p.
Proof.
  intros m b p [_ Hd]. change (align_chunk Mint64) with 8 in Hd. destruct Hd as [k Hk]. lia.
Qed.

Theorem bridge_aligned_word_access_alloc : forall m sz m' b,
  Mem.alloc m 0 sz = (m', b) -> 8 <= sz -> Mem.valid_access m' Mint64 b 0 Freeable.
Proof.
  intros m sz m' b H Hsz. eapply Mem.valid_access_alloc_same; [exact H | lia | simpl; lia |].
  simpl. apply Z.divide_0_r.
Qed.

(* ========================================================================= *)
(* Section 4: ClightBigstep worked examples                                   *)
(* ========================================================================= *)

(** Function-entry predicate of the big-step semantics (Clight1 / Clight2). *)
Definition fentry : Type :=
  genv -> function -> list val -> Memory.mem -> env -> temp_env -> Memory.mem -> Prop.

(** [r = (y != 0) ? x / y : 0] -- the RTE-guarded division of
    [EacslTranslate.binop_guard]. *)
Definition s_guarded_div (r x y : ident) : statement :=
  Sifthenelse (Ebinop One (Etempvar y tint) (Econst_int Int.zero tint) tint)
    (Sset r (Ebinop Odiv (Etempvar x tint) (Etempvar y tint) tint))
    (Sset r (Econst_int Int.zero tint)).

Definition s_unguarded_div (r x y : ident) : statement :=
  Sset r (Ebinop Odiv (Etempvar x tint) (Etempvar y tint) tint).

Theorem bridge_exec_guarded_div_zero : forall (fe : fentry) (ge : genv)
    e le m r x y vx,
  le ! x = Some (Vint vx) -> le ! y = Some (Vint Int.zero) ->
  exec_stmt fe ge e le m (s_guarded_div r x y) E0 (PTree.set r (Vint Int.zero) le) m Out_normal.
Proof.
  intros fe ge e le m r x y vx Hx Hy. unfold s_guarded_div.
  eapply exec_Sifthenelse with (v1 := Vint Int.zero) (b := false).
  - eapply eval_Ebinop; [constructor; exact Hy | constructor | reflexivity].
  - reflexivity.
  - simpl. constructor. constructor.
Qed.

Theorem bridge_unguarded_div_zero_stuck : forall (fe : fentry) (ge : genv)
    e le m r x y vx,
  le ! x = Some (Vint vx) -> le ! y = Some (Vint Int.zero) ->
  ~ exists t le' m' out, exec_stmt fe ge e le m (s_unguarded_div r x y) t le' m' out.
Proof.
  intros fe ge e le m r x y vx Hx Hy [t [le' [m' [out H]]]]. unfold s_unguarded_div in H.
  inversion H; subst.
  match goal with He : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inversion He; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar x _) _ |- _ => inversion H1; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar y _) _ |- _ => inversion H1; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with Hs : sem_binary_operation _ Odiv ?v1 _ ?v2 _ _ = Some _ |- _ =>
    assert (E1 : v1 = Vint vx) by congruence; assert (E2 : v2 = Vint Int.zero) by congruence;
    subst v1 v2;
    unfold sem_binary_operation, Cop.sem_div, sem_binarith, tint in Hs;
    rewrite !sem_cast_int32 in Hs; cbv beta iota in Hs;
    rewrite Int.eq_true in Hs; simpl in Hs; discriminate
  end.
Qed.

(** [c ? *p : 0] with [c == 0] and [p == NULL]: the guarded conditional
    executes normally; the upstream registration [tmp = *p] evaluated before
    it has no execution. *)
Definition s_guarded_deref (r c p : ident) : statement :=
  Sifthenelse (Etempvar c tint) (Sset r (Ederef (Etempvar p tptr) tint)) (Sset r (Econst_int Int.zero tint)).

Definition s_registered_deref (r c p tmp : ident) : statement :=
  Ssequence (Sset tmp (Ederef (Etempvar p tptr) tint)) (s_guarded_deref r c p).

Theorem bridge_exec_guarded_deref_null : forall (fe : fentry) (ge : genv)
    e le m r c p,
  le ! c = Some (Vint Int.zero) -> le ! p = Some (Vlong Int64.zero) ->
  exec_stmt fe ge e le m (s_guarded_deref r c p) E0 (PTree.set r (Vint Int.zero) le) m Out_normal.
Proof.
  intros fe ge e le m r c p Hc Hp. unfold s_guarded_deref.
  eapply exec_Sifthenelse with (v1 := Vint Int.zero) (b := false).
  - constructor; exact Hc.
  - reflexivity.
  - simpl. constructor. constructor.
Qed.

Theorem bridge_registered_deref_null_stuck : forall (fe : fentry) (ge : genv)
    e le m r c p tmp,
  le ! p = Some (Vlong Int64.zero) ->
  ~ exists t le' m' out, exec_stmt fe ge e le m (s_registered_deref r c p tmp) t le' m' out.
Proof.
  intros fe ge e le m r c p tmp Hp [t [le' [m' [out H]]]]. unfold s_registered_deref in H.
  assert (Hs : forall t1 le1 m1 out1,
             ~ exec_stmt fe ge e le m (Sset tmp (Ederef (Etempvar p tptr) tint)) t1 le1 m1 out1).
  { intros t1 le1 m1 out1 Hx. inversion Hx; subst.
    match goal with He : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inversion He; subst end.
    match goal with Hl : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inversion Hl; subst end.
    match goal with He : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inversion He; subst end.
    - congruence.
    - match goal with Hl : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inversion Hl end. }
  inversion H; subst; eapply Hs; eassumption.
Qed.

(** The bounded quantifier loop of [loops.ml] on an empty range
    ([h < i] at entry): the guard breaks immediately. *)
Definition s_forall_loop (i h : ident) (body : statement) : statement :=
  Sloop (Ssequence (Sifthenelse (Ebinop Ole (Etempvar i tint) (Etempvar h tint) tint) Sskip Sbreak) body)
        Sskip.

Theorem bridge_exec_empty_quantifier_loop : forall (fe : fentry) (ge : genv)
    e le m i h body l hh,
  le ! i = Some (Vint (Int.repr l)) -> le ! h = Some (Vint (Int.repr hh)) ->
  in_cint 32 true l = true -> in_cint 32 true hh = true -> hh < l ->
  exec_stmt fe ge e le m (s_forall_loop i h body) E0 le m Out_normal.
Proof.
  intros fe ge e le m i h body l hh Hi Hh Hl Hhh Hlt. unfold s_forall_loop.
  eapply exec_Sloop_stop1; [| constructor].
  eapply exec_Sseq_2; [| discriminate].
  eapply exec_Sifthenelse with (v1 := Vint Int.zero) (b := false).
  - eapply eval_Ebinop; [constructor; exact Hi | constructor; exact Hh |].
    unfold sem_binary_operation, Cop.sem_cmp, sem_binarith, tint. simpl.
    try rewrite !sem_cast_int32. cbv beta iota. simpl.
    unfold Int.cmp, Int.lt. rewrite (bridge_in_cint_int32 l Hl), (bridge_in_cint_int32 hh Hhh).
    destruct (zlt hh l); [reflexivity | lia].
  - reflexivity.
  - simpl. constructor.
Qed.

(** Bounded quantifier loop with counter increment and result flag [res] on a
    non-empty range [[l .. hh]]: iterates from [l] through [hh] and exits
    normally with [i = hh + 1] and [res] unchanged when [check_expr] holds
    on every index. *)
Definition s_forall_range_loop (i h res : ident) (check_expr : expr) : statement :=
  Sloop
    (Ssequence
       (Sifthenelse (Ebinop Ole (Etempvar i tint) (Etempvar h tint) tint) Sskip Sbreak)
       (Sifthenelse check_expr Sskip (Ssequence (Sset res (Econst_int Int.zero tint)) Sbreak)))
    (Sset i (Ebinop Oadd (Etempvar i tint) (Econst_int Int.one tint) tint)).

Lemma eval_le_int32 : forall ge e le m i h l hh,
  le ! i = Some (Vint (Int.repr l)) -> le ! h = Some (Vint (Int.repr hh)) ->
  in_cint 32 true l = true -> in_cint 32 true hh = true ->
  eval_expr ge e le m (Ebinop Ole (Etempvar i tint) (Etempvar h tint) tint)
    (Val.of_bool (l <=? hh)).
Proof.
  intros ge e le m i h l hh Hi Hh Hl Hhh.
  eapply eval_Ebinop; [constructor; exact Hi | constructor; exact Hh|].
  unfold sem_binary_operation, Cop.sem_cmp, sem_binarith, tint; simpl.
  try rewrite !sem_cast_int32; cbv beta iota; simpl.
  unfold Int.cmp, Int.lt; rewrite (bridge_in_cint_int32 l Hl), (bridge_in_cint_int32 hh Hhh).
  destruct (zlt hh l); destruct (Z.leb_spec l hh); try lia; reflexivity.
Qed.

Lemma exec_forall_range_loop_aux : forall (fe : fentry) (ge : genv) e m i h res check_expr hh k,
  i <> h -> i <> res -> h <> res -> typeof check_expr = tint ->
  forall l le,
  k = Z.to_nat (hh - l + 1) ->
  l <= hh + 1 ->
  in_cint 32 true l = true -> in_cint 32 true hh = true -> in_cint 32 true (hh + 1) = true ->
  le ! i = Some (Vint (Int.repr l)) -> le ! h = Some (Vint (Int.repr hh)) ->
  (forall j, l <= j <= hh ->
     eval_expr ge e (PTree.set i (Vint (Int.repr j)) le) m check_expr (Vint Int.one)) ->
  exec_stmt fe ge e le m (s_forall_range_loop i h res check_expr) E0
    (if Z.eqb l (hh + 1) then le else PTree.set i (Vint (Int.repr (hh + 1))) le) m Out_normal.
Proof.
  intros fe ge e m i h res check_expr hh k Hih Hir Hhr Htyc.
  induction k as [|k IH]; intros l le Hk Hle Hl Hhh Hhh1 Hi Hh Hchk.
  - assert (E : l = hh + 1) by lia; subst l; rewrite Z.eqb_refl.
    unfold s_forall_range_loop; eapply exec_Sloop_stop1; [|constructor].
    eapply exec_Sseq_2; [|discriminate].
    eapply exec_Sifthenelse with (v1 := Vint Int.zero) (b := false); [|reflexivity | simpl; constructor].
    pose proof (eval_le_int32 ge e le m i h (hh + 1) hh Hi Hh Hl Hhh) as Hev.
    assert (Hgt : (hh + 1 <=? hh) = false) by (apply Z.leb_gt; lia); rewrite Hgt in Hev; exact Hev.
  - assert (Hlt : l <= hh) by lia.
    assert (Hne : (l =? hh + 1) = false) by (apply Z.eqb_neq; lia); rewrite Hne.
    assert (Hl1_in : in_cint 32 true (l + 1) = true).
    { unfold in_cint, cint_min, cint_max in *; simpl in *;
      apply andb_prop in Hl as [Hl1 Hl2]; apply andb_prop in Hhh1 as [Hh1 Hh2];
      apply Z.leb_le in Hl1; apply Z.leb_le in Hl2; apply Z.leb_le in Hh1; apply Z.leb_le in Hh2;
      apply andb_true_intro; split; apply Z.leb_le; lia. }
    set (le1 := PTree.set i (Vint (Int.repr (l + 1))) le).
    assert (Hset_eq : PTree.set i (Vint (Int.repr l)) le = le).
    { apply PTree.extensionality; intros id; destruct (peq id i) as [->|Hneq];
        [rewrite PTree.gss, Hi; reflexivity | rewrite PTree.gso by exact Hneq; reflexivity]. }
    assert (Hle1_step : exec_stmt fe ge e le m
              (Sset i (Ebinop Oadd (Etempvar i tint) (Econst_int Int.one tint) tint)) E0 le1 m Out_normal).
    { unfold le1; constructor; eapply eval_Ebinop; [constructor; exact Hi | constructor|].
      unfold sem_binary_operation, Cop.sem_add, sem_binarith, tint; simpl.
      rewrite !sem_cast_int32; cbv beta iota; rewrite Int.add_signed, (bridge_in_cint_int32 l Hl); reflexivity. }
    assert (Hbody : exec_stmt fe ge e le m
              (Ssequence
                 (Sifthenelse (Ebinop Ole (Etempvar i tint) (Etempvar h tint) tint) Sskip Sbreak)
                 (Sifthenelse check_expr Sskip (Ssequence (Sset res (Econst_int Int.zero tint)) Sbreak)))
              E0 le m Out_normal).
    { replace E0 with (E0 ** E0) by reflexivity; eapply exec_Sseq_1.
      - eapply exec_Sifthenelse with (v1 := Vint Int.one) (b := true);
          [|reflexivity | simpl; constructor].
        pose proof (eval_le_int32 ge e le m i h l hh Hi Hh Hl Hhh) as Hev.
        assert (Hle_b : (l <=? hh) = true) by (apply Z.leb_le; lia); rewrite Hle_b in Hev; exact Hev.
      - eapply exec_Sifthenelse with (v1 := Vint Int.one) (b := true);
          [|rewrite Htyc; reflexivity | simpl; constructor].
        specialize (Hchk l ltac:(lia)); rewrite Hset_eq in Hchk; exact Hchk. }
    assert (Htail : exec_stmt fe ge e le1 m (s_forall_range_loop i h res check_expr) E0
                      (PTree.set i (Vint (Int.repr (hh + 1))) le) m Out_normal).
    { assert (Hrec := IH (l + 1) le1 ltac:(lia) ltac:(lia) Hl1_in Hhh Hhh1).
      assert (Hi1 : le1 ! i = Some (Vint (Int.repr (l + 1)))) by (unfold le1; rewrite PTree.gss; reflexivity).
      assert (Hh1 : le1 ! h = Some (Vint (Int.repr hh))) by (unfold le1; rewrite PTree.gso by auto; exact Hh).
      assert (Hchk1 : forall j, l + 1 <= j <= hh ->
                eval_expr ge e (PTree.set i (Vint (Int.repr j)) le1) m check_expr (Vint Int.one)).
      { intros j Hj; replace (PTree.set i (Vint (Int.repr j)) le1) with (PTree.set i (Vint (Int.repr j)) le)
          by (unfold le1; apply PTree.extensionality; intros id; destruct (peq id i) as [->|Hneq];
              [rewrite !PTree.gss; reflexivity | rewrite !PTree.gso by exact Hneq; reflexivity]).
        apply Hchk; lia. }
      specialize (Hrec Hi1 Hh1 Hchk1).
      destruct (Z.eqb_spec (l + 1) (hh + 1)) as [Ee|Ene].
      - unfold le1 in *; rewrite Ee in *; exact Hrec.
      - replace (PTree.set i (Vint (Int.repr (hh + 1))) le1)
          with (PTree.set i (Vint (Int.repr (hh + 1))) le) in Hrec
          by (unfold le1; apply PTree.extensionality; intros id; destruct (peq id i) as [->|Hneq];
              [rewrite !PTree.gss; reflexivity | rewrite !PTree.gso by exact Hneq; reflexivity]).
        exact Hrec. }
    unfold s_forall_range_loop; replace E0 with (E0 ** (E0 ** E0)) by reflexivity.
    eapply exec_Sloop_loop; [exact Hbody | constructor | exact Hle1_step | exact Htail].
Qed.

Theorem bridge_exec_nonempty_quantifier_loop : forall (fe : fentry) (ge : genv)
    e le m i h res check_expr l hh,
  i <> h -> i <> res -> h <> res -> typeof check_expr = tint ->
  l <= hh ->
  in_cint 32 true l = true -> in_cint 32 true hh = true -> in_cint 32 true (hh + 1) = true ->
  le ! i = Some (Vint (Int.repr l)) -> le ! h = Some (Vint (Int.repr hh)) ->
  (forall j, l <= j <= hh ->
     eval_expr ge e (PTree.set i (Vint (Int.repr j)) le) m check_expr (Vint Int.one)) ->
  exec_stmt fe ge e le m (s_forall_range_loop i h res check_expr) E0
    (PTree.set i (Vint (Int.repr (hh + 1))) le) m Out_normal.
Proof.
  intros fe ge e le m i h res check_expr l hh Hih Hir Hhr Htyc Hle Hl Hhh Hhh1 Hi Hh Hchk.
  pose proof (exec_forall_range_loop_aux fe ge e m i h res check_expr hh (Z.to_nat (hh - l + 1))
                Hih Hir Hhr Htyc l le eq_refl ltac:(lia) Hl Hhh Hhh1 Hi Hh Hchk) as Hx.
  assert (Hne : (l =? hh + 1) = false) by (apply Z.eqb_neq; lia); rewrite Hne in Hx; exact Hx.
Qed.

