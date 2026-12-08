(** * CilCompCertBridge: Cil_core against upstream CompCert 3.18

    Direct imports of [coq-compcert.3.18] ([Integers], [Floats], [Values],
    [Memory], [Ctypes], [Cop], [Clight], [ClightBigstep]); no mirror.

    - Section 1: integer folding against [Cop] across all 32-bit ([int],
      [unsigned int]) and 64-bit ([long], [unsigned long], [long long],
      [unsigned long long]) promoted integer kinds and all 16 non-lazy
      binary operations of [CilConstFold.binop]: arithmetic ([+], [-], [*]),
      division ([/]), remainder ([%]), shifts ([<<], [>>]), bitwise ([&],
      [|], [^]), and comparisons ([==], [!=], [<], [>], [<=], [>=]).
      [Cop] has no value exactly where the folder refuses [/], [%], and
      [>>] (zero divisor, [MIN / -1], shift counts outside [0 .. width - 1]).
      [Cop] wraps signed [+], [-], [*] and [<<] (it models the target, not
      ISO C): there the strict semantics of [CilConstFold.eval] is the
      reference and [Cop] agrees with the truncating upstream folder.
    - Section 2: casts: general [bridge_need_cast] over all 12x12 integer
      kind pairs against [Cop.sem_cast], narrowing counterexample, integer
      to [float] and [_Bool] conversions against [Cop.sem_cast].
    - Section 3: layout: scalar sizes and alignments of [x86_64] against
      [Ctypes.sizeof] / [Ctypes.alignof], and [CilLayout.layout_from]
      against [Ctypes.bitsizeof_struct] for every struct made of plain and
      [int]-sized bit-field members; [Ctypes.field_offset] examples.
    - Section 4: [ClightBigstep.exec_stmt]: [r = 6 / 3] executes as folded;
      [r = INT_MIN / -1] and [r = 0 * (x / 0)] have no execution while
      the statements produced by the upstream folder ([r = INT_MIN],
      [r = 0]) execute. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Errors Values AST Events Globalenvs Memory.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilVerified Require Import CilTypes CilConstFold CilFloatFold CilLayout.

Import ListNotations.
Open Scope Z_scope.

Local Definition tint : type := Tint I32 Signed noattr.

Definition ctype_of (k : ikind) : type :=
  match k with
  | IBool => Tint Ctypes.IBool Unsigned noattr
  | IChar | ISChar => Tint I8 Signed noattr
  | IUChar => Tint I8 Unsigned noattr
  | IShort => Tint I16 Signed noattr
  | IUShort => Tint I16 Unsigned noattr
  | IInt => Tint I32 Signed noattr
  | IUInt => Tint I32 Unsigned noattr
  | ILong | ILongLong => Tlong Signed noattr
  | IULong | IULongLong => Tlong Unsigned noattr
  end.

Definition cval_of (k : ikind) (v : Z) : val :=
  match k with
  | ILong | IULong | ILongLong | IULongLong => Vlong (Int64.repr v)
  | _ => Vint (Int.repr v)
  end.

Definition cop_binop (op : binop) : option binary_operation :=
  match op with
  | OAdd => Some Oadd
  | OSub => Some Osub
  | OMul => Some Omul
  | ODiv => Some Odiv
  | OMod => Some Omod
  | OShl => Some Oshl
  | OShr => Some Oshr
  | OBAnd => Some Oand
  | OBOr => Some Oor
  | OBXor => Some Oxor
  | OEq => Some Oeq
  | ONe => Some One
  | OLt => Some Olt
  | OGt => Some Ogt
  | OLe => Some Ole
  | OGe => Some Oge
  | OLAnd | OLOr => None
  end.

Definition binop_res_kind (op : binop) (k : ikind) : ikind :=
  match op with
  | OEq | ONe | OLt | OGt | OLe | OGe => IInt
  | _ => k
  end.

(* ========================================================================= *)
(* Section 1: integer folding -> Cop (32-bit and 64-bit promoted kinds)      *)
(* ========================================================================= *)

Lemma int_range_x86_64 : forall v,
  in_ik x86_64 IInt v = true <-> Int.min_signed <= v <= Int.max_signed.
Proof.
  intros v. unfold in_ik. simpl. change Int.min_signed with (-2147483648).
  change Int.max_signed with 2147483647. rewrite andb_true_iff, !Z.leb_le. tauto.
Qed.

Lemma uint_range_x86_64 : forall v,
  in_ik x86_64 IUInt v = true <-> 0 <= v <= Int.max_unsigned.
Proof.
  intros v. unfold in_ik. simpl. change Int.max_unsigned with 4294967295.
  rewrite andb_true_iff, !Z.leb_le. tauto.
Qed.

Lemma long_range_x86_64 : forall v,
  in_ik x86_64 ILong v = true <-> Int64.min_signed <= v <= Int64.max_signed.
Proof.
  intros v. unfold in_ik. simpl.
  change Int64.min_signed with (-9223372036854775808).
  change Int64.max_signed with 9223372036854775807.
  rewrite andb_true_iff, !Z.leb_le. tauto.
Qed.

Lemma ulong_range_x86_64 : forall v,
  in_ik x86_64 IULong v = true <-> 0 <= v <= Int64.max_unsigned.
Proof.
  intros v. unfold in_ik. simpl.
  change Int64.max_unsigned with 18446744073709551615.
  rewrite andb_true_iff, !Z.leb_le. tauto.
Qed.

Lemma sem_cast_int32 : forall i m,
  sem_cast (Vint i) (Tint I32 Signed noattr) (Tint I32 Signed noattr) m = Some (Vint i).
Proof. intros; reflexivity. Qed.

Lemma sem_cast_uint32 : forall i m,
  sem_cast (Vint i) (Tint I32 Unsigned noattr) (Tint I32 Unsigned noattr) m = Some (Vint i).
Proof. intros; reflexivity. Qed.

Lemma sem_cast_int64 : forall i m,
  sem_cast (Vlong i) (Tlong Signed noattr) (Tlong Signed noattr) m = Some (Vlong i).
Proof. intros; reflexivity. Qed.

Lemma sem_cast_uint64 : forall i m,
  sem_cast (Vlong i) (Tlong Unsigned noattr) (Tlong Unsigned noattr) m = Some (Vlong i).
Proof. intros; reflexivity. Qed.

Lemma signed_repr_in : forall v, in_ik x86_64 IInt v = true -> Int.signed (Int.repr v) = v.
Proof. intros v H. apply Int.signed_repr, int_range_x86_64, H. Qed.

Lemma unsigned_repr_in : forall v, in_ik x86_64 IUInt v = true -> Int.unsigned (Int.repr v) = v.
Proof. intros v H. apply Int.unsigned_repr, uint_range_x86_64, H. Qed.

Lemma signed64_repr_in : forall v, in_ik x86_64 ILong v = true -> Int64.signed (Int64.repr v) = v.
Proof. intros v H. apply Int64.signed_repr, long_range_x86_64, H. Qed.

Lemma unsigned64_repr_in : forall v, in_ik x86_64 IULong v = true -> Int64.unsigned (Int64.repr v) = v.
Proof. intros v H. apply Int64.unsigned_repr, ulong_range_x86_64, H. Qed.

Lemma int_repr_wrap32 : forall s x, Int.repr (wrap_bits 32 s x) = Int.repr x.
Proof.
  intros s x. apply Int.eqm_samerepr. unfold wrap_bits, Int.eqm, Zbits.eqmod.
  change Int.modulus with 4294967296.
  change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 32) with 4294967296.
  destruct s.
  - exists (- ((x + 2147483648) / 4294967296)).
    pose proof (Z.div_mod (x + 2147483648) 4294967296 ltac:(lia)). lia.
  - exists (- (x / 4294967296)).
    pose proof (Z.div_mod x 4294967296 ltac:(lia)). lia.
Qed.

Lemma int64_repr_wrap64 : forall s x, Int64.repr (wrap_bits 64 s x) = Int64.repr x.
Proof.
  intros s x. apply Int64.eqm_samerepr. unfold wrap_bits, Int64.eqm, Zbits.eqmod.
  change Int64.modulus with 18446744073709551616.
  change (2 ^ (64 - 1)) with 9223372036854775808. change (2 ^ 64) with 18446744073709551616.
  destruct s.
  - exists (- ((x + 9223372036854775808) / 18446744073709551616)).
    pose proof (Z.div_mod (x + 9223372036854775808) 18446744073709551616 ltac:(lia)). lia.
  - exists (- (x / 18446744073709551616)).
    pose proof (Z.div_mod x 18446744073709551616 ltac:(lia)). lia.
Qed.

Lemma int_repr_mod32 : forall x, Int.repr (x mod Z.pow_pos 2 32) = Int.repr x.
Proof. intros x. exact (int_repr_wrap32 false x). Qed.

Lemma int_repr_wrap32_s : forall x,
  Int.repr ((x + Z.pow_pos 2 31) mod Z.pow_pos 2 32 - Z.pow_pos 2 31) = Int.repr x.
Proof. intros x. exact (int_repr_wrap32 true x). Qed.

Lemma int64_repr_mod64 : forall x, Int64.repr (x mod Z.pow_pos 2 64) = Int64.repr x.
Proof. intros x. exact (int64_repr_wrap64 false x). Qed.

Lemma int64_repr_wrap64_s : forall x,
  Int64.repr ((x + Z.pow_pos 2 63) mod Z.pow_pos 2 64 - Z.pow_pos 2 63) = Int64.repr x.
Proof. intros x. exact (int64_repr_wrap64 true x). Qed.

Lemma int_add_repr : forall a b, Int.add (Int.repr a) (Int.repr b) = Int.repr (a + b).
Proof.
  intros a b. unfold Int.add. apply Int.eqm_samerepr.
  apply Int.eqm_add; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Lemma int_sub_repr : forall a b, Int.sub (Int.repr a) (Int.repr b) = Int.repr (a - b).
Proof.
  intros a b. unfold Int.sub. apply Int.eqm_samerepr.
  apply Int.eqm_sub; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Lemma int_mul_repr : forall a b, Int.mul (Int.repr a) (Int.repr b) = Int.repr (a * b).
Proof.
  intros a b. unfold Int.mul. apply Int.eqm_samerepr.
  apply Int.eqm_mult; apply Int.eqm_sym, Int.eqm_unsigned_repr.
Qed.

Lemma int64_add_repr : forall a b, Int64.add (Int64.repr a) (Int64.repr b) = Int64.repr (a + b).
Proof.
  intros a b. unfold Int64.add. apply Int64.eqm_samerepr.
  apply Int64.eqm_add; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma int64_sub_repr : forall a b, Int64.sub (Int64.repr a) (Int64.repr b) = Int64.repr (a - b).
Proof.
  intros a b. unfold Int64.sub. apply Int64.eqm_samerepr.
  apply Int64.eqm_sub; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma int64_mul_repr : forall a b, Int64.mul (Int64.repr a) (Int64.repr b) = Int64.repr (a * b).
Proof.
  intros a b. unfold Int64.mul. apply Int64.eqm_samerepr.
  apply Int64.eqm_mult; apply Int64.eqm_sym, Int64.eqm_unsigned_repr.
Qed.

Lemma int_and_repr : forall a b, Int.and (Int.repr a) (Int.repr b) = Int.repr (Z.land a b).
Proof.
  intros a b. apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_and by exact Hi. rewrite !Int.testbit_repr by exact Hi.
  rewrite Z.land_spec. reflexivity.
Qed.

Lemma int_or_repr : forall a b, Int.or (Int.repr a) (Int.repr b) = Int.repr (Z.lor a b).
Proof.
  intros a b. apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_or by exact Hi. rewrite !Int.testbit_repr by exact Hi.
  rewrite Z.lor_spec. reflexivity.
Qed.

Lemma int_xor_repr : forall a b, Int.xor (Int.repr a) (Int.repr b) = Int.repr (Z.lxor a b).
Proof.
  intros a b. apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_xor by exact Hi. rewrite !Int.testbit_repr by exact Hi.
  rewrite Z.lxor_spec. reflexivity.
Qed.

Lemma int64_and_repr : forall a b, Int64.and (Int64.repr a) (Int64.repr b) = Int64.repr (Z.land a b).
Proof.
  intros a b. apply Int64.same_bits_eq; intros i Hi.
  rewrite Int64.bits_and by exact Hi. rewrite !Int64.testbit_repr by exact Hi.
  rewrite Z.land_spec. reflexivity.
Qed.

Lemma int64_or_repr : forall a b, Int64.or (Int64.repr a) (Int64.repr b) = Int64.repr (Z.lor a b).
Proof.
  intros a b. apply Int64.same_bits_eq; intros i Hi.
  rewrite Int64.bits_or by exact Hi. rewrite !Int64.testbit_repr by exact Hi.
  rewrite Z.lor_spec. reflexivity.
Qed.

Lemma int64_xor_repr : forall a b, Int64.xor (Int64.repr a) (Int64.repr b) = Int64.repr (Z.lxor a b).
Proof.
  intros a b. apply Int64.same_bits_eq; intros i Hi.
  rewrite Int64.bits_xor by exact Hi. rewrite !Int64.testbit_repr by exact Hi.
  rewrite Z.lxor_spec. reflexivity.
Qed.

Lemma int_shl_repr : forall a b, 0 <= b < 32 ->
  Int.shl (Int.repr a) (Int.repr b) = Int.repr (a * 2 ^ b).
Proof.
  intros a b Hb. unfold Int.shl.
  rewrite (Int.unsigned_repr b) by (change Int.max_unsigned with 4294967295; lia).
  rewrite Z.shiftl_mul_pow2 by lia.
  apply Int.eqm_samerepr.
  apply Int.eqm_mult; [apply Int.eqm_sym, Int.eqm_unsigned_repr | apply Int.eqm_refl].
Qed.

Lemma int64_shl_repr : forall a b, 0 <= b < 64 ->
  Int64.shl (Int64.repr a) (Int64.repr b) = Int64.repr (a * 2 ^ b).
Proof.
  intros a b Hb. unfold Int64.shl.
  rewrite (Int64.unsigned_repr b) by (change Int64.max_unsigned with 18446744073709551615; lia).
  rewrite Z.shiftl_mul_pow2 by lia.
  apply Int64.eqm_samerepr.
  apply Int64.eqm_mult; [apply Int64.eqm_sym, Int64.eqm_unsigned_repr | apply Int64.eqm_refl].
Qed.

Lemma quot_in_range_gen : forall w a b, 2 <= w ->
  - 2 ^ (w - 1) <= a <= 2 ^ (w - 1) - 1 -> b <> 0 ->
  ~ (a = - 2 ^ (w - 1) /\ b = -1) ->
  - 2 ^ (w - 1) <= Z.quot a b <= 2 ^ (w - 1) - 1.
Proof.
  intros w a b Hw Ha Hb Hn.
  assert (Hp : 2 <= 2 ^ (w - 1)).
  { assert (2 ^ 1 <= 2 ^ (w - 1)) by (apply Z.pow_le_mono_r; lia). simpl in *; lia. }
  destruct (Z.eq_dec b 1) as [->|H1]; [rewrite Z.quot_1_r; lia|].
  destruct (Z.eq_dec b (-1)) as [->|H2].
  - pose proof (Z.quot_opp_r a 1 ltac:(lia)) as E. simpl in E. rewrite E, Z.quot_1_r.
    assert (a <> - 2 ^ (w - 1)) by tauto. lia.
  - assert (Hb2 : 2 <= Z.abs b) by lia.
    assert (Hq : Z.abs (Z.quot a b) <= 2 ^ (w - 1) - 1).
    { rewrite <- Z.quot_abs by exact Hb. apply Z.quot_le_upper_bound; [lia|].
      destruct (Z.abs_spec a); nia. }
    destruct (Z.abs_spec (Z.quot a b)); lia.
Qed.

Lemma int_eq_zero_iff : forall v,
  (Int.min_signed <= v <= Int.max_signed \/ 0 <= v <= Int.max_unsigned) ->
  Int.eq (Int.repr v) Int.zero = (v =? 0).
Proof.
  intros v Hv. unfold Int.eq. rewrite Int.unsigned_zero, Int.unsigned_repr_eq.
  change Int.modulus with 4294967296 in *.
  change Int.min_signed with (-2147483648) in Hv.
  change Int.max_signed with 2147483647 in Hv.
  change Int.max_unsigned with 4294967295 in Hv.
  destruct (Z.eqb_spec v 0) as [->|Hn]; [reflexivity|].
  destruct (zeq (v mod 4294967296) 0) as [E|E]; [|reflexivity].
  exfalso. apply Z.mod_divide in E; [|lia]. destruct E as [k Hk]. nia.
Qed.

Lemma int64_eq_zero_iff : forall v,
  (Int64.min_signed <= v <= Int64.max_signed \/ 0 <= v <= Int64.max_unsigned) ->
  Int64.eq (Int64.repr v) Int64.zero = (v =? 0).
Proof.
  intros v Hv. unfold Int64.eq. rewrite Int64.unsigned_zero, Int64.unsigned_repr_eq.
  change Int64.modulus with 18446744073709551616 in *.
  change Int64.min_signed with (-9223372036854775808) in Hv.
  change Int64.max_signed with 9223372036854775807 in Hv.
  change Int64.max_unsigned with 18446744073709551615 in Hv.
  destruct (Z.eqb_spec v 0) as [->|Hn]; [reflexivity|].
  destruct (zeq (v mod 18446744073709551616) 0) as [E|E]; [|reflexivity].
  exfalso. apply Z.mod_divide in E; [|lia]. destruct E as [k Hk]. nia.
Qed.

Lemma int_eq_signed : forall a b,
  in_ik x86_64 IInt a = true -> in_ik x86_64 IInt b = true ->
  Int.eq (Int.repr a) (Int.repr b) = (a =? b).
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|Hn]; [apply Int.eq_true|].
  apply Int.eq_false. intro E. apply Hn.
  apply (f_equal Int.signed) in E. rewrite (signed_repr_in a Ha), (signed_repr_in b Hb) in E. exact E.
Qed.

Lemma int_eq_unsigned : forall a b,
  in_ik x86_64 IUInt a = true -> in_ik x86_64 IUInt b = true ->
  Int.eq (Int.repr a) (Int.repr b) = (a =? b).
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|Hn]; [apply Int.eq_true|].
  apply Int.eq_false. intro E. apply Hn.
  apply (f_equal Int.unsigned) in E. rewrite (unsigned_repr_in a Ha), (unsigned_repr_in b Hb) in E. exact E.
Qed.

Lemma int64_eq_signed : forall a b,
  in_ik x86_64 ILong a = true -> in_ik x86_64 ILong b = true ->
  Int64.eq (Int64.repr a) (Int64.repr b) = (a =? b).
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|Hn]; [apply Int64.eq_true|].
  apply Int64.eq_false. intro E. apply Hn.
  apply (f_equal Int64.signed) in E. rewrite (signed64_repr_in a Ha), (signed64_repr_in b Hb) in E. exact E.
Qed.

Lemma int64_eq_unsigned : forall a b,
  in_ik x86_64 IULong a = true -> in_ik x86_64 IULong b = true ->
  Int64.eq (Int64.repr a) (Int64.repr b) = (a =? b).
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|Hn]; [apply Int64.eq_true|].
  apply Int64.eq_false. intro E. apply Hn.
  apply (f_equal Int64.unsigned) in E. rewrite (unsigned64_repr_in a Ha), (unsigned64_repr_in b Hb) in E. exact E.
Qed.

Lemma int_ltu_32 : forall k b,
  (k = IInt \/ k = IUInt) -> in_ik x86_64 k b = true ->
  Int.ltu (Int.repr b) Int.iwordsize = shift_ok x86_64 k b.
Proof.
  intros k b Hk Hb. unfold Int.ltu, shift_ok.
  rewrite Int.unsigned_repr_eq. change (Int.unsigned Int.iwordsize) with 32.
  change Int.modulus with 4294967296.
  destruct Hk as [->| ->]; unfold ik_bits, ik_size, x86_64; simpl.
  - pose proof (proj1 (int_range_x86_64 b) Hb) as Rb.
    change Int.min_signed with (-2147483648) in Rb. change Int.max_signed with 2147483647 in Rb.
    destruct (Z.leb_spec 0 b) as [H0|H0]; simpl.
    + rewrite Z.mod_small by lia. destruct (Z.ltb_spec b 32), (zlt b 32); lia || reflexivity.
    + assert (E : b mod 4294967296 = b + 4294967296)
        by (symmetry; apply (Z.mod_unique b 4294967296 (-1) (b + 4294967296)); lia).
      rewrite E. destruct (zlt (b + 4294967296) 32); lia || reflexivity.
  - pose proof (proj1 (uint_range_x86_64 b) Hb) as Rb.
    change Int.max_unsigned with 4294967295 in Rb.
    rewrite Z.mod_small by lia.
    destruct (Z.leb_spec 0 b); [|lia]. simpl.
    destruct (Z.ltb_spec b 32), (zlt b 32); lia || reflexivity.
Qed.

Lemma int64_ltu_64 : forall k b,
  (k = ILong \/ k = IULong \/ k = ILongLong \/ k = IULongLong) ->
  in_ik x86_64 k b = true ->
  Int64.ltu (Int64.repr b) Int64.iwordsize = shift_ok x86_64 k b.
Proof.
  intros k b Hk Hb. unfold Int64.ltu, shift_ok.
  rewrite Int64.unsigned_repr_eq. change (Int64.unsigned Int64.iwordsize) with 64.
  change Int64.modulus with 18446744073709551616.
  destruct Hk as [->|[->|[->| ->]]]; unfold ik_bits, ik_size, x86_64; simpl;
    try (pose proof (proj1 (long_range_x86_64 b) Hb) as Rb;
         change Int64.min_signed with (-9223372036854775808) in Rb;
         change Int64.max_signed with 9223372036854775807 in Rb;
         destruct (Z.leb_spec 0 b) as [H0|H0]; simpl;
         [rewrite Z.mod_small by lia; destruct (Z.ltb_spec b 64), (zlt b 64); lia || reflexivity
         |assert (E : b mod 18446744073709551616 = b + 18446744073709551616)
            by (symmetry; apply (Z.mod_unique b 18446744073709551616 (-1) (b + 18446744073709551616)); lia);
          rewrite E; destruct (zlt (b + 18446744073709551616) 64); lia || reflexivity]);
    (pose proof (proj1 (ulong_range_x86_64 b) Hb) as Rb;
     change Int64.max_unsigned with 18446744073709551615 in Rb;
     rewrite Z.mod_small by lia; destruct (Z.leb_spec 0 b); [|lia]; simpl;
     destruct (Z.ltb_spec b 64), (zlt b 64); lia || reflexivity).
Qed.

(** [eval_binop] of [+], [-], [*] on every promoted 32-bit and 64-bit kind
    is [Cop]'s operation when defined. *)
Theorem bridge_fold_arith : forall ce op cop k a b r m,
  In k promoted_kinds ->
  (op = OAdd /\ cop = Oadd \/ op = OSub /\ cop = Osub \/ op = OMul /\ cop = Omul) ->
  in_ik x86_64 k a = true -> in_ik x86_64 k b = true ->
  eval_binop x86_64 op k k a b = Some r ->
  sem_binary_operation ce cop (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m
    = Some (cval_of k r).
Proof.
  intros ce op cop k a b r m Hk Hop Ha Hb Hev.
  destruct Hop as [[-> ->]|[[-> ->]|[-> ->]]];
  simpl in Hk; repeat (destruct Hk as [<-|Hk]); try contradiction;
  unfold eval_binop, arith_result in Hev; cbn [ik_signed] in Hev;
  try (destruct (in_ik x86_64 _ _) eqn:Hr; [|discriminate]);
  inversion Hev; subst; clear Hev;
  unfold sem_binary_operation, sem_add, sem_sub, sem_mul, sem_binarith, ctype_of, cval_of;
  match goal with |- ?L = ?R => set (rhs := R); simpl; rewrite ?sem_cast_int32, ?sem_cast_uint32, ?sem_cast_int64, ?sem_cast_uint64; cbv beta iota; subst rhs end;
  first
    [ rewrite int_add_repr | rewrite int_sub_repr | rewrite int_mul_repr
    | rewrite int64_add_repr | rewrite int64_sub_repr | rewrite int64_mul_repr ];
  rewrite ?int_repr_mod32, ?int64_repr_mod64; reflexivity.
Qed.

(** [eval_binop] of [+] on [int] is [Cop]'s addition when defined. *)
Theorem bridge_fold_add : forall ce a b r m,
  in_ik x86_64 IInt a = true -> in_ik x86_64 IInt b = true ->
  eval_binop x86_64 OAdd IInt IInt a b = Some r ->
  sem_binary_operation ce Oadd (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m = Some (Vint (Int.repr r)).
Proof.
  intros ce a b r m Ha Hb H.
  apply (bridge_fold_arith ce OAdd Oadd IInt a b r m); [simpl; auto | left; split; reflexivity | exact Ha | exact Hb | exact H].
Qed.

(** Division: across all 32-bit and 64-bit promoted kinds, the folder gives
    a value exactly when [Cop] does, and the same value. *)
Theorem bridge_fold_div : forall ce k a b m,
  In k promoted_kinds ->
  in_ik x86_64 k a = true -> in_ik x86_64 k b = true ->
  match eval_binop x86_64 ODiv k k a b with
  | Some r => sem_binary_operation ce Odiv (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m
              = Some (cval_of k r)
  | None => sem_binary_operation ce Odiv (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m = None
  end.
Proof.
  intros ce k a b m Hk Ha Hb.
  simpl in Hk; repeat (destruct Hk as [<-|Hk]); try contradiction;
  unfold sem_binary_operation, sem_div, sem_binarith, ctype_of, cval_of;
  simpl; rewrite ?sem_cast_int32, ?sem_cast_uint32, ?sem_cast_int64, ?sem_cast_uint64; cbv beta iota;
  unfold eval_binop; simpl ik_signed; cbv iota.
  - (* IInt *)
    pose proof (proj1 (int_range_x86_64 a) Ha) as Ra.
    pose proof (proj1 (int_range_x86_64 b) Hb) as Rb.
    rewrite (int_eq_zero_iff b (or_introl Rb)).
    rewrite (int_eq_signed a Int.min_signed Ha eq_refl).
    change Int.mone with (Int.repr (-1)).
    rewrite (int_eq_signed b (-1) Hb eq_refl).
    change Int.min_signed with (-2147483648) in *.
    destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|]. simpl orb.
    destruct ((a =? -2147483648) && (b =? -1)) eqn:M.
    + apply andb_prop in M as [M1 M2]; apply Z.eqb_eq in M1; apply Z.eqb_eq in M2; subst. reflexivity.
    + assert (Q : in_ik x86_64 IInt (Z.quot a b) = true).
      { apply int_range_x86_64. change Int.min_signed with (- 2 ^ (32 - 1)).
        change Int.max_signed with (2 ^ (32 - 1) - 1).
        change Int.max_signed with 2147483647 in Ra.
        apply (quot_in_range_gen 32 a b); [lia | simpl in *; lia | exact Hb0 | intros [E1 E2]; subst; discriminate M]. }
      rewrite Q. unfold Int.divs. rewrite (signed_repr_in _ Ha), (signed_repr_in _ Hb). reflexivity.
  - (* IUInt *)
    pose proof (proj1 (uint_range_x86_64 a) Ha) as Ra.
    pose proof (proj1 (uint_range_x86_64 b) Hb) as Rb.
    rewrite (int_eq_zero_iff b (or_intror Rb)).
    destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|].
    unfold Int.divu. rewrite (unsigned_repr_in _ Ha), (unsigned_repr_in _ Hb).
    f_equal; f_equal. simpl conv_ik. rewrite int_repr_mod32.
    f_equal. symmetry. apply Z.quot_div_nonneg; lia.
  - (* ILong *)
    pose proof (proj1 (long_range_x86_64 a) Ha) as Ra.
    pose proof (proj1 (long_range_x86_64 b) Hb) as Rb.
    rewrite (int64_eq_zero_iff b (or_introl Rb)).
    rewrite (int64_eq_signed a Int64.min_signed Ha eq_refl).
    change Int64.mone with (Int64.repr (-1)).
    rewrite (int64_eq_signed b (-1) Hb eq_refl).
    change Int64.min_signed with (-9223372036854775808) in *.
    destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|]. simpl orb.
    destruct ((a =? -9223372036854775808) && (b =? -1)) eqn:M.
    + apply andb_prop in M as [M1 M2]; apply Z.eqb_eq in M1; apply Z.eqb_eq in M2; subst. reflexivity.
    + assert (Q : in_ik x86_64 ILong (Z.quot a b) = true).
      { apply long_range_x86_64. change Int64.min_signed with (- 2 ^ (64 - 1)).
        change Int64.max_signed with (2 ^ (64 - 1) - 1).
        change Int64.max_signed with 9223372036854775807 in Ra.
        apply (quot_in_range_gen 64 a b); [lia | simpl in *; lia | exact Hb0 | intros [E1 E2]; subst; discriminate M]. }
      rewrite Q. unfold Int64.divs. rewrite (signed64_repr_in _ Ha), (signed64_repr_in _ Hb). reflexivity.
  - (* IULong *)
    pose proof (proj1 (ulong_range_x86_64 a) Ha) as Ra.
    pose proof (proj1 (ulong_range_x86_64 b) Hb) as Rb.
    rewrite (int64_eq_zero_iff b (or_intror Rb)).
    destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|].
    unfold Int64.divu. rewrite (unsigned64_repr_in _ Ha), (unsigned64_repr_in _ Hb).
    f_equal; f_equal. simpl conv_ik. rewrite int64_repr_mod64.
    f_equal. symmetry. apply Z.quot_div_nonneg; lia.
  - (* ILongLong *)
    pose proof (proj1 (long_range_x86_64 a) Ha) as Ra.
    pose proof (proj1 (long_range_x86_64 b) Hb) as Rb.
    rewrite (int64_eq_zero_iff b (or_introl Rb)).
    rewrite (int64_eq_signed a Int64.min_signed Ha eq_refl).
    change Int64.mone with (Int64.repr (-1)).
    rewrite (int64_eq_signed b (-1) Hb eq_refl).
    change Int64.min_signed with (-9223372036854775808) in *.
    destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|]. simpl orb.
    destruct ((a =? -9223372036854775808) && (b =? -1)) eqn:M.
    + apply andb_prop in M as [M1 M2]; apply Z.eqb_eq in M1; apply Z.eqb_eq in M2; subst. reflexivity.
    + assert (Q : in_ik x86_64 ILongLong (Z.quot a b) = true).
      { change (in_ik x86_64 ILong (Z.quot a b) = true).
        apply long_range_x86_64. change Int64.min_signed with (- 2 ^ (64 - 1)).
        change Int64.max_signed with (2 ^ (64 - 1) - 1).
        change Int64.max_signed with 9223372036854775807 in Ra.
        apply (quot_in_range_gen 64 a b); [lia | simpl in *; lia | exact Hb0 | intros [E1 E2]; subst; discriminate M]. }
      rewrite Q. unfold Int64.divs. rewrite (signed64_repr_in _ Ha), (signed64_repr_in _ Hb). reflexivity.
  - (* IULongLong *)
    pose proof (proj1 (ulong_range_x86_64 a) Ha) as Ra.
    pose proof (proj1 (ulong_range_x86_64 b) Hb) as Rb.
    rewrite (int64_eq_zero_iff b (or_intror Rb)).
    destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|].
    unfold Int64.divu. rewrite (unsigned64_repr_in _ Ha), (unsigned64_repr_in _ Hb).
    f_equal; f_equal. simpl conv_ik. rewrite int64_repr_mod64.
    f_equal. symmetry. apply Z.quot_div_nonneg; lia.
Qed.

(** Remainder: across all 32-bit and 64-bit promoted kinds, the folder gives
    a value exactly when [Cop] does, and the same value. *)
Theorem bridge_fold_mod : forall ce k a b m,
  In k promoted_kinds ->
  in_ik x86_64 k a = true -> in_ik x86_64 k b = true ->
  match eval_binop x86_64 OMod k k a b with
  | Some r => sem_binary_operation ce Omod (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m
              = Some (cval_of k r)
  | None => sem_binary_operation ce Omod (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m = None
  end.
Proof.
  intros ce k a b m Hk Ha Hb.
  simpl in Hk; repeat (destruct Hk as [<-|Hk]); try contradiction;
  unfold sem_binary_operation, sem_mod, sem_binarith, ctype_of, cval_of;
  simpl; rewrite ?sem_cast_int32, ?sem_cast_uint32, ?sem_cast_int64, ?sem_cast_uint64; cbv beta iota;
  unfold eval_binop; simpl ik_signed; cbv iota.
  - (* IInt *)
    pose proof (proj1 (int_range_x86_64 a) Ha) as Ra.
    pose proof (proj1 (int_range_x86_64 b) Hb) as Rb.
    rewrite (int_eq_zero_iff b (or_introl Rb)).
    rewrite (int_eq_signed a Int.min_signed Ha eq_refl).
    change Int.mone with (Int.repr (-1)).
    rewrite (int_eq_signed b (-1) Hb eq_refl).
    change Int.min_signed with (-2147483648) in *.
    destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|]. simpl orb.
    destruct ((a =? -2147483648) && (b =? -1)) eqn:M.
    + apply andb_prop in M as [M1 M2]; apply Z.eqb_eq in M1; apply Z.eqb_eq in M2; subst. reflexivity.
    + assert (Q : in_ik x86_64 IInt (Z.quot a b) = true).
      { apply int_range_x86_64. change Int.min_signed with (- 2 ^ (32 - 1)).
        change Int.max_signed with (2 ^ (32 - 1) - 1).
        change Int.max_signed with 2147483647 in Ra.
        apply (quot_in_range_gen 32 a b); [lia | simpl in *; lia | exact Hb0 | intros [E1 E2]; subst; discriminate M]. }
      rewrite Q. unfold Int.mods. rewrite (signed_repr_in _ Ha), (signed_repr_in _ Hb). reflexivity.
  - (* IUInt *)
    pose proof (proj1 (uint_range_x86_64 a) Ha) as Ra.
    pose proof (proj1 (uint_range_x86_64 b) Hb) as Rb.
    rewrite (int_eq_zero_iff b (or_intror Rb)).
    destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|].
    unfold Int.modu. rewrite (unsigned_repr_in _ Ha), (unsigned_repr_in _ Hb).
    f_equal; f_equal. simpl conv_ik. rewrite int_repr_mod32.
    f_equal. symmetry. apply Z.rem_mod_nonneg; lia.
  - (* ILong *)
    pose proof (proj1 (long_range_x86_64 a) Ha) as Ra.
    pose proof (proj1 (long_range_x86_64 b) Hb) as Rb.
    rewrite (int64_eq_zero_iff b (or_introl Rb)).
    rewrite (int64_eq_signed a Int64.min_signed Ha eq_refl).
    change Int64.mone with (Int64.repr (-1)).
    rewrite (int64_eq_signed b (-1) Hb eq_refl).
    change Int64.min_signed with (-9223372036854775808) in *.
    destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|]. simpl orb.
    destruct ((a =? -9223372036854775808) && (b =? -1)) eqn:M.
    + apply andb_prop in M as [M1 M2]; apply Z.eqb_eq in M1; apply Z.eqb_eq in M2; subst. reflexivity.
    + assert (Q : in_ik x86_64 ILong (Z.quot a b) = true).
      { apply long_range_x86_64. change Int64.min_signed with (- 2 ^ (64 - 1)).
        change Int64.max_signed with (2 ^ (64 - 1) - 1).
        change Int64.max_signed with 9223372036854775807 in Ra.
        apply (quot_in_range_gen 64 a b); [lia | simpl in *; lia | exact Hb0 | intros [E1 E2]; subst; discriminate M]. }
      rewrite Q. unfold Int64.mods. rewrite (signed64_repr_in _ Ha), (signed64_repr_in _ Hb). reflexivity.
  - (* IULong *)
    pose proof (proj1 (ulong_range_x86_64 a) Ha) as Ra.
    pose proof (proj1 (ulong_range_x86_64 b) Hb) as Rb.
    rewrite (int64_eq_zero_iff b (or_intror Rb)).
    destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|].
    unfold Int64.modu. rewrite (unsigned64_repr_in _ Ha), (unsigned64_repr_in _ Hb).
    f_equal; f_equal. simpl conv_ik. rewrite int64_repr_mod64.
    f_equal. symmetry. apply Z.rem_mod_nonneg; lia.
  - (* ILongLong *)
    pose proof (proj1 (long_range_x86_64 a) Ha) as Ra.
    pose proof (proj1 (long_range_x86_64 b) Hb) as Rb.
    rewrite (int64_eq_zero_iff b (or_introl Rb)).
    rewrite (int64_eq_signed a Int64.min_signed Ha eq_refl).
    change Int64.mone with (Int64.repr (-1)).
    rewrite (int64_eq_signed b (-1) Hb eq_refl).
    change Int64.min_signed with (-9223372036854775808) in *.
    destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|]. simpl orb.
    destruct ((a =? -9223372036854775808) && (b =? -1)) eqn:M.
    + apply andb_prop in M as [M1 M2]; apply Z.eqb_eq in M1; apply Z.eqb_eq in M2; subst. reflexivity.
    + assert (Q : in_ik x86_64 ILongLong (Z.quot a b) = true).
      { change (in_ik x86_64 ILong (Z.quot a b) = true).
        apply long_range_x86_64. change Int64.min_signed with (- 2 ^ (64 - 1)).
        change Int64.max_signed with (2 ^ (64 - 1) - 1).
        change Int64.max_signed with 9223372036854775807 in Ra.
        apply (quot_in_range_gen 64 a b); [lia | simpl in *; lia | exact Hb0 | intros [E1 E2]; subst; discriminate M]. }
      rewrite Q. unfold Int64.mods. rewrite (signed64_repr_in _ Ha), (signed64_repr_in _ Hb). reflexivity.
  - (* IULongLong *)
    pose proof (proj1 (ulong_range_x86_64 a) Ha) as Ra.
    pose proof (proj1 (ulong_range_x86_64 b) Hb) as Rb.
    rewrite (int64_eq_zero_iff b (or_intror Rb)).
    destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|].
    unfold Int64.modu. rewrite (unsigned64_repr_in _ Ha), (unsigned64_repr_in _ Hb).
    f_equal; f_equal. simpl conv_ik. rewrite int64_repr_mod64.
    f_equal. symmetry. apply Z.rem_mod_nonneg; lia.
Qed.

(** Left shift: when defined in C99, [eval_binop] matches [Cop.sem_shl]
    across all 32-bit and 64-bit promoted kinds. *)
Theorem bridge_fold_shl : forall ce k a b r m,
  In k promoted_kinds ->
  in_ik x86_64 k a = true -> in_ik x86_64 k b = true ->
  eval_binop x86_64 OShl k k a b = Some r ->
  sem_binary_operation ce Oshl (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m
    = Some (cval_of k r).
Proof.
  intros ce k a b r m Hk Ha Hb Hev.
  unfold eval_binop in Hev.
  destruct (shift_ok x86_64 k b) eqn:Hs; [|discriminate]. simpl negb in Hev.
  simpl in Hk; repeat (destruct Hk as [<-|Hk]); try contradiction;
  simpl ik_signed in Hev;
  try (destruct ((0 <=? a) && in_ik x86_64 _ (a * 2 ^ b)) eqn:Hok; [|discriminate]);
  inversion Hev; subst; clear Hev;
  unfold sem_binary_operation, sem_shl, sem_shift, ctype_of, cval_of;
  cbn [classify_shift]; cbv beta iota;
  try (match goal with H : in_ik x86_64 ?k b = true |- _ =>
         rewrite (int_ltu_32 k b ltac:(auto) H) end; rewrite Hs;
       unfold shift_ok, ik_bits, ik_size, x86_64 in Hs; simpl in Hs;
       apply andb_prop in Hs as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2;
       f_equal; f_equal; rewrite int_shl_repr by lia;
       try reflexivity; simpl conv_ik; rewrite int_repr_mod32; reflexivity);
  (match goal with H : in_ik x86_64 ?k b = true |- _ =>
     rewrite (int64_ltu_64 k b ltac:(auto) H) end; rewrite Hs;
   unfold shift_ok, ik_bits, ik_size, x86_64 in Hs; simpl in Hs;
   apply andb_prop in Hs as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2;
   f_equal; f_equal; rewrite int64_shl_repr by lia;
   try reflexivity; simpl conv_ik; rewrite int64_repr_mod64; reflexivity).
Qed.

(** Shifts: [Cop] has no value for a count outside [0 .. width - 1], exactly
    where [eval] is undefined by the count condition (both 32-bit and 64-bit). *)
Theorem bridge_shl_count_undefined : forall ce k a b m,
  In k promoted_kinds ->
  in_ik x86_64 k b = true -> shift_ok x86_64 k b = false ->
  eval_binop x86_64 OShl k k a b = None /\
  sem_binary_operation ce Oshl (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m = None.
Proof.
  intros ce k a b m Hk Hb Hs.
  split; [unfold eval_binop; rewrite Hs; reflexivity|].
  simpl in Hk; repeat (destruct Hk as [<-|Hk]); try contradiction;
  unfold sem_binary_operation, sem_shl, sem_shift, ctype_of, cval_of;
  cbn [classify_shift]; cbv beta iota;
  match goal with H : in_ik x86_64 ?k b = true |- _ =>
    first [rewrite (int_ltu_32 k b ltac:(auto) H) | rewrite (int64_ltu_64 k b ltac:(auto) H)] end;
  rewrite Hs; reflexivity.
Qed.

(** Right shift: across all 32-bit and 64-bit promoted kinds, the folder
    gives a value exactly when [Cop] does, and the same value. *)
Theorem bridge_fold_shr : forall ce k a b m,
  In k promoted_kinds ->
  in_ik x86_64 k a = true -> in_ik x86_64 k b = true ->
  match eval_binop x86_64 OShr k k a b with
  | Some r => sem_binary_operation ce Oshr (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m
              = Some (cval_of k r)
  | None => sem_binary_operation ce Oshr (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m = None
  end.
Proof.
  intros ce k a b m Hk Ha Hb.
  unfold eval_binop.
  simpl in Hk; repeat (destruct Hk as [<-|Hk]); try contradiction;
  unfold sem_binary_operation, sem_shr, sem_shift, ctype_of, cval_of;
  cbn [classify_shift]; cbv beta iota;
  match goal with H : in_ik x86_64 ?k b = true |- _ =>
    first [rewrite (int_ltu_32 k b ltac:(auto) H) | rewrite (int64_ltu_64 k b ltac:(auto) H)] end;
  (destruct (shift_ok x86_64 _ b) eqn:Hs; [|reflexivity]); simpl negb;
  unfold shift_ok, ik_bits, ik_size, x86_64 in Hs; simpl in Hs;
  apply andb_prop in Hs as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2;
  f_equal; f_equal;
  first
    [ unfold Int.shr; rewrite (signed_repr_in a Ha), Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); reflexivity
    | unfold Int.shru; rewrite (unsigned_repr_in a Ha), Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); reflexivity
    | unfold Int64.shr; rewrite (signed64_repr_in a Ha), Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia); reflexivity
    | unfold Int64.shru; rewrite (unsigned64_repr_in a Ha), Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615; lia); reflexivity ].
Qed.

(** Bitwise [&], [|], [^]: across all 32-bit and 64-bit promoted kinds,
    [eval_binop] matches [Cop]. *)
Theorem bridge_fold_bitwise : forall ce op cop k a b r m,
  In k promoted_kinds ->
  (op = OBAnd /\ cop = Oand \/ op = OBOr /\ cop = Oor \/ op = OBXor /\ cop = Oxor) ->
  eval_binop x86_64 op k k a b = Some r ->
  sem_binary_operation ce cop (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m
    = Some (cval_of k r).
Proof.
  intros ce op cop k a b r m Hk Hop Hev.
  destruct Hop as [[-> ->]|[[-> ->]|[-> ->]]];
  simpl in Hk; repeat (destruct Hk as [<-|Hk]); try contradiction;
  unfold eval_binop in Hev; inversion Hev; subst; clear Hev;
  unfold sem_binary_operation, sem_and, sem_or, sem_xor, sem_binarith, ctype_of, cval_of;
  simpl; rewrite ?sem_cast_int32, ?sem_cast_uint32, ?sem_cast_int64, ?sem_cast_uint64; cbv beta iota;
  f_equal; f_equal; simpl conv_ik;
  rewrite ?int_repr_mod32, ?int_repr_wrap32_s, ?int64_repr_mod64, ?int64_repr_wrap64_s;
  first
    [ apply int_and_repr | apply int_or_repr | apply int_xor_repr
    | apply int64_and_repr | apply int64_or_repr | apply int64_xor_repr ].
Qed.

Lemma val_of_bool_repr : forall b, Val.of_bool b = Vint (Int.repr (bool_z b)).
Proof. intros []; reflexivity. Qed.

Lemma int_lt_signed : forall a b,
  in_ik x86_64 IInt a = true -> in_ik x86_64 IInt b = true ->
  Int.lt (Int.repr a) (Int.repr b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold Int.lt.
  rewrite (signed_repr_in a Ha), (signed_repr_in b Hb).
  destruct (zlt a b), (Z.ltb_spec a b); lia || reflexivity.
Qed.

Lemma int_ltu_unsigned : forall a b,
  in_ik x86_64 IUInt a = true -> in_ik x86_64 IUInt b = true ->
  Int.ltu (Int.repr a) (Int.repr b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold Int.ltu.
  rewrite (unsigned_repr_in a Ha), (unsigned_repr_in b Hb).
  destruct (zlt a b), (Z.ltb_spec a b); lia || reflexivity.
Qed.

Lemma int64_lt_signed : forall a b,
  in_ik x86_64 ILong a = true -> in_ik x86_64 ILong b = true ->
  Int64.lt (Int64.repr a) (Int64.repr b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold Int64.lt.
  rewrite (signed64_repr_in a Ha), (signed64_repr_in b Hb).
  destruct (zlt a b), (Z.ltb_spec a b); lia || reflexivity.
Qed.

Lemma int64_ltu_unsigned : forall a b,
  in_ik x86_64 IULong a = true -> in_ik x86_64 IULong b = true ->
  Int64.ltu (Int64.repr a) (Int64.repr b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold Int64.ltu.
  rewrite (unsigned64_repr_in a Ha), (unsigned64_repr_in b Hb).
  destruct (zlt a b), (Z.ltb_spec a b); lia || reflexivity.
Qed.

Lemma negb_ltb_leb : forall a b, negb (b <? a) = (a <=? b).
Proof. intros a b. destruct (Z.ltb_spec b a), (Z.leb_spec a b); lia || reflexivity. Qed.

(** Comparisons ([==], [!=], [<], [>], [<=], [>=]): across all 32-bit and
    64-bit promoted kinds, [eval_binop] matches [Cop.sem_cmp]. *)
Theorem bridge_fold_cmp : forall ce op cop k a b r m,
  In k promoted_kinds ->
  (op = OEq /\ cop = Oeq \/ op = ONe /\ cop = One \/
   op = OLt /\ cop = Olt \/ op = OGt /\ cop = Ogt \/
   op = OLe /\ cop = Ole \/ op = OGe /\ cop = Oge) ->
  in_ik x86_64 k a = true -> in_ik x86_64 k b = true ->
  eval_binop x86_64 op k IInt a b = Some r ->
  sem_binary_operation ce cop (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m
    = Some (Vint (Int.repr r)).
Proof.
  intros ce op cop k a b r m Hk Hop Ha Hb Hev.
  destruct Hop as [[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]]];
  simpl in Hk; repeat (destruct Hk as [<-|Hk]); try contradiction;
  unfold eval_binop in Hev; inversion Hev; subst; clear Hev;
  unfold sem_binary_operation, sem_cmp, sem_binarith, ctype_of, cval_of;
  match goal with |- ?L = ?R => set (rhs := R); simpl; rewrite ?sem_cast_int32, ?sem_cast_uint32, ?sem_cast_int64, ?sem_cast_uint64; cbv beta iota; subst rhs end;
  rewrite val_of_bool_repr; do 4 f_equal;
  unfold Int.cmp, Int.cmpu, Int64.cmp, Int64.cmpu;
  first
    [ rewrite (int_eq_signed a b Ha Hb); reflexivity
    | rewrite (int_eq_unsigned a b Ha Hb); reflexivity
    | rewrite (int64_eq_signed a b Ha Hb); reflexivity
    | rewrite (int64_eq_unsigned a b Ha Hb); reflexivity
    | rewrite (int_lt_signed a b Ha Hb); reflexivity
    | rewrite (int_lt_signed b a Hb Ha); first [reflexivity | apply negb_ltb_leb]
    | rewrite (int_lt_signed a b Ha Hb); apply negb_ltb_leb
    | rewrite (int_ltu_unsigned a b Ha Hb); reflexivity
    | rewrite (int_ltu_unsigned b a Hb Ha); first [reflexivity | apply negb_ltb_leb]
    | rewrite (int_ltu_unsigned a b Ha Hb); apply negb_ltb_leb
    | rewrite (int64_lt_signed a b Ha Hb); reflexivity
    | rewrite (int64_lt_signed b a Hb Ha); first [reflexivity | apply negb_ltb_leb]
    | rewrite (int64_lt_signed a b Ha Hb); apply negb_ltb_leb
    | rewrite (int64_ltu_unsigned a b Ha Hb); reflexivity
    | rewrite (int64_ltu_unsigned b a Hb Ha); first [reflexivity | apply negb_ltb_leb]
    | rewrite (int64_ltu_unsigned a b Ha Hb); apply negb_ltb_leb ].
Qed.

(** Unified binary-operation bridge: for every non-lazy binary operation
    ([+], [-], [*], [/], [%], [<<], [>>], [&], [|], [^], [==], [!=], [<],
    [>], [<=], [>=]) and every 32-bit or 64-bit promoted integer kind,
    whenever [eval_binop] is defined, [Cop.sem_binary_operation] computes
    the exact same value. *)
Theorem bridge_fold_binop : forall ce op cop k a b r m,
  In k promoted_kinds ->
  cop_binop op = Some cop ->
  in_ik x86_64 k a = true -> in_ik x86_64 k b = true ->
  eval_binop x86_64 op k (binop_res_kind op k) a b = Some r ->
  sem_binary_operation ce cop (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m
    = Some (cval_of (binop_res_kind op k) r).
Proof.
  intros ce op cop k a b r m Hk Hcop Ha Hb Hev.
  destruct op; simpl in Hcop; try discriminate; inversion Hcop; subst; clear Hcop;
  simpl binop_res_kind in *.
  - eapply bridge_fold_arith; eauto.
  - eapply bridge_fold_arith; eauto.
  - eapply bridge_fold_arith; eauto.
  - pose proof (bridge_fold_div ce k a b m Hk Ha Hb) as D. rewrite Hev in D. exact D.
  - pose proof (bridge_fold_mod ce k a b m Hk Ha Hb) as D. rewrite Hev in D. exact D.
  - eapply bridge_fold_shl; eauto.
  - pose proof (bridge_fold_shr ce k a b m Hk Ha Hb) as D. rewrite Hev in D. exact D.
  - eapply bridge_fold_bitwise; eauto.
  - eapply bridge_fold_bitwise; eauto.
  - eapply bridge_fold_bitwise; eauto.
  - eapply bridge_fold_cmp; eauto 10.
  - eapply bridge_fold_cmp; eauto 10.
  - eapply bridge_fold_cmp; eauto 10.
  - eapply bridge_fold_cmp; eauto 10.
  - eapply bridge_fold_cmp; eauto 10.
  - eapply bridge_fold_cmp; eauto 10.
Qed.

(** The gap: [INT_MAX + 1] is undefined in C99 (and [eval] has no value),
    while [Cop] wraps to [INT_MIN]; the upstream folder computes the [Cop]
    value, which is why it hides the overflow from the analyses. *)
Theorem bridge_overflow_gap : forall ce m,
  eval x86_64 (fun _ => 0) (EBin OAdd (EConst 2147483647 IInt) (EConst 1 IInt) IInt IInt) = None /\
  sem_binary_operation ce Oadd (Vint (Int.repr 2147483647)) tint (Vint (Int.repr 1)) tint m
    = Some (Vint (Int.repr (-2147483648))) /\
  const_fold_upstream x86_64 (EBin OAdd (EConst 2147483647 IInt) (EConst 1 IInt) IInt IInt)
    = EConst (-2147483648) IInt.
Proof.
  intros ce m. split; [reflexivity|]. split; [|reflexivity].
  unfold sem_binary_operation, sem_add, sem_binarith, tint. simpl. rewrite !sem_cast_int32.
  do 2 f_equal. apply Int.same_if_eq. reflexivity.
Qed.

(** Whenever the verified folder produces a constant from two constants of
    any promoted 32-bit or 64-bit kind under any of the 16 non-lazy binary
    operations, [Cop.sem_binary_operation] computes the exact same value. *)
Theorem bridge_const_fold_cop : forall ce op cop k a b r kr m,
  In k promoted_kinds ->
  cop_binop op = Some cop ->
  in_ik x86_64 k a = true -> in_ik x86_64 k b = true ->
  const_fold x86_64 (EBin op (EConst a k) (EConst b k) k (binop_res_kind op k)) = EConst r kr ->
  sem_binary_operation ce cop (cval_of k a) (ctype_of k) (cval_of k b) (ctype_of k) m
    = Some (cval_of (binop_res_kind op k) r).
Proof.
  intros ce op cop k a b r kr m Hk Hcop Ha Hb Hcf.
  eapply bridge_fold_binop; [exact Hk | exact Hcop | exact Ha | exact Hb|].
  pose proof (const_fold_value x86_64 (fun _ => 0) _ r kr x86_64_wf Hcf) as V.
  destruct op; simpl in Hcop; try discriminate; exact V.
Qed.

(* ========================================================================= *)
(* Section 2: casts -> Cop.sem_cast                                           *)
(* ========================================================================= *)

Lemma z_testbit_above_nonneg : forall n v i, 0 <= n -> 0 <= v < 2 ^ n -> n <= i ->
  Z.testbit v i = false.
Proof.
  intros n v i Hn Hv Hi.
  destruct (Z.eq_dec v 0) as [->|Hv0]; [apply Z.testbit_0_l|].
  apply Z.bits_above_log2; [lia|].
  assert (Z.log2 v < n) by (apply Z.log2_lt_pow2; lia). lia.
Qed.

Lemma z_testbit_above_neg : forall n v i, 0 <= n -> - 2 ^ n <= v < 0 -> n <= i ->
  Z.testbit v i = true.
Proof.
  intros n v i Hn Hv Hi.
  destruct (Z.eq_dec v (-1)) as [->|Hv1]; [apply Z.bits_m1; lia|].
  apply Z.bits_above_log2_neg; [lia|].
  assert (Z.log2 (Z.pred (- v)) < n) by (apply Z.log2_lt_pow2; lia). lia.
Qed.

Lemma int_zero_ext_id_range : forall n v, 0 < n <= 32 -> 0 <= v < 2 ^ n ->
  Int.zero_ext n (Int.repr v) = Int.repr v.
Proof.
  intros n v Hn Hv. apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_zero_ext by lia. rewrite !Int.testbit_repr by exact Hi.
  destruct (zlt i n); [reflexivity|].
  symmetry. apply (z_testbit_above_nonneg n v i); lia.
Qed.

Lemma int_sign_ext_id_range : forall n v, 0 < n <= 32 -> - 2 ^ (n - 1) <= v <= 2 ^ (n - 1) - 1 ->
  Int.sign_ext n (Int.repr v) = Int.repr v.
Proof.
  intros n v Hn Hv. apply Int.same_bits_eq; intros i Hi.
  rewrite Int.bits_sign_ext by exact Hi.
  rewrite !Int.testbit_repr by (change Int.zwordsize with 32 in *; destruct (zlt i n); lia).
  destruct (zlt i n); [reflexivity|].
  destruct (Z.leb_spec 0 v) as [H0|H0].
  - rewrite !(z_testbit_above_nonneg (n - 1) v) by lia. reflexivity.
  - rewrite !(z_testbit_above_neg (n - 1) v) by lia. reflexivity.
Qed.

(** General cast-elision bridge: across all 12x12 integer kind pairs on
    [x86_64], whenever [need_cast] elides a cast from [k1] to [k2] and [v]
    is in the range of [k1], [Cop.sem_cast] maps [cval_of k1 v] to
    [cval_of k2 v] unchanged (preserving both value and representation). *)
Theorem bridge_need_cast : forall k1 k2 v m,
  in_ik x86_64 k1 v = true ->
  need_cast x86_64 (AInt k1) (AInt k2) = false ->
  sem_cast (cval_of k1 v) (ctype_of k1) (ctype_of k2) m = Some (cval_of k2 v).
Proof.
  intros k1 k2 v m Hv Hnc.
  destruct k1, k2; try discriminate Hnc;
  unfold in_ik in Hv; simpl in Hv;
  apply andb_prop in Hv as [Hlo Hhi]; apply Z.leb_le in Hlo; apply Z.leb_le in Hhi;
  unfold sem_cast, ctype_of, cval_of; cbn [classify_cast];
  try reflexivity;
  try (f_equal; f_equal; unfold cast_int_int;
       first
         [ apply (int_sign_ext_id_range 8 v ltac:(lia)); simpl; lia
         | apply (int_zero_ext_id_range 8 v ltac:(lia)); simpl; lia
         | apply (int_sign_ext_id_range 16 v ltac:(lia)); simpl; lia
         | apply (int_zero_ext_id_range 16 v ltac:(lia)); simpl; lia
         | reflexivity ]);
  try (f_equal; f_equal; unfold cast_int_long;
       first
         [ rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia); reflexivity
         | rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); reflexivity ]).
  (* IBool -> IBool *)
  destruct (Z.eq_dec v 0) as [->|Hv0]; [reflexivity|].
  assert (Hv1 : v = 1) by lia. subst v. reflexivity.
Qed.

(** The opposite direction must be kept: [int] to [short] truncates. *)
Theorem bridge_need_cast_int_short : need_cast x86_64 (AInt IInt) (AInt IShort) = true /\
  sem_cast (Vint (Int.repr 65536)) tint (Tint I16 Signed noattr) Mem.empty = Some (Vint Int.zero).
Proof. split; reflexivity. Qed.

(** Integer to [float]: the verified fold is [Cop]'s conversion. *)
Theorem bridge_long_to_single : forall n m,
  sem_cast (Vlong (Int64.repr n)) (Tlong Signed noattr) (Tfloat F32 noattr) m
  = Some (Vsingle (fold_long_to_single n)).
Proof. intros; reflexivity. Qed.

(** ... so the upstream fold of the witness differs from [Cop]. *)
Theorem bridge_long_to_single_upstream_differs : forall m,
  sem_cast (Vlong (Int64.repr dr_witness)) (Tlong Signed noattr) (Tfloat F32 noattr) m
  <> Some (Vsingle (fold_long_to_single_upstream dr_witness)).
Proof.
  intros m. rewrite bridge_long_to_single. intro E. inversion E.
Qed.

(** [_Bool] conversion of a [double] (C99 6.3.1.2) is [Cop]'s. *)
Theorem bridge_bool_of_double : forall f m,
  sem_cast (Vfloat f) (Tfloat F64 noattr) (Tint Ctypes.IBool Signed noattr) m
  = Some (Vint (Int.repr (bool_of_double f))).
Proof.
  intros f m. unfold bool_of_double, sem_cast. simpl. destruct (Float.cmp Ceq f Float.zero); reflexivity.
Qed.

(* ========================================================================= *)
(* Section 3: layout -> Ctypes                                                *)
(* ========================================================================= *)

Theorem bridge_scalar_layout : forall ce k,
  Ctypes.sizeof ce (ctype_of k) = ik_size x86_64 k /\
  Ctypes.alignof ce (ctype_of k) = ik_align x86_64 k.
Proof. intros ce []; split; reflexivity. Qed.

Theorem bridge_array_size : forall ce t n,
  Ctypes.sizeof ce (Tarray t n noattr) = Ctypes.sizeof ce t * Z.max 0 n.
Proof. reflexivity. Qed.

(** Members of a CompCert struct as field descriptors (bit-fields of the
    [int] sizes CompCert supports). *)
Definition fd_of_member (ce : composite_env) (mb : member) : fdesc :=
  match mb with
  | Member_plain _ t => mk_fdesc (Ctypes.sizeof ce t) (Ctypes.alignof ce t) None 0
  | Member_bitfield _ sz _ _ w _ =>
      mk_fdesc (bitalignof_intsize sz / 8) (bitalignof_intsize sz / 8) (Some w) 0
  end.

Definition member_ok (mb : member) : Prop :=
  match mb with
  | Member_plain _ _ => True
  | Member_bitfield _ sz _ _ w _ => 0 <= w <= bitalignof_intsize sz
  end.

Lemma align_up_align : forall x a, 0 < a -> align_up x a = align x a.
Proof. intros x a H. unfold align_up, align. destruct (Z.leb_spec a 0); [lia|reflexivity]. Qed.

Lemma floor_mod : forall x a, 0 < a -> floor x a = x - x mod a.
Proof. intros x a H. unfold floor. pose proof (Z.div_mod x a ltac:(lia)). lia. Qed.

Lemma align_up_not_multiple : forall x a, 0 < a -> x mod a <> 0 -> align_up x a = floor x a + a.
Proof.
  intros x a H Hm. unfold align_up, floor. destruct (Z.leb_spec a 0); [lia|].
  assert (E : (x + a - 1) / a = x / a + 1).
  { pose proof (Z.div_mod x a ltac:(lia)). pose proof (Z.mod_pos_bound x a H).
    symmetry. apply Z.div_unique with (x mod a - 1); lia. }
  rewrite E. lia.
Qed.

Lemma bitalign_cases : forall sz, bitalignof_intsize sz = 8 \/ bitalignof_intsize sz = 16 \/ bitalignof_intsize sz = 32.
Proof. intros []; simpl; tauto. Qed.

Lemma next_field_place : forall ce cur mb, member_ok mb ->
  next_field ce cur mb = fst (place false cur (fd_of_member ce mb)) + snd (place false cur (fd_of_member ce mb)).
Proof.
  intros ce cur mb Hok. destruct mb as [id t|id sz sg a w p].
  - cbn [next_field fd_of_member place fd_bits fd_size fd_align fd_alignas fst snd eff_align].
    pose proof (alignof_pos ce t).
    unfold eff_align; cbn [fd_align fd_alignas]. rewrite (Z.max_l (alignof ce t) 0) by lia. unfold bitalignof, bitsizeof.
    rewrite align_up_align by lia.
    rewrite (Z.mul_comm 8 (alignof ce t)), (Z.mul_comm 8 (sizeof ce t)). reflexivity.
  - cbn [next_field fd_of_member place fd_bits fd_size fd_align fd_alignas fst snd].
    simpl in Hok. pose proof (bitalign_cases sz) as Hs.
    set (s := bitalignof_intsize sz) in *.
    assert (Es : 8 * (s / 8) = s) by (destruct Hs as [E|[E|E]]; rewrite E; reflexivity).
    rewrite Es, ?Z.ltb_irrefl, ?andb_false_l.
    destruct (Z.eqb_spec w 0) as [->|Hw].
    + simpl. destruct (zle 0 0); [|lia]. rewrite Z.add_0_r. symmetry. apply align_up_align. lia.
    + destruct (zle w 0); [lia|].
      assert (Hpos : 0 < s) by lia.
      rewrite (floor_mod cur s Hpos).
      destruct (Z.leb_spec (cur mod s + w) s) as [L|L]; simpl.
      * destruct (zle (cur + w) (cur - cur mod s + s)); [reflexivity | lia].
      * destruct (zle (cur + w) (cur - cur mod s + s)); [lia|].
        assert (cur mod s <> 0) by lia.
        rewrite (align_up_not_multiple cur s Hpos H), (floor_mod cur s Hpos). lia.
Qed.

(** The verified struct layout is CompCert's for every struct of plain
    members and [int]-sized bit-fields. *)
Theorem bridge_bitsizeof_struct : forall ce ms cur, Forall member_ok ms ->
  bitsizeof_struct ce cur ms = snd (layout_from false cur (map (fd_of_member ce) ms)).
Proof.
  intros ce ms. induction ms as [|mb r IH]; intros cur Hall; [reflexivity|].
  inversion Hall as [|? ? Hm Hr]; subst. simpl.
  destruct (place false cur (fd_of_member ce mb)) as [o w] eqn:P.
  destruct (layout_from false (o + w) (map (fd_of_member ce) r)) as [l e] eqn:L. simpl.
  rewrite (next_field_place ce cur mb Hm), P. simpl.
  rewrite (IH (o + w) Hr), L. reflexivity.
Qed.

(** [Ctypes.field_offset] on [struct { char c; int x; char d; }] and on
    [struct { unsigned a:31; unsigned b:1; char c; }]. *)
Definition m_cxd : members :=
  [Member_plain 1%positive (Tint I8 Signed noattr); Member_plain 2%positive tint;
   Member_plain 3%positive (Tint I8 Signed noattr)].
Definition m_bits : members :=
  [Member_bitfield 1%positive I32 Unsigned noattr 31 false;
   Member_bitfield 2%positive I32 Unsigned noattr 1 false;
   Member_plain 3%positive (Tint I8 Signed noattr)].

Theorem bridge_field_offsets : forall ce,
  field_offset ce 2%positive m_cxd = OK (4, Full) /\
  field_offset ce 3%positive m_cxd = OK (8, Full) /\
  offsetof false (map (fd_of_member ce) m_cxd) 1 = 4 /\
  offsetof false (map (fd_of_member ce) m_cxd) 2 = 8 /\
  field_offset ce 3%positive m_bits = OK (4, Full) /\
  offsetof false (map (fd_of_member ce) m_bits) 2 = 4.
Proof. intros ce. repeat split; reflexivity. Qed.

(* ========================================================================= *)
(* Section 4: ClightBigstep worked examples                                   *)
(* ========================================================================= *)

Definition fentry : Type :=
  genv -> function -> list val -> Memory.mem -> Clight.env -> temp_env -> Memory.mem -> Prop.

Definition cint (z : Z) : Clight.expr := Econst_int (Int.repr z) tint.

(** [r = 6 / 3]: executes and stores the folded value [2]. *)
Theorem bridge_exec_folded_div : forall (fe : fentry) (ge : genv) e le m r,
  const_fold x86_64 (EBin ODiv (EConst 6 IInt) (EConst 3 IInt) IInt IInt) = EConst 2 IInt /\
  exec_stmt fe ge e le m (Sset r (Ebinop Odiv (cint 6) (cint 3) tint)) E0
            (PTree.set r (Vint (Int.repr 2)) le) m Out_normal.
Proof.
  intros fe ge e le m r. split; [reflexivity|].
  constructor. eapply eval_Ebinop; [constructor | constructor |].
  unfold sem_binary_operation, sem_div, sem_binarith, tint. rewrite !sem_cast_int32. reflexivity.
Qed.

Lemma div_stuck : forall (fe : fentry) (ge : genv) e le m r a b,
  sem_binary_operation ge Odiv (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m = None ->
  ~ exists t le' m' out, exec_stmt fe ge e le m (Sset r (Ebinop Odiv (cint a) (cint b) tint)) t le' m' out.
Proof.
  intros fe ge e le m r a b Hn [t [le' [m' [out H]]]].
  unfold cint in H. inversion H; subst.
  match goal with He : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inversion He; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with H1 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inversion H1; subst; clear H1 end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with H1 : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inversion H1; subst; clear H1 end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  simpl in *. congruence.
Qed.

(** [r = INT_MIN / -1] has no execution; the statement produced by the
    upstream folder, [r = INT_MIN], executes ([bug_constfold_overflow_wrap]). *)
Theorem bridge_exec_int_min_div : forall (fe : fentry) (ge : genv) e le m r,
  (~ exists t le' m' out,
       exec_stmt fe ge e le m (Sset r (Ebinop Odiv (cint (-2147483648)) (cint (-1)) tint)) t le' m' out) /\
  const_fold_upstream x86_64 (EBin ODiv (EConst (-2147483648) IInt) (EConst (-1) IInt) IInt IInt)
    = EConst (-2147483648) IInt /\
  exec_stmt fe ge e le m (Sset r (cint (-2147483648))) E0 (PTree.set r (Vint (Int.repr (-2147483648))) le) m Out_normal.
Proof.
  intros fe ge e le m r. split; [|split; [reflexivity | constructor; constructor]].
  apply div_stuck. unfold sem_binary_operation, sem_div, sem_binarith, tint. rewrite !sem_cast_int32. reflexivity.
Qed.

(** [r = 0 * (x / 0)] has no execution; upstream folds it to [r = 0]
    ([bug_constfold_absorb_ub]). *)
Definition s_mul_div0 (r x : ident) : statement :=
  Sset r (Ebinop Omul (cint 0) (Ebinop Odiv (Etempvar x tint) (cint 0) tint) tint).

Theorem bridge_exec_absorb_div0 : forall (fe : fentry) (ge : genv) e le m r x vx,
  le ! x = Some (Vint vx) ->
  (~ exists t le' m' out, exec_stmt fe ge e le m (s_mul_div0 r x) t le' m' out) /\
  const_fold_upstream x86_64 (EBin OMul (EConst 0 IInt) (EBin ODiv (EVar 0 IInt) (EConst 0 IInt) IInt IInt) IInt IInt)
    = EConst 0 IInt /\
  exec_stmt fe ge e le m (Sset r (cint 0)) E0 (PTree.set r (Vint (Int.repr 0)) le) m Out_normal.
Proof.
  intros fe ge e le m r x vx Hx. split; [|split; [reflexivity | constructor; constructor]].
  intros [t [le' [m' [out H]]]]. unfold s_mul_div0 in H. inversion H; subst.
  match goal with He : eval_expr _ _ _ _ (Ebinop Omul _ _ _) _ |- _ => inversion He; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with Hd : eval_expr _ _ _ _ (Ebinop Odiv _ _ _) _ |- _ => inversion Hd; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar x _) _ |- _ => inversion H1; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with H1 : eval_expr _ _ _ _ (cint 0) _ |- _ => inversion H1; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with Hs : sem_binary_operation _ Odiv ?v1 _ _ _ _ = Some _ |- _ =>
    assert (E1 : v1 = Vint vx) by congruence; subst v1;
    unfold sem_binary_operation, sem_div, sem_binarith, tint in Hs;
    rewrite !sem_cast_int32 in Hs; cbv beta iota in Hs;
    change (Int.eq (Int.repr 0) Int.zero) with true in Hs; simpl in Hs; discriminate
  end.
Qed.
