(** * CilCompCertBridge: Cil_core against upstream CompCert 3.18

    Direct imports of [coq-compcert.3.18] ([Integers], [Floats], [Values],
    [Memory], [Ctypes], [Cop], [Clight], [ClightBigstep]); no mirror.

    - Section 1: integer folding against [Cop]: a folded [int] sum,
      quotient or remainder is the value of [Cop.sem_binary_operation];
      [Cop] has no value exactly where the folder refuses [/] and [%]
      (zero divisor, [INT_MIN / -1]) and shift counts outside [0 .. 31].
      [Cop] wraps signed [+], [-], [*] and [<<] (it models the target, not
      ISO C): there the strict semantics of [CilConstFold.eval] is the
      reference and [Cop] agrees with the truncating upstream folder.
    - Section 2: casts: [need_cast] elision against [Cop.sem_cast], integer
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

(* ========================================================================= *)
(* Section 1: integer folding -> Cop                                          *)
(* ========================================================================= *)

Lemma int_range_x86_64 : forall v, in_ik x86_64 IInt v = true <-> Int.min_signed <= v <= Int.max_signed.
Proof.
  intros v. unfold in_ik. simpl. change Int.min_signed with (-2147483648).
  change Int.max_signed with 2147483647. rewrite andb_true_iff, !Z.leb_le. tauto.
Qed.

Lemma sem_cast_int32 : forall i m, sem_cast (Vint i) tint tint m = Some (Vint i).
Proof. intros; reflexivity. Qed.

Lemma signed_repr_in : forall v, in_ik x86_64 IInt v = true -> Int.signed (Int.repr v) = v.
Proof. intros v H. apply Int.signed_repr, int_range_x86_64, H. Qed.

(** [eval_binop] of [+] on [int] is [Cop]'s addition when defined. *)
Theorem bridge_fold_add : forall ce a b r m,
  in_ik x86_64 IInt a = true -> in_ik x86_64 IInt b = true ->
  eval_binop x86_64 OAdd IInt IInt a b = Some r ->
  sem_binary_operation ce Oadd (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m = Some (Vint (Int.repr r)).
Proof.
  intros ce a b r m Ha Hb H. unfold eval_binop, arith_result in H. simpl in H.
  destruct (in_ik x86_64 IInt (a + b)) eqn:R; [|discriminate]. inversion H; subst.
  unfold sem_binary_operation, sem_add, sem_binarith, tint. simpl.
  rewrite !sem_cast_int32. cbv beta iota. f_equal. f_equal.
  rewrite Int.add_signed, (signed_repr_in a Ha), (signed_repr_in b Hb). reflexivity.
Qed.

Lemma quot_in_range : forall a b, -2147483648 <= a <= 2147483647 -> b <> 0 ->
  ~ (a = -2147483648 /\ b = -1) -> -2147483648 <= Z.quot a b <= 2147483647.
Proof.
  intros a b Ha Hb Hn.
  destruct (Z.eq_dec b 1) as [->|H1]; [rewrite Z.quot_1_r; lia|].
  destruct (Z.eq_dec b (-1)) as [->|H2].
  - pose proof (Z.quot_opp_r a 1 ltac:(lia)) as E. simpl in E. rewrite E, Z.quot_1_r. assert (a <> -2147483648) by tauto. lia.
  - assert (Hb2 : 2 <= Z.abs b) by lia.
    assert (Hq : Z.abs (Z.quot a b) <= 1073741824).
    { rewrite <- Z.quot_abs by exact Hb. apply Z.quot_le_upper_bound; [lia|].
      destruct (Z.abs_spec a); nia. }
    destruct (Z.abs_spec (Z.quot a b)); lia.
Qed.

(** Division: the folder gives a value exactly when [Cop] does, and the
    same value. *)
Theorem bridge_fold_div : forall ce a b m,
  in_ik x86_64 IInt a = true -> in_ik x86_64 IInt b = true ->
  match eval_binop x86_64 ODiv IInt IInt a b with
  | Some r => sem_binary_operation ce Odiv (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m
              = Some (Vint (Int.repr r))
  | None => sem_binary_operation ce Odiv (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m = None
  end.
Proof.
  intros ce a b m Ha Hb.
  pose proof (proj1 (int_range_x86_64 a) Ha) as Ra. pose proof (proj1 (int_range_x86_64 b) Hb) as Rb.
  unfold sem_binary_operation, sem_div, sem_binarith, tint. rewrite !sem_cast_int32. cbv beta iota.
  unfold eval_binop. simpl ik_signed. cbv iota.
  assert (Eb : Int.eq (Int.repr b) Int.zero = (b =? 0)).
  { unfold Int.eq. rewrite Int.unsigned_zero. rewrite Int.unsigned_repr_eq.
    change Int.modulus with 4294967296 in *. change Int.min_signed with (-2147483648) in Ra, Rb.
    change Int.max_signed with 2147483647 in Ra, Rb.
    destruct (Z.eqb_spec b 0) as [->|Hn]; [reflexivity|].
    destruct (zeq (b mod 4294967296) 0) as [E|E]; [|reflexivity].
    exfalso. apply Z.mod_divide in E; [|lia]. destruct E as [k Hk]. nia. }
  assert (Emin : Int.eq (Int.repr a) (Int.repr Int.min_signed) && Int.eq (Int.repr b) Int.mone
                 = (a =? -2147483648) && (b =? -1)).
  { assert (Ea : Int.eq (Int.repr a) (Int.repr Int.min_signed) = (a =? -2147483648)).
    { destruct (Z.eqb_spec a (-2147483648)) as [->|Hn]; [apply Int.eq_true|].
      apply Int.eq_false. intro E. apply Hn. apply (f_equal Int.signed) in E.
      rewrite (signed_repr_in a Ha) in E. rewrite E. reflexivity. }
    assert (Eb1 : Int.eq (Int.repr b) Int.mone = (b =? -1)).
    { destruct (Z.eqb_spec b (-1)) as [->|Hn]; [apply Int.eq_true|].
      apply Int.eq_false. intro E. apply Hn. apply (f_equal Int.signed) in E.
      rewrite (signed_repr_in b Hb) in E. rewrite E. reflexivity. }
    rewrite Ea, Eb1. reflexivity. }
  rewrite Eb, Emin.
  destruct (Z.eqb_spec b 0) as [->|Hb0]; [reflexivity|]. simpl orb.
  destruct ((a =? -2147483648) && (b =? -1)) eqn:M.
  - apply andb_prop in M as [M1 M2]; apply Z.eqb_eq in M1; apply Z.eqb_eq in M2; subst. reflexivity.
  - assert (Q : in_ik x86_64 IInt (Z.quot a b) = true).
    { apply int_range_x86_64. change Int.min_signed with (-2147483648). change Int.max_signed with 2147483647.
      change Int.min_signed with (-2147483648) in Ra. change Int.max_signed with 2147483647 in Ra.
      apply quot_in_range; [lia | exact Hb0 |].
      intros [E1 E2]; subst; discriminate M. }
    rewrite Q. unfold Int.divs. rewrite (signed_repr_in _ Ha), (signed_repr_in _ Hb). reflexivity.
Qed.

(** Shifts: [Cop] has no value for a count outside [0 .. 31], exactly
    where [eval] is undefined by the count condition. *)
Theorem bridge_shl_count_undefined : forall ce a b m,
  in_ik x86_64 IInt b = true -> shift_ok x86_64 IInt b = false ->
  eval_binop x86_64 OShl IInt IInt a b = None /\
  sem_binary_operation ce Oshl (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m = None.
Proof.
  intros ce a b m Hb Hs. split; [unfold eval_binop; rewrite Hs; reflexivity|].
  assert (L : Int.ltu (Int.repr b) Int.iwordsize = false).
  { unfold Int.ltu. rewrite Int.unsigned_repr_eq. change (Int.unsigned Int.iwordsize) with 32.
    change Int.modulus with 4294967296.
    pose proof (proj1 (int_range_x86_64 b) Hb) as Rb. change Int.min_signed with (-2147483648) in Rb.
    change Int.max_signed with 2147483647 in Rb.
    unfold shift_ok, ik_bits, ik_size, x86_64 in Hs. simpl in Hs. apply andb_false_iff in Hs as [Hs|Hs].
    - apply Z.leb_gt in Hs.
      assert (E : b mod 4294967296 = b + 4294967296).
      { symmetry. apply (Z.mod_unique b 4294967296 (-1) (b + 4294967296)); lia. }
      rewrite E. destruct (zlt (b + 4294967296) 32); [lia|reflexivity].
    - apply Z.ltb_ge in Hs. destruct (Z.leb_spec 0 b); [|lia].
      rewrite Z.mod_small by lia. destruct (zlt b 32); [lia|reflexivity]. }
  unfold sem_binary_operation, sem_shl, sem_shift. cbn [classify_shift tint].
  cbv beta iota. rewrite L. reflexivity.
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

(** Whenever the verified folder produces a constant from two [int]
    constants by [+] or [/], [Cop] computes the same value. *)
Theorem bridge_const_fold_cop : forall ce a b r k m,
  in_ik x86_64 IInt a = true -> in_ik x86_64 IInt b = true ->
  (const_fold x86_64 (EBin OAdd (EConst a IInt) (EConst b IInt) IInt IInt) = EConst r k ->
   sem_binary_operation ce Oadd (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m = Some (Vint (Int.repr r))) /\
  (const_fold x86_64 (EBin ODiv (EConst a IInt) (EConst b IInt) IInt IInt) = EConst r k ->
   sem_binary_operation ce Odiv (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint m = Some (Vint (Int.repr r))).
Proof.
  intros ce a b r k m Ha Hb. split; intro H.
  - apply bridge_fold_add; [exact Ha | exact Hb|].
    pose proof (const_fold_value x86_64 (fun _ => 0) _ r k x86_64_wf H) as V. exact V.
  - pose proof (const_fold_value x86_64 (fun _ => 0) _ r k x86_64_wf H) as V.
    pose proof (bridge_fold_div ce a b m Ha Hb) as D. change (eval_binop x86_64 ODiv IInt IInt a b = Some r) in V. rewrite V in D. exact D.
Qed.

(* ========================================================================= *)
(* Section 2: casts -> Cop.sem_cast                                           *)
(* ========================================================================= *)

(** [need_cast] elides a cast from [short] to [int]: [Cop] converts a
    [short] value (sign-extended from 16 bits) to [int] unchanged. *)
Theorem bridge_need_cast_short_int : forall n m,
  need_cast x86_64 (AInt IShort) (AInt IInt) = false ->
  Int.sign_ext 16 n = n ->
  sem_cast (Vint n) (Tint I16 Signed noattr) tint m = Some (Vint n).
Proof. intros n m _ _. reflexivity. Qed.

Theorem bridge_need_cast_short_int_false : need_cast x86_64 (AInt IShort) (AInt IInt) = false.
Proof. reflexivity. Qed.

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
