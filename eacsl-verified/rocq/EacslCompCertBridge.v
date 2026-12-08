(** * EacslCompCertBridge: Eacsl_core against upstream CompCert 3.18

    Direct imports of [coq-compcert.3.18] ([Integers], [Floats], [Values],
    [Memdata], [Memory], [Cop], [Clight], [ClightBigstep]); no mirror.
    - Section 1: number typing -> [Int.signed] / [Int64.signed], exact
      [Int.add] / [Int.sub] / [Int.mul] / [Int.divs] / [Int.mods] when the
      selected C type holds every value, and [Cop.sem_div] / [Cop.sem_mod]
      undefined exactly on [c_div_overflow] (C99 6.5.5p6).
    - Section 2: [EacslFloat] -> [Floats.Float]: real comparison, bit-level
      literals, and the CompCert value of the upstream literal check.
    - Section 3: observation memory -> [Mem.alloc] / [Mem.free] /
      [Mem.store] / [Mem.load] / [Mem.valid_access] / [Mem.range_perm].
    - Section 4: [ClightBigstep.exec_stmt] worked examples: guarded division
      and dereference execute normally where the unguarded forms (the upstream
      registration of #184) have no execution, and an empty bounded
      quantifier loop exits without running its body. *)

From Stdlib Require Import ZArith Reals Lia Bool List.
From Flocq Require Import Core IEEE754.Binary IEEE754.BinarySingleNaN IEEE754.Bits.
From compcert.lib Require Import Integers Floats Coqlib Maps.
From compcert.common Require Import Values Memdata Memory AST Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From EacslVerified Require Import EacslTypes EacslTyping EacslMemory EacslFloat.

Import ListNotations.
Open Scope Z_scope.

Local Definition tint : type := Tint I32 Signed noattr.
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
(* Section 3: Observation memory -> CompCert Memory                           *)
(* ========================================================================= *)

Theorem bridge_alloc_valid : forall m sz m' b mm base heap,
  Mem.alloc m 0 sz = (m', b) -> 0 < sz ->
  (forall ofs, 0 <= ofs < sz -> Mem.valid_access m' Mint8unsigned b ofs Freeable) /\
  sem_valid (rt_alloc mm base sz heap false) base sz = true.
Proof.
  intros m sz m' b mm base heap Halloc Hsz. split.
  - intros ofs Hofs. eapply Mem.valid_access_alloc_same; [exact Halloc | lia | simpl; lia |].
    simpl. apply Z.divide_1_l.
  - apply alloc_valid; exact Hsz.
Qed.

Theorem bridge_free_invalid : forall m b sz m',
  Mem.free m b 0 sz = Some m' -> 0 < sz ->
  forall ofs p, 0 <= ofs < sz -> ~ Mem.valid_access m' Mint8unsigned b ofs p.
Proof.
  intros m b sz m' Hfree Hsz ofs p Hofs.
  eapply Mem.valid_access_free_2; [exact Hfree | lia | simpl; lia | lia].
Qed.

Theorem bridge_store_load : forall m b ofs v m',
  Mem.store Mint32 m b ofs v = Some m' -> Mem.load Mint32 m' b ofs = Some (Val.load_result Mint32 v).
Proof. intros m b ofs v m' H. eapply Mem.load_store_same; exact H. Qed.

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

Theorem bridge_initialize_marks_fresh_block : forall mm base sz heap,
  0 < sz ->
  sem_initialized (rt_initialize (rt_alloc mm base sz heap false) base sz) base sz = true.
Proof.
  intros mm base sz heap Hsz.
  set (b0 := new_block base sz heap false).
  assert (Hin : b_alive b0 && in_block b0 base = true).
  { unfold b0, in_block, new_block; simpl. rewrite Z.leb_refl. simpl. apply Z.ltb_lt; lia. }
  unfold rt_alloc. cbn [rt_initialize]. fold b0. rewrite Hin.
  set (b1 := set_init b0 (base - b_base b0) sz).
  assert (Hin1 : b_alive b1 && in_block b1 base = true) by (unfold b1, set_init; simpl; exact Hin).
  unfold sem_initialized, range_in_block. cbn [find_block]. rewrite Hin1.
  assert (Hle : (sz <=? 0) = false) by (apply Z.leb_gt; lia). rewrite Hle. simpl orb.
  rewrite Z.leb_refl.
  apply all_init_from_true. intros o Ho.
  unfold b1, b0, set_init, new_block in *; simpl in *.
  rewrite Z2Nat.id in Ho by lia.
  destruct (Z.leb_spec (base - base) o); [|lia].
  destruct (Z.ltb_spec o (base - base + sz)); [|lia]. reflexivity.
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

