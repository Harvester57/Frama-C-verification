(** * InoutSignCompCertBridge: [InoutSign_core] against upstream CompCert 3.18.

    Direct bridge, with zero CompCert mirror, from the models of
    [SignValue], [SimpleMemory] and [InoutDomain] to
    [compcert.lib.Integers], [compcert.common.{Values,Memory}] and
    [compcert.cfrontend.{Ctypes,Cop,Clight,ClightBigstep}]:

    1. Sign transfer functions against [Cop] on 32-bit [int]: the signed
       view of [Int.neg], [Int.add], [Int.sub], [Int.mul], [Int.and],
       [Int.or], [Int.xor], [Int.not], [Int.divs] is in the concretization
       of the sign result (with [rewrap_integer] when the operation can
       wrap), and the backward reductions of comparisons are sound for
       [Cop.sem_cmp].
    2. [Simple_memory] against [Mem.mem]: a [Mem.store] of a 32-bit integer
       in the block of a tracked variable is a precise concrete write
       ([write_rel]), [Mem.load] a precise read, [Mem.free] a scope exit;
       the sign memory stays sound across [Clight] assignments of constants
       ([ClightBigstep.exec_stmt] / [exec_Sassign]).
    3. [Inout_domain] against [ClightBigstep]: the over-approximated
       outputs of an assignment to a variable frame the memory
       ([Mem.unchanged_on]), the sure output is written, expressions and
       call arguments read only their input variables (non-interference of
       [eval_expr] / [eval_exprlist]), and statements of the
       assignment/sequence/conditional/loop fragment leave every block
       outside their written set unchanged. *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memdata Memory Globalenvs Events.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From OffsetmapVerified Require Import IntIntervals.
From ModelVerified Require Import ModelTypes MemoryZone.
From InoutSignVerified Require Import SignValue SimpleMemory InoutDomain.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Signed 32-bit integers                                         *)
(** ========================================================================= *)

Definition r32 : irange := mk_irange 32 true.

Lemma wf_r32 : wf_irange r32.
Proof. unfold wf_irange; simpl; lia. Qed.

Lemma int_modulus_eq : Int.modulus = 2 ^ 32.
Proof. reflexivity. Qed.

Lemma int_half_modulus_eq : Int.half_modulus = 2 ^ 31.
Proof. reflexivity. Qed.

Theorem signed_repr_wrap : forall z, Int.signed (Int.repr z) = wrap r32 z.
Proof.
  intros z. unfold Int.signed. rewrite Int.unsigned_repr_eq.
  rewrite int_modulus_eq, int_half_modulus_eq. unfold wrap, ir_max; simpl.
  match goal with |- context [zlt ?a ?b] => destruct (zlt a b) end;
  match goal with |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b) end; lia.
Qed.

Lemma signed_in_range : forall i, ir_min r32 <= Int.signed i <= ir_max r32.
Proof.
  intros i. pose proof (Int.signed_range i) as H.
  change Int.min_signed with (-2147483648) in H. change Int.max_signed with 2147483647 in H.
  unfold ir_min, ir_max; simpl. lia.
Qed.

Lemma wrap_mod : forall r z, wrap r z = wrap r (z mod 2 ^ ir_bits r).
Proof. intros r z. unfold wrap. rewrite Zmod_mod. reflexivity. Qed.

Lemma signed_unsigned_mod : forall i, Int.signed i mod 2 ^ 32 = Int.unsigned i mod 2 ^ 32.
Proof.
  intros i. pose proof (Int.eqm_signed_unsigned i) as E. unfold Int.eqm, Zbits.eqmod in E.
  destruct E as [k E]. rewrite int_modulus_eq in E. rewrite E.
  rewrite Z.add_comm, Z_mod_plus_full. reflexivity.
Qed.

(** A value is in the signed 32-bit range iff its arithmetic shift by 31
    is [0] or [-1]. *)
Lemma range32_shiftr : forall x,
  ir_min r32 <= x <= ir_max r32 <-> Z.shiftr x 31 = 0 \/ Z.shiftr x 31 = -1.
Proof.
  intros x. rewrite Z.shiftr_div_pow2 by lia.
  change (ir_min r32) with (-2147483648). change (ir_max r32) with 2147483647.
  change (2 ^ 31) with 2147483648.
  pose proof (Z.div_mod x 2147483648 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound x 2147483648 ltac:(lia)) as M.
  set (q := x / 2147483648) in *. set (r := x mod 2147483648) in *.
  split.
  - intros R. destruct (Z.leb_spec 0 x); [left | right]; lia.
  - intros [E|E]; rewrite E in D; lia.
Qed.

Lemma land_m1_0 : forall a b, (a = 0 \/ a = -1) -> (b = 0 \/ b = -1) ->
  Z.land a b = 0 \/ Z.land a b = -1.
Proof. intros a b [-> | ->] [-> | ->]; simpl; auto. Qed.

Lemma lor_m1_0 : forall a b, (a = 0 \/ a = -1) -> (b = 0 \/ b = -1) ->
  Z.lor a b = 0 \/ Z.lor a b = -1.
Proof. intros a b [-> | ->] [-> | ->]; simpl; auto. Qed.

Lemma lxor_m1_0 : forall a b, (a = 0 \/ a = -1) -> (b = 0 \/ b = -1) ->
  Z.lxor a b = 0 \/ Z.lxor a b = -1.
Proof. intros a b [-> | ->] [-> | ->]; simpl; auto. Qed.

Lemma ones_mod : forall a, a mod 2 ^ 32 = Z.land a (Z.ones 32).
Proof. intros a. rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma land_mod : forall a b, Z.land a b mod 2 ^ 32 = Z.land (a mod 2 ^ 32) (b mod 2 ^ 32).
Proof.
  intros a b. rewrite !ones_mod.
  rewrite <- (Z.land_diag (Z.ones 32)) at 1.
  rewrite Z.land_assoc, (Z.land_comm a b), <- (Z.land_assoc b a), (Z.land_comm b), <- !Z.land_assoc.
  rewrite (Z.land_comm (Z.ones 32) (Z.land b (Z.ones 32))). rewrite Z.land_assoc. reflexivity.
Qed.

Lemma bitwise_mod : forall f a b,
  (forall n, Z.testbit (f a b) n = xorb (Z.testbit a n) (Z.testbit b n) \/ True) ->
  True.
Proof. intros. exact I. Qed.

Theorem signed_and : forall i j, Int.signed (Int.and i j) = Z.land (Int.signed i) (Int.signed j).
Proof.
  intros i j. unfold Int.and. rewrite signed_repr_wrap, wrap_mod. simpl ir_bits.
  rewrite land_mod, <- !signed_unsigned_mod, <- land_mod, <- (wrap_mod r32).
  apply wrap_in_range; [exact wf_r32 |]. apply range32_shiftr. rewrite Z.shiftr_land.
  apply land_m1_0; apply range32_shiftr; apply signed_in_range.
Qed.

Lemma lor_mod : forall a b, Z.lor a b mod 2 ^ 32 = Z.lor (a mod 2 ^ 32) (b mod 2 ^ 32).
Proof.
  intros a b. rewrite !ones_mod. rewrite Z.land_lor_distr_l. reflexivity.
Qed.

Lemma lxor_mod : forall a b, Z.lxor a b mod 2 ^ 32 = Z.lxor (a mod 2 ^ 32) (b mod 2 ^ 32).
Proof.
  intros a b. rewrite !ones_mod. apply Z.bits_inj. intros n.
  rewrite Z.land_spec, !Z.lxor_spec, !Z.land_spec.
  destruct (Z.testbit (Z.ones 32) n); [rewrite !andb_true_r; reflexivity |]. rewrite !andb_false_r. reflexivity.
Qed.

Theorem signed_or : forall i j, Int.signed (Int.or i j) = Z.lor (Int.signed i) (Int.signed j).
Proof.
  intros i j. unfold Int.or. rewrite signed_repr_wrap, wrap_mod. simpl ir_bits.
  rewrite lor_mod, <- !signed_unsigned_mod, <- lor_mod, <- (wrap_mod r32).
  apply wrap_in_range; [exact wf_r32 |]. apply range32_shiftr. rewrite Z.shiftr_lor.
  apply lor_m1_0; apply range32_shiftr; apply signed_in_range.
Qed.

Theorem signed_xor : forall i j, Int.signed (Int.xor i j) = Z.lxor (Int.signed i) (Int.signed j).
Proof.
  intros i j. unfold Int.xor. rewrite signed_repr_wrap, wrap_mod. simpl ir_bits.
  rewrite lxor_mod, <- !signed_unsigned_mod, <- lxor_mod, <- (wrap_mod r32).
  apply wrap_in_range; [exact wf_r32 |]. apply range32_shiftr. rewrite Z.shiftr_lxor.
  apply lxor_m1_0; apply range32_shiftr; apply signed_in_range.
Qed.

Theorem signed_not : forall i, Int.signed (Int.not i) = Z.lnot (Int.signed i).
Proof.
  intros i. unfold Int.not. rewrite signed_xor.
  replace (Int.signed Int.mone) with (-1) by reflexivity.
  rewrite Z.lxor_m1_r. reflexivity.
Qed.

Theorem signed_neg : forall i, Int.signed (Int.neg i) = wrap r32 (- Int.signed i).
Proof.
  intros i. rewrite <- (Int.repr_signed i) at 1. rewrite Int.neg_repr. apply signed_repr_wrap.
Qed.

Theorem signed_add : forall i j, Int.signed (Int.add i j) = wrap r32 (Int.signed i + Int.signed j).
Proof. intros i j. rewrite Int.add_signed. apply signed_repr_wrap. Qed.

Theorem signed_sub : forall i j, Int.signed (Int.sub i j) = wrap r32 (Int.signed i - Int.signed j).
Proof. intros i j. rewrite Int.sub_signed. apply signed_repr_wrap. Qed.

Theorem signed_mul : forall i j, Int.signed (Int.mul i j) = wrap r32 (Int.signed i * Int.signed j).
Proof. intros i j. rewrite Int.mul_signed. apply signed_repr_wrap. Qed.

Theorem signed_divs : forall i j, Int.signed (Int.divs i j) = wrap r32 (Z.quot (Int.signed i) (Int.signed j)).
Proof. intros i j. unfold Int.divs. apply signed_repr_wrap. Qed.

(** ========================================================================= *)
(** Section 2: Sign transfer functions against Cop                           *)
(** ========================================================================= *)

Definition gamma_int (s : sign) (i : int) : Prop := gamma s (Int.signed i).

(** The C type [int]. *)
Definition tint : type := Tint I32 Signed noattr.

Theorem bridge_sign_add : forall ce a b i j m v,
  gamma_int a i -> gamma_int b j ->
  sem_binary_operation ce Oadd (Vint i) tint (Vint j) tint m = Some v ->
  exists k, v = Vint k /\ gamma_int (rewrap_integer r32 (plus a b)) k /\
            (ir_min r32 <= Int.signed i + Int.signed j <= ir_max r32 -> gamma_int (plus a b) k).
Proof.
  intros ce a b i j m v Ha Hb E. cbn in E. inversion E; subst. exists (Int.add i j).
  split; [reflexivity |]. unfold gamma_int. rewrite signed_add. split.
  - apply rewrap_integer_sound; [exact wf_r32 | apply plus_sound; assumption].
  - intros R. rewrite wrap_in_range by (exact wf_r32 || exact R). apply plus_sound; assumption.
Qed.

Theorem bridge_sign_sub : forall ce a b i j m v,
  gamma_int a i -> gamma_int b j ->
  sem_binary_operation ce Osub (Vint i) tint (Vint j) tint m = Some v ->
  exists k, v = Vint k /\ gamma_int (rewrap_integer r32 (plus a (neg_unop b))) k /\
            (ir_min r32 <= Int.signed i - Int.signed j <= ir_max r32 -> gamma_int (plus a (neg_unop b)) k).
Proof.
  intros ce a b i j m v Ha Hb E. cbn in E. inversion E; subst. exists (Int.sub i j).
  split; [reflexivity |]. unfold gamma_int. rewrite signed_sub. split.
  - apply rewrap_integer_sound; [exact wf_r32 | apply minus_sound; assumption].
  - intros R. rewrite wrap_in_range by (exact wf_r32 || exact R). apply minus_sound; assumption.
Qed.

Theorem bridge_sign_mul : forall ce a b i j m v,
  gamma_int a i -> gamma_int b j ->
  sem_binary_operation ce Omul (Vint i) tint (Vint j) tint m = Some v ->
  exists k, v = Vint k /\ gamma_int (rewrap_integer r32 (mul a b)) k /\
            (ir_min r32 <= Int.signed i * Int.signed j <= ir_max r32 -> gamma_int (mul a b) k).
Proof.
  intros ce a b i j m v Ha Hb E. cbn in E. inversion E; subst. exists (Int.mul i j).
  split; [reflexivity |]. unfold gamma_int. rewrite signed_mul. split.
  - apply rewrap_integer_sound; [exact wf_r32 | apply mul_sound; assumption].
  - intros R. rewrite wrap_in_range by (exact wf_r32 || exact R). apply mul_sound; assumption.
Qed.

Theorem bridge_sign_and : forall ce a b i j m v,
  gamma_int a i -> gamma_int b j ->
  sem_binary_operation ce Oand (Vint i) tint (Vint j) tint m = Some v ->
  exists k, v = Vint k /\ gamma_int (bitwise_and a b) k.
Proof.
  intros ce a b i j m v Ha Hb E. cbn in E. inversion E; subst. exists (Int.and i j).
  split; [reflexivity |]. unfold gamma_int. rewrite signed_and. apply bitwise_and_sound; assumption.
Qed.

Theorem bridge_sign_or : forall ce a b i j m v,
  gamma_int a i -> gamma_int b j ->
  sem_binary_operation ce Oor (Vint i) tint (Vint j) tint m = Some v ->
  exists k, v = Vint k /\ gamma_int (bitwise_or a b) k.
Proof.
  intros ce a b i j m v Ha Hb E. cbn in E. inversion E; subst. exists (Int.or i j).
  split; [reflexivity |]. unfold gamma_int. rewrite signed_or. apply bitwise_or_sound; assumption.
Qed.

Theorem bridge_sign_xor : forall ce a b i j m v,
  gamma_int a i -> gamma_int b j ->
  sem_binary_operation ce Oxor (Vint i) tint (Vint j) tint m = Some v ->
  exists k, v = Vint k /\ gamma_int (bitwise_xor a b) k.
Proof.
  intros ce a b i j m v Ha Hb E. cbn in E. inversion E; subst. exists (Int.xor i j).
  split; [reflexivity |]. unfold gamma_int. rewrite signed_xor. apply bitwise_xor_sound; assumption.
Qed.

Theorem bridge_sign_notint : forall a i m v, gamma_int a i ->
  sem_unary_operation Onotint (Vint i) tint m = Some v ->
  exists k, v = Vint k /\ gamma_int (bitwise_not (Some r32) a) k.
Proof.
  intros a i m v Ha E. cbn in E. inversion E; subst. exists (Int.not i). split; [reflexivity |].
  unfold gamma_int. rewrite signed_not. unfold bitwise_not; simpl. apply bitwise_not_signed_sound. exact Ha.
Qed.

Theorem bridge_sign_neg : forall a i m v, gamma_int a i ->
  sem_unary_operation Oneg (Vint i) tint m = Some v ->
  exists k, v = Vint k /\ gamma_int (rewrap_integer r32 (neg_unop a)) k /\
            (i <> Int.repr Int.min_signed -> gamma_int (neg_unop a) k).
Proof.
  intros a i m v Ha E. cbn in E. inversion E; subst. exists (Int.neg i). split; [reflexivity |].
  unfold gamma_int. rewrite signed_neg. split.
  - apply rewrap_integer_sound; [exact wf_r32 | apply neg_unop_sound; exact Ha].
  - intros N. rewrite wrap_in_range; [apply neg_unop_sound; exact Ha | exact wf_r32 |].
    pose proof (signed_in_range i) as R. unfold ir_min, ir_max in *; simpl in *.
    assert (Int.signed i <> -2147483648).
    { intros Em. apply N. rewrite <- (Int.repr_signed i), Em. reflexivity. }
    lia.
Qed.

Theorem bridge_sign_notbool : forall a i m v, gamma_int a i ->
  sem_unary_operation Onotbool (Vint i) tint m = Some v ->
  exists k, v = Vint k /\ gamma (logical_not a) (Int.signed k).
Proof.
  intros a i m v Ha E. cbn in E. inversion E; subst.
  pose proof (logical_not_sound a (Int.signed i) Ha) as G.
  destruct (Int.eq i Int.zero) eqn:Q; simpl.
  - exists Int.one. split; [reflexivity |].
    apply Int.same_if_eq in Q. subst. exact G.
  - exists Int.zero. split; [reflexivity |].
    assert (Int.signed i <> 0).
    { intros Z0. apply (f_equal Int.repr) in Z0. rewrite Int.repr_signed in Z0. subst.
      rewrite Int.eq_true in Q. discriminate. }
    rewrite (proj2 (Z.eqb_neq _ 0) H) in G. exact G.
Qed.

Lemma sem_div_tint : forall i j m,
  sem_div (Vint i) tint (Vint j) tint m =
  if Int.eq j Int.zero || Int.eq i (Int.repr Int.min_signed) && Int.eq j Int.mone
  then None else Some (Vint (Int.divs i j)).
Proof. intros. reflexivity. Qed.

Theorem bridge_sign_divs : forall ce a b i j m v,
  gamma_int a i -> gamma_int b j ->
  sem_binary_operation ce Odiv (Vint i) tint (Vint j) tint m = Some v ->
  exists k, v = Vint k /\ exists r, forward_binop BDiv a b = Some r /\ gamma_int r k.
Proof.
  intros ce a b i j m v Ha Hb E. cbn in E. rewrite sem_div_tint in E.
  destruct (Int.eq j Int.zero || Int.eq i (Int.repr Int.min_signed) && Int.eq j Int.mone) eqn:Q;
    [discriminate |].
  inversion E; subst. exists (Int.divs i j). split; [reflexivity |].
  apply orb_false_iff in Q as [Q1 Q2].
  assert (J : Int.signed j <> 0).
  { intros Z0. apply (f_equal Int.repr) in Z0. rewrite Int.repr_signed in Z0. subst.
    rewrite Int.eq_true in Q1. discriminate. }
  destruct (forward_binop_sound BDiv a b (Int.signed i) (Int.signed j) (Z.quot (Int.signed i) (Int.signed j))
              Ha Hb) as [r [Er Gr]].
  { simpl. rewrite (proj2 (Z.eqb_neq _ 0) J). reflexivity. }
  exists r. split; [exact Er |]. unfold gamma_int. rewrite signed_divs.
  rewrite wrap_in_range; [exact Gr | exact wf_r32 |].
  pose proof (signed_in_range i) as Ri. pose proof (signed_in_range j) as Rj.
  unfold ir_min, ir_max in *; simpl in *.
  assert (~ (Int.signed i = -2147483648 /\ Int.signed j = -1)) as NO.
  { intros [E1 E2]. apply andb_false_iff in Q2 as [Q2|Q2].
    - rewrite <- (Int.repr_signed i), E1 in Q2. rewrite Int.eq_true in Q2. discriminate.
    - rewrite <- (Int.repr_signed j), E2 in Q2. rewrite Int.eq_true in Q2. discriminate. }
  set (x := Int.signed i) in *. set (y := Int.signed j) in *.
  assert (Habs : Z.abs (Z.quot x y) = Z.abs x / Z.abs y).
  { rewrite <- Z.quot_abs by exact J. apply Z.quot_div_nonneg; lia. }
  destruct (Z.eq_dec (Z.abs y) 1) as [O|O].
  - destruct (Z.abs_spec y) as [[_ Ey]|[_ Ey]]; rewrite Ey in O.
    + assert (y = 1) as Ey' by lia. rewrite Ey', Z.quot_1_r. lia.
    + assert (y = -1) as Ey' by lia. rewrite Ey'. replace (-1) with (Z.opp 1) by reflexivity. rewrite Z.quot_opp_r, Z.quot_1_r by lia. lia.
  - assert (Z.abs x / Z.abs y <= Z.abs x / 2) by (apply Z.div_le_compat_l; lia).
    assert (Z.abs x / 2 <= 1073741824) by (apply Z.div_le_upper_bound; lia).
    lia.
Qed.

(** Comparisons on [int]: [Cop.sem_cmp] returns [Val.of_bool] of the
    signed comparison; the backward reductions of [Sign_value] keep both
    operands. *)
Definition rel_of_cmp (c : comparison) : rel :=
  match c with Clt => RLt | Cle => RLe | Cgt => RGt | Cge => RGe | Ceq => REq | Cne => RNe end.

Lemma int_eq_signed : forall i j, Int.eq i j = true <-> Int.signed i = Int.signed j.
Proof.
  intros i j. split; intros H.
  - apply Int.same_if_eq in H. subst. reflexivity.
  - apply (f_equal Int.repr) in H. rewrite !Int.repr_signed in H. subst. apply Int.eq_true.
Qed.

Lemma int_lt_signed : forall i j, Int.lt i j = true <-> Int.signed i < Int.signed j.
Proof.
  intros i j. unfold Int.lt. destruct (zlt (Int.signed i) (Int.signed j)); split; intros; try lia; try discriminate; reflexivity.
Qed.

Lemma int_cmp_signed : forall c i j, Int.cmp c i j = true <-> eval_rel (rel_of_cmp c) (Int.signed i) (Int.signed j).
Proof.
  intros c i j. destruct c; unfold Int.cmp, rel_of_cmp, eval_rel.
  - apply int_eq_signed.
  - rewrite negb_true_iff. split; intros H1.
    + intros E. apply int_eq_signed in E. congruence.
    + destruct (Int.eq i j) eqn:L; [apply int_eq_signed in L; contradiction | reflexivity].
  - apply int_lt_signed.
  - rewrite negb_true_iff. split; intros H1.
    + destruct (Z.le_gt_cases (Int.signed i) (Int.signed j)) as [G|G]; [exact G |].
      apply int_lt_signed in G. congruence.
    + destruct (Int.lt j i) eqn:L; [apply int_lt_signed in L; lia | reflexivity].
  - rewrite int_lt_signed. lia.
  - rewrite negb_true_iff. split; intros H1.
    + destruct (Z.le_gt_cases (Int.signed j) (Int.signed i)) as [G|G]; [lia |].
      apply int_lt_signed in G. congruence.
    + destruct (Int.lt i j) eqn:L; [apply int_lt_signed in L; lia | reflexivity].
Qed.

Theorem bridge_sign_backward_cmp : forall c left right i j,
  gamma_int left i -> gamma_int right j -> Int.cmp c i j = true ->
  comp_result_ok (backward_comp_right (rel_of_cmp c) left right) (Int.signed j).
Proof.
  intros c left right i j Hl Hr H. apply (backward_comp_right_sound _ left right (Int.signed i)); try assumption.
  apply int_cmp_signed. exact H.
Qed.

(** Cast of an [int] to [unsigned char]: [Cop.sem_cast] zero-extends, and
    [forward_cast] covers the result. *)
Definition r8u : irange := mk_irange 8 false.

Lemma sem_cast_int_uchar : forall i m,
  sem_cast (Vint i) tint (Tint I8 Unsigned noattr) m = Some (Vint (Int.zero_ext 8 i)).
Proof. intros. reflexivity. Qed.

Theorem bridge_sign_cast_uchar : forall a i m v, gamma_int a i ->
  sem_cast (Vint i) tint (Tint I8 Unsigned noattr) m = Some v ->
  exists k, v = Vint k /\ gamma (forward_cast (TSInt r32) (TSInt r8u) a) (Int.unsigned k).
Proof.
  intros a i m v Ha E. rewrite sem_cast_int_uchar in E. inversion E; subst.
  exists (Int.zero_ext 8 i). split; [reflexivity |].
  rewrite Int.zero_ext_mod by (cbn; lia).
  replace (Int.unsigned i mod two_p 8) with (wrap r8u (Int.signed i)).
  - apply forward_cast_sound; [exact wf_r32 | unfold wf_irange; simpl; lia | apply signed_in_range | exact Ha].
  - pose proof (signed_unsigned_mod i) as M. change (2 ^ 32) with 4294967296 in M.
    assert (E8 : Int.signed i mod 256 = Int.unsigned i mod 256).
    { rewrite <- (Z.mod_mod_divide (Int.signed i) 4294967296 256) by (exists 16777216; reflexivity).
      rewrite <- (Z.mod_mod_divide (Int.unsigned i) 4294967296 256) by (exists 16777216; reflexivity).
      rewrite M. reflexivity. }
    unfold wrap; simpl. change (two_p 8) with 256. exact E8.
Qed.

(** ========================================================================= *)
(** Section 3: Simple_memory against Mem.mem                                  *)
(** ========================================================================= *)

(** The concrete memory seen by [Simple_memory]: the 32-bit integer stored
    at offset 0 of the block of each variable. *)
Definition cm_of (m : mem) (blk : Z -> block) : cmem :=
  fun b => match Mem.load Mint32 m (blk b) 0 with Some (Vint i) => Some (Int.signed i) | _ => None end.

Definition blk_injective (blk : Z -> block) : Prop := forall b1 b2, blk b1 = blk b2 -> b1 = b2.

Theorem bridge_store_write_rel : forall e blk m m' b0 i size typ,
  blk_injective blk -> Mem.store Mint32 m (blk b0) 0 (Vint i) = Some m' ->
  write_rel e b0 0 size typ (Int.signed i) (cm_of m blk) (cm_of m' blk).
Proof.
  intros e blk m m' b0 i size typ Inj S. split.
  - intros b' N. unfold cm_of. rewrite (Mem.load_store_other _ _ _ _ _ _ S).
    + reflexivity.
    + left. intros E. apply N. apply Inj. exact E.
  - intros _. unfold cm_of. rewrite (Mem.load_store_same _ _ _ _ _ _ S). reflexivity.
Qed.

Theorem bridge_load_read_rel : forall e blk m b0 i size typ,
  Mem.load Mint32 m (blk b0) 0 = Some (Vint i) ->
  read_rel e b0 0 size typ (Int.signed i) (cm_of m blk).
Proof. intros e blk m b0 i size typ L _. unfold cm_of. rewrite L. reflexivity. Qed.

Definition var_loc (b : Z) : sloc := mk_sloc (AMap [(b, Some [0])]) (Some 32).

Lemma var_loc_contains : forall b, loc_contains (var_loc b) b 0.
Proof. intros b. unfold loc_contains, var_loc; simpl. exists (Some [0]). split; [left; reflexivity | left; reflexivity]. Qed.

Theorem bridge_sign_store : forall e blk m m' st b0 i s typ,
  blk_injective blk -> gamma_sm gamma st (cm_of m blk) -> gamma s (Int.signed i) ->
  Mem.store Mint32 m (blk b0) 0 (Vint i) = Some m' ->
  gamma_sm gamma (sign_add e (var_loc b0) typ s st) (cm_of m' blk).
Proof.
  intros e blk m m' st b0 i s typ Inj G Gs S.
  apply (sign_add_sound e (var_loc b0) typ s st (cm_of m blk) (cm_of m' blk) b0 0 (Int.signed i) G
           (var_loc_contains b0) Gs).
  apply bridge_store_write_rel; assumption.
Qed.

Theorem bridge_sign_load : forall e blk m st b0 i typ,
  gamma_sm gamma st (cm_of m blk) -> Mem.load Mint32 m (blk b0) 0 = Some (Vint i) ->
  gamma (sign_find e (var_loc b0) typ st) (Int.signed i).
Proof.
  intros e blk m st b0 i typ G L.
  apply (sign_find_sound e (var_loc b0) typ st (cm_of m blk) b0 0 (Int.signed i) G (var_loc_contains b0)).
  apply bridge_load_read_rel. exact L.
Qed.

Theorem bridge_sign_free : forall blk m m' st b0 lo hi,
  blk_injective blk -> gamma_sm gamma st (cm_of m blk) -> Mem.free m (blk b0) lo hi = Some m' ->
  gamma_sm gamma (sd_leave_scope [b0] st) (cm_of m' blk).
Proof.
  intros blk m m' st b0 lo hi Inj G F. apply (sd_leave_scope_sound sign gamma [b0] st (cm_of m blk)); [exact G |].
  intros b N. unfold cm_of. rewrite (Mem.load_free _ _ _ _ _ F).
  - reflexivity.
  - left. intros E. apply N. left. symmetry. apply Inj. exact E.
Qed.

(** Clight helpers on [int] variables. *)
Lemma eval_lvalue_local_var : forall (ge : genv) e le m x ty l b ofs bf,
  e ! x = Some (l, ty) -> eval_lvalue ge e le m (Evar x ty) b ofs bf ->
  b = l /\ ofs = Ptrofs.zero /\ bf = Full.
Proof. intros ge e le m x ty l b ofs bf E H. inversion H; subst; repeat split; congruence. Qed.

Lemma assign_loc_tint : forall ce m b ofs v m',
  assign_loc ce tint m b ofs Full v m' -> Mem.storev Mint32 m (Vptr b ofs) v = Some m'.
Proof.
  intros ce m b ofs v m' H. inversion H; subst.
  - simpl in H0. inversion H0; subst. exact H1.
  - simpl in H0. discriminate.
Qed.

Lemma deref_loc_tint : forall m b ofs v, deref_loc tint m b ofs Full v -> Mem.loadv Mint32 m (Vptr b ofs) = Some v.
Proof.
  intros m b ofs v H. inversion H; subst.
  - simpl in H0. inversion H0; subst. exact H1.
  - simpl in H0. discriminate.
  - simpl in H0. discriminate.
Qed.

Lemma sem_cast_tint_tint : forall v m, sem_cast v tint tint m = match v with Vint i => Some (Vint i) | _ => None end.
Proof. intros [] m; reflexivity. Qed.

Lemma eval_const_int : forall (ge : genv) e le m n v, eval_expr ge e le m (Econst_int n tint) v -> v = Vint n.
Proof.
  intros ge e le m n v H. inversion H; subst; [reflexivity |].
  match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
Qed.

(** A Clight assignment [x = n;] of an [int] constant to a local variable
    ([ClightBigstep.exec_Sassign]) keeps the sign memory sound once the
    sign of [n] is stored for [x]. *)
Theorem bridge_sign_exec_assign_const : forall fe (ge : genv) e le m m' le' x bx n st blk env typ,
  blk_injective blk -> e ! x = Some (blk bx, tint) ->
  gamma_sm gamma st (cm_of m blk) ->
  exec_stmt fe ge e le m (Sassign (Evar x tint) (Econst_int n tint)) E0 le' m' Out_normal ->
  gamma_sm gamma (sign_add env (var_loc bx) typ (inject_int (Int.signed n)) st) (cm_of m' blk).
Proof.
  intros fe ge e le m m' le' x bx n st blk env typ Inj Ex G H.
  inversion H; subst.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    destruct (eval_lvalue_local_var _ _ _ _ _ _ _ _ _ _ Ex Hl) as [-> [-> ->]] end.
  match goal with He : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => apply eval_const_int in He; subst end.
  match goal with Hc : sem_cast _ _ _ _ = Some _ |- _ => simpl typeof in Hc; rewrite sem_cast_tint_tint in Hc; inversion Hc; subst end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => simpl typeof in Ha; apply assign_loc_tint in Ha; simpl in Ha end.
  apply (bridge_sign_store env blk m m' st bx n _ typ Inj G (inject_int_sound _)). assumption.
Qed.

(** ========================================================================= *)
(** Section 4: Inout_domain against ClightBigstep                            *)
(** ========================================================================= *)


(** ========================================================================= *)
(** Section 4: Inout_domain against ClightBigstep                            *)
(** ========================================================================= *)

Lemma exec_assign_store : forall fe (ge : genv) e le m m' le' x bx a out t,
  e ! x = Some (bx, tint) -> typeof a = tint ->
  exec_stmt fe ge e le m (Sassign (Evar x tint) a) t le' m' out ->
  exists i, eval_expr ge e le m a (Vint i) /\ Mem.store Mint32 m bx 0 (Vint i) = Some m'.
Proof.
  intros fe ge e le m m' le' x bx a out t Ex Ta H. inversion H; subst.
  match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
    destruct (eval_lvalue_local_var _ _ _ _ _ _ _ _ _ _ Ex Hl) as [-> [-> ->]] end.
  match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => simpl typeof in Ha; apply assign_loc_tint in Ha; simpl in Ha end.
  match goal with Hc : sem_cast ?v2 _ _ _ = Some _ |- _ =>
    rewrite Ta in Hc; simpl typeof in Hc; rewrite sem_cast_tint_tint in Hc; destruct v2; try discriminate;
    inversion Hc; subst end.
  eexists. split; eassumption.
Qed.

(** Over-approximated outputs: an assignment [x = a;] to a local [int]
    leaves every other block unchanged. *)
Theorem bridge_inout_assign_frame : forall fe (ge : genv) e le m m' le' x bx a,
  e ! x = Some (bx, tint) -> typeof a = tint ->
  exec_stmt fe ge e le m (Sassign (Evar x tint) a) E0 le' m' Out_normal ->
  Mem.unchanged_on (fun b _ => b <> bx) m m'.
Proof.
  intros fe ge e le m m' le' x bx a Ex Ta H.
  destruct (exec_assign_store fe ge e le m m' le' x bx a Out_normal E0 Ex Ta H) as [i [_ S]].
  eapply Mem.store_unchanged_on; [exact S |]. intros k _ N. apply N. reflexivity.
Qed.

(** The zone view of the frame: with [bid] mapping blocks to bases, every
    byte outside the output zone [z_inject (bid bx) IItvTop] is unchanged. *)
Theorem bridge_inout_assign_outputs : forall fe (ge : genv) e le m m' le' x bx a (bid : block -> Z),
  e ! x = Some (bx, tint) -> typeof a = tint ->
  exec_stmt fe ge e le m (Sassign (Evar x tint) a) E0 le' m' Out_normal ->
  Mem.unchanged_on (fun b _ => forall p, ~ gamma_zone (z_inject (bid bx) IItvTop) (bid b) p) m m'.
Proof.
  intros fe ge e le m m' le' x bx a bid Ex Ta H.
  apply (Mem.unchanged_on_implies (fun b _ => b <> bx)).
  - exact (bridge_inout_assign_frame fe ge e le m m' le' x bx a Ex Ta H).
  - intros b ofs P _ E. subst. apply (P 0). apply z_inject_iff. split; [reflexivity | exact I].
Qed.

(** Sure output: after [x = a;], [x] holds the assigned value. *)
Theorem bridge_inout_assign_sure_output : forall fe (ge : genv) e le m m' le' x bx a,
  e ! x = Some (bx, tint) -> typeof a = tint ->
  exec_stmt fe ge e le m (Sassign (Evar x tint) a) E0 le' m' Out_normal ->
  exists i, eval_expr ge e le m a (Vint i) /\ Mem.load Mint32 m' bx 0 = Some (Vint i).
Proof.
  intros fe ge e le m m' le' x bx a Ex Ta H.
  destruct (exec_assign_store fe ge e le m m' le' x bx a Out_normal E0 Ex Ta H) as [i [Ev S]].
  exists i. split; [exact Ev |]. rewrite (Mem.load_store_same _ _ _ _ _ _ S). reflexivity.
Qed.

(** Over-approximated inputs: pure [int] expressions read only the
    variables they mention. *)
Inductive pure_expr (e : Clight.env) (vars : list block) : expr -> Prop :=
| pure_const : forall n, pure_expr e vars (Econst_int n tint)
| pure_temp : forall id, pure_expr e vars (Etempvar id tint)
| pure_var : forall id b, e ! id = Some (b, tint) -> In b vars -> pure_expr e vars (Evar id tint)
| pure_unop : forall op a, pure_expr e vars a -> pure_expr e vars (Eunop op a tint)
| pure_binop : forall op a1 a2, pure_expr e vars a1 -> pure_expr e vars a2 ->
    pure_expr e vars (Ebinop op a1 a2 tint).

Definition agree_vars (vars : list block) (m1 m2 : mem) : Prop :=
  forall b, In b vars -> Mem.load Mint32 m1 b 0 = Mem.load Mint32 m2 b 0.

Lemma pure_expr_type : forall e vars a, pure_expr e vars a -> typeof a = tint.
Proof. intros e vars a H. destruct H; reflexivity. Qed.

Lemma sem_unary_tint_mem : forall op v m1 m2,
  sem_unary_operation op v tint m1 = sem_unary_operation op v tint m2.
Proof. intros op v m1 m2. destruct op; reflexivity. Qed.

Lemma sem_binary_tint_mem : forall ce op v1 v2 m1 m2,
  sem_binary_operation ce op v1 tint v2 tint m1 = sem_binary_operation ce op v1 tint v2 tint m2.
Proof. intros ce op v1 v2 m1 m2. destruct op; reflexivity. Qed.

Theorem bridge_eval_expr_reads : forall (ge : genv) e le vars a,
  pure_expr e vars a -> forall m1 m2 v,
  agree_vars vars m1 m2 -> eval_expr ge e le m1 a v -> eval_expr ge e le m2 a v.
Proof.
  intros ge e le vars a P. induction P as [n | id | id b Eb Ib | op a P IH | op a1 a2 P1 IH1 P2 IH2];
    intros m1 m2 v A H.
  - apply eval_const_int in H. subst. constructor.
  - inversion H; subst; [constructor; assumption |].
    match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  - inversion H; subst.
    match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _ |- _ =>
      destruct (eval_lvalue_local_var _ _ _ _ _ _ _ _ _ _ Eb Hl) as [-> [-> ->]] end.
    match goal with Hd : deref_loc _ _ _ _ _ _ |- _ => apply deref_loc_tint in Hd; simpl in Hd end.
    eapply eval_Elvalue.
    + apply eval_Evar_local. exact Eb.
    + eapply deref_loc_value; [reflexivity |]. simpl. change (Ptrofs.unsigned Ptrofs.zero) with 0 in *. rewrite <- (A b Ib). assumption.
  - inversion H; subst.
    + eapply eval_Eunop; [eapply IH; eassumption |].
      rewrite (pure_expr_type _ _ _ P) in *. rewrite (sem_unary_tint_mem op v1 m2 m1). assumption.
    + match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  - inversion H; subst.
    + eapply eval_Ebinop; [eapply IH1; eassumption | eapply IH2; eassumption |].
      rewrite (pure_expr_type _ _ _ P1), (pure_expr_type _ _ _ P2) in *.
      rewrite (sem_binary_tint_mem ge op v1 v2 m2 m1). assumption.
    + match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
Qed.

(** Call arguments: the caller reads the variables of the arguments
    ([eval_exprlist] at [exec_Scall]); the fixed [finalize_call] records
    them as inputs. *)
Theorem bridge_eval_exprlist_reads : forall (ge : genv) e le vars al tyargs m1 m2 vargs,
  Forall (pure_expr e vars) al -> Forall (fun ty => ty = tint) tyargs ->
  agree_vars vars m1 m2 -> eval_exprlist ge e le m1 al tyargs vargs -> eval_exprlist ge e le m2 al tyargs vargs.
Proof.
  intros ge e le vars al tyargs m1 m2 vargs Pa Pt A H. induction H; [constructor |].
  inversion Pa; subst. inversion Pt; subst.
  econstructor.
  - eapply bridge_eval_expr_reads; eassumption.
  - match goal with Hp : pure_expr _ _ ?x |- sem_cast _ (typeof ?x) _ _ = _ => rewrite (pure_expr_type _ _ _ Hp) in * end.
    rewrite sem_cast_tint_tint in *. assumption.
  - apply IHeval_exprlist; assumption.
Qed.

(** Statements of the assignment/sequence/conditional/loop fragment write
    only their declared output blocks: every other block is unchanged
    (soundness of the over-approximated outputs over [exec_stmt]). *)
Inductive frag_stmt (e : Clight.env) (W : list block) : statement -> Prop :=
| fs_skip : frag_stmt e W Sskip
| fs_set : forall id a, frag_stmt e W (Sset id a)
| fs_assign : forall x b a, e ! x = Some (b, tint) -> In b W -> typeof a = tint ->
    frag_stmt e W (Sassign (Evar x tint) a)
| fs_seq : forall s1 s2, frag_stmt e W s1 -> frag_stmt e W s2 -> frag_stmt e W (Ssequence s1 s2)
| fs_if : forall a s1 s2, frag_stmt e W s1 -> frag_stmt e W s2 -> frag_stmt e W (Sifthenelse a s1 s2)
| fs_loop : forall s1 s2, frag_stmt e W s1 -> frag_stmt e W s2 -> frag_stmt e W (Sloop s1 s2)
| fs_break : frag_stmt e W Sbreak
| fs_continue : frag_stmt e W Scontinue
| fs_return : forall oa, frag_stmt e W (Sreturn oa).

Theorem bridge_exec_stmt_frame : forall fe (ge : genv) e W le m s t le' m' out,
  exec_stmt fe ge e le m s t le' m' out -> frag_stmt e W s ->
  Mem.unchanged_on (fun b _ => ~ In b W) m m'.
Proof.
  intros fe ge e W le m s t le' m' out H. induction H; intros F; inversion F; subst;
    try apply Mem.unchanged_on_refl.
  - match goal with Hl : eval_lvalue _ _ _ _ (Evar _ _) _ _ _, Ex : _ ! _ = Some (_, tint) |- _ =>
      destruct (eval_lvalue_local_var _ _ _ _ _ _ _ _ _ _ Ex Hl) as [-> [-> ->]] end.
    match goal with Ha : assign_loc _ _ _ _ _ _ _ _ |- _ => simpl typeof in Ha; apply assign_loc_tint in Ha; unfold Mem.storev in Ha end.
    match goal with Ha : (if ?c then _ else _) = Some _ |- _ => destruct c; [| discriminate] end.
    eapply Mem.store_unchanged_on; [eassumption |]. intros k _ N. apply N. assumption.
  - eapply Mem.unchanged_on_trans; [apply IHexec_stmt1 | apply IHexec_stmt2]; assumption.
  - apply IHexec_stmt. assumption.
  - apply IHexec_stmt. destruct b; assumption.
  - apply IHexec_stmt. assumption.
  - eapply Mem.unchanged_on_trans; [apply IHexec_stmt1 | apply IHexec_stmt2]; assumption.
  - eapply Mem.unchanged_on_trans; [apply IHexec_stmt1; assumption |].
    eapply Mem.unchanged_on_trans; [apply IHexec_stmt2; assumption | apply IHexec_stmt3; assumption].
Qed.

(** Link with the abstract over-approximation: when the output zone of the
    domain covers the bases of the written blocks, every block outside the
    zone is unchanged by the statement. *)
Theorem bridge_exec_stmt_outputs : forall fe (ge : genv) e W le m s t le' m' out (bid : block -> Z) z,
  exec_stmt fe ge e le m s t le' m' out -> frag_stmt e W s ->
  (forall b, In b W -> forall p, gamma_zone z (bid b) p) ->
  Mem.unchanged_on (fun b _ => forall p, ~ gamma_zone z (bid b) p) m m'.
Proof.
  intros fe ge e W le m s t le' m' out bid z H F C.
  apply (Mem.unchanged_on_implies (fun b _ => ~ In b W)).
  - exact (bridge_exec_stmt_frame fe ge e W le m s t le' m' out H F).
  - intros b ofs P _ I. exact (P 0 (C b I 0)).
Qed.
