(** * CertifiedEvaFloatCast: Bridge soundness lemmas connecting
      `CertifiedEvaDomain` (`abs_eval_cast`, `abs_eval_int_binop`) and
      `CertifiedEvaFloat` (`f64_fin_*`, `f32_fin_*`) against CompCert 3.18
      `Cop.sem_cast` and `Cop.sem_binary_operation`. *)

From Stdlib Require Import ZArith Reals Lia Lra Bool List.
From compcert.lib Require Import Integers Floats Coqlib.
From compcert.common Require Import Values.
From compcert.cfrontend Require Import Ctypes Cop.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding
  CertifiedEvaFloat CertifiedEvaDomain.

Import ListNotations.
Open Scope Z_scope.

Local Lemma int_sign_ext_exact_fc : forall n x,
  0 < n < Int.zwordsize ->
  -(2 ^ (n - 1)) <= Int.signed x < 2 ^ (n - 1) ->
  Int.signed (Int.sign_ext n x) = Int.signed x.
Proof.
  intros n x Hn [Hlo Hhi].
  assert (Hre : Int.sign_ext n x = x).
  { apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_sign_ext by exact Hi.
    destruct (zlt i n); [reflexivity |].
    rewrite <- (Int.repr_signed x).
    rewrite !Int.testbit_repr by (change Int.zwordsize with 32 in *; lia).
    destruct (Z_le_gt_dec 0 (Int.signed x)).
    - assert (Hz : forall k, n - 1 <= k -> Z.testbit (Int.signed x) k = false).
      { intros k Hk. destruct (Z.eq_dec (Int.signed x) 0) as [->|Hnz].
        - apply Z.bits_0.
        - apply Z.bits_above_log2; [lia |].
          apply Z.lt_le_trans with (m := n - 1); [apply Z.log2_lt_pow2; lia | exact Hk]. }
      rewrite !Hz by lia. reflexivity.
    - assert (Hm : forall k, n - 1 <= k -> Z.testbit (Int.signed x) k = true).
      { intros k Hk.
        destruct (Z.eq_dec (Int.signed x) (-1)) as [->|Hne].
        - apply Z.bits_m1. lia.
        - apply Z.bits_above_log2_neg; [lia |].
          apply Z.lt_le_trans with (m := n - 1); [apply Z.log2_lt_pow2; lia | exact Hk]. }
      rewrite !Hm by lia. reflexivity. }
  rewrite Hre. reflexivity.
Qed.

Local Lemma int_zero_ext_small_fc : forall n x,
  0 <= n < Int.zwordsize ->
  Int.unsigned x < 2 ^ n ->
  Int.unsigned (Int.zero_ext n x) = Int.unsigned x.
Proof.
  intros n x Hn Hlt.
  assert (Heq : Int.zero_ext n x = x).
  { apply Int.same_bits_eq. intros i Hi.
    rewrite Int.bits_zero_ext by lia.
    destruct (zlt i n); [reflexivity |].
    symmetry.
    pose proof (Int.unsigned_range x) as [Hx0 _].
    rewrite <- (Int.repr_unsigned x), Int.testbit_repr by exact Hi.
    destruct (Z.eq_dec (Int.unsigned x) 0) as [->|Hnz].
    - apply Z.bits_0.
    - apply Z.bits_above_log2; [exact Hx0 |].
      apply Z.lt_le_trans with (m := n); [apply Z.log2_lt_pow2; lia | lia]. }
  rewrite Heq. reflexivity.
Qed.

Local Lemma int_zero_ext_range_fc : forall n x,
  0 <= n < Int.zwordsize ->
  0 <= Int.unsigned (Int.zero_ext n x) < 2 ^ n.
Proof.
  intros n x Hn.
  pose proof (Int.unsigned_range (Int.zero_ext n x)) as [H0 _].
  split; [exact H0 |].
  rewrite Int.zero_ext_mod by lia.
  rewrite two_p_equiv by lia.
  apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

Local Lemma cast_int_int_bounds_s : forall sz (n : int) ilo ihi dmin dmax,
  (sz = BI8 /\ dmin = i8_min /\ dmax = i8_max) \/
  (sz = BI16 /\ dmin = i16_min /\ dmax = i16_max) \/
  (sz = BI32 /\ dmin = i32_min /\ dmax = i32_max) ->
  ilo <= Int.signed n <= ihi ->
  if Z.leb dmin ilo && Z.leb ihi dmax then
    ilo <= Int.signed (Cop.cast_int_int (to_intsize sz) Signed n) <= ihi
  else
    dmin <= Int.signed (Cop.cast_int_int (to_intsize sz) Signed n) <= dmax.
Proof.
  intros sz n ilo ihi dmin dmax Hsz Hn.
  destruct Hsz as [[-> [-> ->]] | [[-> [-> ->]] | [-> [-> ->]]]]; simpl.
  - destruct (Z.leb i8_min ilo && Z.leb ihi i8_max) eqn:Ef.
    + apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
      rewrite int_sign_ext_exact_fc by (unfold i8_min, i8_max in *; change Int.zwordsize with 32; change (2 ^ (8 - 1)) with 128; lia). exact Hn.
    + pose proof (Int.sign_ext_range 8 n ltac:(change Int.zwordsize with 32; lia)) as [H1 H2].
      rewrite two_p_equiv in H1, H2 by lia. change (2 ^ (8 - 1)) with 128 in H1, H2. unfold i8_min, i8_max; lia.
  - destruct (Z.leb i16_min ilo && Z.leb ihi i16_max) eqn:Ef.
    + apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
      rewrite int_sign_ext_exact_fc by (unfold i16_min, i16_max in *; change Int.zwordsize with 32; change (2 ^ (16 - 1)) with 32768; lia). exact Hn.
    + pose proof (Int.sign_ext_range 16 n ltac:(change Int.zwordsize with 32; lia)) as [H1 H2].
      rewrite two_p_equiv in H1, H2 by lia. change (2 ^ (16 - 1)) with 32768 in H1, H2. unfold i16_min, i16_max; lia.
  - destruct (Z.leb i32_min ilo && Z.leb ihi i32_max) eqn:Ef; [exact Hn |].
    pose proof (Int.signed_range n) as [H1 H2].
    unfold i32_min, i32_max; change Int.min_signed with (-2147483648) in H1; change Int.max_signed with 2147483647 in H2; lia.
Qed.

Local Lemma cast_int_int_bounds_u : forall sz (n : int) ilo ihi dmax,
  (sz = BI8 /\ dmax = u8_max) \/
  (sz = BI16 /\ dmax = u16_max) \/
  (sz = BI32 /\ dmax = u32_max) ->
  ilo <= Int.unsigned n <= ihi ->
  if Z.leb 0 ilo && Z.leb ihi dmax then
    ilo <= Int.unsigned (Cop.cast_int_int (to_intsize sz) Unsigned n) <= ihi
  else
    0 <= Int.unsigned (Cop.cast_int_int (to_intsize sz) Unsigned n) <= dmax.
Proof.
  intros sz n ilo ihi dmax Hsz Hn.
  destruct Hsz as [[-> ->] | [[-> ->] | [-> ->]]]; simpl.
  - destruct (Z.leb 0 ilo && Z.leb ihi u8_max) eqn:Ef.
    + apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
      rewrite int_zero_ext_small_fc by (unfold u8_max in *; change Int.zwordsize with 32; change (2 ^ 8) with 256; lia). exact Hn.
    + pose proof (int_zero_ext_range_fc 8 n ltac:(change Int.zwordsize with 32; lia)) as [H1 H2].
      unfold u8_max; change (2 ^ 8) with 256 in H2; lia.
  - destruct (Z.leb 0 ilo && Z.leb ihi u16_max) eqn:Ef.
    + apply andb_true_iff in Ef; destruct Ef as [E1 E2]; apply Z.leb_le in E1; apply Z.leb_le in E2.
      rewrite int_zero_ext_small_fc by (unfold u16_max in *; change Int.zwordsize with 32; change (2 ^ 16) with 65536; lia). exact Hn.
    + pose proof (int_zero_ext_range_fc 16 n ltac:(change Int.zwordsize with 32; lia)) as [H1 H2].
      unfold u16_max; change (2 ^ 16) with 65536 in H2; lia.
  - destruct (Z.leb 0 ilo && Z.leb ihi u32_max) eqn:Ef; [exact Hn |].
    pose proof (Int.unsigned_range n) as [H1 H2].
    unfold u32_max; change Int.modulus with 4294967296 in H2; lia.
Qed.

Theorem abs_eval_cast_f64_fin_sound : forall lo hi dst_ty f v' m mb bs,
  abs_cast_ub_free (BTfloat BF64 false) dst_ty (AVFloat64Fin lo hi) = true ->
  f64_in_bounds lo hi f ->
  Cop.sem_cast (Vfloat f) (to_ctype (BTfloat BF64 false)) (to_ctype dst_ty) m = Some v' ->
  gamma_val mb bs (abs_eval_cast (BTfloat BF64 false) dst_ty (AVFloat64Fin lo hi)) v'.
Proof.
  intros lo hi dst_ty f v' m mb bs Hub Hf Hcast.
  destruct dst_ty as [|dsz dsg dvol|dsg dvol|dfsz dvol| | | | |];
    try (cbn [abs_cast_ub_free abs_eval_cast abs_eval_float_to_int int_bounds_of_btype] in Hub; discriminate).
  - (* BTint *)
    destruct dvol; [destruct dsz, dsg; cbn [abs_cast_ub_free abs_eval_cast abs_eval_float_to_int int_bounds_of_btype] in Hub; discriminate |].
    destruct dsz; cbn [abs_cast_ub_free abs_eval_cast abs_eval_float_to_int int_bounds_of_btype] in Hub |- *;
      cbv zeta in Hub |- *;
      cbn [to_ctype to_floatsize to_intsize to_signedness to_attr] in Hcast;
      unfold Cop.sem_cast, Cop.classify_cast, Cop.cast_float_int, Cop.cast_single_int,
             Cop.cast_float_long, Cop.cast_single_long in Hcast; simpl in Hcast.
    + (* BI8 *)
      destruct dsg; simpl in Hcast.
      * destruct (f_fin_to_int_bounds lo hi i32_min i32_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
        destruct (f64_fin_to_int_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
        rewrite Hfn in Hcast; injection Hcast as <-.
        pose proof (cast_int_int_bounds_s BI8 n ilo ihi i8_min i8_max ltac:(left; auto) Hnb) as Hc.
        destruct (Z.leb i8_min ilo && Z.leb ihi i8_max); simpl in *; (eexists; split; [reflexivity | exact Hc]).
      * destruct (f_fin_to_int_bounds lo hi 0 u32_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
        destruct (f64_fin_to_intu_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
        rewrite Hfn in Hcast; injection Hcast as <-.
        pose proof (cast_int_int_bounds_u BI8 n ilo ihi u8_max ltac:(left; auto) Hnb) as Hc.
        destruct (Z.leb 0 ilo && Z.leb ihi u8_max); simpl in *; (eexists; split; [reflexivity | exact Hc]).
    + (* BI16 *)
      destruct dsg; simpl in Hcast.
      * destruct (f_fin_to_int_bounds lo hi i32_min i32_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
        destruct (f64_fin_to_int_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
        rewrite Hfn in Hcast; injection Hcast as <-.
        pose proof (cast_int_int_bounds_s BI16 n ilo ihi i16_min i16_max ltac:(right; left; auto) Hnb) as Hc.
        destruct (Z.leb i16_min ilo && Z.leb ihi i16_max); simpl in *; (eexists; split; [reflexivity | exact Hc]).
      * destruct (f_fin_to_int_bounds lo hi 0 u32_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
        destruct (f64_fin_to_intu_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
        rewrite Hfn in Hcast; injection Hcast as <-.
        pose proof (cast_int_int_bounds_u BI16 n ilo ihi u16_max ltac:(right; left; auto) Hnb) as Hc.
        destruct (Z.leb 0 ilo && Z.leb ihi u16_max); simpl in *; (eexists; split; [reflexivity | exact Hc]).
    + (* BI32 *)
      destruct dsg; simpl in Hcast.
      * destruct (f_fin_to_int_bounds lo hi i32_min i32_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
        destruct (f64_fin_to_int_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
        rewrite Hfn in Hcast; injection Hcast as <-.
        pose proof (cast_int_int_bounds_s BI32 n ilo ihi i32_min i32_max ltac:(right; right; auto) Hnb) as Hc.
        destruct (Z.leb i32_min ilo && Z.leb ihi i32_max); simpl in *; (eexists; split; [reflexivity | exact Hc]).
      * destruct (f_fin_to_int_bounds lo hi 0 u32_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
        destruct (f64_fin_to_intu_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
        rewrite Hfn in Hcast; injection Hcast as <-.
        pose proof (cast_int_int_bounds_u BI32 n ilo ihi u32_max ltac:(right; right; auto) Hnb) as Hc.
        destruct (Z.leb 0 ilo && Z.leb ihi u32_max); simpl in *; (eexists; split; [reflexivity | exact Hc]).
    + (* BIBool *)
      destruct dsg; destruct (intsize_eq IBool IBool); try congruence;
        simpl in Hcast; injection Hcast as <-;
        (destruct (Float.cmp Ceq f Float.zero); simpl; [exists Int.zero | exists Int.one];
         (split; [reflexivity | change (Int.unsigned Int.zero) with 0; change (Int.unsigned Int.one) with 1; lia])).
  - (* BTlong *)
    destruct dvol; [destruct dsg; cbn [abs_cast_ub_free abs_eval_cast abs_eval_float_to_int int_bounds_of_btype] in Hub; discriminate |].
    cbn [abs_cast_ub_free abs_eval_cast abs_eval_float_to_int int_bounds_of_btype] in Hub |- *;
      cbv zeta in Hub |- *;
      cbn [to_ctype to_floatsize to_signedness to_attr] in Hcast;
      unfold Cop.sem_cast, Cop.classify_cast, Cop.cast_float_int, Cop.cast_single_int,
             Cop.cast_float_long, Cop.cast_single_long in Hcast; simpl in Hcast.
    destruct dsg; simpl in Hcast.
    + destruct (f_fin_to_int_bounds lo hi i64_min i64_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
      destruct (f64_fin_to_long_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
      rewrite Hfn in Hcast; injection Hcast as <-.
      destruct (Z.leb i64_min ilo && Z.leb ihi i64_max) eqn:Ef; simpl.
      * exists n. split; [reflexivity | exact Hnb].
      * exists n. split; [reflexivity | pose proof (Int64.signed_range n); unfold i64_min, i64_max; change Int64.min_signed with (-9223372036854775808) in H; change Int64.max_signed with 9223372036854775807 in H; lia].
    + destruct (f_fin_to_int_bounds lo hi 0 u64_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
      destruct (f64_fin_to_longu_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
      rewrite Hfn in Hcast; injection Hcast as <-.
      destruct (Z.leb 0 ilo && Z.leb ihi u64_max) eqn:Ef; simpl.
      * exists n. split; [reflexivity | exact Hnb].
      * exists n. split; [reflexivity | pose proof (Int64.unsigned_range n); unfold u64_max; change Int64.modulus with 18446744073709551616 in H; lia].
  - (* BTfloat *)
    destruct dfsz, dvol;
      try (cbn [abs_cast_ub_free abs_eval_cast abs_eval_float_to_int int_bounds_of_btype] in Hub; discriminate).
    + cbn [abs_eval_cast].
      cbn [to_ctype to_floatsize to_attr] in Hcast.
      unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-.
      destruct (f_fin_in_range f32_fin_max lo hi) eqn:Hrng; simpl.
      * exists (Float.to_single f). split; [reflexivity | apply f64_to_f32_fin_sound; assumption].
      * exists (Float.to_single f). reflexivity.
    + cbn [abs_eval_cast].
      cbn [to_ctype to_floatsize to_attr] in Hcast.
      unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-.
      exists f. split; [reflexivity | exact Hf].
Qed.

Theorem abs_eval_cast_f32_fin_sound : forall lo hi dst_ty f v' m mb bs,
  abs_cast_ub_free (BTfloat BF32 false) dst_ty (AVFloat32Fin lo hi) = true ->
  f32_in_bounds lo hi f ->
  Cop.sem_cast (Vsingle f) (to_ctype (BTfloat BF32 false)) (to_ctype dst_ty) m = Some v' ->
  gamma_val mb bs (abs_eval_cast (BTfloat BF32 false) dst_ty (AVFloat32Fin lo hi)) v'.
Proof.
  intros lo hi dst_ty f v' m mb bs Hub Hf Hcast.
  destruct dst_ty as [|dsz dsg dvol|dsg dvol|dfsz dvol| | | | |];
    try (cbn [abs_cast_ub_free abs_eval_cast abs_eval_float_to_int int_bounds_of_btype] in Hub; discriminate).
  - (* BTint *)
    destruct dvol; [destruct dsz, dsg; cbn [abs_cast_ub_free abs_eval_cast abs_eval_float_to_int int_bounds_of_btype] in Hub; discriminate |].
    destruct dsz; cbn [abs_cast_ub_free abs_eval_cast abs_eval_float_to_int int_bounds_of_btype] in Hub |- *;
      cbv zeta in Hub |- *;
      cbn [to_ctype to_floatsize to_intsize to_signedness to_attr] in Hcast;
      unfold Cop.sem_cast, Cop.classify_cast, Cop.cast_float_int, Cop.cast_single_int,
             Cop.cast_float_long, Cop.cast_single_long in Hcast; simpl in Hcast.
    + destruct dsg; simpl in Hcast.
      * destruct (f_fin_to_int_bounds lo hi i32_min i32_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
        destruct (f32_fin_to_int_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
        rewrite Hfn in Hcast; injection Hcast as <-.
        pose proof (cast_int_int_bounds_s BI8 n ilo ihi i8_min i8_max ltac:(left; auto) Hnb) as Hc.
        destruct (Z.leb i8_min ilo && Z.leb ihi i8_max); simpl in *; (eexists; split; [reflexivity | exact Hc]).
      * destruct (f_fin_to_int_bounds lo hi 0 u32_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
        destruct (f32_fin_to_intu_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
        rewrite Hfn in Hcast; injection Hcast as <-.
        pose proof (cast_int_int_bounds_u BI8 n ilo ihi u8_max ltac:(left; auto) Hnb) as Hc.
        destruct (Z.leb 0 ilo && Z.leb ihi u8_max); simpl in *; (eexists; split; [reflexivity | exact Hc]).
    + destruct dsg; simpl in Hcast.
      * destruct (f_fin_to_int_bounds lo hi i32_min i32_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
        destruct (f32_fin_to_int_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
        rewrite Hfn in Hcast; injection Hcast as <-.
        pose proof (cast_int_int_bounds_s BI16 n ilo ihi i16_min i16_max ltac:(right; left; auto) Hnb) as Hc.
        destruct (Z.leb i16_min ilo && Z.leb ihi i16_max); simpl in *; (eexists; split; [reflexivity | exact Hc]).
      * destruct (f_fin_to_int_bounds lo hi 0 u32_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
        destruct (f32_fin_to_intu_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
        rewrite Hfn in Hcast; injection Hcast as <-.
        pose proof (cast_int_int_bounds_u BI16 n ilo ihi u16_max ltac:(right; left; auto) Hnb) as Hc.
        destruct (Z.leb 0 ilo && Z.leb ihi u16_max); simpl in *; (eexists; split; [reflexivity | exact Hc]).
    + destruct dsg; simpl in Hcast.
      * destruct (f_fin_to_int_bounds lo hi i32_min i32_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
        destruct (f32_fin_to_int_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
        rewrite Hfn in Hcast; injection Hcast as <-.
        pose proof (cast_int_int_bounds_s BI32 n ilo ihi i32_min i32_max ltac:(right; right; auto) Hnb) as Hc.
        destruct (Z.leb i32_min ilo && Z.leb ihi i32_max); simpl in *; (eexists; split; [reflexivity | exact Hc]).
      * destruct (f_fin_to_int_bounds lo hi 0 u32_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
        destruct (f32_fin_to_intu_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
        rewrite Hfn in Hcast; injection Hcast as <-.
        pose proof (cast_int_int_bounds_u BI32 n ilo ihi u32_max ltac:(right; right; auto) Hnb) as Hc.
        destruct (Z.leb 0 ilo && Z.leb ihi u32_max); simpl in *; (eexists; split; [reflexivity | exact Hc]).
    + destruct dsg; destruct (intsize_eq IBool IBool); try congruence;
        simpl in Hcast; injection Hcast as <-;
        (destruct (Float32.cmp Ceq f Float32.zero); simpl; [exists Int.zero | exists Int.one];
         (split; [reflexivity | change (Int.unsigned Int.zero) with 0; change (Int.unsigned Int.one) with 1; lia])).
  - (* BTlong *)
    destruct dvol; [destruct dsg; cbn [abs_cast_ub_free abs_eval_cast abs_eval_float_to_int int_bounds_of_btype] in Hub; discriminate |].
    cbn [abs_cast_ub_free abs_eval_cast abs_eval_float_to_int int_bounds_of_btype] in Hub |- *;
      cbv zeta in Hub |- *;
      cbn [to_ctype to_floatsize to_signedness to_attr] in Hcast;
      unfold Cop.sem_cast, Cop.classify_cast, Cop.cast_float_int, Cop.cast_single_int,
             Cop.cast_float_long, Cop.cast_single_long in Hcast; simpl in Hcast.
    destruct dsg; simpl in Hcast.
    + destruct (f_fin_to_int_bounds lo hi i64_min i64_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
      destruct (f32_fin_to_long_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
      rewrite Hfn in Hcast; injection Hcast as <-.
      destruct (Z.leb i64_min ilo && Z.leb ihi i64_max) eqn:Ef; simpl.
      * exists n. split; [reflexivity | exact Hnb].
      * exists n. split; [reflexivity | pose proof (Int64.signed_range n); unfold i64_min, i64_max; change Int64.min_signed with (-9223372036854775808) in H; change Int64.max_signed with 9223372036854775807 in H; lia].
    + destruct (f_fin_to_int_bounds lo hi 0 u64_max) as [[ilo ihi]|] eqn:Htb; [|discriminate].
      destruct (f32_fin_to_longu_sound lo hi ilo ihi f Hf Htb) as [n [Hfn Hnb]].
      rewrite Hfn in Hcast; injection Hcast as <-.
      destruct (Z.leb 0 ilo && Z.leb ihi u64_max) eqn:Ef; simpl.
      * exists n. split; [reflexivity | exact Hnb].
      * exists n. split; [reflexivity | pose proof (Int64.unsigned_range n); unfold u64_max; change Int64.modulus with 18446744073709551616 in H; lia].
  - (* BTfloat *)
    destruct dfsz, dvol;
      try (cbn [abs_cast_ub_free abs_eval_cast abs_eval_float_to_int int_bounds_of_btype] in Hub; discriminate).
    + cbn [abs_eval_cast].
      cbn [to_ctype to_floatsize to_attr] in Hcast.
      unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-.
      exists f. split; [reflexivity | exact Hf].
    + cbn [abs_eval_cast].
      cbn [to_ctype to_floatsize to_attr] in Hcast.
      unfold Cop.sem_cast, Cop.classify_cast in Hcast; simpl in Hcast; injection Hcast as <-.
      destruct (f_fin_in_range f64_fin_max lo hi) eqn:Hrng; simpl.
      * exists (Float.of_single f). split; [reflexivity | apply f32_to_f64_fin_sound; assumption].
      * exists (Float.of_single f). reflexivity.
Qed.

Lemma gamma_int_to_f64_sound : forall mb bs z lo hi,
  lo <= z <= hi ->
  gamma_val mb bs
    (match int_to_f_fin_bounds f64_fin_max lo hi with
     | Some (flo, fhi) => AVFloat64Fin flo fhi
     | None => AVFloat64
     end)
    (Vfloat (IEEE754_extra.BofZ 53 1024 eq_refl eq_refl z)).
Proof.
  intros mb bs z lo hi Hz.
  destruct (int_to_f_fin_bounds f64_fin_max lo hi) as [[flo fhi]|] eqn:Htb; simpl.
  - eexists; split; [reflexivity | eapply bofz_f64_fin_sound; eassumption].
  - eexists; reflexivity.
Qed.

Lemma gamma_int_to_f32_sound : forall mb bs z lo hi,
  lo <= z <= hi ->
  gamma_val mb bs
    (match int_to_f_fin_bounds f32_fin_max lo hi with
     | Some (flo, fhi) => AVFloat32Fin flo fhi
     | None => AVFloat32
     end)
    (Vsingle (IEEE754_extra.BofZ 24 128 eq_refl eq_refl z)).
Proof.
  intros mb bs z lo hi Hz.
  destruct (int_to_f_fin_bounds f32_fin_max lo hi) as [[flo fhi]|] eqn:Htb; simpl.
  - eexists; split; [reflexivity | eapply bofz_f32_fin_sound; eassumption].
  - eexists; reflexivity.
Qed.
