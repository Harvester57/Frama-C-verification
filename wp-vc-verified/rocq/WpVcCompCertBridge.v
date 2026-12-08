(** * WpVcCompCertBridge: the WP model against upstream CompCert 3.18

    Direct imports of [coq-compcert.3.18] ([Integers], [Values], [Ctypes],
    [Cop], [Clight], [ClightBigstep]); no mirror.
    - Section 1: the integer operators of [WpVcTypes.binop_sem] (C99
      truncated [/] and [%]) are CompCert's [Int.divs] / [Int.mods] and
      [Cop.sem_div] / [Cop.sem_mod] wherever C defines them.
    - Section 2: the [wrap] of the sequent logic ([TacOverflow]'s modular
      reduction) is CompCert's [Int.repr] / [Int.signed] (32-bit) and
      [Int.sign_ext 8] / [Int.zero_ext 8] (8-bit); the concrete witnesses
      of issues #229 (Lower range) and #230 (truncated division) evaluated
      by CompCert.
    - Section 3: [ClightBigstep.exec_stmt] worked examples: a loop body that
      writes a location outside a behavior-guarded [loop assigns] clause
      (issue #219), and a [switch] whose case value is reduced by
      [Int64.repr] before selection (issue #221). *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Integers Coqlib Maps Zbits.
From compcert.common Require Import Values Memory AST Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From WpVcVerified Require Import WpVcTypes WpConditions.

Import ListNotations.
Open Scope Z_scope.

Local Definition tint : type := Tint I32 Signed noattr.

(* ========================================================================= *)
(* Section 1: truncated division -> Int.divs / Int.mods / Cop                 *)
(* ========================================================================= *)

Definition in_int (z : Z) : Prop := Int.min_signed <= z <= Int.max_signed.

Lemma quot_in_int : forall a b, in_int a -> in_int b -> b <> 0 ->
  ~ (a = Int.min_signed /\ b = -1) -> in_int (Z.quot a b).
Proof.
  unfold in_int; intros a b Ha Hb Hb0 Hn.
  change Int.min_signed with (-2147483648) in *; change Int.max_signed with 2147483647 in *.
  assert (Hq : Z.abs (Z.quot a b) = Z.abs a / Z.abs b)
    by (rewrite <- Z.quot_abs by lia; apply Z.quot_div_nonneg; lia).
  assert (Hle : Z.abs a / Z.abs b <= Z.abs a)
    by (apply Z.div_le_upper_bound; [lia | nia]).
  destruct (Z.eq_dec a (-2147483648)) as [->|Ha'].
  - destruct (Z.eq_dec b 1) as [->|Hb1]; [rewrite Z.quot_1_r; lia|].
    assert (b <> -1) by tauto.
    assert (Z.abs (-2147483648) / Z.abs b <= 1073741824)
      by (apply Z.div_le_upper_bound; [lia | nia]).
    lia.
  - lia.
Qed.

Theorem bridge_divs : forall a b, in_int a -> in_int b -> b <> 0 ->
  ~ (a = Int.min_signed /\ b = -1) ->
  Int.divs (Int.repr a) (Int.repr b) = Int.repr (binop_sem ODiv a b) /\
  Int.signed (Int.repr (binop_sem ODiv a b)) = binop_sem ODiv a b.
Proof.
  intros a b Ha Hb Hb0 Hn. unfold Int.divs. rewrite !Int.signed_repr by assumption.
  split; [reflexivity|]. apply Int.signed_repr, quot_in_int; assumption.
Qed.

Theorem bridge_mods : forall a b, in_int a -> in_int b -> b <> 0 ->
  Int.mods (Int.repr a) (Int.repr b) = Int.repr (binop_sem OMod a b).
Proof. intros a b Ha Hb Hb0. unfold Int.mods. rewrite !Int.signed_repr by assumption. reflexivity. Qed.

Lemma sem_cast_int32 : forall i m, sem_cast (Vint i) tint tint m = Some (Vint i).
Proof. intros; reflexivity. Qed.

Lemma repr_eq_int32 : forall a b, in_int a -> in_int b -> Int.eq (Int.repr a) (Int.repr b) = Z.eqb a b.
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|Hne]; [apply Int.eq_true|].
  apply Int.eq_false. intro E. apply Hne.
  rewrite <- (Int.signed_repr a Ha), <- (Int.signed_repr b Hb), E. reflexivity.
Qed.

Lemma int_consts : in_int Int.min_signed /\ in_int (-1) /\ in_int 0.
Proof. unfold in_int; cbv; repeat split; discriminate. Qed.

(** C's [/] on [int], where defined, is the model's [ODiv]. *)
Theorem bridge_sem_div : forall a b cm, in_int a -> in_int b -> b <> 0 ->
  ~ (a = Int.min_signed /\ b = -1) ->
  Cop.sem_div (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint cm =
  Some (Vint (Int.repr (binop_sem ODiv a b))).
Proof.
  intros a b cm Ha Hb Hb0 Hn. destruct int_consts as (Hmin & Hm1 & Hz).
  assert (E0 : Int.eq (Int.repr b) Int.zero = false)
    by (change Int.zero with (Int.repr 0); rewrite repr_eq_int32 by assumption; apply Z.eqb_neq; exact Hb0).
  assert (E1 : Int.eq (Int.repr a) (Int.repr Int.min_signed) && Int.eq (Int.repr b) Int.mone = false).
  { change Int.mone with (Int.repr (-1)). rewrite !repr_eq_int32 by assumption.
    destruct (Z.eqb_spec a Int.min_signed); destruct (Z.eqb_spec b (-1)); tauto. }
  unfold Cop.sem_div, sem_binarith, tint; simpl. rewrite !sem_cast_int32. cbv beta iota.
  rewrite E0, E1. cbn [orb]. f_equal. f_equal. apply bridge_divs; assumption.
Qed.

(** C's [%] on [int], where defined, is the model's [OMod]. *)
Theorem bridge_sem_mod : forall a b cm, in_int a -> in_int b -> b <> 0 ->
  ~ (a = Int.min_signed /\ b = -1) ->
  Cop.sem_mod (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint cm =
  Some (Vint (Int.repr (binop_sem OMod a b))).
Proof.
  intros a b cm Ha Hb Hb0 Hn. destruct int_consts as (Hmin & Hm1 & Hz).
  assert (E0 : Int.eq (Int.repr b) Int.zero = false)
    by (change Int.zero with (Int.repr 0); rewrite repr_eq_int32 by assumption; apply Z.eqb_neq; exact Hb0).
  assert (E1 : Int.eq (Int.repr a) (Int.repr Int.min_signed) && Int.eq (Int.repr b) Int.mone = false).
  { change Int.mone with (Int.repr (-1)). rewrite !repr_eq_int32 by assumption.
    destruct (Z.eqb_spec a Int.min_signed); destruct (Z.eqb_spec b (-1)); tauto. }
  unfold Cop.sem_mod, sem_binarith, tint; simpl. rewrite !sem_cast_int32. cbv beta iota.
  rewrite E0, E1. cbn [orb]. f_equal. f_equal. apply bridge_mods; assumption.
Qed.

(** Division by zero: no value in CompCert; the model's [ODiv] is total
    and the WP side condition ([RTE] guard) is what excludes it. *)
Theorem bridge_sem_div_zero : forall a cm,
  Cop.sem_div (Vint (Int.repr a)) tint (Vint (Int.repr 0)) tint cm = None.
Proof. intros a cm. unfold Cop.sem_div, sem_binarith, tint; simpl. rewrite !sem_cast_int32; reflexivity. Qed.

(* ========================================================================= *)
(* Section 2: modular reduction and the tactical witnesses                    *)
(* ========================================================================= *)

(** The sequent logic's [wrap] on the [int] range is CompCert's two's
    complement reduction. *)
Theorem bridge_wrap_int32 : forall z,
  WpConditions.wrap Int.min_signed Int.max_signed z = Int.signed (Int.repr z).
Proof.
  intros z; unfold WpConditions.wrap, Int.signed; rewrite Int.unsigned_repr_eq.
  change Int.modulus with 4294967296; change Int.half_modulus with 2147483648.
  change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647.
  replace (2147483647 - -2147483648 + 1) with 4294967296 by reflexivity.
  pose proof (Z.mod_pos_bound (z - -2147483648) 4294967296 ltac:(lia)) as B1.
  pose proof (Z.mod_pos_bound z 4294967296 ltac:(lia)) as B2.
  pose proof (Z.div_mod (z - -2147483648) 4294967296 ltac:(lia)) as D1.
  pose proof (Z.div_mod z 4294967296 ltac:(lia)) as D2.
  destruct (zlt (z mod 4294967296) 2147483648); lia.
Qed.

(** The sequent logic's [wrap] on the [signed char] and [unsigned char]
    ranges is CompCert's 8-bit sign/zero extension for every integer [z]. *)
Theorem bridge_wrap_int8 : forall z,
  WpConditions.wrap (-128) 127 z = Int.signed (Int.sign_ext 8 (Int.repr z)) /\
  WpConditions.wrap 0 255 z = Int.unsigned (Int.zero_ext 8 (Int.repr z)).
Proof.
  intros z. split.
  - unfold WpConditions.wrap, Int.sign_ext.
    replace (127 - -128 + 1) with 256 by reflexivity.
    set (u := Int.unsigned (Int.repr z)).
    pose proof (Zsign_ext_range 8 u ltac:(lia)) as Hr.
    change (two_p (8 - 1)) with 128 in Hr.
    rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
    pose proof (eqmod_Zsign_ext 8 u ltac:(lia)) as [k Hk].
    change (two_p 8) with 256 in Hk.
    assert (Hu : u = z mod 4294967296) by (unfold u; rewrite Int.unsigned_repr_eq; reflexivity).
    pose proof (Z.div_mod z 4294967296 ltac:(lia)) as Dz.
    pose proof (Z.mod_pos_bound (z - -128) 256 ltac:(lia)) as Bm.
    pose proof (Z.div_mod (z - -128) 256 ltac:(lia)) as Dm.
    lia.
  - unfold WpConditions.wrap, Int.zero_ext.
    replace (255 - 0 + 1) with 256 by reflexivity.
    set (u := Int.unsigned (Int.repr z)).
    rewrite Zzero_ext_mod by lia.
    change (two_p 8) with 256.
    assert (Hu : u = z mod 4294967296) by (unfold u; rewrite Int.unsigned_repr_eq; reflexivity).
    pose proof (Z.mod_pos_bound u 256 ltac:(lia)) as B1.
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia).
    pose proof (Z.div_mod z 4294967296 ltac:(lia)) as Dz.
    pose proof (Z.div_mod u 256 ltac:(lia)) as D1.
    pose proof (Z.mod_pos_bound (z - 0) 256 ltac:(lia)) as B2.
    pose proof (Z.div_mod (z - 0) 256 ltac:(lia)) as D2.
    lia.
Qed.

(** Issue #229: for a [signed char] [x = -129], the true wrapped value
    ([Int.sign_ext 8]) is [127], while TacOverflow's Lower sub-goal
    replaces [x] by [-128 + Z.rem (x + 128) 256 = -129]. *)
Theorem bridge_overflow_lower_witness :
  Int.signed (Int.sign_ext 8 (Int.repr (-129))) = 127 /\
  WpConditions.wrap (-128) 127 (-129) = 127 /\
  -128 + Z.rem (-129 - -128) (127 - -128 + 1) = -129.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Issue #230: [x = 2], [y = 0] satisfies [x <= 2 * y + 2] but C's
    [2 / 2 = 1 > 0 = y]: TacCongruence's single sub-goal does not entail
    [x / 2 <= y]. *)
Theorem bridge_congruence_witness : forall cm,
  2 <= 2 * (0 + 1) /\
  Cop.sem_div (Vint (Int.repr 2)) tint (Vint (Int.repr 2)) tint cm = Some (Vint (Int.repr 1)) /\
  1 > 0.
Proof.
  intros cm. split; [lia|]. split; [|lia].
  rewrite bridge_sem_div; [reflexivity| | | |]; unfold in_int; cbv; try split; try discriminate; lia.
Qed.

(* ========================================================================= *)
(* Section 3: ClightBigstep worked examples                                   *)
(* ========================================================================= *)

Definition fentry : Type :=
  Globalenvs.Genv.t fundef type -> function -> list Values.val -> Mem.mem -> Clight.env ->
  temp_env -> Mem.mem -> Prop.

(** Issue #219: the loop body [i = 1; y = 1;] of
    [for B: loop assigns i;] (B: [c == 1]) entered with [c = 0] writes
    [y], which the unconditional use of B's clause leaves out of the
    havoc frame. *)
Definition s_body (i y : ident) : statement :=
  Ssequence (Sset i (Econst_int (Int.repr 1) tint)) (Sset y (Econst_int (Int.repr 1) tint)).

Theorem bridge_body_writes_unframed : forall (fe : fentry) ge e le m i y,
  i <> y -> le ! y = Some (Vint Int.zero) ->
  exists le', exec_stmt fe ge e le m (s_body i y) E0 le' m Out_normal /\
              le' ! y = Some (Vint Int.one) /\ le' ! y <> le ! y.
Proof.
  intros fe ge e le m i y Hiy Hy.
  exists (PTree.set y (Vint (Int.repr 1)) (PTree.set i (Vint (Int.repr 1)) le)).
  split; [|split].
  - unfold s_body. change E0 with (Events.Eapp E0 E0). eapply exec_Sseq_1; constructor; constructor.
  - rewrite PTree.gss; reflexivity.
  - rewrite PTree.gss, Hy. intros E; inversion E.
Qed.

(** Issue #221: a [long long] switch scrutinee is compared to case labels
    after [Int64.repr]: the case value [2^63] (out of [int64]) is the label
    [Int64.min_signed]. *)
Theorem bridge_switch_case_int64 :
  Int64.unsigned (Int64.repr (2 ^ 63)) = Int64.unsigned (Int64.repr Int64.min_signed) /\
  select_switch (Int64.unsigned (Int64.repr Int64.min_signed))
    (LScons (Some (Int64.unsigned (Int64.repr (2 ^ 63)))) Sbreak (LScons None Sskip LSnil)) =
  LScons (Some (Int64.unsigned (Int64.repr (2 ^ 63)))) Sbreak (LScons None Sskip LSnil).
Proof. split; vm_compute; reflexivity. Qed.
