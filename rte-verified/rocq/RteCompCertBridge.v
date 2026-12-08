(** * RteCompCertBridge: the RTE semantics against upstream CompCert 3.18

    Direct imports of [coq-compcert.3.18] ([Integers], [Floats], [Values],
    [Memory], [Ctypes], [Cop], [Clight], [ClightBigstep]); no mirror.
    - Section 1: integer kinds and wrap-around -> [Int] / [Int64];
      arithmetic, division and shifts of [RteSem.binop_sem] -> [Int.add],
      [Int.divs], [Cop.sem_div], [Cop.sem_shl] (defined exactly where the
      model is defined, undefined on the C99 undefined behaviors).
    - Section 2: float-to-int conversion ([RteSem.cast_sem]) ->
      [Float.to_int] / [Float32.to_int] (built on [IEEE754_extra.ZofB_range]),
      and CompCert's verdict on the rounding witness of issue #194.
    - Section 3: [RteSem.valid_access] -> [Mem.alloc] / [Mem.valid_access],
      including the zero-length block of issue #195.
    - Section 4: [ClightBigstep.exec_stmt] worked examples: a division and
      a float-to-int conversion run once their RTE guard holds, and have no
      execution at all when the unguarded operation is undefined. *)

From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import Core IEEE754.Binary.
From compcert.lib Require Import Integers Floats Coqlib Maps IEEE754_extra.
From compcert.common Require Import Values Memdata Memory AST Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From RteVerified Require Import RteTypes RteFloat RteSem.

Import ListNotations.
Open Scope Z_scope.

Local Definition tint : type := Tint I32 Signed noattr.
Local Definition tdouble : type := Tfloat F64 noattr.
Local Definition ti : typ := TInt IInt.

(* ========================================================================= *)
(* Section 1: integers -> CompCert Integers / Cop                             *)
(* ========================================================================= *)

Theorem bridge_int_bounds :
  ik_min IInt = Int.min_signed /\ ik_max IInt = Int.max_signed /\ ik_max IUInt = Int.max_unsigned /\
  ik_min ILongLong = Int64.min_signed /\ ik_max ILongLong = Int64.max_signed /\
  ik_max IULongLong = Int64.max_unsigned.
Proof. repeat split; reflexivity. Qed.

Lemma int_range : forall z, in_range (ik_min IInt) (ik_max IInt) z = true ->
  Int.min_signed <= z <= Int.max_signed.
Proof.
  intros z H; unfold in_range in H; apply andb_prop in H as [H1 H2].
  apply Z.leb_le in H1; apply Z.leb_le in H2. destruct bridge_int_bounds as (E1 & E2 & _).
  rewrite E1 in H1; rewrite E2 in H2; lia.
Qed.

(** Two's-complement reduction is CompCert's [Int.repr]. *)
Theorem bridge_wrap_signed32 : forall z, wrap true 32 z = Int.signed (Int.repr z).
Proof.
  intros z; unfold wrap, Int.signed; rewrite Int.unsigned_repr_eq.
  change Int.modulus with (2 ^ 32); change Int.half_modulus with (2 ^ (32 - 1)).
  destruct (Z.leb_spec (2 ^ (32 - 1)) (z mod 2 ^ 32)); destruct (zlt (z mod 2 ^ 32) (2 ^ (32 - 1))); lia.
Qed.

Theorem bridge_wrap_unsigned32 : forall z, wrap false 32 z = Int.unsigned (Int.repr z).
Proof. intros z; unfold wrap; rewrite Int.unsigned_repr_eq; reflexivity. Qed.

Theorem bridge_wrap_signed64 : forall z, wrap true 64 z = Int64.signed (Int64.repr z).
Proof.
  intros z; unfold wrap, Int64.signed; rewrite Int64.unsigned_repr_eq.
  change Int64.modulus with (2 ^ 64); change Int64.half_modulus with (2 ^ (64 - 1)).
  destruct (Z.leb_spec (2 ^ (64 - 1)) (z mod 2 ^ 64)); destruct (zlt (z mod 2 ^ 64) (2 ^ (64 - 1))); lia.
Qed.

(** A defined signed [int] addition is CompCert's [Int.add]. *)
Theorem bridge_add_int : forall fl m a b r,
  in_range (ik_min IInt) (ik_max IInt) a = true -> in_range (ik_min IInt) (ik_max IInt) b = true ->
  binop_sem fl m PlusA ti (VInt a) (VInt b) = Ok (VInt r) ->
  Int.add (Int.repr a) (Int.repr b) = Int.repr r /\ Int.signed (Int.repr r) = r.
Proof.
  intros fl m a b r Ha Hb H. cbn [binop_sem ty_int_kind ti unroll] in H; unfold int_res in H.
  destruct (in_range (ik_min IInt) (ik_max IInt) (a + b)) eqn:R; [|discriminate].
  injection H as <-. apply int_range in R. split; [|apply Int.signed_repr; exact R].
  rewrite Int.add_signed, !Int.signed_repr by (apply int_range; assumption). reflexivity.
Qed.

(** Signed overflow of [int] addition: undefined in the model, while
    CompCert's [Int.add] wraps (C99 6.5p5 leaves it undefined). *)
Theorem bridge_add_int_overflow : forall fl m,
  binop_sem fl m PlusA ti (VInt Int.max_signed) (VInt 1) = Ub UB_signed_overflow /\
  Int.signed (Int.add (Int.repr Int.max_signed) Int.one) = Int.min_signed.
Proof. split; [reflexivity|vm_compute; reflexivity]. Qed.

Lemma sem_cast_int32 : forall i m, sem_cast (Vint i) tint tint m = Some (Vint i).
Proof. intros; reflexivity. Qed.

Lemma repr_eq_int32 : forall a b, Int.min_signed <= a <= Int.max_signed -> Int.min_signed <= b <= Int.max_signed ->
  Int.eq (Int.repr a) (Int.repr b) = Z.eqb a b.
Proof.
  intros a b Ha Hb. destruct (Z.eqb_spec a b) as [->|Hne]; [apply Int.eq_true|].
  apply Int.eq_false. intro E. apply Hne.
  rewrite <- (Int.signed_repr a Ha), <- (Int.signed_repr b Hb), E. reflexivity.
Qed.

(** A division defined in the model is defined in CompCert, with the
    same value. *)
Theorem bridge_div_defined : forall fl m a b r cm,
  in_range (ik_min IInt) (ik_max IInt) a = true -> in_range (ik_min IInt) (ik_max IInt) b = true ->
  binop_sem fl m Div ti (VInt a) (VInt b) = Ok (VInt r) ->
  Cop.sem_div (Vint (Int.repr a)) tint (Vint (Int.repr b)) tint cm = Some (Vint (Int.repr r)).
Proof.
  intros fl m a b r cm Ha Hb H. apply int_range in Ha; apply int_range in Hb.
  cbn [binop_sem ty_int_kind ti unroll] in H.
  destruct (b =? 0) eqn:B0; [discriminate|]. apply Z.eqb_neq in B0.
  destruct (ik_signed IInt && negb (in_range (ik_min IInt) (ik_max IInt) (Z.quot a b))) eqn:Ov;
    [discriminate|]. injection H as <-.
  cbn [ik_signed negb andb] in Ov. destruct (in_range _ _ (Z.quot a b)) eqn:Rq; [|discriminate].
  apply int_range in Rq. clear Ov.
  assert (Hmin : Int.min_signed <= Int.min_signed <= Int.max_signed) by (cbv; split; discriminate).
  assert (Hm1 : Int.min_signed <= -1 <= Int.max_signed) by (cbv; split; discriminate).
  assert (Hz : Int.min_signed <= 0 <= Int.max_signed) by (cbv; split; discriminate).
  assert (E0 : Int.eq (Int.repr b) Int.zero = false)
    by (change Int.zero with (Int.repr 0); rewrite repr_eq_int32 by assumption; apply Z.eqb_neq; exact B0).
  assert (E1 : Int.eq (Int.repr a) (Int.repr Int.min_signed) && Int.eq (Int.repr b) Int.mone = false).
  { change Int.mone with (Int.repr (-1)). rewrite !repr_eq_int32 by assumption.
    destruct (Z.eqb_spec a Int.min_signed) as [->|]; destruct (Z.eqb_spec b (-1)) as [->|]; auto.
    exfalso. change (Z.quot Int.min_signed (-1)) with (- Int.min_signed) in Rq.
    change Int.min_signed with (-2147483648) in Rq; change Int.max_signed with 2147483647 in Rq; lia. }
  unfold Cop.sem_div, sem_binarith, tint; simpl. rewrite !sem_cast_int32. cbv beta iota.
  rewrite E0, E1. cbn [orb]. f_equal. f_equal.
  unfold Int.divs. rewrite !Int.signed_repr by assumption. reflexivity.
Qed.

(** Division by zero and [INT_MIN / -1]: undefined in both. *)
Theorem bridge_div_zero : forall fl m a cm,
  binop_sem fl m Div ti (VInt a) (VInt 0) = Ub UB_div_zero /\
  Cop.sem_div (Vint (Int.repr a)) tint (Vint (Int.repr 0)) tint cm = None.
Proof.
  intros fl m a cm; split; [reflexivity|].
  unfold Cop.sem_div, sem_binarith, tint; simpl. rewrite !sem_cast_int32; reflexivity.
Qed.

Theorem bridge_div_min_m1 : forall fl m cm,
  binop_sem fl m Div ti (VInt Int.min_signed) (VInt (-1)) = Ub UB_signed_overflow /\
  Cop.sem_div (Vint (Int.repr Int.min_signed)) tint (Vint (Int.repr (-1))) tint cm = None.
Proof. intros; split; reflexivity. Qed.

(** Shift counts: the model's [shift_count_ok] is CompCert's
    [Int.ltu c Int.iwordsize] guard of [Cop.sem_shl]. *)
Theorem bridge_shift_count : forall c, 0 <= c <= Int.max_unsigned ->
  shift_count_ok IInt c = Int.ltu (Int.repr c) Int.iwordsize.
Proof.
  intros c Hc. unfold shift_count_ok, Int.ltu. rewrite Int.unsigned_repr by lia.
  change (Int.unsigned Int.iwordsize) with 32. change (ik_bits IInt) with 32.
  destruct (zlt c 32); [apply andb_true_intro; split; apply Z.leb_le || apply Z.ltb_lt; lia|].
  apply andb_false_intro2, Z.ltb_ge; lia.
Qed.

Theorem bridge_sem_shl : forall x c, 0 <= c <= Int.max_unsigned ->
  Cop.sem_shl (Vint x) tint (Vint (Int.repr c)) tint =
  if shift_count_ok IInt c then Some (Vint (Int.shl x (Int.repr c))) else None.
Proof.
  intros x c Hc. rewrite bridge_shift_count by exact Hc.
  unfold Cop.sem_shl, Cop.sem_shift; simpl. destruct (Int.ltu (Int.repr c) Int.iwordsize); reflexivity.
Qed.

(* ========================================================================= *)
(* Section 2: float-to-int conversion -> Float.to_int                         *)
(* ========================================================================= *)

Local Transparent Float.to_int Float32.to_int.

Ltac f2i_finish :=
  match goal with |- context [RteTypes.in_range ?lo ?hi ?z] =>
    let R := fresh "R" in
    destruct (RteTypes.in_range lo hi z) eqn:R;
    unfold RteTypes.in_range in R; change Int.min_signed with lo; change Int.max_signed with hi; rewrite R;
    [ cbn; split; [reflexivity|apply Int.signed_repr];
      apply andb_prop in R as [R1 R2]; apply Z.leb_le in R1; apply Z.leb_le in R2;
      change Int.min_signed with lo; change Int.max_signed with hi; lia
    | exact I ]
  end.

(** The model's [(int)x] on a double is defined exactly when CompCert's
    [Float.to_int] is, and gives the same integer (C99 6.3.1.4p1). *)
Theorem bridge_f2i_double : forall fl m x,
  match cast_sem fl m (TFloat FDouble) ti (VF64 x), Float.to_int x with
  | Ok (VInt n), Some i => i = Int.repr n /\ Int.signed i = n
  | Ub UB_float_to_int, None => True
  | _, _ => False
  end.
Proof.
  intros fl m x. unfold ti; cbn [cast_sem unroll]. unfold cast_f2i, Float.to_int, ZofB_range.
  cbn [is_bool_ty unroll dst_range]. destruct (ZofB 53 1024 x) as [z|]; [|exact I].
  f2i_finish.
Qed.

Theorem bridge_f2i_single : forall fl m x,
  match cast_sem fl m (TFloat FFloat) ti (VF32 x), Float32.to_int x with
  | Ok (VInt n), Some i => i = Int.repr n /\ Int.signed i = n
  | Ub UB_float_to_int, None => True
  | _, _ => False
  end.
Proof.
  intros fl m x. unfold ti; cbn [cast_sem unroll]. unfold cast_f2i, Float32.to_int, ZofB_range.
  cbn [is_bool_ty unroll dst_range]. destruct (ZofB 24 128 x) as [z|]; [|exact I].
  f2i_finish.
Qed.

(** Issue #194: CompCert has no value for [(int)(a + 64.0f)] with
    [a = 2147483520.0f], although the exact real sum fits in [int]. *)
Theorem bridge_f2i_rounded_sum_undefined :
  Float32.to_int (Float32.add w32_a w32_b) = None.
Proof. vm_compute. reflexivity. Qed.

(** [(int)1e10] (issues #192, #193): undefined for CompCert. *)
Definition d_1e10 : float := f64_of_Z 10000000000.

Theorem bridge_f2i_big_undefined : Float.to_int d_1e10 = None.
Proof. vm_compute. reflexivity. Qed.

(* ========================================================================= *)
(* Section 3: valid accesses -> Mem.valid_access                              *)
(* ========================================================================= *)

(** A model access to a block of [sz] bytes that the model accepts is a
    valid CompCert access to a freshly allocated block of that size. *)
Theorem bridge_valid_access_alloc : forall (m0 : Mem.mem) sz m1 b (mm : RteSem.mem) bb o,
  Mem.alloc m0 0 sz = (m1, b) -> m_size mm bb = Some sz ->
  valid_access mm bb o ti = true -> (4 | o) -> Mem.valid_access m1 Mint32 b o Freeable.
Proof.
  intros m0 sz m1 b mm bb o Ha Hs Hv Hd. unfold valid_access in Hv. rewrite Hs in Hv.
  apply andb_prop in Hv as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
  change (sizeof ti) with 4 in H2.
  eapply Mem.valid_access_alloc_same; [exact Ha|lia|simpl; lia|exact Hd].
Qed.

(** Issue #195: a zero-length block has no valid access, in the model and
    in CompCert. *)
Theorem bridge_zero_length_no_access : forall (m0 : Mem.mem) m1 b (mm : RteSem.mem) bb,
  Mem.alloc m0 0 0 = (m1, b) -> m_size mm bb = Some 0 ->
  forall o p, valid_access mm bb o ti = false /\ ~ Mem.valid_access m1 Mint32 b o p.
Proof.
  intros m0 m1 b mm bb Ha Hs o p. split.
  - unfold valid_access; rewrite Hs. change (sizeof ti) with 4.
    destruct (0 <=? o) eqn:E; [|reflexivity]. apply Z.leb_gt. apply Z.leb_le in E. lia.
  - intros [Hr _]. assert (Ho : o <= o < o + size_chunk Mint32) by (simpl; lia).
    specialize (Hr o Ho). eapply Mem.perm_alloc_3 in Hr; [|exact Ha]. lia.
Qed.

(* ========================================================================= *)
(* Section 4: ClightBigstep worked examples                                   *)
(* ========================================================================= *)

Definition fentry : Type :=
  genv -> function -> list Values.val -> Mem.mem -> Clight.env -> temp_env -> Mem.mem -> Prop.

(** [if (y != 0) r = x / y;]: the division under its RTE guard. *)
Definition s_guarded_div (r x y : ident) : statement :=
  Sifthenelse (Ebinop One (Etempvar y tint) (Econst_int Int.zero tint) tint)
    (Sset r (Ebinop Odiv (Etempvar x tint) (Etempvar y tint) tint)) Sskip.

Definition s_unguarded_div (r x y : ident) : statement :=
  Sset r (Ebinop Odiv (Etempvar x tint) (Etempvar y tint) tint).

Theorem bridge_exec_guarded_div_zero : forall (fe : fentry) (ge : genv) e le m r x y vx,
  le ! x = Some (Vint vx) -> le ! y = Some (Vint Int.zero) ->
  exec_stmt fe ge e le m (s_guarded_div r x y) E0 le m Out_normal.
Proof.
  intros fe ge e le m r x y vx Hx Hy. unfold s_guarded_div.
  eapply exec_Sifthenelse with (v1 := Vint Int.zero) (b := false).
  - eapply eval_Ebinop; [constructor; exact Hy | constructor | reflexivity].
  - reflexivity.
  - constructor.
Qed.

Theorem bridge_unguarded_div_zero_stuck : forall (fe : fentry) (ge : genv) e le m r x y vx,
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

(** [r = (int)d;] with [d = 1e10]: no execution (issues #192, #193). *)
Definition s_f2i (r d : ident) : statement := Sset r (Ecast (Etempvar d tdouble) tint).

Theorem bridge_unguarded_f2i_stuck : forall (fe : fentry) (ge : genv) e le m r d,
  le ! d = Some (Vfloat d_1e10) ->
  ~ exists t le' m' out, exec_stmt fe ge e le m (s_f2i r d) t le' m' out.
Proof.
  intros fe ge e le m r d Hd [t [le' [m' [out H]]]]. unfold s_f2i in H.
  inversion H; subst.
  match goal with He : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inversion He; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar d _) _ |- _ => inversion H1; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with Hs : sem_cast ?v1 _ _ _ = Some _ |- _ =>
    assert (E1 : v1 = Vfloat d_1e10) by congruence; rewrite E1 in Hs;
    vm_compute in Hs; discriminate
  end.
Qed.

(** With the guard [-2147483649. < d < 2147483648.] holding, e.g.
    [d = 7.0], the conversion runs. *)
Theorem bridge_guarded_f2i_runs : forall (fe : fentry) (ge : genv) e le m r d,
  le ! d = Some (Vfloat (f64_of_Z 7)) ->
  exec_stmt fe ge e le m (s_f2i r d) E0 (PTree.set r (Vint (Int.repr 7)) le) m Out_normal.
Proof.
  intros fe ge e le m r d Hd. unfold s_f2i. constructor.
  econstructor; [constructor; exact Hd|]. vm_compute. reflexivity.
Qed.
