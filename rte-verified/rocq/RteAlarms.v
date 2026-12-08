(** * RteAlarms: [Alarms.create_predicate] and the semantics of the guards

    [create_pred q a] builds the ACSL predicate of alarm [a] as
    [alarms.ml:471-668] does. The only quirk is [q_f2i_real_pred]
    (issue #194): upstream reads the operand of a [Float_to_int] alarm
    with [overflowed_expr_to_term], i.e. a floating-point [BinOp] as an
    exact real operation, where the C conversion applies to the rounded
    value.

    [eval_pred] evaluates a predicate in a concrete state; [None] means
    the predicate is undefined there (a term reads an invalid location,
    a NaN has no real value, ...). An alarm {i holds} when its predicate
    evaluates to [Some true].

    Exactness theorems ([*_pred_exact]) show that the verified guards are
    not stronger than C99 requires: they hold exactly when the guarded
    operation is defined. *)

From Stdlib Require Import ZArith Bool List Lia QArith.
From compcert Require Import IEEE754_extra Floats.
From RteVerified Require Import RteTypes RteFloat RteSem.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Terms                                                                   *)
(* ========================================================================= *)

Inductive tval := TVZ (z : Z) | TVQ (q : Q).

Definition tv_Q (t : tval) : Q := match t with TVZ z => inject_Z z | TVQ q => q end.

Definition val_term (m : mem) (v : val) : option tval :=
  match v with
  | VInt z => Some (TVZ z)
  | VF64 x => option_map TVQ (f64_to_Q x)
  | VF32 x => option_map TVQ (f32_to_Q x)
  | VPtr b o => Some (TVZ (ptr_int m b o))
  | VFun _ => None
  end.

Definition eval_tc (fl : flags) (en : env) (m : mem) (e : exp) : option tval :=
  match eval fl en m e with Ok v => val_term m v | _ => None end.

(** Shape check for raw loads: matches the scalar kind of [t] without
    enforcing the value range (so a stored trap integer in a [_Bool]
    lvalue is read as an integer rather than rejected). *)
Definition raw_fits (t : typ) (v : val) : bool :=
  match unroll t, v with
  | (TInt _ | TEnum _ | TBitfield _ _), VInt _ => true
  | TFloat FDouble, VF64 _ => true
  | TFloat FFloat, VF32 _ => true
  | TPtr _, (VPtr _ _ | VFun _) => true
  | _, _ => false
  end.

(** Non-raising raw evaluation of the top-level operation of [e]:
    evaluates subexpressions with [eval], then produces the top-level
    floating-point, pointer, or loaded value before the node's own
    [UB_special_float], [UB_pointer_value], or [UB_bool] check. *)
Definition eval_raw (fl : flags) (en : env) (m : mem) (e : exp) : option val :=
  match e with
  | EFConst32 f => Some (VF32 f)
  | EFConst64 f => Some (VF64 f)
  | ELval lv =>
      match eval_lval fl en m lv, eval_align fl en m lv with
      | Ok (b, o), Ok tt =>
          if is_scalar (typeof_lval lv) && valid_access m b o (typeof_lval lv) then
            match m_cont m b o with
            | Some v => if raw_fits (typeof_lval lv) v then Some v else None
            | None => None
            end
          else None
      | _, _ => None
      end
  | EUnOp Neg e1 _ =>
      match eval fl en m e1 with
      | Ok (VF64 x) => Some (VF64 (Float.neg x))
      | Ok (VF32 x) => Some (VF32 (Float32.neg x))
      | _ => match eval fl en m e with Ok v => Some v | _ => None end
      end
  | EBinOp op e1 e2 t =>
      match op, eval fl en m e1, eval fl en m e2 with
      | (PlusA | MinusA | Mult | Div), Ok (VF64 x), Ok (VF64 y) => option_map VF64 (fop64 op x y)
      | (PlusA | MinusA | Mult | Div), Ok (VF32 x), Ok (VF32 y) => option_map VF32 (fop32 op x y)
      | PlusPI, Ok (VPtr b o), Ok (VInt i) => Some (VPtr b (o + i * sizeof (pointee t)))
      | MinusPI, Ok (VPtr b o), Ok (VInt i) => Some (VPtr b (o - i * sizeof (pointee t)))
      | _, _, _ => match eval fl en m e with Ok v => Some v | _ => None end
      end
  | ECast t e1 =>
      match unroll t, eval fl en m e1 with
      | TFloat FFloat, Ok (VF64 x) => Some (VF32 (Float.to_single x))
      | _, _ => match eval fl en m e with Ok v => Some v | _ => None end
      end
  | EAddrOf lv | EStartOf lv =>
      match eval_lval fl en m lv with
      | Ok (b, o) => Some (VPtr b o)
      | _ => None
      end
  | _ => match eval fl en m e with Ok v => Some v | _ => None end
  end.

Definition eval_traw (fl : flags) (en : env) (m : mem) (e : exp) : option tval :=
  match eval_raw fl en m e with Some v => val_term m v | None => None end.

(** ACSL shifts of huge counts are left undefined ([None]) so that the
    extracted evaluator never builds [2 ^ y] for a large [y]; every RTE
    shift alarm on such a count is accompanied by the failing
    [0 <= y < width] alarm. *)
Definition shift_cap : Z := 1024.

Definition math_bin (op : binop) (a b : tval) : option tval :=
  match a, b with
  | TVZ x, TVZ y =>
      match op with
      | PlusA => Some (TVZ (x + y))
      | MinusA => Some (TVZ (x - y))
      | Mult => Some (TVZ (x * y))
      | Div => if y =? 0 then None else Some (TVZ (Z.quot x y))
      | Mod => if y =? 0 then None else Some (TVZ (Z.rem x y))
      | Shiftlt => if (0 <=? y) && (y <=? shift_cap) then Some (TVZ (x * 2 ^ y)) else None
      | Shiftrt => if (0 <=? y) && (y <=? shift_cap) then Some (TVZ (Z.shiftr x y)) else None
      | _ => None
      end
  | _, _ =>
      match op with
      | PlusA => Some (TVQ (tv_Q a + tv_Q b))
      | MinusA => Some (TVQ (tv_Q a - tv_Q b))
      | Mult => Some (TVQ (tv_Q a * tv_Q b))
      | Div => if Qeq_bool (tv_Q b) 0 then None else Some (TVQ (tv_Q a / tv_Q b))
      | _ => None
      end
  end.

(** Operators whose ACSL term is read as a mathematical operation
    ([Alarms.overflowed_expr_to_term]); the others keep their C value. *)
Definition math_op (op : binop) : bool :=
  match op with PlusA | MinusA | Mult | Div | Mod | Shiftlt | Shiftrt => true | _ => false end.

Definition obind {A B : Type} (o : option A) (f : A -> option B) : option B :=
  match o with Some a => f a | None => None end.

Definition eval_term (fl : flags) (en : env) (m : mem) (t : term) : option tval :=
  match t with
  | TmC e => eval_tc fl en m e
  | TmMath e =>
      match e with
      | EBinOp op e1 e2 _ =>
          if math_op op then
            obind (eval_tc fl en m e1) (fun a => obind (eval_tc fl en m e2) (fun b => math_bin op a b))
          else eval_tc fl en m e
      | EUnOp Neg e1 _ =>
          obind (eval_tc fl en m e1)
                (fun a => match a with TVZ z => Some (TVZ (- z)) | TVQ q => Some (TVQ (- q)) end)
      | _ => eval_tc fl en m e
      end
  | TmRaw e => eval_traw fl en m e
  | TmZ z => Some (TVZ z)
  | TmUintptr e =>
      match eval fl en m e with
      | Ok (VPtr b o) => Some (TVZ (ptr_int m b o))
      | Ok (VInt z) => Some (TVZ (z mod 2 ^ 64))
      | _ => None
      end
  end.

Definition eval_rel (r : rel) (a b : tval) : bool :=
  match a, b with
  | TVZ x, TVZ y =>
      match r with RLt => x <? y | RLe => x <=? y | REq => x =? y | RNe => negb (x =? y) end
  | _, _ =>
      let x := tv_Q a in let y := tv_Q b in
      match r with
      | RLt => Qltb x y | RLe => Qle_bool x y
      | REq => Qeq_bool x y | RNe => negb (Qeq_bool x y)
      end
  end.

(* ========================================================================= *)
(* 2. Predicates                                                              *)
(* ========================================================================= *)

Fixpoint eval_pred (fl : flags) (en : env) (m : mem) (p : pred) : option bool :=
  match p with
  | PTrue => Some true
  | PRel r t1 t2 =>
      obind (eval_term fl en m t1) (fun a => obind (eval_term fl en m t2) (fun b => Some (eval_rel r a b)))
  | PAnd p1 p2 =>
      match eval_pred fl en m p1 with
      | Some true => eval_pred fl en m p2
      | Some false => Some false
      | None => None
      end
  | POr p1 p2 =>
      match eval_pred fl en m p1 with
      | Some false => eval_pred fl en m p2
      | Some true => Some true
      | None => None
      end
  | PNot p1 => option_map negb (eval_pred fl en m p1)
  | PValid lv | PValidRead lv =>
      match eval_lval fl en m lv with
      | Ok (b, o) => Some (valid_access m b o (typeof_lval lv))
      | _ => None
      end
  | PInitialized lv =>
      match eval_lval fl en m lv with
      | Ok (b, o) =>
          Some (valid_access m b o (typeof_lval lv) &&
                match m_cont m b o with Some _ => true | None => false end)
      | _ => None
      end
  | PIsFinite e _ =>
      match eval_raw fl en m e with
      | Some (VF64 x) => Some (Binary.is_finite _ _ x)
      | Some (VF32 x) => Some (Binary.is_finite _ _ x)
      | _ => None
      end
  | PIsNaN e _ =>
      match eval_raw fl en m e with
      | Some (VF64 x) => Some (Binary.is_nan _ _ x)
      | Some (VF32 x) => Some (Binary.is_nan _ _ x)
      | _ => None
      end
  | PValidFunction e n =>
      match eval fl en m e with
      | Ok (VFun f) =>
          Some (match m_fun m f with Some n' => Nat.eqb n n' | None => false end)
      | Ok _ => Some false
      | _ => None
      end
  | PObjectPointerOrNull e =>
      match eval_raw fl en m e with
      | Some (VPtr b o) => Some (is_null b o || object_pointer m b o)
      | _ => None
      end
  | PAligned e a =>
      match eval fl en m e with
      | Ok (VPtr b o) => Some (ptr_int m b o mod a =? 0)
      | Ok (VInt z) => Some (z mod a =? 0)
      | _ => None
      end
  end.

(* ========================================================================= *)
(* 3. create_predicate                                                        *)
(* ========================================================================= *)

Definition bound_rel (b : bkind) (n : Z) (t : term) : pred :=
  match b with
  | Lower => PRel RLe (TmZ n) t
  | Upper => PRel RLe t (TmZ n)
  end.

Definition create_pred (q : quirks) (a : alarm) : pred :=
  match a with
  | ADivByZero e => PRel RNe (TmC e) (TmZ 0)
  | AMemAccess lv ForReading => PValidRead lv
  | AMemAccess lv ForWriting => PValid lv
  | AIndexBound i None => PRel RLe (TmZ 0) (TmC i)
  | AIndexBound i (Some n) => PRel RLt (TmC i) (TmZ n)
  | AInvalidShift e None => PRel RLe (TmZ 0) (TmC e)
  | AInvalidShift e (Some n) => PAnd (PRel RLe (TmZ 0) (TmC e)) (PRel RLt (TmC e) (TmZ n))
  | AOverflow OPointerDowncast e n b => bound_rel b n (TmUintptr e)
  | AOverflow (OSignedDowncast | OUnsignedDowncast) e n b => bound_rel b n (TmC e)
  | AOverflow (OSigned | OUnsigned) e n b => bound_rel b n (TmMath e)
  | AFloatToInt e n b =>
      let t := if q_f2i_real_pred q then TmMath e else TmC e in
      match b with
      | Lower => PRel RLt (TmZ (n - 1)) t
      | Upper => PRel RLt t (TmZ (n + 1))
      end
  | AUninitialized lv => PInitialized lv
  | AIsNanOrInf e fk => PIsFinite e fk
  | AIsNan e fk => PNot (PIsNaN e fk)
  | AFunctionPointer e n => PValidFunction e n
  | AInvalidBool lv =>
      POr (PRel REq (TmRaw (ELval lv)) (TmZ 0)) (PRel REq (TmRaw (ELval lv)) (TmZ 1))
  | AInvalidPointer e => PObjectPointerOrNull e
  | AUnalignedPointer e t => PAligned e (alignof t)
  end.

(** The [Float_to_int] predicate ([Alarms.create_predicate]). *)
Definition f2i_pred (q : quirks) (e : exp) (n : Z) (b : bkind) : pred := create_pred q (AFloatToInt e n b).

Definition holds (q : quirks) (fl : flags) (en : env) (m : mem) (a : alarm) : Prop :=
  eval_pred fl en m (create_pred q a) = Some true.

Definition all_hold (q : quirks) (fl : flags) (en : env) (m : mem) (l : list (alarm * bool)) : Prop :=
  forall a inv, In (a, inv) l -> holds q fl en m a.

Lemma all_hold_app : forall q fl en m l1 l2,
  all_hold q fl en m (l1 ++ l2) <-> all_hold q fl en m l1 /\ all_hold q fl en m l2.
Proof.
  intros; unfold all_hold; split.
  - intros H; split; intros a inv Hin; apply (H a inv); apply in_or_app; auto.
  - intros [H1 H2] a inv Hin; apply in_app_or in Hin as [Hin|Hin]; eauto.
Qed.

(* ========================================================================= *)
(* 4. Reading guards                                                          *)
(* ========================================================================= *)

Lemma eval_tc_int : forall fl en m e z, eval fl en m e = Ok (VInt z) -> eval_tc fl en m e = Some (TVZ z).
Proof. intros; unfold eval_tc; rewrite H; reflexivity. Qed.

Lemma eval_tc_some : forall fl en m e t, eval_tc fl en m e = Some t ->
  exists v, eval fl en m e = Ok v /\ val_term m v = Some t.
Proof.
  intros fl en m e t H; unfold eval_tc in H.
  destruct (eval fl en m e) as [v| |]; try discriminate; eauto.
Qed.

Lemma rel_int_holds : forall fl en m r t1 t2 z1 z2,
  eval_term fl en m t1 = Some (TVZ z1) -> eval_term fl en m t2 = Some (TVZ z2) ->
  eval_pred fl en m (PRel r t1 t2) = Some (eval_rel r (TVZ z1) (TVZ z2)).
Proof. intros; simpl; rewrite H, H0; reflexivity. Qed.

(** [ADivByZero] holds exactly when the divisor is not zero. *)
Theorem div_pred_exact : forall q fl en m e z, eval fl en m e = Ok (VInt z) ->
  holds q fl en m (ADivByZero e) <-> z <> 0.
Proof.
  intros q fl en m e z H; unfold holds; simpl. rewrite (eval_tc_int _ _ _ _ _ H); simpl.
  destruct (z =? 0) eqn:E; simpl; split; intros; try discriminate; try reflexivity.
  - apply Z.eqb_eq in E; contradiction.
  - apply Z.eqb_neq in E; auto.
Qed.

(** [Index_out_of_bound]: both guards hold exactly when [0 <= i < n]. *)
Theorem index_pred_exact : forall q fl en m i z n, eval fl en m i = Ok (VInt z) ->
  (holds q fl en m (AIndexBound i None) /\ holds q fl en m (AIndexBound i (Some n))) <->
  0 <= z < n.
Proof.
  intros q fl en m i z n H; unfold holds; simpl. rewrite (eval_tc_int _ _ _ _ _ H); simpl.
  destruct (0 <=? z) eqn:E1; destruct (z <? n) eqn:E2;
    rewrite ?Z.leb_le, ?Z.leb_gt, ?Z.ltb_lt, ?Z.ltb_ge in *; split; intros HH;
    try (destruct HH; discriminate); try lia; auto.
Qed.

(** [Invalid_shift]: holds exactly when the count is in [[0, w)]. *)
Theorem shift_pred_exact : forall q fl en m e z w, eval fl en m e = Ok (VInt z) ->
  holds q fl en m (AInvalidShift e (Some w)) <-> 0 <= z < w.
Proof.
  intros q fl en m e z w H; unfold holds; simpl. rewrite (eval_tc_int _ _ _ _ _ H); simpl.
  destruct (0 <=? z) eqn:E1; destruct (z <? w) eqn:E2;
    rewrite ?Z.leb_le, ?Z.leb_gt, ?Z.ltb_lt, ?Z.ltb_ge in *; split; intros HH;
    try discriminate; try lia; auto.
Qed.

Lemma math_holds_int : forall q fl en m k op e1 e2 t n b z1 z2 r,
  eval fl en m e1 = Ok (VInt z1) -> eval fl en m e2 = Ok (VInt z2) ->
  math_bin op (TVZ z1) (TVZ z2) = Some (TVZ r) ->
  (k = OSigned \/ k = OUnsigned) ->
  (holds q fl en m (AOverflow k (EBinOp op e1 e2 t) n b) <->
   match b with Lower => n <= r | Upper => r <= n end).
Proof.
  intros q fl en m k op e1 e2 t n b z1 z2 r H1 H2 Hm Hk; unfold holds.
  assert (Hp : create_pred q (AOverflow k (EBinOp op e1 e2 t) n b) =
               bound_rel b n (TmMath (EBinOp op e1 e2 t)))
    by (destruct Hk; subst; reflexivity).
  destruct op; try discriminate Hm.
  all: rewrite Hp; destruct b; unfold bound_rel; cbn [eval_pred eval_term obind math_op];
    rewrite (eval_tc_int _ _ _ _ _ H1), (eval_tc_int _ _ _ _ _ H2); cbv beta iota;
    cbn [obind]; rewrite Hm; cbn [obind eval_rel]; rewrite <- Z.leb_le;
    split; intros HH; [inversion HH; auto | rewrite HH; auto | inversion HH; auto | rewrite HH; auto].
Qed.

(** Arithmetic overflow guards: both bounds hold exactly when the
    mathematical result is in range ([Rte.mult_sub_add_assertion]). *)
Theorem overflow_pred_exact : forall q fl en m op e1 e2 t z1 z2 lo hi k,
  (op = PlusA \/ op = MinusA \/ op = Mult) ->
  eval fl en m e1 = Ok (VInt z1) -> eval fl en m e2 = Ok (VInt z2) ->
  (k = OSigned \/ k = OUnsigned) ->
  let r := match op with PlusA => z1 + z2 | MinusA => z1 - z2 | _ => z1 * z2 end in
  (holds q fl en m (AOverflow k (EBinOp op e1 e2 t) lo Lower) /\
   holds q fl en m (AOverflow k (EBinOp op e1 e2 t) hi Upper)) <-> lo <= r <= hi.
Proof.
  intros q fl en m op e1 e2 t z1 z2 lo hi k Hop H1 H2 Hk r.
  assert (Hm : math_bin op (TVZ z1) (TVZ z2) = Some (TVZ r))
    by (destruct Hop as [-> | [-> | ->]]; reflexivity).
  rewrite (math_holds_int _ _ _ _ _ _ _ _ _ _ Lower _ _ _ H1 H2 Hm Hk).
  rewrite (math_holds_int _ _ _ _ _ _ _ _ _ _ Upper _ _ _ H1 H2 Hm Hk). lia.
Qed.

Lemma some_Qltb : forall a b, Some (Qltb a b) = Some true <-> (a < b)%Q.
Proof. intros a b; rewrite <- Qltb_spec; split; [intros H; inversion H; auto | intros ->; auto]. Qed.

(** The verified [Float_to_int] guard on a double: both bounds hold
    exactly when the conversion of the evaluated (rounded) value is
    defined (C99 6.3.1.4p1). *)
Theorem f2i_pred_exact : forall fl en m e x lo hi,
  lo <= 0 <= hi -> eval fl en m e = Ok (VF64 x) ->
  (holds q_verified fl en m (AFloatToInt e lo Lower) /\
   holds q_verified fl en m (AFloatToInt e hi Upper)) <->
  (exists z, ZofB _ _ x = Some z /\ lo <= z <= hi).
Proof.
  intros fl en m e x lo hi Hr H; unfold holds, create_pred, eval_pred, eval_term, obind.
  cbn [q_f2i_real_pred q_verified]. unfold eval_tc; rewrite H; cbn [val_term].
  destruct (f64_to_Q x) as [qx|] eqn:Eq; cbn [option_map eval_rel tv_Q].
  - rewrite <- (f2i_float_exact _ _ x qx lo hi Hr Eq). rewrite !some_Qltb. tauto.
  - split; [intros [Hf _]; discriminate|].
    intros (z & Hz & _). rewrite zofb_qtrunc in Hz. unfold f64_to_Q in Eq. rewrite Eq in Hz. discriminate.
Qed.

Theorem f2i_pred_exact32 : forall fl en m e x lo hi,
  lo <= 0 <= hi -> eval fl en m e = Ok (VF32 x) ->
  (holds q_verified fl en m (AFloatToInt e lo Lower) /\
   holds q_verified fl en m (AFloatToInt e hi Upper)) <->
  (exists z, ZofB _ _ x = Some z /\ lo <= z <= hi).
Proof.
  intros fl en m e x lo hi Hr H; unfold holds, create_pred, eval_pred, eval_term, obind.
  cbn [q_f2i_real_pred q_verified]. unfold eval_tc; rewrite H; cbn [val_term].
  destruct (f32_to_Q x) as [qx|] eqn:Eq; cbn [option_map eval_rel tv_Q].
  - rewrite <- (f2i_float_exact _ _ x qx lo hi Hr Eq). rewrite !some_Qltb. tauto.
  - split; [intros [Hf _]; discriminate|].
    intros (z & Hz & _). rewrite zofb_qtrunc in Hz. unfold f32_to_Q in Eq. rewrite Eq in Hz. discriminate.
Qed.

Lemma fits_raw_fits : forall t v, fits t v = true -> raw_fits t v = true.
Proof.
  intros t v H; unfold fits, raw_fits in *.
  destruct (unroll t), v; try destruct f; try discriminate; reflexivity.
Qed.

(** Whenever standard C evaluation succeeds, raw evaluation produces the
    same value. *)
Lemma eval_ok_raw : forall fl en m e v, eval fl en m e = Ok v -> eval_raw fl en m e = Some v.
Proof.
  intros fl en m e v H. pose proof H as H0.
  destruct e; cbn [eval_raw].
  - rewrite H0; reflexivity.
  - cbn [eval typeof] in H. apply tc_ok in H as [H _]. unfold fres32, raise in H.
    destruct (special32 fl f); [destruct (ub_is_c99 UB_special_float || ub_enabled fl UB_special_float)|];
      inversion H; reflexivity.
  - cbn [eval typeof] in H. apply tc_ok in H as [H _]. unfold fres64, raise in H.
    destruct (special64 fl f); [destruct (ub_is_c99 UB_special_float || ub_enabled fl UB_special_float)|];
      inversion H; reflexivity.
  - cbn [eval typeof] in H. apply tc_ok in H as [H F].
    destruct (eval_lval fl en m lv) as [[b o]| |] eqn:Hl; cbn [bind] in H; try discriminate.
    destruct (eval_align fl en m lv) as [[]| |] eqn:Ha; cbn [bind] in H; try discriminate.
    unfold load in H. destruct (is_scalar (typeof_lval lv)) eqn:Sc; cbn [negb] in H; try discriminate.
    destruct (valid_access m b o (typeof_lval lv)) eqn:Va; cbn [negb] in H; try discriminate.
    destruct (m_cont m b o) as [x|] eqn:Mc; try discriminate.
    assert (Ex : x = v).
    { destruct (is_bool_ty (typeof_lval lv)); [|inversion H; auto].
      destruct x as [[|[p|p|]|p]| | | |]; inversion H; reflexivity. }
    subst x. cbn [andb]. rewrite (fits_raw_fits _ _ F). reflexivity.
  - rewrite H0; reflexivity.
  - rewrite H0; reflexivity.
  - rewrite H0; reflexivity.
  - destruct op; [|rewrite H0; reflexivity|rewrite H0; reflexivity].
    cbn [eval typeof] in H. apply tc_ok in H as [H _].
    destruct (eval fl en m e) as [v1| |] eqn:H1; cbn [bind] in H; try discriminate.
    destruct v1 as [|x|x| |]; try (rewrite H0; reflexivity);
      cbn [unop_sem] in H; unfold fres32, fres64, raise in H;
      (destruct (special32 fl _) || destruct (special64 fl _));
      try destruct (ub_is_c99 UB_special_float || ub_enabled fl UB_special_float);
      inversion H; reflexivity.
  - cbn [eval typeof] in H. apply tc_ok in H as [H _].
    destruct (eval fl en m e1) as [v1| |] eqn:H1; cbn [bind] in H; try discriminate.
    destruct (eval fl en m e2) as [v2| |] eqn:H2; cbn [bind] in H; try discriminate.
    destruct op; try (rewrite H0; reflexivity); destruct v1 as [a|x|x|b o|f1]; destruct v2 as [c|y|y|b2 o2|f2];
      try (rewrite H0; reflexivity); cbn [binop_sem] in H.
    all: try (unfold obj_check in H; destruct (_ || _); inversion H; reflexivity).
    all: try (cbn [fop32 fop64 option_map] in *; unfold fres32, fres64, raise in H;
              (destruct (special32 fl _) || destruct (special64 fl _));
              try destruct (ub_is_c99 UB_special_float || ub_enabled fl UB_special_float);
              inversion H; reflexivity).
  - cbn [eval typeof] in H. apply tc_ok in H as [H _].
    destruct (eval fl en m e) as [v1| |] eqn:H1; cbn [bind] in H; try discriminate.
    unfold cast_sem in H. destruct (unroll t) as [| | | |fk| | | | |]; try (rewrite H0; reflexivity).
    destruct fk; try (rewrite H0; reflexivity).
    destruct v1 as [| |x| |]; try (rewrite H0; reflexivity).
    unfold fres32, raise in H. destruct (special32 fl _);
      try destruct (ub_is_c99 UB_special_float || ub_enabled fl UB_special_float);
      inversion H; reflexivity.
  - cbn [eval typeof] in H. apply tc_ok in H as [H _].
    destruct (eval_lval fl en m lv) as [[b o]| |] eqn:Hl; cbn [bind] in H; try discriminate.
    destruct lv as [h [|fty foff o'|i o']]; cbn [fst snd] in H; [inversion H; reflexivity| |];
      unfold obj_check in H; destruct (_ || _); inversion H; reflexivity.
  - cbn [eval typeof] in H. apply tc_ok in H as [H _].
    destruct (eval_lval fl en m lv) as [[b o]| |] eqn:Hl; cbn [bind] in H; try discriminate.
    destruct lv as [h [|fty foff o'|i o']]; cbn [fst snd] in H; [inversion H; reflexivity| |];
      unfold obj_check in H; destruct (_ || _); inversion H; reflexivity.
Qed.

(** [Is_nan_or_infinite]: holds exactly when the raw float value is finite. *)
Theorem finite_pred_exact64 : forall q fl en m e fk x,
  eval_raw fl en m e = Some (VF64 x) ->
  (holds q fl en m (AIsNanOrInf e fk) <-> Binary.is_finite _ _ x = true).
Proof.
  intros q fl en m e fk x H; unfold holds; cbn [create_pred eval_pred]; rewrite H.
  split; [intros E; inversion E; auto | intros ->; reflexivity].
Qed.

Theorem finite_pred_exact32 : forall q fl en m e fk x,
  eval_raw fl en m e = Some (VF32 x) ->
  (holds q fl en m (AIsNanOrInf e fk) <-> Binary.is_finite _ _ x = true).
Proof.
  intros q fl en m e fk x H; unfold holds; cbn [create_pred eval_pred]; rewrite H.
  split; [intros E; inversion E; auto | intros ->; reflexivity].
Qed.

(** [Is_nan]: holds exactly when the raw float value is not NaN. *)
Theorem nan_pred_exact64 : forall q fl en m e fk x,
  eval_raw fl en m e = Some (VF64 x) ->
  (holds q fl en m (AIsNan e fk) <-> Binary.is_nan _ _ x = false).
Proof.
  intros q fl en m e fk x H; unfold holds; cbn [create_pred eval_pred]; rewrite H; cbn [option_map].
  destruct (Binary.is_nan _ _ x); split; intros E; try discriminate; reflexivity.
Qed.

Theorem nan_pred_exact32 : forall q fl en m e fk x,
  eval_raw fl en m e = Some (VF32 x) ->
  (holds q fl en m (AIsNan e fk) <-> Binary.is_nan _ _ x = false).
Proof.
  intros q fl en m e fk x H; unfold holds; cbn [create_pred eval_pred]; rewrite H; cbn [option_map].
  destruct (Binary.is_nan _ _ x); split; intros E; try discriminate; reflexivity.
Qed.

(** [Invalid_pointer]: holds exactly when the raw pointer is null or
    an object pointer (inside a live block or one past its end). *)
Theorem pointer_value_pred_exact : forall q fl en m e b o,
  eval_raw fl en m e = Some (VPtr b o) ->
  (holds q fl en m (AInvalidPointer e) <-> is_null b o || object_pointer m b o = true).
Proof.
  intros q fl en m e b o H; unfold holds; cbn [create_pred eval_pred]; rewrite H.
  split; [intros E; inversion E; auto | intros ->; reflexivity].
Qed.

(** [Invalid_bool]: holds exactly when the stored value of a valid
    [_Bool] lvalue is [0] or [1]. *)
Theorem bool_pred_exact : forall q fl en m lv b o x,
  eval_lval fl en m lv = Ok (b, o) ->
  eval_align fl en m lv = Ok tt ->
  is_scalar (typeof_lval lv) = true ->
  valid_access m b o (typeof_lval lv) = true ->
  is_bool_ty (typeof_lval lv) = true ->
  m_cont m b o = Some x ->
  (holds q fl en m (AInvalidBool lv) <-> (x = VInt 0 \/ x = VInt 1)).
Proof.
  intros q fl en m lv b o x Hl Ha Sc Va B Mc.
  assert (Rf : raw_fits (typeof_lval lv) x = match x with VInt _ => true | _ => false end).
  { unfold is_bool_ty in B; unfold raw_fits.
    destruct (unroll (typeof_lval lv)) as [|k|k w|k| | | | | |]; try discriminate B;
      destruct x; reflexivity. }
  unfold holds; cbn [create_pred eval_pred eval_term obind].
  unfold eval_traw; cbn [eval_raw]; rewrite Hl, Ha, Sc, Va, Mc, Rf; cbn [andb].
  destruct x as [z| | | |]; cbn [val_term obind eval_rel].
  - destruct (z =? 0) eqn:E0; destruct (z =? 1) eqn:E1;
      rewrite ?Z.eqb_eq, ?Z.eqb_neq in *; split; intros H;
      try discriminate; try (subst; auto); try reflexivity;
      destruct H as [H|H]; injection H as H; congruence.
  - split; [discriminate | intros [H|H]; discriminate].
  - split; [discriminate | intros [H|H]; discriminate].
  - split; [discriminate | intros [H|H]; discriminate].
  - split; [discriminate | intros [H|H]; discriminate].
Qed.
