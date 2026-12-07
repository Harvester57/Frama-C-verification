(** * SignValue: verified model of Frama-C 34.0~beta [Sign_val] and
    [Sign_value] (kernel_base/services/abstract_interp/sign_val.ml and
    plugins/eva/src/values/sign_value.ml).

    A sign value is the three-bit record [{pos; zero; neg}]; [gamma s z]
    holds when the mathematical integer [z] is allowed by [s].  Every
    transfer function is transcribed from the upstream source and proved
    sound against the mathematical semantics of the C operators on [Z]
    (wrapping is the business of [rewrap_integer] and [forward_cast]). *)

From Stdlib Require Import ZArith Bool Lia List.
From IvalVerified Require IvalSpec.
From CvalueVerified Require Import CvalTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: The lattice                                                    *)
(** ========================================================================= *)

Record sign : Type := mk_sign {
  s_pos : bool;
  s_zero : bool;
  s_neg : bool
}.

Definition s_top : sign := mk_sign true true true.
Definition s_pos_or_zero : sign := mk_sign true true false.
Definition s_posv : sign := mk_sign true false false.
Definition s_neg_or_zero : sign := mk_sign false true true.
Definition s_negv : sign := mk_sign false false true.
Definition s_zerov : sign := mk_sign false true false.
Definition s_non_zero : sign := mk_sign true false true.
Definition s_empty : sign := mk_sign false false false.

Definition gamma (s : sign) (z : Z) : Prop :=
  (0 < z /\ Is_true (s_pos s)) \/ (z = 0 /\ Is_true (s_zero s)) \/ (z < 0 /\ Is_true (s_neg s)).

Definition sign_eqb (a b : sign) : bool :=
  Bool.eqb (s_pos a) (s_pos b) && Bool.eqb (s_zero a) (s_zero b) && Bool.eqb (s_neg a) (s_neg b).

Definition ge_zero (v : sign) : bool := negb (s_neg v).
Definition le_zero (v : sign) : bool := negb (s_pos v).

Definition s_is_included (v1 v2 : sign) : bool :=
  let bincl b1 b2 := negb b1 || b2 in
  bincl (s_pos v1) (s_pos v2) && bincl (s_zero v1) (s_zero v2) && bincl (s_neg v1) (s_neg v2).

Definition s_join (v1 v2 : sign) : sign :=
  mk_sign (s_pos v1 || s_pos v2) (s_zero v1 || s_zero v2) (s_neg v1 || s_neg v2).

(** [narrow] returns [None] for [`Bottom]. *)
Definition s_narrow (v1 v2 : sign) : option sign :=
  let r := mk_sign (s_pos v1 && s_pos v2) (s_zero v1 && s_zero v2) (s_neg v1 && s_neg v2) in
  if sign_eqb r s_empty then None else Some r.

Definition s_widen (v1 v2 : sign) : sign := s_join v1 v2.

Definition inject_int (i : Z) : sign :=
  if i <? 0 then s_negv else if 0 <? i then s_posv else s_zerov.

(** ========================================================================= *)
(** Section 2: Forward operators of [Sign_val]                               *)
(** ========================================================================= *)

Definition neg_unop (v : sign) : sign := mk_sign (s_neg v) (s_zero v) (s_pos v).

Definition bitwise_not_signed (v : sign) : sign :=
  mk_sign (s_neg v) (s_neg v) (s_pos v || s_zero v).

Definition logical_not (v : sign) : sign :=
  mk_sign (s_zero v) (s_pos v || s_neg v) false.

Definition plus (v1 v2 : sign) : sign :=
  let neg := s_neg v1 || s_neg v2 in
  let pos := s_pos v1 || s_pos v2 in
  let same_sign := (le_zero v1 && le_zero v2) || (ge_zero v1 && ge_zero v2) in
  let zero := negb same_sign || (s_zero v1 && s_zero v2) in
  mk_sign pos zero neg.

Definition mul (v1 v2 : sign) : sign :=
  mk_sign ((s_pos v1 && s_pos v2) || (s_neg v1 && s_neg v2))
          (s_zero v1 || s_zero v2)
          ((s_pos v1 && s_neg v2) || (s_neg v1 && s_pos v2)).

Definition cdiv (v1 v2 : sign) : sign :=
  mk_sign ((s_pos v1 && s_pos v2) || (s_neg v1 && s_neg v2) || s_zero v2)
          true
          ((s_pos v1 && s_neg v2) || (s_neg v1 && s_pos v2) || s_zero v2).

Definition cmod (v1 v2 : sign) : sign :=
  mk_sign (s_pos v1 || s_zero v2) true (s_neg v1 || s_zero v2).

Definition bitwise_and (v1 v2 : sign) : sign :=
  mk_sign ((s_pos v1 && (s_pos v2 || s_neg v2)) || (s_pos v2 && s_neg v1))
          (s_zero v1 || s_pos v1 || s_zero v2 || s_pos v2)
          (s_neg v1 && s_neg v2).

Definition bitwise_or (v1 v2 : sign) : sign :=
  mk_sign ((s_pos v1 && (s_pos v2 || s_zero v2)) || (s_zero v1 && s_pos v2))
          (s_zero v1 && s_zero v2)
          (s_neg v1 || s_neg v2).

Definition bitwise_xor (v1 v2 : sign) : sign :=
  mk_sign ((s_pos v1 && s_pos v2) || (s_pos v1 && s_zero v2) || (s_zero v1 && s_pos v2)
             || (s_neg v1 && s_neg v2))
          ((s_zero v1 && s_zero v2) || (s_pos v1 && s_pos v2) || (s_neg v1 && s_neg v2))
          ((s_neg v1 && (s_pos v2 || s_zero v2)) || (s_neg v2 && (s_pos v1 || s_zero v1))).

Definition logical_and (v1 v2 : sign) : sign :=
  mk_sign ((s_pos v1 || s_neg v1) && (s_pos v2 || s_neg v2)) (s_zero v1 || s_zero v2) false.

Definition logical_or (v1 v2 : sign) : sign :=
  mk_sign (s_pos v1 || s_neg v1 || s_pos v2 || s_neg v2) (s_zero v1) false.

(** ========================================================================= *)
(** Section 3: [Sign_value] transfer functions                               *)
(** ========================================================================= *)

(** Integer ranges ([Eval_typ.integer_range]). *)
Record irange : Type := mk_irange {
  ir_bits : Z;
  ir_signed : bool
}.

Definition ir_min (r : irange) : Z :=
  if ir_signed r then - 2 ^ (ir_bits r - 1) else 0.
Definition ir_max (r : irange) : Z :=
  if ir_signed r then 2 ^ (ir_bits r - 1) - 1 else 2 ^ ir_bits r - 1.
Definition wf_irange (r : irange) : Prop := 1 <= ir_bits r.

Definition range_inclusion (r1 r2 : irange) : bool :=
  (ir_min r2 <=? ir_min r1) && (ir_max r1 <=? ir_max r2).

(** Two's-complement wrap of a mathematical integer into a range. *)
Definition wrap (r : irange) (z : Z) : Z :=
  let m := z mod 2 ^ ir_bits r in
  if ir_signed r && (ir_max r <? m) then m - 2 ^ ir_bits r else m.

(** Unary operators of [Eva_ast]: the argument type of [~] is given by
    [Some r] for an integer type and [None] otherwise. *)
Inductive unop : Type := UNeg | UBNot | ULNot.

Inductive binop : Type :=
| BPlusA | BMinusA | BMult | BDiv | BMod | BShiftlt | BShiftrt
| BLt | BGt | BLe | BGe | BEq | BNe
| BBAnd | BBXor | BBOr | BLAnd | BLOr | BOther.

Definition bitwise_not (ty : option irange) (v : sign) : sign :=
  match ty with
  | Some r =>
      if ir_signed r then bitwise_not_signed v
      else mk_sign (s_pos v || s_zero v) (s_pos v) false
  | None => s_top
  end.

Definition forward_unop (ty : option irange) (op : unop) (v : sign) : option sign :=
  match op with
  | UNeg => Some (neg_unop v)
  | UBNot => Some (bitwise_not ty v)
  | ULNot => Some (logical_not v)
  end.

Definition forward_binop (op : binop) (v1 v2 : sign) : option sign :=
  match op with
  | BPlusA => Some (plus v1 v2)
  | BMinusA => Some (plus v1 (neg_unop v2))
  | BMult => Some (mul v1 v2)
  | BDiv => if sign_eqb s_zerov v2 then None else Some (cdiv v1 v2)
  | BBAnd => Some (bitwise_and v1 v2)
  | BBOr => Some (bitwise_or v1 v2)
  | BBXor => Some (bitwise_xor v1 v2)
  | BLAnd => Some (logical_and v1 v2)
  | BLOr => Some (logical_or v1 v2)
  | _ => Some s_top
  end.

Definition rewrap_integer (r : irange) (v : sign) : sign :=
  if sign_eqb v s_zerov then v else if ir_signed r then s_top else s_pos_or_zero.

(** [Eval_typ.scalar_typ]: [TSInt r], or anything else. *)
Inductive scalar_typ : Type := TSInt (r : irange) | TSOther.

Definition forward_cast (src dst : scalar_typ) (v : sign) : sign :=
  match src, dst with
  | TSInt rs, TSInt rd =>
      if sign_eqb v s_zerov then v
      else if range_inclusion rs rd then v
      else if ir_signed rd then s_top else s_pos_or_zero
  | _, _ => s_top
  end.

(** [assume_non_zero]: [`False] / [`Unknown v'] / [`True]. *)
Inductive sign_truth : Type := STFalse | STUnknown (v : sign) | STTrue.

Definition assume_non_zero (v : sign) : sign_truth :=
  if sign_eqb v s_zerov then STFalse
  else if s_zero v then STUnknown (mk_sign (s_pos v) false (s_neg v))
  else STTrue.

(** Relations ([Abstract_interp.Comp]). *)
Inductive rel : Type := RLt | RGt | RLe | RGe | REq | RNe.

Definition eval_rel (op : rel) (x y : Z) : Prop :=
  match op with
  | RLt => x < y | RGt => x > y | RLe => x <= y
  | RGe => x >= y | REq => x = y | RNe => x <> y
  end.

Definition rel_opposite (op : rel) : rel :=
  match op with
  | RLt => RGe | RGe => RLt | RLe => RGt | RGt => RLe | REq => RNe | RNe => REq
  end.

Definition rel_symmetric (op : rel) : rel :=
  match op with
  | RLt => RGt | RGt => RLt | RLe => RGe | RGe => RLe | REq => REq | RNe => RNe
  end.

(** [backward_comp_right]: [None] is [`Bottom], [Some None] is "no
    reduction", [Some (Some v)] is a reduction. *)
Definition reduced (o : option sign) : option (option sign) :=
  match o with None => None | Some v => Some (Some v) end.

Definition backward_comp_right (op : rel) (left right : sign) : option (option sign) :=
  match op with
  | REq => reduced (s_narrow left right)
  | RNe => if sign_eqb left s_zerov then reduced (s_narrow right s_non_zero) else Some None
  | RLe =>
      if ge_zero left then
        if s_zero left then reduced (s_narrow right s_pos_or_zero)
        else reduced (s_narrow right s_posv)
      else Some None
  | RLt => if ge_zero left then reduced (s_narrow right s_posv) else Some None
  | RGe =>
      if le_zero left then
        if s_zero left then reduced (s_narrow right s_neg_or_zero)
        else reduced (s_narrow right s_negv)
      else Some None
  | RGt => if le_zero left then reduced (s_narrow right s_negv) else Some None
  end.

Definition binop_rel (op : binop) : option rel :=
  match op with
  | BLt => Some RLt | BGt => Some RGt | BLe => Some RLe
  | BGe => Some RGe | BEq => Some REq | BNe => Some RNe
  | _ => None
  end.

Definition backward_binop (op : binop) (left right result : sign)
  : option (option sign * option sign) :=
  match binop_rel op with
  | Some r =>
      if sign_eqb s_zerov result then
        let op' := rel_opposite r in
        let sym := rel_symmetric op' in
        match backward_comp_right op' left right with
        | None => None
        | Some right' =>
            match backward_comp_right sym right left with
            | None => None
            | Some left' => Some (left', right')
            end
        end
      else if negb (s_zero result) then
        let sym := rel_symmetric r in
        match backward_comp_right r left right with
        | None => None
        | Some right' =>
            match backward_comp_right sym right left with
            | None => None
            | Some left' => Some (left', right')
            end
        end
      else Some (None, None)
  | None => Some (None, None)
  end.

(** Constants: [CInt64 i] gives [inject_int i], any other constant top. *)
Inductive sconst : Type := SCInt (i : Z) | SCOther.

Definition sign_constant (c : sconst) : sign :=
  match c with SCInt i => inject_int i | SCOther => s_top end.

(** ========================================================================= *)
(** Section 4: Lattice laws                                                   *)
(** ========================================================================= *)

Lemma is_true_of_eq : forall b, b = true -> Is_true b.
Proof. intros [] H; [exact I | discriminate]. Qed.

Lemma eq_of_is_true : forall b, Is_true b -> b = true.
Proof. intros [] H; [reflexivity | contradiction]. Qed.

(** Decides a goal over sign values by enumerating the flags. *)
Ltac sign_brute :=
  repeat match goal with v : sign |- _ => destruct v as [? ? ?] end;
  repeat match goal with b : bool |- _ => destruct b end;
  unfold gamma in *; simpl in *; lia.

Lemma sign_eqb_eq : forall a b, sign_eqb a b = true <-> a = b.
Proof.
  intros [p1 z1 n1] [p2 z2 n2]. unfold sign_eqb; simpl.
  destruct p1, z1, n1, p2, z2, n2; simpl; split; intros H; try discriminate; try reflexivity;
    inversion H.
Qed.

Theorem gamma_top : forall z, gamma s_top z.
Proof. intros z. unfold gamma; simpl. lia. Qed.

Theorem gamma_empty : forall z, ~ gamma s_empty z.
Proof. intros z H. unfold gamma in H; simpl in H. lia. Qed.

Theorem s_join_sound_l : forall v1 v2 z, gamma v1 z -> gamma (s_join v1 v2) z.
Proof. intros v1 v2 z H. unfold s_join. sign_brute. Qed.

Theorem s_join_sound_r : forall v1 v2 z, gamma v2 z -> gamma (s_join v1 v2) z.
Proof. intros v1 v2 z H. unfold s_join. sign_brute. Qed.

Theorem s_is_included_sound : forall v1 v2,
  s_is_included v1 v2 = true -> forall z, gamma v1 z -> gamma v2 z.
Proof.
  intros v1 v2 H z G. unfold s_is_included in H.
  repeat match goal with v : sign |- _ => destruct v as [? ? ?] end;
  repeat match goal with b : bool |- _ => destruct b end;
  simpl in H; try discriminate; unfold gamma in *; simpl in *; lia.
Qed.

Theorem s_narrow_sound : forall v1 v2 z,
  gamma v1 z -> gamma v2 z -> exists r, s_narrow v1 v2 = Some r /\ gamma r z.
Proof.
  intros [p1 z1 n1] [p2 z2 n2] z H1 H2. unfold s_narrow.
  destruct p1, z1, n1, p2, z2, n2; unfold gamma in *; simpl in *;
    first [ (exfalso; lia) | (eexists; split; [reflexivity | unfold gamma; simpl; lia]) ].
Qed.

Theorem s_narrow_reduce : forall v1 v2 r z,
  s_narrow v1 v2 = Some r -> gamma r z -> gamma v1 z /\ gamma v2 z.
Proof.
  intros [p1 z1 n1] [p2 z2 n2] r z H G. unfold s_narrow in H; simpl in H.
  destruct p1, z1, n1, p2, z2, n2; simpl in H; inversion H; subst; unfold gamma in *; simpl in *;
    split; lia.
Qed.

Theorem s_is_included_refl : forall v, s_is_included v v = true.
Proof. intros [p z n]; destruct p, z, n; reflexivity. Qed.

Theorem s_join_upper : forall v1 v2,
  s_is_included v1 (s_join v1 v2) = true /\ s_is_included v2 (s_join v1 v2) = true.
Proof. intros [p1 z1 n1] [p2 z2 n2]; destruct p1, z1, n1, p2, z2, n2; split; reflexivity. Qed.

Theorem s_join_comm : forall v1 v2, s_join v1 v2 = s_join v2 v1.
Proof. intros [p1 z1 n1] [p2 z2 n2]; destruct p1, z1, n1, p2, z2, n2; reflexivity. Qed.

Theorem inject_int_sound : forall i, gamma (inject_int i) i.
Proof.
  intros i. unfold inject_int, gamma.
  destruct (Z.ltb_spec i 0); [simpl; lia |].
  destruct (Z.ltb_spec 0 i); simpl; lia.
Qed.

Theorem inject_int_exact : forall i z, gamma (inject_int i) z ->
  (i < 0 -> z < 0) /\ (i = 0 -> z = 0) /\ (0 < i -> 0 < z).
Proof.
  intros i z G. unfold inject_int, gamma in *.
  destruct (Z.ltb_spec i 0); [simpl in G; lia |].
  destruct (Z.ltb_spec 0 i); simpl in G; lia.
Qed.

Theorem sign_constant_sound : forall i, gamma (sign_constant (SCInt i)) i.
Proof. intros i. apply inject_int_sound. Qed.

Theorem sign_constant_other_top : forall z, gamma (sign_constant SCOther) z.
Proof. intros z. apply gamma_top. Qed.

(** ========================================================================= *)
(** Section 5: Soundness of the forward operators on Z                       *)
(** ========================================================================= *)

Theorem neg_unop_sound : forall v x, gamma v x -> gamma (neg_unop v) (- x).
Proof. intros v x H. unfold neg_unop. sign_brute. Qed.

Theorem bitwise_not_signed_sound : forall v x, gamma v x -> gamma (bitwise_not_signed v) (Z.lnot x).
Proof. intros v x H. rewrite Z.lnot_eq_pred_opp. unfold bitwise_not_signed. sign_brute. Qed.

(** Unsigned [~x] in a range [r]: [ir_max r - x]. *)
Theorem bitwise_not_unsigned_sound : forall r v x,
  wf_irange r -> ir_signed r = false -> 0 <= x <= ir_max r -> gamma v x ->
  gamma (bitwise_not (Some r) v) (ir_max r - x).
Proof.
  intros r v x Hr Hs Hx H. unfold bitwise_not. rewrite Hs.
  assert (0 < ir_max r) as Hm.
  { unfold ir_max. rewrite Hs. unfold wf_irange in Hr.
    assert (P : 2 ^ 1 <= 2 ^ ir_bits r) by (apply Z.pow_le_mono_r; lia).
    simpl in P. lia. }
  sign_brute.
Qed.

Theorem logical_not_sound : forall v x, gamma v x ->
  gamma (logical_not v) (if Z.eqb x 0 then 1 else 0).
Proof. intros v x H. unfold logical_not. destruct (Z.eqb_spec x 0); sign_brute. Qed.

Theorem plus_sound : forall v1 v2 x y, gamma v1 x -> gamma v2 y -> gamma (plus v1 v2) (x + y).
Proof. intros v1 v2 x y H1 H2. unfold plus, le_zero, ge_zero. sign_brute. Qed.

Theorem minus_sound : forall v1 v2 x y, gamma v1 x -> gamma v2 y ->
  gamma (plus v1 (neg_unop v2)) (x - y).
Proof.
  intros v1 v2 x y H1 H2. replace (x - y) with (x + - y) by lia.
  apply plus_sound; [exact H1 | apply neg_unop_sound; exact H2].
Qed.

Lemma mul_sign_facts : forall x y,
  (0 < x -> 0 < y -> 0 < x * y) /\ (x < 0 -> y < 0 -> 0 < x * y) /\
  (0 < x -> y < 0 -> x * y < 0) /\ (x < 0 -> 0 < y -> x * y < 0) /\
  (x = 0 -> x * y = 0) /\ (y = 0 -> x * y = 0).
Proof. intros x y. repeat split; intros; subst; nia. Qed.

Theorem mul_sound : forall v1 v2 x y, gamma v1 x -> gamma v2 y -> gamma (mul v1 v2) (x * y).
Proof.
  intros v1 v2 x y H1 H2. pose proof (mul_sign_facts x y). unfold mul.
  sign_brute.
Qed.

Lemma quot_sign_facts : forall x y, y <> 0 ->
  (0 < Z.quot x y -> (0 < x /\ 0 < y) \/ (x < 0 /\ y < 0)) /\
  (Z.quot x y < 0 -> (0 < x /\ y < 0) \/ (x < 0 /\ 0 < y)).
Proof.
  intros x y Hy.
  destruct (Z.lt_trichotomy x 0) as [Hx|[Hx|Hx]];
  destruct (Z.lt_trichotomy y 0) as [Hy'|[Hy'|Hy']]; try lia.
  - assert (0 <= Z.quot (- x) (- y)) by (apply Z.quot_pos; lia).
    rewrite Z.quot_opp_opp in H by lia. lia.
  - assert (0 <= Z.quot (- x) y) by (apply Z.quot_pos; lia).
    rewrite Z.quot_opp_l in H by lia. lia.
  - subst. rewrite Z.quot_0_l by lia. lia.
  - subst. rewrite Z.quot_0_l by lia. lia.
  - assert (0 <= Z.quot x (- y)) by (apply Z.quot_pos; lia).
    rewrite Z.quot_opp_r in H by lia. lia.
  - assert (0 <= Z.quot x y) by (apply Z.quot_pos; lia). lia.
Qed.

Theorem cdiv_sound : forall v1 v2 x y, y <> 0 -> gamma v1 x -> gamma v2 y ->
  gamma (cdiv v1 v2) (Z.quot x y).
Proof.
  intros v1 v2 x y Hy H1 H2. pose proof (quot_sign_facts x y Hy). unfold cdiv.
  sign_brute.
Qed.

Lemma rem_sign_facts : forall x y, y <> 0 ->
  (0 < Z.rem x y -> 0 < x) /\ (Z.rem x y < 0 -> x < 0).
Proof.
  intros x y Hy. split; intros H.
  - destruct (Z.lt_trichotomy x 0) as [Hx|[Hx|Hx]]; [| subst; rewrite Z.rem_0_l in H; lia | lia].
    assert (Z.rem x y <= 0) by (apply Z.rem_nonpos; lia). lia.
  - destruct (Z.lt_trichotomy x 0) as [Hx|[Hx|Hx]]; [lia | subst; rewrite Z.rem_0_l in H; lia |].
    assert (0 <= Z.rem x y) by (apply Z.rem_nonneg; lia). lia.
Qed.

Theorem cmod_sound : forall v1 v2 x y, y <> 0 -> gamma v1 x -> gamma v2 y ->
  gamma (cmod v1 v2) (Z.rem x y).
Proof.
  intros v1 v2 x y Hy H1 H2. pose proof (rem_sign_facts x y Hy). unfold cmod.
  sign_brute.
Qed.

Lemma land_sign_facts : forall x y,
  (0 <= Z.land x y <-> 0 <= x \/ 0 <= y) /\ (x = 0 -> Z.land x y = 0) /\ (y = 0 -> Z.land x y = 0).
Proof.
  intros x y. split; [apply Z.land_nonneg |].
  split; intros ->; [apply Z.land_0_l | apply Z.land_0_r].
Qed.

Theorem bitwise_and_sound : forall v1 v2 x y, gamma v1 x -> gamma v2 y ->
  gamma (bitwise_and v1 v2) (Z.land x y).
Proof.
  intros v1 v2 x y H1 H2. pose proof (land_sign_facts x y). unfold bitwise_and.
  sign_brute.
Qed.

Lemma lor_sign_facts : forall x y,
  (0 <= Z.lor x y <-> 0 <= x /\ 0 <= y) /\ (Z.lor x y = 0 <-> x = 0 /\ y = 0).
Proof. intros x y. split; [apply Z.lor_nonneg | apply Z.lor_eq_0_iff]. Qed.

Theorem bitwise_or_sound : forall v1 v2 x y, gamma v1 x -> gamma v2 y ->
  gamma (bitwise_or v1 v2) (Z.lor x y).
Proof.
  intros v1 v2 x y H1 H2. pose proof (lor_sign_facts x y). unfold bitwise_or.
  sign_brute.
Qed.

Lemma lxor_sign_facts : forall x y,
  (0 <= Z.lxor x y <-> (0 <= x <-> 0 <= y)) /\ (Z.lxor x y = 0 <-> x = y).
Proof. intros x y. split; [apply Z.lxor_nonneg | apply Z.lxor_eq_0_iff]. Qed.

Theorem bitwise_xor_sound : forall v1 v2 x y, gamma v1 x -> gamma v2 y ->
  gamma (bitwise_xor v1 v2) (Z.lxor x y).
Proof.
  intros v1 v2 x y H1 H2. pose proof (lxor_sign_facts x y). unfold bitwise_xor.
  sign_brute.
Qed.

Theorem logical_and_sound : forall v1 v2 x y, gamma v1 x -> gamma v2 y ->
  gamma (logical_and v1 v2) (if negb (Z.eqb x 0) && negb (Z.eqb y 0) then 1 else 0).
Proof.
  intros v1 v2 x y H1 H2. unfold logical_and.
  destruct (Z.eqb_spec x 0), (Z.eqb_spec y 0); simpl; sign_brute.
Qed.

Theorem logical_or_sound : forall v1 v2 x y, gamma v1 x -> gamma v2 y ->
  gamma (logical_or v1 v2) (if negb (Z.eqb x 0) || negb (Z.eqb y 0) then 1 else 0).
Proof.
  intros v1 v2 x y H1 H2. unfold logical_or.
  destruct (Z.eqb_spec x 0), (Z.eqb_spec y 0); simpl; sign_brute.
Qed.

(** [logical_or] keeps [zero] whenever the left operand may be zero: sound,
    but less precise than [zero := zero1 && zero2] (rejected candidate). *)
Theorem logical_or_zero_imprecise : s_zero (logical_or s_zerov s_posv) = true.
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** Section 6: Wrapping, casts, alarms and backward propagation              *)
(** ========================================================================= *)

Lemma pow2_pos : forall n, 0 <= n -> 0 < 2 ^ n.
Proof. intros n Hn. apply Z.pow_pos_nonneg; lia. Qed.

Lemma wrap_unsigned_range : forall r z, ir_signed r = false -> 0 <= ir_bits r ->
  0 <= wrap r z <= ir_max r.
Proof.
  intros r z Hs Hb. unfold wrap, ir_max. rewrite Hs. simpl.
  pose proof (pow2_pos (ir_bits r) Hb).
  pose proof (Z.mod_pos_bound z (2 ^ ir_bits r) H). lia.
Qed.

Lemma wrap_zero : forall r, 1 <= ir_bits r -> wrap r 0 = 0.
Proof.
  intros r Hb. unfold wrap. rewrite Z.mod_0_l by (pose proof (pow2_pos (ir_bits r)); lia).
  unfold ir_max. destruct (ir_signed r); simpl; [| reflexivity].
  assert (P : 2 ^ 0 <= 2 ^ (ir_bits r - 1)) by (apply Z.pow_le_mono_r; lia).
  simpl in P. destruct (Z.ltb_spec (2 ^ (ir_bits r - 1) - 1) 0); [lia | reflexivity].
Qed.

Theorem rewrap_integer_sound : forall r v z, wf_irange r -> gamma v z ->
  gamma (rewrap_integer r v) (wrap r z).
Proof.
  intros r v z Hr H. unfold rewrap_integer.
  destruct (sign_eqb v s_zerov) eqn:E.
  - apply sign_eqb_eq in E. subst. unfold gamma in H; simpl in H.
    assert (z = 0) by lia. subst. rewrite wrap_zero by exact Hr. unfold gamma; simpl; lia.
  - destruct (ir_signed r) eqn:S; [apply gamma_top |].
    pose proof (wrap_unsigned_range r z S) as R. unfold wf_irange in Hr.
    unfold gamma; simpl. lia.
Qed.

Lemma wrap_in_range : forall r z, wf_irange r -> ir_min r <= z <= ir_max r -> wrap r z = z.
Proof.
  intros r z Hr Hz. unfold wf_irange, wrap, ir_min, ir_max in *.
  assert (Hp : 2 ^ ir_bits r = 2 * 2 ^ (ir_bits r - 1)).
  { replace (ir_bits r) with (Z.succ (ir_bits r - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. lia. }
  pose proof (pow2_pos (ir_bits r - 1) ltac:(lia)) as P.
  destruct (ir_signed r); simpl.
  - destruct (Z.leb_spec 0 z).
    + rewrite Z.mod_small by lia.
      destruct (Z.ltb_spec (2 ^ (ir_bits r - 1) - 1) z); [lia | reflexivity].
    + replace (z mod 2 ^ ir_bits r) with (z + 2 ^ ir_bits r).
      * destruct (Z.ltb_spec (2 ^ (ir_bits r - 1) - 1) (z + 2 ^ ir_bits r)); lia.
      * symmetry. rewrite <- (Z.mod_small (z + 2 ^ ir_bits r) (2 ^ ir_bits r)) by lia.
        rewrite Zplus_mod, Z_mod_same_full, Z.add_0_r, Zmod_mod. reflexivity.
  - rewrite Z.mod_small by lia. reflexivity.
Qed.

Theorem wrap_range : forall r z, wf_irange r -> ir_min r <= wrap r z <= ir_max r.
Proof.
  intros r z Hr. unfold wf_irange, wrap, ir_min, ir_max in *.
  assert (Hp : 2 ^ ir_bits r = 2 * 2 ^ (ir_bits r - 1)).
  { replace (ir_bits r) with (Z.succ (ir_bits r - 1)) at 1 by lia. rewrite Z.pow_succ_r by lia. lia. }
  pose proof (pow2_pos (ir_bits r - 1) ltac:(lia)) as P.
  pose proof (Z.mod_pos_bound z (2 ^ ir_bits r) ltac:(lia)) as M.
  destruct (ir_signed r); simpl.
  - destruct (Z.ltb_spec (2 ^ (ir_bits r - 1) - 1) (z mod 2 ^ ir_bits r)); lia.
  - lia.
Qed.

Theorem forward_cast_sound : forall rs rd v z,
  wf_irange rs -> wf_irange rd -> ir_min rs <= z <= ir_max rs -> gamma v z ->
  gamma (forward_cast (TSInt rs) (TSInt rd) v) (wrap rd z).
Proof.
  intros rs rd v z Hs Hd Hz H. unfold forward_cast.
  destruct (sign_eqb v s_zerov) eqn:E.
  - apply sign_eqb_eq in E. subst. unfold gamma in H; simpl in H.
    assert (z = 0) by lia. subst. rewrite wrap_zero by exact Hd. unfold gamma; simpl; lia.
  - destruct (range_inclusion rs rd) eqn:I.
    + unfold range_inclusion in I. apply andb_prop in I as [I1 I2].
      apply Z.leb_le in I1. apply Z.leb_le in I2.
      rewrite wrap_in_range by (assumption || lia). exact H.
    + destruct (ir_signed rd) eqn:S; [apply gamma_top |].
      pose proof (wrap_unsigned_range rd z S) as R. unfold wf_irange in Hd.
      unfold gamma; simpl. lia.
Qed.

Theorem forward_cast_other_sound : forall src dst v z,
  (src = TSOther \/ dst = TSOther) -> gamma (forward_cast src dst v) z.
Proof.
  intros src dst v z [-> | ->]; [| destruct src]; apply gamma_top.
Qed.

Theorem assume_non_zero_sound : forall v z, gamma v z -> z <> 0 ->
  match assume_non_zero v with
  | STFalse => False
  | STUnknown v' => gamma v' z
  | STTrue => True
  end.
Proof.
  intros v z H Hz. unfold assume_non_zero.
  destruct (sign_eqb v s_zerov) eqn:E.
  - apply sign_eqb_eq in E. subst. unfold gamma in H; simpl in H. lia.
  - destruct v as [p zz n]. destruct zz, p, n; simpl; try exact I; unfold gamma in *; simpl in *; lia.
Qed.

Theorem assume_non_zero_false_complete : forall v,
  assume_non_zero v = STFalse -> forall z, gamma v z -> z = 0.
Proof.
  intros v E z H. unfold assume_non_zero in E.
  destruct (sign_eqb v s_zerov) eqn:Q; [| destruct (s_zero v); discriminate].
  apply sign_eqb_eq in Q. subst. unfold gamma in H; simpl in H. lia.
Qed.

(** [backward_comp_right op left right] reduces [right] knowing that
    [x op y] holds for [x] in [left] and [y] in [right]. *)
Definition comp_result_ok (o : option (option sign)) (y : Z) : Prop :=
  match o with
  | None => False
  | Some None => True
  | Some (Some r) => gamma r y
  end.

Theorem backward_comp_right_sound : forall op left right x y,
  gamma left x -> gamma right y -> eval_rel op x y ->
  comp_result_ok (backward_comp_right op left right) y.
Proof.
  intros op left right x y Hl Hr Hop.
  destruct left as [lp lz ln], right as [rp rz rn].
  destruct op; simpl in Hop;
    destruct lp, lz, ln, rp, rz, rn; unfold gamma in Hl, Hr; simpl in Hl, Hr;
    simpl; unfold gamma; simpl; lia.
Qed.

Lemma rel_opposite_sound : forall op x y, ~ eval_rel op x y -> eval_rel (rel_opposite op) x y.
Proof. intros [] x y H; simpl in *; lia. Qed.

Lemma rel_symmetric_sound : forall op x y, eval_rel op x y -> eval_rel (rel_symmetric op) y x.
Proof. intros [] x y H; simpl in *; lia. Qed.

Definition cmp_value (op : rel) (x y : Z) : Z :=
  match op with
  | RLt => if x <? y then 1 else 0
  | RGt => if y <? x then 1 else 0
  | RLe => if x <=? y then 1 else 0
  | RGe => if y <=? x then 1 else 0
  | REq => if x =? y then 1 else 0
  | RNe => if x =? y then 0 else 1
  end.

Lemma cmp_value_iff : forall op x y, cmp_value op x y = 1 <-> eval_rel op x y.
Proof.
  intros [] x y; simpl.
  - destruct (Z.ltb_spec x y); split; intros; lia.
  - destruct (Z.ltb_spec y x); split; intros; lia.
  - destruct (Z.leb_spec x y); split; intros; lia.
  - destruct (Z.leb_spec y x); split; intros; lia.
  - destruct (Z.eqb_spec x y); split; intros; lia.
  - destruct (Z.eqb_spec x y); split; intros; lia.
Qed.

Lemma cmp_value_01 : forall op x y, cmp_value op x y = 0 \/ cmp_value op x y = 1.
Proof.
  intros [] x y; simpl;
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; auto.
Qed.

Definition opt_ok (o : option sign) (z : Z) : Prop :=
  match o with None => True | Some r => gamma r z end.

(** [backward_binop]: whenever [x op y] evaluates to a value of [result],
    the reductions keep [x] and [y]. *)
Theorem backward_binop_sound : forall op r left right result x y,
  binop_rel op = Some r ->
  gamma left x -> gamma right y -> gamma result (cmp_value r x y) ->
  exists l' r', backward_binop op left right result = Some (l', r') /\ opt_ok l' x /\ opt_ok r' y.
Proof.
  intros op r left right result x y Hop Hl Hr Hres.
  unfold backward_binop. rewrite Hop.
  destruct (sign_eqb s_zerov result) eqn:Z0.
  - apply sign_eqb_eq in Z0. subst result. unfold gamma in Hres; simpl in Hres.
    assert (~ eval_rel r x y) as NR by (rewrite <- cmp_value_iff; lia).
    pose proof (rel_opposite_sound r x y NR) as Ro.
    pose proof (backward_comp_right_sound (rel_opposite r) left right x y Hl Hr Ro) as B1.
    pose proof (backward_comp_right_sound (rel_symmetric (rel_opposite r)) right left y x Hr Hl
                  (rel_symmetric_sound _ _ _ Ro)) as B2.
    destruct (backward_comp_right (rel_opposite r) left right) as [o1|]; [| contradiction].
    destruct (backward_comp_right (rel_symmetric (rel_opposite r)) right left) as [o2|]; [| contradiction].
    exists o2, o1. split; [reflexivity |]. split; destruct o1, o2; simpl in *; auto.
  - destruct (negb (s_zero result)) eqn:NZ.
    + assert (cmp_value r x y = 1) as C.
      { destruct (cmp_value_01 r x y) as [E|E]; [| exact E].
        rewrite E in Hres. unfold gamma in Hres. apply negb_true_iff in NZ. rewrite NZ in Hres.
        simpl in Hres. lia. }
      apply cmp_value_iff in C.
      pose proof (backward_comp_right_sound r left right x y Hl Hr C) as B1.
      pose proof (backward_comp_right_sound (rel_symmetric r) right left y x Hr Hl
                    (rel_symmetric_sound _ _ _ C)) as B2.
      destruct (backward_comp_right r left right) as [o1|]; [| contradiction].
      destruct (backward_comp_right (rel_symmetric r) right left) as [o2|]; [| contradiction].
      exists o2, o1. split; [reflexivity |]. split; destruct o1, o2; simpl in *; auto.
    + exists None, None. split; [reflexivity | split; exact I].
Qed.

Theorem backward_binop_other : forall op left right result,
  binop_rel op = None -> backward_binop op left right result = Some (None, None).
Proof. intros op left right result H. unfold backward_binop. rewrite H. reflexivity. Qed.

(** ========================================================================= *)
(** Section 7: Forward transfer functions of [Sign_value]                    *)
(** ========================================================================= *)

(** Mathematical result of a binary operator (division and remainder by
    zero are undefined, [None]). *)
Definition math_binop (op : binop) (x y : Z) : option Z :=
  match op with
  | BPlusA => Some (x + y)
  | BMinusA => Some (x - y)
  | BMult => Some (x * y)
  | BDiv => if y =? 0 then None else Some (Z.quot x y)
  | BMod => if y =? 0 then None else Some (Z.rem x y)
  | BShiftlt => Some (Z.shiftl x y)
  | BShiftrt => Some (Z.shiftr x y)
  | BLt => Some (cmp_value RLt x y)
  | BGt => Some (cmp_value RGt x y)
  | BLe => Some (cmp_value RLe x y)
  | BGe => Some (cmp_value RGe x y)
  | BEq => Some (cmp_value REq x y)
  | BNe => Some (cmp_value RNe x y)
  | BBAnd => Some (Z.land x y)
  | BBXor => Some (Z.lxor x y)
  | BBOr => Some (Z.lor x y)
  | BLAnd => Some (if negb (x =? 0) && negb (y =? 0) then 1 else 0)
  | BLOr => Some (if negb (x =? 0) || negb (y =? 0) then 1 else 0)
  | BOther => None
  end.

Theorem forward_binop_sound : forall op v1 v2 x y z,
  gamma v1 x -> gamma v2 y -> math_binop op x y = Some z ->
  exists r, forward_binop op v1 v2 = Some r /\ gamma r z.
Proof.
  intros op v1 v2 x y z H1 H2 E.
  destruct op; simpl in E.
  all: try (revert E; destruct (y =? 0) eqn:Y0; intros E; [discriminate |];
            apply Z.eqb_neq in Y0).
  all: inversion E; subst; simpl forward_binop.
  all: first
    [ eexists; split; [reflexivity | apply gamma_top]
    | eexists; split; [reflexivity |
        first [ apply minus_sound | apply plus_sound | apply mul_sound | apply bitwise_and_sound
              | apply bitwise_or_sound | apply bitwise_xor_sound | apply logical_and_sound
              | apply logical_or_sound ]; assumption]
    | destruct (sign_eqb s_zerov v2) eqn:Q;
      [ apply sign_eqb_eq in Q; subst; unfold gamma in H2; simpl in H2; lia
      | eexists; split; [reflexivity | apply cdiv_sound; assumption] ] ].
Qed.

Theorem forward_div_by_zero_bottom : forall v1, forward_binop BDiv v1 s_zerov = None.
Proof. intros v1. reflexivity. Qed.

Theorem forward_unop_sound_neg : forall ty v x, gamma v x ->
  exists r, forward_unop ty UNeg v = Some r /\ gamma r (- x).
Proof. intros ty v x H. eexists; split; [reflexivity | apply neg_unop_sound; exact H]. Qed.

Theorem forward_unop_sound_lnot : forall ty v x, gamma v x ->
  exists r, forward_unop ty ULNot v = Some r /\ gamma r (if Z.eqb x 0 then 1 else 0).
Proof. intros ty v x H. eexists; split; [reflexivity | apply logical_not_sound; exact H]. Qed.

Theorem forward_unop_sound_bnot_signed : forall r v x, ir_signed r = true -> gamma v x ->
  exists s, forward_unop (Some r) UBNot v = Some s /\ gamma s (Z.lnot x).
Proof.
  intros r v x Hs H. eexists; split; [reflexivity |].
  unfold bitwise_not. rewrite Hs. apply bitwise_not_signed_sound. exact H.
Qed.

(** ========================================================================= *)
(** Section 8: Reduced product with the Cvalue abstraction ([Ival])           *)
(** ========================================================================= *)

Definition itv_sign (iv : IvalSpec.itv) : sign :=
  mk_sign
    (match IvalSpec.max iv with None => true | Some b => 0 <? b end)
    (match IvalSpec.min iv, IvalSpec.max iv with
     | Some a, Some b => (a <=? 0) && (0 <=? b)
     | Some a, None => a <=? 0
     | None, Some b => 0 <=? b
     | None, None => true
     end)
    (match IvalSpec.min iv with None => true | Some a => a <? 0 end).

Definition set_sign (s : list Z) : sign :=
  mk_sign (existsb (fun z => 0 <? z) s) (existsb (fun z => z =? 0) s) (existsb (fun z => z <? 0) s).

(** Sign abstraction of an integer [Ival]; floats give top. *)
Definition sign_of_ival (v : ival) : sign :=
  match v with
  | ISet s => set_sign s
  | ITop iv => itv_sign iv
  | IFloat32 _ | IFloat64 _ => s_top
  end.

Theorem sign_of_ival_sound : forall v z, gamma_ival_int v z -> gamma (sign_of_ival v) z.
Proof.
  intros v z H. unfold gamma_ival_int, gamma_ival in H.
  destruct v as [s | f | f | iv]; simpl in H; try contradiction.
  - unfold gamma, set_sign; simpl.
    destruct (Z.lt_trichotomy z 0) as [L|[L|L]].
    + right; right. split; [exact L |]. apply is_true_of_eq. apply existsb_exists.
      exists z. split; [exact H | apply Z.ltb_lt; exact L].
    + right; left. split; [exact L |]. apply is_true_of_eq. apply existsb_exists.
      exists z. split; [exact H | apply Z.eqb_eq; exact L].
    + left. split; [exact L |]. apply is_true_of_eq. apply existsb_exists.
      exists z. split; [exact H | apply Z.ltb_lt; exact L].
  - unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge in H. destruct H as [Hmin [Hmax _]].
    unfold gamma, itv_sign; simpl.
    destruct (Z.lt_trichotomy z 0) as [L|[L|L]].
    + right; right. split; [exact L |]. apply is_true_of_eq.
      destruct (IvalSpec.min iv); [apply Z.ltb_lt; lia | reflexivity].
    + right; left. split; [exact L |]. apply is_true_of_eq. subst.
      destruct (IvalSpec.min iv), (IvalSpec.max iv); simpl;
        rewrite ?andb_true_iff, ?Z.leb_le; try split; lia || reflexivity.
    + left. split; [exact L |]. apply is_true_of_eq.
      destruct (IvalSpec.max iv); [apply Z.ltb_lt; lia | reflexivity].
Qed.

(** Concretization of the (Cvalue, Sign) product: the intersection. *)
Definition gamma_product (cv : ival) (s : sign) (z : Z) : Prop :=
  gamma_ival_int cv z /\ gamma s z.

(** Reduction of the sign component by the Cvalue component. *)
Definition reduce_product (cv : ival) (s : sign) : option sign :=
  s_narrow s (sign_of_ival cv).

Theorem reduce_product_sound : forall cv s z, gamma_product cv s z ->
  exists s', reduce_product cv s = Some s' /\ gamma_product cv s' z.
Proof.
  intros cv s z [Hc Hs]. unfold reduce_product.
  destruct (s_narrow_sound s (sign_of_ival cv) z Hs (sign_of_ival_sound cv z Hc)) as [r [E G]].
  exists r. split; [exact E | split; assumption].
Qed.

Theorem reduce_product_bottom : forall cv s,
  reduce_product cv s = None -> forall z, ~ gamma_product cv s z.
Proof.
  intros cv s E z G. destruct (reduce_product_sound cv s z G) as [s' [E' _]]. congruence.
Qed.

Theorem reduce_product_refines : forall cv s s' z,
  reduce_product cv s = Some s' -> gamma s' z -> gamma s z.
Proof. intros cv s s' z E G. exact (proj1 (s_narrow_reduce _ _ _ _ E G)). Qed.
