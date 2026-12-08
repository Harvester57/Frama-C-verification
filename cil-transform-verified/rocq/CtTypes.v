(** * CtTypes: integer kinds, conversions and checked C99 arithmetic

    Shared vocabulary of CilTransform_core (Frama-C 35.0~~dev, git
    438c6df4c2): the integer kinds of the x86_64 machdep (plain [char]
    signed), bit-field kinds [KBits signed width], C99 6.3.1.2 / 6.3.1.3
    conversions (gcc implementation-defined modular reduction for signed
    targets), 6.3.1.1 integer promotions, 6.3.1.8 usual arithmetic
    conversions and checked arithmetic returning [None] on undefined
    behaviour (signed overflow, division by zero, out-of-range shifts).

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

Definition ident := Z.

Inductive ikind : Type :=
  | KBool | KChar | KUChar | KShort | KUShort | KInt | KUInt | KLong | KULong
  | KBits (sg : bool) (w : Z).

Definition ik_signed (k : ikind) : bool :=
  match k with
  | KBool | KUChar | KUShort | KUInt | KULong => false
  | KChar | KShort | KInt | KLong => true
  | KBits sg _ => sg
  end.

Definition ik_bits (k : ikind) : Z :=
  match k with
  | KBool => 1
  | KChar | KUChar => 8
  | KShort | KUShort => 16
  | KInt | KUInt => 32
  | KLong | KULong => 64
  | KBits _ w => Z.max 1 (Z.min 64 w)
  end.

Definition wrap_u (n z : Z) : Z := z mod 2 ^ n.

Definition wrap_s (n z : Z) : Z :=
  let m := z mod 2 ^ n in if 2 ^ (n - 1) <=? m then m - 2 ^ n else m.

(** C99 6.3.1.2 ([_Bool]) and 6.3.1.3 (other integer targets). *)
Definition conv (k : ikind) (z : Z) : Z :=
  match k with
  | KBool => if Z.eqb z 0 then 0 else 1
  | _ => if ik_signed k then wrap_s (ik_bits k) z else wrap_u (ik_bits k) z
  end.

Definition min_of (k : ikind) : Z :=
  match k with
  | KBool => 0
  | _ => if ik_signed k then - 2 ^ (ik_bits k - 1) else 0
  end.

Definition max_of (k : ikind) : Z :=
  match k with
  | KBool => 1
  | _ => if ik_signed k then 2 ^ (ik_bits k - 1) - 1 else 2 ^ ik_bits k - 1
  end.

Definition in_range (k : ikind) (z : Z) : bool := (min_of k <=? z) && (z <=? max_of k).

Lemma ik_bits_pos : forall k, 1 <= ik_bits k.
Proof. destruct k; simpl; lia. Qed.

Lemma wrap_u_range : forall n z, 0 <= n -> 0 <= wrap_u n z < 2 ^ n.
Proof. intros n z H; unfold wrap_u; apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; lia. Qed.

Lemma pow_pred : forall n, 1 <= n -> 2 ^ n = 2 * 2 ^ (n - 1).
Proof.
  intros n H; replace n with (Z.succ (n - 1)) at 1 by lia; rewrite Z.pow_succ_r by lia; lia.
Qed.

Lemma wrap_s_range : forall n z, 1 <= n -> - 2 ^ (n - 1) <= wrap_s n z < 2 ^ (n - 1).
Proof.
  intros n z H; unfold wrap_s.
  pose proof (pow_pred n H) as P.
  pose proof (Z.mod_pos_bound z (2 ^ n) ltac:(apply Z.pow_pos_nonneg; lia)) as B.
  destruct (Z.leb_spec (2 ^ (n - 1)) (z mod 2 ^ n)); lia.
Qed.

Lemma conv_nb : forall k z, k <> KBool ->
  conv k z = if ik_signed k then wrap_s (ik_bits k) z else wrap_u (ik_bits k) z.
Proof. intros k z H; destruct k; simpl; congruence. Qed.

Lemma min_nb : forall k, k <> KBool -> min_of k = if ik_signed k then - 2 ^ (ik_bits k - 1) else 0.
Proof. intros k H; destruct k; simpl; congruence. Qed.

Lemma max_nb : forall k, k <> KBool ->
  max_of k = if ik_signed k then 2 ^ (ik_bits k - 1) - 1 else 2 ^ ik_bits k - 1.
Proof. intros k H; destruct k; simpl; congruence. Qed.

Lemma ikind_eq_dec : forall k1 k2 : ikind, {k1 = k2} + {k1 <> k2}.
Proof. decide equality; [apply Z.eq_dec | apply bool_dec]. Qed.

Lemma conv_in_range : forall k z, in_range k (conv k z) = true.
Proof.
  intros k z; unfold in_range; apply andb_true_intro; rewrite !Z.leb_le.
  pose proof (ik_bits_pos k) as Hb.
  destruct (ikind_eq_dec k KBool) as [->|N].
  - simpl; destruct (Z.eqb z 0); lia.
  - rewrite conv_nb, min_nb, max_nb by exact N.
    destruct (ik_signed k).
    + pose proof (wrap_s_range (ik_bits k) z Hb); lia.
    + pose proof (wrap_u_range (ik_bits k) z ltac:(lia)); lia.
Qed.

Lemma wrap_u_id : forall n z, 0 <= z < 2 ^ n -> wrap_u n z = z.
Proof. intros n z H; unfold wrap_u; apply Z.mod_small; lia. Qed.

Lemma wrap_s_id : forall n z, 1 <= n -> - 2 ^ (n - 1) <= z < 2 ^ (n - 1) -> wrap_s n z = z.
Proof.
  intros n z Hn H; unfold wrap_s; pose proof (pow_pred n Hn) as P.
  destruct (Z.leb_spec 0 z) as [Z0|Z0].
  - rewrite Z.mod_small by lia; destruct (Z.leb_spec (2 ^ (n - 1)) z); lia.
  - assert (E : z mod 2 ^ n = z + 2 ^ n).
    { rewrite <- (Z.mod_small (z + 2 ^ n) (2 ^ n)) by lia.
      rewrite Zplus_mod, Z_mod_same_full, Z.add_0_r, Zmod_mod; reflexivity. }
    rewrite E; destruct (Z.leb_spec (2 ^ (n - 1)) (z + 2 ^ n)); lia.
Qed.

Lemma conv_id : forall k z, in_range k z = true -> conv k z = z.
Proof.
  intros k z H; unfold in_range in H; apply andb_prop in H; destruct H as [H1 H2];
    rewrite Z.leb_le in H1, H2.
  pose proof (ik_bits_pos k) as Hb.
  destruct (ikind_eq_dec k KBool) as [->|N].
  - simpl in *; destruct (Z.eqb_spec z 0); lia.
  - rewrite conv_nb by exact N; rewrite min_nb, max_nb in * by exact N.
    destruct (ik_signed k); [apply wrap_s_id | apply wrap_u_id]; lia.
Qed.

Lemma conv_idem : forall k z, conv k (conv k z) = conv k z.
Proof. intros; apply conv_id, conv_in_range. Qed.

Lemma conv_zero : forall k, conv k 0 = 0.
Proof.
  intro k; apply conv_id; unfold in_range; apply andb_true_intro; rewrite !Z.leb_le.
  pose proof (ik_bits_pos k) as Hb.
  destruct (ikind_eq_dec k KBool) as [->|N]; [simpl; lia|].
  rewrite min_nb, max_nb by exact N.
  destruct (ik_signed k).
  - pose proof (Z.pow_pos_nonneg 2 (ik_bits k - 1) ltac:(lia) ltac:(lia)); lia.
  - pose proof (Z.pow_pos_nonneg 2 (ik_bits k) ltac:(lia) ltac:(lia)); lia.
Qed.

(** ** Promotions and usual arithmetic conversions *)

(** C99 6.3.1.1p2: every kind whose values fit in [int] promotes to
    [int]; a 32-bit unsigned bit-field to [unsigned int]; wider
    bit-fields keep their declared [long] kind (gcc). *)
Definition promote (k : ikind) : ikind :=
  match k with
  | KBool | KChar | KUChar | KShort | KUShort => KInt
  | KBits sg w =>
      let bw := ik_bits (KBits sg w) in
      if bw <? 32 then KInt
      else if bw =? 32 then (if sg then KInt else KUInt)
      else (if sg then KLong else KULong)
  | k => k
  end.

Definition uac (k1 k2 : ikind) : ikind :=
  match promote k1, promote k2 with
  | KULong, _ | _, KULong => KULong
  | KLong, _ | _, KLong => KLong
  | KUInt, _ | _, KUInt => KUInt
  | _, _ => KInt
  end.

Inductive binop : Type :=
  | OAdd | OSub | OMul | ODiv | OMod | OShl | OShr | OAnd | OOr | OXor
  | OLt | OLe | OGt | OGe | OEq | ONe.

Definition is_cmp (o : binop) : bool :=
  match o with OLt | OLe | OGt | OGe | OEq | ONe => true | _ => false end.

(** Result kind of [a op b] (comparisons yield [int], shifts the
    promoted left operand). *)
Definition res_kind (o : binop) (k1 k2 : ikind) : ikind :=
  if is_cmp o then KInt else
  match o with OShl | OShr => promote k1 | _ => uac k1 k2 end.

(** Operand kind in which [a op b] is computed. *)
Definition op_kind (o : binop) (k1 k2 : ikind) : ikind :=
  match o with OShl | OShr => promote k1 | _ => uac k1 k2 end.

Definition b2z (b : bool) : Z := if b then 1 else 0.

(** Mathematical result, [None] when undefined (C99 6.5.5p5, 6.5.7p3-4,
    6.5p5 for signed overflow). Operands are already converted to [k]. *)
Definition arith (o : binop) (k : ikind) (a b : Z) : option Z :=
  let chk r := if ik_signed k then (if in_range k r then Some r else None) else Some (conv k r) in
  match o with
  | OAdd => chk (a + b)
  | OSub => chk (a - b)
  | OMul => chk (a * b)
  | ODiv => if Z.eqb b 0 then None else chk (Z.quot a b)
  | OMod => if Z.eqb b 0 then None
            else if ik_signed k && negb (in_range k (Z.quot a b)) then None
            else Some (Z.rem a b)
  | OShl => if (b <? 0) || (ik_bits k <=? b) then None
            else if ik_signed k then (if (a <? 0) then None else chk (Z.shiftl a b))
            else Some (conv k (Z.shiftl a b))
  | OShr => if (b <? 0) || (ik_bits k <=? b) then None else Some (Z.shiftr a b)
  | OAnd => Some (conv k (Z.land a b))
  | OOr => Some (conv k (Z.lor a b))
  | OXor => Some (conv k (Z.lxor a b))
  | OLt => Some (b2z (a <? b))
  | OLe => Some (b2z (a <=? b))
  | OGt => Some (b2z (b <? a))
  | OGe => Some (b2z (b <=? a))
  | OEq => Some (b2z (a =? b))
  | ONe => Some (b2z (negb (a =? b)))
  end.

(** Typed binary operation: convert both operands to the operation kind
    (6.3.1.8; for shifts, C99 6.5.7p3 applies integer promotion to both
    operands), compute, and report the result kind. *)
Definition binop_eval (o : binop) (k1 : ikind) (a : Z) (k2 : ikind) (b : Z) : option (Z * ikind) :=
  let k := op_kind o k1 k2 in
  let b' := match o with OShl | OShr => conv (promote k2) b | _ => conv k b end in
  match arith o k (conv k a) b' with
  | Some r => Some (r, res_kind o k1 k2)
  | None => None
  end.
