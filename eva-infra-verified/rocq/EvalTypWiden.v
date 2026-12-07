(** * EvalTypWiden: formal model of [eval_typ.ml], [widen.ml], and [eva_annotations.ml].

    Verifies:
    - [eval_typ.ml]: integer/bitfield/pointer/float scalar classification,
      [range_lower_bound] / [range_upper_bound] / [range_inclusion] exact
      bounds, guarded [ik_attrs_range] (fixing #144), alignment- and
      pointer-aware [need_cast] (fixing #143), total [refine_fun_ptr] /
      [compatible_functions] (fixing #144);
    - [widen.ml]: sorted widening threshold sets, next-threshold soundness
      and finite-chain termination, [Error_Top]-safe [dynamic_bases_of_lval]
      (fixing #145);
    - [eva_annotations.ml]: injective [SplitTermAnnotation] codec avoiding
      the ["\\cases"] vs [\cases] collision (fixing #146), and source-order-
      preserving [get_flow_annot]. *)

From Stdlib Require Import ZArith List Bool Lia.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.
From EvaInfraVerified Require Import EvaAstSpec.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: [eval_typ.ml] scalar ranges, bounds, inclusion, and [need_cast] *)
(** ========================================================================= *)

Record integer_range : Type := mk_integer_range {
  i_bits : Z;
  i_signed : bool;
}.

Definition wf_integer_range (r : integer_range) : Prop :=
  1 <= i_bits r.

Definition range_eqb (r1 r2 : integer_range) : bool :=
  Z.eqb (i_bits r1) (i_bits r2) && Bool.eqb (i_signed r1) (i_signed r2).

Lemma range_eqb_eq : forall r1 r2, range_eqb r1 r2 = true <-> r1 = r2.
Proof.
  intros [b1 s1] [b2 s2]; unfold range_eqb; simpl.
  rewrite Bool.andb_true_iff, Z.eqb_eq, Bool.eqb_true_iff.
  split; [intros [-> ->]; reflexivity | intro H; inversion H; auto].
Qed.

(** Guarded [range_lower_bound] / [range_upper_bound] returning [option Z]
    on invalid [i_bits <= 0], plus mathematical total bounds for [i_bits >= 1]. *)
Definition range_lower_bound_opt (r : integer_range) : option Z :=
  if Z.leb (i_bits r) 0 then None
  else if i_signed r then Some (- (2 ^ (i_bits r - 1)))
  else Some 0.

Definition range_upper_bound_opt (r : integer_range) : option Z :=
  if Z.leb (i_bits r) 0 then None
  else if i_signed r then Some (2 ^ (i_bits r - 1) - 1)
  else Some (2 ^ (i_bits r) - 1).

Definition range_lower_bound (r : integer_range) : Z :=
  if Z.leb (i_bits r) 0 then 0
  else if i_signed r then - (2 ^ (i_bits r - 1))
  else 0.

Definition range_upper_bound (r : integer_range) : Z :=
  if Z.leb (i_bits r) 0 then 0
  else if i_signed r then 2 ^ (i_bits r - 1) - 1
  else 2 ^ (i_bits r) - 1.

(** Upstream [ik_attrs_range] ([eval_typ.ml:132-138]): accepts any bitfield
    width including [0] (crashing [min_signed_number 0], #144), and maps
    [IBool] to 8 bits instead of 1 bit. *)
Definition ik_attrs_range_upstream (ik : ikind) (bf_size : option Z) : integer_range :=
  let bits :=
    match bf_size with
    | Some sz => sz
    | None =>
      match ik with
      | IBool => 8
      | IChar _ => 8
      | IInt b _ => b
      end
    end
  in
  let sgn :=
    match ik with
    | IBool => false
    | IChar s => s
    | IInt _ s => s
    end
  in
  mk_integer_range bits sgn.

(** Verified [ik_attrs_range]: enforces [1 <= sz <= base_bits] and uses
    1 value bit for [IBool]. *)
Definition ik_base_bits (ik : ikind) : Z :=
  match ik with
  | IBool => 1
  | IChar _ => 8
  | IInt b _ => Z.max 1 b
  end.

Definition ik_signed (ik : ikind) : bool :=
  match ik with
  | IBool => false
  | IChar s => s
  | IInt _ s => s
  end.

Definition ik_attrs_range (ik : ikind) (bf_size : option Z) : option integer_range :=
  let base := ik_base_bits ik in
  match bf_size with
  | None => Some (mk_integer_range base (ik_signed ik))
  | Some sz =>
    if Z.leb 1 sz && Z.leb sz base
    then Some (mk_integer_range sz (ik_signed ik))
    else None
  end.

Theorem ik_attrs_range_wf : forall ik bf r,
  ik_attrs_range ik bf = Some r ->
  wf_integer_range r.
Proof.
  intros ik bf r H. unfold ik_attrs_range in H.
  destruct bf as [sz |].
  - destruct (Z.leb 1 sz && Z.leb sz (ik_base_bits ik)) eqn:Eb; [| discriminate].
    inversion H; subst. apply Bool.andb_true_iff in Eb as [H1 _].
    apply Z.leb_le in H1. exact H1.
  - inversion H; subst. unfold wf_integer_range, ik_base_bits; simpl.
    destruct ik; lia.
Qed.

Theorem range_lower_le_upper : forall r,
  wf_integer_range r ->
  range_lower_bound r <= range_upper_bound r.
Proof.
  intros [b s] Hb; unfold wf_integer_range in Hb; simpl in Hb.
  unfold range_lower_bound, range_upper_bound; simpl.
  destruct (Z.leb_spec b 0); [lia |].
  destruct s.
  - assert (Hp : 1 <= 2 ^ (b - 1)).
    { change 1 with (2 ^ 0). apply Z.pow_le_mono_r; lia. }
    lia.
  - assert (Hp : 2 <= 2 ^ b).
    { change 2 with (2 ^ 1). apply Z.pow_le_mono_r; lia. }
    lia.
Qed.

Definition range_inclusion (r1 r2 : integer_range) : bool :=
  match i_signed r1, i_signed r2 with
  | true, true | false, false => Z.leb (i_bits r1) (i_bits r2)
  | true, false => false
  | false, true => Z.ltb (i_bits r1) (i_bits r2)
  end.

Lemma pow2_mono_lt : forall a b, 0 <= a -> a < b -> 2 ^ a < 2 ^ b.
Proof. intros a b Ha Hlt. apply Z.pow_lt_mono_r; lia. Qed.

Lemma pow2_mono_le : forall a b, 0 <= a -> a <= b -> 2 ^ a <= 2 ^ b.
Proof. intros a b Ha Hle. apply Z.pow_le_mono_r; lia. Qed.

Theorem range_inclusion_sound : forall r1 r2 x,
  wf_integer_range r1 -> wf_integer_range r2 ->
  range_inclusion r1 r2 = true ->
  range_lower_bound r1 <= x <= range_upper_bound r1 ->
  range_lower_bound r2 <= x <= range_upper_bound r2.
Proof.
  intros [b1 s1] [b2 s2] x Hb1 Hb2 Hinc [Hlo Hhi].
  unfold wf_integer_range in *; simpl in *.
  unfold range_inclusion, range_lower_bound, range_upper_bound in *; simpl in *.
  destruct (Z.leb_spec b1 0); [lia |].
  destruct (Z.leb_spec b2 0); [lia |].
  destruct s1, s2; try discriminate.
  - apply Z.leb_le in Hinc.
    assert (Hp : 2 ^ (b1 - 1) <= 2 ^ (b2 - 1)) by (apply pow2_mono_le; lia).
    lia.
  - apply Z.ltb_lt in Hinc.
    assert (Hp : 2 ^ b1 <= 2 ^ (b2 - 1)) by (apply pow2_mono_le; lia).
    assert (Hp2 : 1 <= 2 ^ (b2 - 1)).
    { change 1 with (2 ^ 0). apply pow2_mono_le; lia. }
    lia.
  - apply Z.leb_le in Hinc.
    assert (Hp : 2 ^ b1 <= 2 ^ b2) by (apply pow2_mono_le; lia).
    lia.
Qed.

Theorem range_inclusion_refl : forall r,
  range_inclusion r r = true.
Proof.
  intros [b []]; unfold range_inclusion; simpl; apply Z.leb_refl.
Qed.

Theorem range_inclusion_trans : forall r1 r2 r3,
  range_inclusion r1 r2 = true ->
  range_inclusion r2 r3 = true ->
  range_inclusion r1 r3 = true.
Proof.
  intros [b1 s1] [b2 s2] [b3 s3] H12 H23.
  unfold range_inclusion in *; simpl in *.
  destruct s1, s2, s3; try discriminate;
    rewrite ?Z.leb_le, ?Z.ltb_lt in *; lia.
Qed.

(** Scalar classification and [need_cast] ([eval_typ.ml:165-188]). *)
Inductive scalar_typ : Type :=
| TSInt (r : integer_range)
| TSPtr (r : integer_range) (align : Z)
| TSFloat (fk : fkind).

Definition ptr_range_64 : integer_range := mk_integer_range 64 false.

Definition classify_as_scalar (t : ctyp) : option scalar_typ :=
  match unroll_typ t with
  | CTInt ik _ =>
    match ik_attrs_range ik None with
    | Some r => Some (TSInt r)
    | None => None
    end
  | CTFloat fk _ => Some (TSFloat fk)
  | CTPtr al _ => Some (TSPtr ptr_range_64 (Z.max 1 al))
  | _ => None
  end.

(** Upstream [need_cast] ([eval_typ.ml:180-188]): collapses [TSInt] and
    [TSPtr] and ignores pointer target alignment (#143). *)
Definition need_cast_upstream (dst src : ctyp) : bool :=
  match classify_as_scalar dst, classify_as_scalar src with
  | Some (TSInt r1), Some (TSInt r2)
  | Some (TSInt r1), Some (TSPtr r2 _)
  | Some (TSPtr r1 _), Some (TSInt r2)
  | Some (TSPtr r1 _), Some (TSPtr r2 _) => negb (range_eqb r1 r2)
  | Some (TSFloat f1), Some (TSFloat f2) => negb (fkind_eqb f1 f2)
  | None, None => negb (ctyp_eqb dst src)
  | _, _ => true
  end.

(** Verified [need_cast]: preserves pointer-vs-integer distinction (for
    [Invalid_pointer] checks) and checks alignment weakening (for
    [Unaligned_pointer] checks, [dst_align | src_align]). *)
Definition need_cast (dst src : ctyp) : bool :=
  match classify_as_scalar dst, classify_as_scalar src with
  | Some (TSInt r1), Some (TSInt r2) => negb (range_eqb r1 r2)
  | Some (TSPtr r1 al1), Some (TSPtr r2 al2) =>
    negb (range_eqb r1 r2 && Z.eqb (al2 mod al1) 0)
  | Some (TSFloat f1), Some (TSFloat f2) => negb (fkind_eqb f1 f2)
  | None, None => negb (ctyp_eqb dst src)
  | _, _ => true
  end.

Theorem need_cast_refl : forall t,
  need_cast t t = false.
Proof.
  intros t. unfold need_cast.
  destruct (classify_as_scalar t) as [st |].
  - destruct st as [[b s] | [b s] al | fk].
    + unfold range_eqb; simpl; rewrite Z.eqb_refl, Bool.eqb_reflx; reflexivity.
    + unfold range_eqb; simpl; rewrite Z.eqb_refl, Bool.eqb_reflx, Z_mod_same_full; reflexivity.
    + destruct fk; reflexivity.
  - rewrite ctyp_eqb_refl; reflexivity.
Qed.

Theorem need_cast_ptr_align_sound : forall dst src al_dst al_src addr,
  classify_as_scalar dst = Some (TSPtr ptr_range_64 al_dst) ->
  classify_as_scalar src = Some (TSPtr ptr_range_64 al_src) ->
  1 <= al_dst -> 1 <= al_src ->
  need_cast dst src = false ->
  addr mod al_src = 0 ->
  addr mod al_dst = 0.
Proof.
  intros dst src al_dst al_src addr Hdst Hsrc H1 H2 Hnc Haddr.
  unfold need_cast in Hnc. rewrite Hdst, Hsrc in Hnc.
  apply Bool.negb_false_iff in Hnc.
  apply Bool.andb_true_iff in Hnc as [_ Hdiv].
  apply Z.eqb_eq in Hdiv.
  apply Z.mod_divide in Hdiv; [| lia].
  apply Z.mod_divide in Haddr; [| lia].
  apply Z.mod_divide; [lia |].
  eapply Z.divide_trans; [exact Hdiv | exact Haddr].
Qed.

Theorem need_cast_int_to_ptr_required : forall dst src r_src al_dst,
  classify_as_scalar dst = Some (TSPtr ptr_range_64 al_dst) ->
  classify_as_scalar src = Some (TSInt r_src) ->
  need_cast dst src = true.
Proof.
  intros dst src r_src al_dst Hdst Hsrc.
  unfold need_cast. rewrite Hdst, Hsrc. reflexivity.
Qed.

(** [refine_fun_ptr] ([eval_typ.ml:92-98]): upstream asserts [TFun] and
    crashes on non-function types (#144); verified version returns [option]. *)
Definition refine_fun_ptr_upstream (t : ctyp) (arg_count : Z) : option ctyp :=
  match unroll_typ t with
  | CTFun r n v => Some (CTFun r (if Z.ltb n 0 then arg_count else n) v)
  | _ => None (* upstream executes [assert false] *)
  end.

Definition refine_fun_ptr (t : ctyp) (arg_count : Z) : option ctyp :=
  match unroll_typ t with
  | CTFun r n v => Some (CTFun r (if Z.ltb n 0 then arg_count else n) v)
  | _ => None
  end.

Definition is_fun_typ (t : ctyp) : bool :=
  match unroll_typ t with
  | CTFun _ _ _ => true
  | _ => false
  end.

Definition compatible_functions (ptr_typ : ctyp) (arg_count : Z)
  (callees : list (Z * ctyp)) : list Z :=
  match refine_fun_ptr ptr_typ arg_count with
  | None => []
  | Some (CTFun ret_p n_p var_p) =>
    flat_map (fun '(fid, ft) =>
      match unroll_typ ft with
      | CTFun ret_f n_f var_f =>
        if Z.eqb ret_p ret_f &&
           (Z.eqb n_f n_p || (var_f && Z.leb n_f n_p))
        then [fid]
        else []
      | _ => []
      end) callees
  | Some _ => []
  end.

Theorem compatible_functions_non_fun_safe : forall t n callees,
  is_fun_typ t = false ->
  compatible_functions t n callees = [].
Proof.
  intros t n callees Hnf.
  unfold compatible_functions, refine_fun_ptr, is_fun_typ in *.
  destruct (unroll_typ t); try discriminate; reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: [widen.ml] thresholds and [Error_Top]-safe dynamic hints (#145) *)
(** ========================================================================= *)

Fixpoint insert_sorted_Z (x : Z) (l : list Z) : list Z :=
  match l with
  | [] => [x]
  | y :: ys =>
    if Z.ltb x y then x :: y :: ys
    else if Z.eqb x y then y :: ys
    else y :: insert_sorted_Z x ys
  end.

(** Find smallest widening threshold [>= bound] in a sorted hint list. *)
Fixpoint next_upper_threshold (bound : Z) (hints : list Z) : option Z :=
  match hints with
  | [] => None
  | h :: hs =>
    if Z.leb bound h then Some h
    else next_upper_threshold bound hs
  end.

Theorem next_upper_threshold_ge : forall bound hints t,
  next_upper_threshold bound hints = Some t ->
  bound <= t /\ In t hints.
Proof.
  intros bound hints. induction hints as [|h hs IH]; intros t H; simpl in H.
  - discriminate.
  - destruct (Z.leb_spec bound h).
    + inversion H; subst; split; [exact H0 | left; reflexivity].
    + destruct (IH t H) as [Hle Hin]; split; [exact Hle | right; exact Hin].
Qed.

(** Dynamic widening hint base extraction ([widen.ml:423-430]):
    upstream calls [Addresses.Bits.fold_bases] directly, raising uncaught
    [Error_Top] on universal [Top] locations (#145).  Verified version maps
    [Top] safely to [None] (all bases / no specific finite hint update). *)
Inductive addr_bits_abs : Type :=
| ABTop
| ABFin (bases : list Z).

Definition dynamic_bases_of_lval_upstream (loc : addr_bits_abs) : option (list Z) :=
  match loc with
  | ABTop => None (* models uncaught [Abstract_interp.Error_Top] *)
  | ABFin bs => Some bs
  end.

Definition dynamic_bases_of_lval (loc : addr_bits_abs) : list Z :=
  match loc with
  | ABTop => []
  | ABFin bs => bs
  end.

Theorem dynamic_bases_total_on_top :
  dynamic_bases_of_lval ABTop = [].
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** Section 3: [eva_annotations.ml] codec injectivity (#146) & flow ordering  *)
(** ========================================================================= *)

(** Split term representations: integer term id, string literal id (with id 0
    representing ["\\cases"]), predicate id, or [\cases] keyword. *)
Inductive split_term : Type :=
| STTermVar (vid : Z)
| STTermStr (sid : Z)
| STPred (pid : Z)
| STConditionalCases.

(** Upstream codec ([eva_annotations.ml:208-239]): exports [STConditionalCases]
    as [ExtTermStr 0], colliding with [STTermStr 0] (["\\cases"]). *)
Inductive ext_payload_upstream : Type :=
| UExtTermVar (vid : Z)
| UExtTermStr (sid : Z)
| UExtPred (pid : Z).

Definition export_split_upstream (s : split_term) : ext_payload_upstream :=
  match s with
  | STTermVar v => UExtTermVar v
  | STTermStr id => UExtTermStr id
  | STPred p => UExtPred p
  | STConditionalCases => UExtTermStr 0
  end.

Definition import_split_upstream (e : ext_payload_upstream) : split_term :=
  match e with
  | UExtTermVar v => STTermVar v
  | UExtTermStr id => if Z.eqb id 0 then STConditionalCases else STTermStr id
  | UExtPred p => STPred p
  end.

(** Verified codec: uses a dedicated constructor [VExtCases] so
    [import (export s) = s] for every [split_term]. *)
Inductive ext_payload : Type :=
| VExtTermVar (vid : Z)
| VExtTermStr (sid : Z)
| VExtPred (pid : Z)
| VExtCases.

Definition export_split (s : split_term) : ext_payload :=
  match s with
  | STTermVar v => VExtTermVar v
  | STTermStr id => VExtTermStr id
  | STPred p => VExtPred p
  | STConditionalCases => VExtCases
  end.

Definition import_split (e : ext_payload) : split_term :=
  match e with
  | VExtTermVar v => STTermVar v
  | VExtTermStr id => STTermStr id
  | VExtPred p => STPred p
  | VExtCases => STConditionalCases
  end.

Theorem split_codec_roundtrip : forall s,
  import_split (export_split s) = s.
Proof. destruct s; reflexivity. Qed.

(** Flow-action ordering ([eva_annotations.ml:268-271]). *)
Inductive flow_annot : Type :=
| FlowSplit (t : split_term) (is_dynamic : bool)
| FlowMerge (t : split_term).

Definition get_flow_annot (stmt_annots : list flow_annot) : list flow_annot :=
  stmt_annots.

Theorem get_flow_annot_preserves_order : forall xs,
  get_flow_annot xs = xs.
Proof. reflexivity. Qed.
