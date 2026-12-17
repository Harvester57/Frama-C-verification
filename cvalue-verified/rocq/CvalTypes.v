From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec.
From FvalVerified Require Import FvalFloat FvalSpec.
From OffsetmapVerified Require Import TrOffset.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Canonical core types and concrete semantics for Cvalue_core.              *)
(** All constructors are strictly non-dependent so OCaml extraction produces  *)
(** zero Obj.magic and zero assert false.                                     *)
(** ========================================================================= *)

(** Standard bottom-lifting option type for Cvalue_core. *)
Inductive cval_or_bottom (A : Type) : Type :=
| CVBot : cval_or_bottom A
| CVVal : A -> cval_or_bottom A.

Arguments CVBot {A}.
Arguments CVVal {A} _.

(** Comparison relation (shared across integer, float, and pointer ops). *)
Inductive crel : Type :=
| CLt | CLe | CGt | CGe | CEq | CNe.

Definition crel_to_ival (r : crel) : IvalSpec.relation :=
  match r with
  | CLt => IvalSpec.Lt
  | CLe => IvalSpec.Le
  | CGt => IvalSpec.Gt
  | CGe => IvalSpec.Ge
  | CEq => IvalSpec.Eq
  | CNe => IvalSpec.Ne
  end.

Definition crel_to_fval (r : crel) : FvalFloat.relation :=
  match r with
  | CLt => FvalFloat.Lt
  | CLe => FvalFloat.Le
  | CGt => FvalFloat.Gt
  | CGe => FvalFloat.Ge
  | CEq => FvalFloat.Eq
  | CNe => FvalFloat.Ne
  end.

Definition eval_crel (r : crel) (x y : Z) : Prop :=
  IvalSpec.eval_rel (crel_to_ival r) x y.

Definition eval_crel_bool (r : crel) (x y : Z) : bool :=
  match r with
  | CLt => x <? y
  | CLe => x <=? y
  | CGt => y <? x
  | CGe => y <=? x
  | CEq => x =? y
  | CNe => negb (x =? y)
  end.

Lemma eval_crel_bool_spec : forall r x y,
  eval_crel_bool r x y = true <-> eval_crel r x y.
Proof.
  intros [] x y; unfold eval_crel_bool, eval_crel, IvalSpec.eval_rel; simpl;
    try rewrite Z.ltb_lt; try rewrite Z.leb_le; try rewrite Z.eqb_eq;
    try (rewrite negb_true_iff, Z.eqb_neq); lia.
Qed.

(** Three-valued abstract truth. *)
Inductive ctruth : Type :=
| CTTrue
| CTFalse
| CTUnknown.

Definition ctruth_of_ival (t : IvalSpec.truth) : ctruth :=
  match t with
  | IvalSpec.True => CTTrue
  | IvalSpec.False => CTFalse
  | IvalSpec.Unknown => CTUnknown
  end.

Definition ctruth_of_fval (t : FvalSpec.truth) : ctruth :=
  match t with
  | FvalSpec.True => CTTrue
  | FvalSpec.False => CTFalse
  | FvalSpec.Unknown => CTUnknown
  end.

Definition ctruth_join (t1 t2 : ctruth) : ctruth :=
  match t1, t2 with
  | CTTrue, CTTrue => CTTrue
  | CTFalse, CTFalse => CTFalse
  | _, _ => CTUnknown
  end.

(** Alarm truth carrying a reduced abstract value on Unknown. *)
Inductive atruth (A : Type) : Type :=
| TTrue : atruth A
| TFalse : atruth A
| TUnknown : A -> atruth A.

Arguments TTrue {A}.
Arguments TFalse {A}.
Arguments TUnknown {A} _.

Definition atruth_sound {A C : Type}
  (wf_A : A -> Prop) (gamma_A : A -> C -> Prop)
  (P : C -> Prop) (v : A) (res : atruth A) : Prop :=
  match res with
  | TTrue => forall c, gamma_A v c -> P c
  | TFalse => forall c, gamma_A v c -> ~ P c
  | TUnknown r => wf_A r /\ (forall c, gamma_A v c -> P c -> gamma_A r c)
  end.

(** ========================================================================= *)
(** Sorted strictly ascending integer list invariant (for Int_set & BaseSet). *)
(** ========================================================================= *)

Fixpoint sorted_strict (l : list Z) : Prop :=
  match l with
  | [] => Logic.True
  | x :: xs =>
      match xs with
      | [] => Logic.True
      | y :: _ => x < y /\ sorted_strict xs
      end
  end.

Lemma sorted_strict_tail : forall x xs,
  sorted_strict (x :: xs) -> sorted_strict xs.
Proof.
  intros x [| y ys] H; simpl in *; [exact I | destruct H; assumption].
Qed.

Lemma sorted_strict_hd_lt : forall x xs z,
  sorted_strict (x :: xs) -> In z xs -> x < z.
Proof.
  intros x xs. revert x.
  induction xs as [| y ys IH]; intros x z Hsort Hin; simpl in *.
  - contradiction.
  - destruct Hsort as [Hxy Hys].
    destruct Hin as [Heq | Hin'].
    + subst; lia.
    + specialize (IH y z Hys Hin'). lia.
Qed.

Lemma sorted_strict_NoDup : forall l,
  sorted_strict l -> NoDup l.
Proof.
  induction l as [| x xs IH]; intros Hsort.
  - constructor.
  - constructor.
    + intro Hin. pose proof (sorted_strict_hd_lt x xs x Hsort Hin). lia.
    + apply IH. eapply sorted_strict_tail; eauto.
Qed.

(** ========================================================================= *)
(** Tier 1: Int_set and Unified Ival                                          *)
(** ========================================================================= *)

Definition int_set : Type := list Z.

Definition default_small_cardinal : Z := 8.

Definition wf_int_set (sc : Z) (s : int_set) : Prop :=
  sorted_strict s /\ Z.of_nat (length s) <= sc.

Definition gamma_int_set (s : int_set) (z : Z) : Prop :=
  In z s.

(** Non-dependent unified Ival:
    - [ISet []] is canonical Bottom.
    - [IFloat32 fv] holds an IEEE-754 binary32 interval (prec=24, emax=128).
    - [IFloat64 fv] holds an IEEE-754 binary64 interval (prec=53, emax=1024).
    - [ITop iv] holds a non-empty integer congruence interval from [IvalSpec.itv]. *)
Inductive ival : Type :=
| ISet (s : int_set)
| IFloat32 (fv : FvalSpec.fval 24 128)
| IFloat64 (fv : FvalSpec.fval 53 1024)
| ITop (iv : IvalSpec.itv).

Definition wf_ival (sc : Z) (v : ival) : Prop :=
  match v with
  | ISet s => wf_int_set sc s
  | IFloat32 fv => FvalSpec.wf fv
  | IFloat64 fv => FvalSpec.wf fv
  | ITop iv => IvalSpec.wf iv
  end.

Definition ival_non_bottom (v : ival) : Prop :=
  match v with
  | ISet [] => Logic.False
  | _ => Logic.True
  end.

Definition ival_is_int_only (v : ival) : Prop :=
  match v with
  | ISet _ | ITop _ => Logic.True
  | IFloat32 _ | IFloat64 _ => Logic.False
  end.

Inductive cscalar : Type :=
| CSInt (z : Z)
| CSFloat32 (f : flt 24 128)
| CSFloat64 (f : flt 53 1024).

Definition gamma_ival (v : ival) (c : cscalar) : Prop :=
  match v, c with
  | ISet s, CSInt z => In z s
  | ISet s, CSFloat32 f => In 0 s /\ f = flt_pos_zero 24 128
  | ISet s, CSFloat64 f => In 0 s /\ f = flt_pos_zero 53 1024
  | IFloat32 fv, CSFloat32 f => FvalSpec.gamma fv f
  | IFloat64 fv, CSFloat64 f => FvalSpec.gamma fv f
  | ITop iv, CSInt z => IvalSpec.gamma iv z
  | ITop iv, CSFloat32 f => IvalSpec.gamma iv 0 /\ f = flt_pos_zero 24 128
  | ITop iv, CSFloat64 f => IvalSpec.gamma iv 0 /\ f = flt_pos_zero 53 1024
  | _, _ => Logic.False
  end.

Definition gamma_ival_int (v : ival) (z : Z) : Prop :=
  gamma_ival v (CSInt z).

Definition gamma_ival_f32 (v : ival) (f : flt 24 128) : Prop :=
  gamma_ival v (CSFloat32 f).

Definition gamma_ival_f64 (v : ival) (f : flt 53 1024) : Prop :=
  gamma_ival v (CSFloat64 f).

(** ========================================================================= *)
(** Tier 2: Addresses.Bytes & Cvalue.V                                        *)
(** ========================================================================= *)

Definition base_id : Type := Z.
Definition base_null : base_id := 0.
Definition base_env : Type := base_id -> TrOffset.base_validity.

Inductive base_set : Type :=
| BSTop
| BSFin (bs : list base_id).

Definition wf_base_set (bs : base_set) : Prop :=
  match bs with
  | BSTop => Logic.True
  | BSFin l => sorted_strict l /\ Forall (fun b => 0 < b) l
  end.

Definition base_set_mem (b : base_id) (bs : base_set) : Prop :=
  match bs with
  | BSTop => 0 < b
  | BSFin l => In b l
  end.

Definition base_set_subset (bs1 bs2 : base_set) : Prop :=
  forall b, base_set_mem b bs1 -> base_set_mem b bs2.

Definition origin : Type := Z.

Inductive cval : Type :=
| CVTop (bs : base_set) (org : origin)
| CVMap (m : list (base_id * ival)).

Fixpoint map_lookup (b : base_id) (m : list (base_id * ival)) : option ival :=
  match m with
  | [] => None
  | (k, v) :: rest =>
      if Z.eqb k b then Some v
      else if Z.ltb b k then None
      else map_lookup b rest
  end.

Definition wf_cval_entry (sc : Z) (kv : base_id * ival) : Prop :=
  0 <= fst kv /\
  wf_ival sc (snd kv) /\
  ival_non_bottom (snd kv) /\
  (0 < fst kv -> ival_is_int_only (snd kv)).

Definition wf_cval (sc : Z) (cv : cval) : Prop :=
  match cv with
  | CVTop bs _ => wf_base_set bs
  | CVMap m =>
      sorted_strict (map fst m) /\
      Forall (wf_cval_entry sc) m
  end.

Inductive cval_conc : Type :=
| CCInt (z : Z)
| CCFloat32 (f : flt 24 128)
| CCFloat64 (f : flt 53 1024)
| CCPtr (b : base_id) (ofs : Z)
| CCGarbled (bs : base_set).

Definition gamma_cval (cv : cval) (c : cval_conc) : Prop :=
  match cv with
  | CVTop bs _ =>
      match c with
      | CCInt _ => Logic.True
      | CCFloat32 _ => Logic.True
      | CCFloat64 _ => Logic.True
      | CCPtr b _ => 0 < b /\ base_set_mem b bs
      | CCGarbled bs' => base_set_subset bs' bs
      end
  | CVMap m =>
      match c with
      | CCInt z =>
          match map_lookup base_null m with
          | Some iv => gamma_ival iv (CSInt z)
          | None => Logic.False
          end
      | CCFloat32 f =>
          match map_lookup base_null m with
          | Some iv => gamma_ival iv (CSFloat32 f)
          | None => Logic.False
          end
      | CCFloat64 f =>
          match map_lookup base_null m with
          | Some iv => gamma_ival iv (CSFloat64 f)
          | None => Logic.False
          end
      | CCPtr b ofs =>
          0 < b /\
          match map_lookup b m with
          | Some iv => gamma_ival iv (CSInt ofs)
          | None => Logic.False
          end
      | CCGarbled _ => Logic.False
      end
  end.

Lemma map_lookup_In : forall m b v,
  sorted_strict (map fst m) ->
  map_lookup b m = Some v <-> In (b, v) m.
Proof.
  induction m as [| [k iv] rest IH]; intros b v Hsort; simpl in *.
  - split; [discriminate | contradiction].
  - assert (Hrest : sorted_strict (map fst rest)) by (eapply sorted_strict_tail; eauto).
    destruct (Z.eqb_spec k b) as [Heq | Hne].
    + subst k. split; intro H.
      * inversion H; subst. left; reflexivity.
      * destruct H as [Heq' | Hin'].
        -- inversion Heq'; subst; reflexivity.
        -- assert (Hin_k : In b (map fst rest)) by (apply in_map_iff; exists (b, v); auto).
           pose proof (sorted_strict_hd_lt b (map fst rest) b Hsort Hin_k). lia.
    + destruct (Z.ltb_spec b k) as [Hlt | Hge].
      * split; [discriminate | intro H].
        destruct H as [Heq' | Hin'].
        -- inversion Heq'; subst; lia.
        -- assert (Hin_k : In b (map fst rest)) by (apply in_map_iff; exists (b, v); auto).
           pose proof (sorted_strict_hd_lt k (map fst rest) b Hsort Hin_k). lia.
      * rewrite IH by exact Hrest.
        split; [intro H; right; exact H | intro H].
        destruct H as [Heq' | Hin']; [inversion Heq'; subst; lia | exact Hin'].
Qed.

(** ========================================================================= *)
(** Tier 3: Operator and C type descriptors for Cvalue_forward / backward     *)
(** ========================================================================= *)

Inductive unop : Type :=
| UNeg
| UBNot
| ULNot.

Inductive binop : Type :=
| BPlusA
| BMinusA
| BMult
| BDiv
| BMod
| BShiftlt
| BShiftrt
| BBAnd
| BBOr
| BBXor
| BLt
| BGt
| BLe
| BGe
| BEq
| BNe
| BPlusPI (factor : Z)
| BMinusPI (factor : Z)
| BMinusPP (factor : Z).

Record ikind : Type := mk_ikind {
  ik_size : Z;
  ik_signed : bool
}.

Inductive ctype : Type :=
| CTInt (ik : ikind)
| CTFloat (p : fprec)
| CTPtr (pointee_size : Z).

(** Extended float precision kind covering all four Frama-C Fval.kind values. *)
Inductive fkind_ext : Type :=
| FKSingle
| FKDouble
| FKLongDouble
| FKReal.

Definition fkind_of_fprec (p : fprec) : fkind_ext :=
  match p with
  | Single => FKSingle
  | Double => FKDouble
  | Long_Double => FKLongDouble
  | Real => FKReal
  end.
