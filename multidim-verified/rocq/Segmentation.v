From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From MultidimVerified Require Import MultidimTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Array segmentations: Frama-C 34.0~beta                                    *)
(** [src/plugins/eva/domains/multidim/segmentation.ml].                       *)
(**                                                                           *)
(** Part 1: bounds ([Bound], [AgingBound]) and their comparison under an      *)
(** oracle.  Part 2: the segmentation operations, on segments whose contents  *)
(** are memories ([mem]); the operations on contents that upstream takes from *)
(** the functor argument ([smash], the unification function, the update       *)
(** function) are explicit arguments here.  Every soundness statement is      *)
(** generic in the predicate [G] that relates a content and a concrete cell.  *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Comparison of bounds                                                   *)
(** ------------------------------------------------------------------------- *)

Inductive bcmp : Type :=
| CEqual
| CLower
| CGreater
| CLowerOrEqual
| CGreaterOrEqual
| CUncomparable.

Definition cmp_holds (c : bcmp) (x y : Z) : Prop :=
  match c with
  | CEqual => x = y
  | CLower => x < y
  | CGreater => x > y
  | CLowerOrEqual => x <= y
  | CGreaterOrEqual => x >= y
  | CUncomparable => True
  end.

Definition cmp_int (i1 i2 : Z) : bcmp :=
  if Z.eqb i1 i2 then CEqual else if Z.ltb i1 i2 then CLower else CGreater.

Definition opt_add (o : option Z) (c : Z) : option Z :=
  match o with
  | Some a => Some (a + c)
  | None => None
  end.

(** [Bound.lower_integer] and [Bound.upper_integer]; [None] is upstream's
    [`Top]. *)
Definition b_lo (o : oracle) (b : mbound) : option Z :=
  match b with
  | BConst c => Some c
  | BVar x c => opt_add (IvalSpec.min (o x)) c
  end.

Definition b_hi (o : oracle) (b : mbound) : option Z :=
  match b with
  | BConst c => Some c
  | BVar x c => opt_add (IvalSpec.max (o x)) c
  end.

Definition opt_sub (o1 o2 : option Z) : option Z :=
  match o1, o2 with
  | Some a, Some b => Some (a - b)
  | _, _ => None
  end.

Definition cmp_sign_lo (mn : Z) : bcmp :=
  if Z.leb 0 mn then (if Z.ltb 0 mn then CGreater else CGreaterOrEqual) else CUncomparable.

Definition cmp_sign_hi (mx : Z) : bcmp :=
  if Z.leb mx 0 then (if Z.ltb mx 0 then CLower else CLowerOrEqual) else CUncomparable.

(** The sign of [b1 - b2] from the intervals of the two bounds. *)
Definition cmp_itv (lo1 hi1 lo2 hi2 : option Z) : bcmp :=
  match opt_sub lo1 hi2, opt_sub hi1 lo2 with
  | Some mn, Some mx =>
    if Z.eqb mn 0 && Z.eqb mx 0 then CEqual
    else if Z.leb 0 mn then cmp_sign_lo mn
    else cmp_sign_hi mx
  | Some mn, None => cmp_sign_lo mn
  | None, Some mx => cmp_sign_hi mx
  | None, None => CUncomparable
  end.

(** [Bound.cmp]. *)
Definition b_cmp (o : oracle) (b1 b2 : mbound) : bcmp :=
  match b1, b2 with
  | BConst i1, BConst i2 => cmp_int i1 i2
  | BVar x1 i1, BVar x2 i2 =>
    if Z.eqb x1 x2 then cmp_int i1 i2
    else cmp_itv (b_lo o b1) (b_hi o b1) (b_lo o b2) (b_hi o b2)
  | _, _ => cmp_itv (b_lo o b1) (b_hi o b1) (b_lo o b2) (b_hi o b2)
  end.

Definition b_lt (o : oracle) (b1 b2 : mbound) : bool :=
  match b_cmp o b1 b2 with CLower => true | _ => false end.

Definition b_le (o : oracle) (b1 b2 : mbound) : bool :=
  match b_cmp o b1 b2 with CLower | CEqual | CLowerOrEqual => true | _ => false end.

Definition b_gt (o : oracle) (b1 b2 : mbound) : bool :=
  match b_cmp o b1 b2 with CGreater => true | _ => false end.

Definition b_ge (o : oracle) (b1 b2 : mbound) : bool :=
  match b_cmp o b1 b2 with CGreater | CGreaterOrEqual | CEqual => true | _ => false end.

Definition b_eq (o : oracle) (b1 b2 : mbound) : bool :=
  match b_cmp o b1 b2 with CEqual => true | _ => false end.

(** The oracle that knows nothing ([no_oracle]). *)
Definition o_top : oracle := fun _ => IvalSpec.top.

Lemma o_top_sound : forall e, oracle_sound o_top e.
Proof. intros e x. apply IvalSpec.top_sound. Qed.

Lemma b_lo_sound : forall o e b l,
  oracle_sound o e -> b_lo o b = Some l -> l <= eval_bound e b.
Proof.
  intros o e [c|x c] l Ho; simpl.
  - intros [= <-]. lia.
  - specialize (Ho x). unfold IvalSpec.gamma, IvalSpec.bound_le in Ho. destruct Ho as [H1 _].
    destruct (IvalSpec.min (o x)) as [a|]; simpl; [| discriminate]. intros [= <-]. lia.
Qed.

Lemma b_hi_sound : forall o e b h,
  oracle_sound o e -> b_hi o b = Some h -> eval_bound e b <= h.
Proof.
  intros o e [c|x c] h Ho; simpl.
  - intros [= <-]. lia.
  - specialize (Ho x). unfold IvalSpec.gamma, IvalSpec.bound_ge in Ho. destruct Ho as [_ [H2 _]].
    destruct (IvalSpec.max (o x)) as [a|]; simpl; [| discriminate]. intros [= <-]. lia.
Qed.

Lemma cmp_int_sound : forall k a b, cmp_holds (cmp_int a b) (k + a) (k + b).
Proof.
  intros k a b. unfold cmp_int.
  destruct (Z.eqb a b) eqn:E1; [apply Z.eqb_eq in E1; simpl; lia |].
  destruct (Z.ltb a b) eqn:E2; simpl.
  - apply Z.ltb_lt in E2. lia.
  - apply Z.ltb_ge in E2. apply Z.eqb_neq in E1. lia.
Qed.

Lemma cmp_sign_lo_sound : forall mn x y, mn <= x - y -> cmp_holds (cmp_sign_lo mn) x y.
Proof.
  intros mn x y H. unfold cmp_sign_lo.
  destruct (Z.leb 0 mn) eqn:E1; simpl; [| exact I].
  apply Z.leb_le in E1. destruct (Z.ltb 0 mn) eqn:E2; simpl.
  - apply Z.ltb_lt in E2. lia.
  - lia.
Qed.

Lemma cmp_sign_hi_sound : forall mx x y, x - y <= mx -> cmp_holds (cmp_sign_hi mx) x y.
Proof.
  intros mx x y H. unfold cmp_sign_hi.
  destruct (Z.leb mx 0) eqn:E1; simpl; [| exact I].
  apply Z.leb_le in E1. destruct (Z.ltb mx 0) eqn:E2; simpl.
  - apply Z.ltb_lt in E2. lia.
  - lia.
Qed.

Lemma cmp_itv_sound : forall lo1 hi1 lo2 hi2 x y,
  (forall a, lo1 = Some a -> a <= x) -> (forall a, hi1 = Some a -> x <= a) ->
  (forall a, lo2 = Some a -> a <= y) -> (forall a, hi2 = Some a -> y <= a) ->
  cmp_holds (cmp_itv lo1 hi1 lo2 hi2) x y.
Proof.
  intros lo1 hi1 lo2 hi2 x y H1 H2 H3 H4. unfold cmp_itv.
  assert (Hmn : forall mn, opt_sub lo1 hi2 = Some mn -> mn <= x - y).
  { intros mn. unfold opt_sub. destruct lo1 as [a|]; [| discriminate].
    destruct hi2 as [b|]; [| discriminate]. intros [= <-].
    pose proof (H1 _ eq_refl). pose proof (H4 _ eq_refl). lia. }
  assert (Hmx : forall mx, opt_sub hi1 lo2 = Some mx -> x - y <= mx).
  { intros mx. unfold opt_sub. destruct hi1 as [a|]; [| discriminate].
    destruct lo2 as [b|]; [| discriminate]. intros [= <-].
    pose proof (H2 _ eq_refl). pose proof (H3 _ eq_refl). lia. }
  destruct (opt_sub lo1 hi2) as [mn|]; destruct (opt_sub hi1 lo2) as [mx|].
  - pose proof (Hmn _ eq_refl). pose proof (Hmx _ eq_refl).
    destruct (Z.eqb mn 0 && Z.eqb mx 0) eqn:E.
    + apply andb_true_iff in E. destruct E as [E1 E2].
      apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. simpl. lia.
    + destruct (Z.leb 0 mn); [apply cmp_sign_lo_sound | apply cmp_sign_hi_sound]; assumption.
  - apply cmp_sign_lo_sound. apply Hmn. reflexivity.
  - apply cmp_sign_hi_sound. apply Hmx. reflexivity.
  - exact I.
Qed.

Lemma b_cmp_itv_sound : forall o e b1 b2,
  oracle_sound o e ->
  cmp_holds (cmp_itv (b_lo o b1) (b_hi o b1) (b_lo o b2) (b_hi o b2))
    (eval_bound e b1) (eval_bound e b2).
Proof.
  intros o e b1 b2 Ho. apply cmp_itv_sound; intros a Ha.
  - eapply b_lo_sound; eassumption.
  - eapply b_hi_sound; eassumption.
  - eapply b_lo_sound; eassumption.
  - eapply b_hi_sound; eassumption.
Qed.

Theorem b_cmp_sound : forall o e b1 b2,
  oracle_sound o e -> cmp_holds (b_cmp o b1 b2) (eval_bound e b1) (eval_bound e b2).
Proof.
  intros o e b1 b2 Ho. destruct b1 as [i1|x1 i1]; destruct b2 as [i2|x2 i2];
    try (apply b_cmp_itv_sound; exact Ho).
  - unfold b_cmp. simpl. pose proof (cmp_int_sound 0 i1 i2) as H. simpl in H. exact H.
  - unfold b_cmp. destruct (Z.eqb x1 x2) eqn:E.
    + apply Z.eqb_eq in E; subst x2. simpl. apply cmp_int_sound.
    + apply b_cmp_itv_sound; exact Ho.
Qed.

Lemma b_lt_sound : forall o e b1 b2,
  oracle_sound o e -> b_lt o b1 b2 = true -> eval_bound e b1 < eval_bound e b2.
Proof.
  intros o e b1 b2 Ho. unfold b_lt. pose proof (b_cmp_sound o e b1 b2 Ho) as H.
  destruct (b_cmp o b1 b2); simpl in H; intros; try discriminate; lia.
Qed.

Lemma b_le_sound : forall o e b1 b2,
  oracle_sound o e -> b_le o b1 b2 = true -> eval_bound e b1 <= eval_bound e b2.
Proof.
  intros o e b1 b2 Ho. unfold b_le. pose proof (b_cmp_sound o e b1 b2 Ho) as H.
  destruct (b_cmp o b1 b2); simpl in H; intros; try discriminate; lia.
Qed.

Lemma b_gt_sound : forall o e b1 b2,
  oracle_sound o e -> b_gt o b1 b2 = true -> eval_bound e b1 > eval_bound e b2.
Proof.
  intros o e b1 b2 Ho. unfold b_gt. pose proof (b_cmp_sound o e b1 b2 Ho) as H.
  destruct (b_cmp o b1 b2); simpl in H; intros; try discriminate; lia.
Qed.

Lemma b_ge_sound : forall o e b1 b2,
  oracle_sound o e -> b_ge o b1 b2 = true -> eval_bound e b1 >= eval_bound e b2.
Proof.
  intros o e b1 b2 Ho. unfold b_ge. pose proof (b_cmp_sound o e b1 b2 Ho) as H.
  destruct (b_cmp o b1 b2); simpl in H; intros; try discriminate; lia.
Qed.

Lemma b_eq_sound : forall o e b1 b2,
  oracle_sound o e -> b_eq o b1 b2 = true -> eval_bound e b1 = eval_bound e b2.
Proof.
  intros o e b1 b2 Ho. unfold b_eq. pose proof (b_cmp_sound o e b1 b2 Ho) as H.
  destruct (b_cmp o b1 b2); simpl in H; intros; try discriminate; lia.
Qed.

(** Equality without oracle holds in every environment. *)
Lemma b_eq_top_sound : forall e b1 b2,
  b_eq o_top b1 b2 = true -> eval_bound e b1 = eval_bound e b2.
Proof. intros e b1 b2. apply b_eq_sound. apply o_top_sound. Qed.

(** ------------------------------------------------------------------------- *)
(** 2. Operations on bounds                                                   *)
(** ------------------------------------------------------------------------- *)

Definition mb_succ (b : mbound) : mbound :=
  match b with
  | BConst i => BConst (i + 1)
  | BVar x i => BVar x (i + 1)
  end.

Definition mb_pred (b : mbound) : mbound :=
  match b with
  | BConst i => BConst (i - 1)
  | BVar x i => BVar x (i - 1)
  end.

Lemma mb_succ_eval : forall e b, eval_bound e (mb_succ b) = eval_bound e b + 1.
Proof. intros e [i|x i]; simpl; lia. Qed.

Lemma mb_pred_eval : forall e b, eval_bound e (mb_pred b) = eval_bound e b - 1.
Proof. intros e [i|x i]; simpl; lia. Qed.

(** [Bound.to_integer]. *)
Definition b_to_integer (o : oracle) (b : mbound) : option Z :=
  match b with
  | BConst c => Some c
  | BVar x c => opt_add (itv_singleton (o x)) c
  end.

Lemma b_to_integer_sound : forall o e b i,
  oracle_sound o e -> b_to_integer o b = Some i -> eval_bound e b = i.
Proof.
  intros o e [c|x c] i Ho; simpl.
  - intros [= <-]. reflexivity.
  - destruct (itv_singleton (o x)) as [a|] eqn:E; simpl; [| discriminate].
    intros [= <-]. rewrite (itv_singleton_sound _ _ _ E (Ho x)). reflexivity.
Qed.

(** [Bound.lower_bound] and [Bound.upper_bound]: a bound below (above) both
    arguments, the first one being read with the left oracle and the second
    with the right one. *)
Definition b_lower_bound (bo : bioracle) (b1 b2 : mbound) : option mbound :=
  if b_eq o_top b1 b2 then Some b1
  else
    match b_lo (bo SLeft) b1, b_lo (bo SRight) b2 with
    | Some i1, Some i2 => Some (BConst (Z.min i1 i2))
    | _, _ => None
    end.

Definition b_upper_bound (bo : bioracle) (b1 b2 : mbound) : option mbound :=
  if b_eq o_top b1 b2 then Some b1
  else
    match b_hi (bo SLeft) b1, b_hi (bo SRight) b2 with
    | Some i1, Some i2 => Some (BConst (Z.max i1 i2))
    | _, _ => None
    end.

Lemma b_lower_bound_sound_l : forall bo e b1 b2 b,
  oracle_sound (bo SLeft) e -> b_lower_bound bo b1 b2 = Some b ->
  eval_bound e b <= eval_bound e b1.
Proof.
  intros bo e b1 b2 b Ho. unfold b_lower_bound.
  destruct (b_eq o_top b1 b2) eqn:E; [intros [= <-]; lia |].
  destruct (b_lo (bo SLeft) b1) as [i1|] eqn:E1; [| discriminate].
  destruct (b_lo (bo SRight) b2) as [i2|]; [| discriminate].
  intros [= <-]. simpl. pose proof (b_lo_sound _ _ _ _ Ho E1). lia.
Qed.

Lemma b_lower_bound_sound_r : forall bo e b1 b2 b,
  oracle_sound (bo SRight) e -> b_lower_bound bo b1 b2 = Some b ->
  eval_bound e b <= eval_bound e b2.
Proof.
  intros bo e b1 b2 b Ho. unfold b_lower_bound.
  destruct (b_eq o_top b1 b2) eqn:E.
  { intros [= <-]. rewrite (b_eq_top_sound e _ _ E). lia. }
  destruct (b_lo (bo SLeft) b1) as [i1|]; [| discriminate].
  destruct (b_lo (bo SRight) b2) as [i2|] eqn:E2; [| discriminate].
  intros [= <-]. simpl. pose proof (b_lo_sound _ _ _ _ Ho E2). lia.
Qed.

Lemma b_upper_bound_sound_l : forall bo e b1 b2 b,
  oracle_sound (bo SLeft) e -> b_upper_bound bo b1 b2 = Some b ->
  eval_bound e b1 <= eval_bound e b.
Proof.
  intros bo e b1 b2 b Ho. unfold b_upper_bound.
  destruct (b_eq o_top b1 b2) eqn:E; [intros [= <-]; lia |].
  destruct (b_hi (bo SLeft) b1) as [i1|] eqn:E1; [| discriminate].
  destruct (b_hi (bo SRight) b2) as [i2|]; [| discriminate].
  intros [= <-]. simpl. pose proof (b_hi_sound _ _ _ _ Ho E1). lia.
Qed.

Lemma b_upper_bound_sound_r : forall bo e b1 b2 b,
  oracle_sound (bo SRight) e -> b_upper_bound bo b1 b2 = Some b ->
  eval_bound e b2 <= eval_bound e b.
Proof.
  intros bo e b1 b2 b Ho. unfold b_upper_bound.
  destruct (b_eq o_top b1 b2) eqn:E.
  { intros [= <-]. rewrite (b_eq_top_sound e _ _ E). lia. }
  destruct (b_hi (bo SLeft) b1) as [i1|]; [| discriminate].
  destruct (b_hi (bo SRight) b2) as [i2|] eqn:E2; [| discriminate].
  intros [= <-]. simpl. pose proof (b_hi_sound _ _ _ _ Ho E2). lia.
Qed.

(** [Bound.equivalent_bounds]. *)
Definition b_equivalent_bounds (o : oracle) (b : mbound) : list mbound :=
  match b with
  | BConst _ => [b]
  | BVar _ _ =>
    b :: match b_to_integer o b with
         | Some i => [BConst i]
         | None => []
         end
  end.

Lemma b_equivalent_bounds_sound : forall o e b b',
  oracle_sound o e -> In b' (b_equivalent_bounds o b) -> eval_bound e b' = eval_bound e b.
Proof.
  intros o e [c|x c] b' Ho; simpl.
  - intros [<- | []]. reflexivity.
  - intros [<- | H]; [reflexivity |].
    destruct (opt_add (itv_singleton (o x)) c) as [i|] eqn:E; simpl in H; [| contradiction].
    destruct H as [<- | []]. simpl.
    symmetry. apply (b_to_integer_sound o e (BVar x c) i Ho). exact E.
Qed.

(** [Bound.incr]: the bound after the assignment [x := x + i] ([i = None]:
    any other assignment to [x]).  [None] when the bound cannot be kept. *)
Definition mb_incr (x : var_id) (i : option Z) (b : mbound) : option mbound :=
  match b with
  | BConst _ => Some b
  | BVar y j =>
    if Z.eqb y x then
      match i with
      | Some d => Some (BVar y (j - d))
      | None => None
      end
    else Some b
  end.

(** [Bound.incr_or_constantify]. *)
Definition mb_incr_or_const (o : oracle) (x : var_id) (i : option Z) (b : mbound) :
  option mbound :=
  match mb_incr x i b with
  | Some v => Some v
  | None =>
    match b_to_integer o b with
    | Some c => Some (BConst c)
    | None => None
    end
  end.

(** The environments before and after an assignment to [x]. *)
Definition env_incr (e e' : env) (x : var_id) (i : option Z) : Prop :=
  (forall y, y <> x -> e' y = e y) /\
  match i with
  | Some d => e' x = e x + d
  | None => True
  end.

Lemma mb_incr_sound : forall e e' x i b b',
  env_incr e e' x i -> mb_incr x i b = Some b' -> eval_bound e' b' = eval_bound e b.
Proof.
  intros e e' x i [c|y j] b' [Hy Hx]; simpl.
  - intros [= <-]. reflexivity.
  - destruct (Z.eqb y x) eqn:E.
    + apply Z.eqb_eq in E; subst y. destruct i as [d|]; [| discriminate].
      intros [= <-]. simpl. rewrite Hx. lia.
    + apply Z.eqb_neq in E. intros [= <-]. simpl. rewrite (Hy y E). reflexivity.
Qed.

Lemma mb_incr_or_const_sound : forall o e e' x i b b',
  oracle_sound o e -> env_incr e e' x i -> mb_incr_or_const o x i b = Some b' ->
  eval_bound e' b' = eval_bound e b.
Proof.
  intros o e e' x i b b' Ho He. unfold mb_incr_or_const.
  destruct (mb_incr x i b) as [v|] eqn:E.
  - intros [= <-]. eapply mb_incr_sound; eassumption.
  - destruct (b_to_integer o b) as [c|] eqn:E2; [| discriminate].
    intros [= <-]. simpl. symmetry. eapply b_to_integer_sound; eassumption.
Qed.

(** Aging bounds ([AgingBound]). *)
Definition ab_birth (b : mbound) : abound := (b, 0).
Definition ab_everlasting (b : mbound) : abound := (b, -1).
Definition ab_is_everlasting (b : abound) : bool := Z.ltb (snd b) 0.
Definition ab_aging (b : abound) : abound :=
  (fst b, if Z.leb 0 (snd b) then snd b + 1 else snd b).
Definition ab_age (b : abound) : Z := snd b.
Definition ab_unify_age (other b : abound) : abound := (fst b, Z.min (snd other) (snd b)).

Definition ab_lower_bound (bo : bioracle) (b1 b2 : abound) : option abound :=
  match b_lower_bound bo (fst b1) (fst b2) with
  | Some b => Some (b, Z.min (snd b1) (snd b2))
  | None => None
  end.

Definition ab_upper_bound (bo : bioracle) (b1 b2 : abound) : option abound :=
  match b_upper_bound bo (fst b1) (fst b2) with
  | Some b => Some (b, Z.min (snd b1) (snd b2))
  | None => None
  end.

Definition ab_incr_or_const (o : oracle) (x : var_id) (i : option Z) (b : abound) :
  option abound :=
  match mb_incr_or_const o x i (fst b) with
  | Some b' => Some (b', snd b)
  | None => None
  end.

Lemma ab_incr_or_const_sound : forall o e e' x i b b',
  oracle_sound o e -> env_incr e e' x i -> ab_incr_or_const o x i b = Some b' ->
  eval_bound e' (fst b') = eval_bound e (fst b).
Proof.
  intros o e e' x i b b' Ho He. unfold ab_incr_or_const.
  destruct (mb_incr_or_const o x i (fst b)) as [c|] eqn:E; [| discriminate].
  intros [= <-]. simpl. eapply mb_incr_or_const_sound; eassumption.
Qed.

Lemma ab_lower_bound_sound_l : forall bo e b1 b2 b,
  oracle_sound (bo SLeft) e -> ab_lower_bound bo b1 b2 = Some b ->
  eval_bound e (fst b) <= eval_bound e (fst b1).
Proof.
  intros bo e b1 b2 b Ho. unfold ab_lower_bound.
  destruct (b_lower_bound bo (fst b1) (fst b2)) as [c|] eqn:E; [| discriminate].
  intros [= <-]. simpl. eapply b_lower_bound_sound_l; eassumption.
Qed.

Lemma ab_lower_bound_sound_r : forall bo e b1 b2 b,
  oracle_sound (bo SRight) e -> ab_lower_bound bo b1 b2 = Some b ->
  eval_bound e (fst b) <= eval_bound e (fst b2).
Proof.
  intros bo e b1 b2 b Ho. unfold ab_lower_bound.
  destruct (b_lower_bound bo (fst b1) (fst b2)) as [c|] eqn:E; [| discriminate].
  intros [= <-]. simpl. eapply b_lower_bound_sound_r; eassumption.
Qed.

Lemma ab_upper_bound_sound_l : forall bo e b1 b2 b,
  oracle_sound (bo SLeft) e -> ab_upper_bound bo b1 b2 = Some b ->
  eval_bound e (fst b1) <= eval_bound e (fst b).
Proof.
  intros bo e b1 b2 b Ho. unfold ab_upper_bound.
  destruct (b_upper_bound bo (fst b1) (fst b2)) as [c|] eqn:E; [| discriminate].
  intros [= <-]. simpl. eapply b_upper_bound_sound_l; eassumption.
Qed.

Lemma ab_upper_bound_sound_r : forall bo e b1 b2 b,
  oracle_sound (bo SRight) e -> ab_upper_bound bo b1 b2 = Some b ->
  eval_bound e (fst b2) <= eval_bound e (fst b).
Proof.
  intros bo e b1 b2 b Ho. unfold ab_upper_bound.
  destruct (b_upper_bound bo (fst b1) (fst b2)) as [c|] eqn:E; [| discriminate].
  intros [= <-]. simpl. eapply b_upper_bound_sound_r; eassumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Segmentations                                                          *)
(** ------------------------------------------------------------------------- *)

(** A segmentation: the start bound, the segments (content and upper bound,
    excluded) and the padding outside.  Upstream keeps the list of segments
    non-empty and asserts it; here an empty list is a segmentation where
    every cell is padding. *)
Record sgm (M : Type) : Type := mk_sgm {
  sg_start : abound;
  sg_segs : list (M * abound);
  sg_pad : bit
}.

Arguments mk_sgm {M} _ _ _.
Arguments sg_start {M} _.
Arguments sg_segs {M} _.
Arguments sg_pad {M} _.

Definition sgm_sat {M : Type} (G : M -> ctree -> Prop) (ev : mbound -> Z) (s : sgm M)
    (cells : Z -> ctree) : Prop :=
  seg_sat G ev (sg_start s) (sg_segs s) (sg_pad s) cells.

(** Top, bottom or a value ([or_top_bottom]). *)
Inductive tb (A : Type) : Type :=
| TBTop
| TBBot
| TBVal (a : A).

Arguments TBTop {A}.
Arguments TBBot {A}.
Arguments TBVal {A} _.

Definition ocons {A : Type} (x : option A) (l : list A) : list A :=
  match x with
  | Some a => a :: l
  | None => l
  end.

Lemma segs_sat_app : forall (M : Type) (G : M -> ctree -> Prop) ev a b l cells,
  segs_sat G ev l (a ++ b) cells <->
  segs_sat G ev l a cells /\ segs_sat G ev (segs_last ev l a) b cells.
Proof.
  intros M G ev a. induction a as [|x a IH]; intros b l cells; simpl.
  - tauto.
  - rewrite IH. tauto.
Qed.

Lemma segs_last_app : forall (M : Type) ev (a b : list (M * abound)) l,
  segs_last ev l (a ++ b) = segs_last ev (segs_last ev l a) b.
Proof.
  intros M ev a. induction a as [|x a IH]; intros b l; simpl; [reflexivity | apply IH].
Qed.

Lemma segs_sat_last_ge : forall (M : Type) (G : M -> ctree -> Prop) ev s l cells,
  segs_sat G ev l s cells -> l <= segs_last ev l s.
Proof.
  intros M G ev s. induction s as [|x s IH]; intros l cells; simpl.
  - intros _. lia.
  - intros [H1 [_ H3]]. apply IH in H3. lia.
Qed.

Lemma segs_sat_ext : forall (M : Type) (G : M -> ctree -> Prop) ev s l cells cells',
  (forall i, l <= i -> cells' i = cells i) ->
  segs_sat G ev l s cells -> segs_sat G ev l s cells'.
Proof.
  intros M G ev s. induction s as [|x s IH]; intros l cells cells' He; simpl; [auto |].
  intros [H1 [H2 H3]]. split; [exact H1 |]. split.
  - intros i Hi. rewrite He by lia. apply H2. exact Hi.
  - eapply IH; [| exact H3]. intros i Hi. apply He. lia.
Qed.

Lemma segs_last_map : forall (M N : Type) (h : M -> N) ev s l,
  segs_last ev l (map (fun x => (h (fst x), snd x)) s) = segs_last ev l s.
Proof.
  intros M N h ev s. induction s as [|x s IH]; intros l; simpl; [reflexivity | apply IH].
Qed.

Lemma segs_sat_map : forall (M N : Type) (G : M -> ctree -> Prop) (G' : N -> ctree -> Prop)
    ev (h : M -> N) s l cells cells',
  (forall v i, G v (cells i) -> G' (h v) (cells' i)) ->
  segs_sat G ev l s cells ->
  segs_sat G' ev l (map (fun x => (h (fst x), snd x)) s) cells'.
Proof.
  intros M N G G' ev h s. induction s as [|x s IH]; intros l cells cells' Hh; simpl; [auto |].
  intros [H1 [H2 H3]]. split; [exact H1 |]. split.
  - intros i Hi. apply Hh. apply H2. exact Hi.
  - eapply IH; eassumption.
Qed.

Lemma segs_sat_in : forall (M : Type) (G : M -> ctree -> Prop) ev s l cells i,
  segs_sat G ev l s cells -> l <= i < segs_last ev l s ->
  exists x, In x s /\ G (fst x) (cells i).
Proof.
  intros M G ev s. induction s as [|x s IH]; intros l cells i; simpl.
  - intros _ H. lia.
  - intros [H1 [H2 H3]] Hi. destruct (Z_lt_dec i (ev (fst (snd x)))) as [Hlt|Hge].
    + exists x. split; [left; reflexivity | apply H2; lia].
    + destruct (IH _ _ i H3) as [y [Hy1 Hy2]]; [lia |]. exists y. split; [right; exact Hy1 | exact Hy2].
Qed.

(** Changing the environment of the bounds. *)
Lemma segs_sat_ev : forall (M : Type) (G : M -> ctree -> Prop) ev ev' s l cells,
  Forall (fun x : M * abound => ev' (fst (snd x)) = ev (fst (snd x))) s ->
  segs_sat G ev l s cells -> segs_sat G ev' l s cells /\ segs_last ev' l s = segs_last ev l s.
Proof.
  intros M G ev ev' s. induction s as [|x s IH]; intros l cells Hf; simpl; [auto |].
  inversion Hf as [|y q Hx Hq]; subst. intros [H1 [H2 H3]].
  rewrite Hx. destruct (IH _ _ Hq H3) as [I1 I2]. repeat split; assumption.
Qed.

(** [single]. *)
Definition seg_single {M : Type} (pad : bit) (l u : mbound) (v : M) : sgm M :=
  mk_sgm (ab_birth l) [(v, ab_birth u)] pad.

Theorem seg_single_sound : forall (M : Type) (G : M -> ctree -> Prop) ev pad l u (v : M) cells,
  ev l <= ev u ->
  (forall i, ev l <= i < ev u -> G v (cells i)) ->
  (forall i, i < ev l \/ ev u <= i -> leaves_sat (gamma_bit pad) (cells i)) ->
  sgm_sat G ev (seg_single pad l u v) cells.
Proof.
  intros M G ev pad l u v cells H1 H2 H3. unfold sgm_sat, seg_single, seg_sat. simpl.
  repeat split; assumption.
Qed.

(** [raw]. *)
Definition seg_raw {M : Type} (rw : M -> bit) (s : sgm M) : bit :=
  fold_right (fun x acc => bit_join acc (rw (fst x))) (sg_pad s) (sg_segs s).

Lemma segs_raw_gen_sound : forall (M : Type) (G : M -> ctree -> Prop) ev (rw : M -> bit)
    (segs : list (M * abound)) pad cells l i,
  (forall m c, G m c -> leaves_sat (gamma_bit (rw m)) c) ->
  l <= i -> segs_sat G ev l segs cells ->
  (segs_last ev l segs <= i -> leaves_sat (gamma_bit pad) (cells i)) ->
  leaves_sat (gamma_bit (fold_right (fun x acc => bit_join acc (rw (fst x))) pad segs)) (cells i).
Proof.
  intros M G ev rw segs. induction segs as [|x q IH]; intros pad cells l i Hrw Hl Hs Hp; simpl in *.
  - apply Hp. lia.
  - destruct Hs as [H1 [H2 H3]]. destruct (Z_lt_dec i (ev (fst (snd x)))) as [Hlt|Hge].
    + apply leaves_sat_join_r. apply Hrw. apply H2. lia.
    + apply leaves_sat_join_l.
      apply (IH pad cells (ev (fst (snd x))) i Hrw); [lia | exact H3 | exact Hp].
Qed.

Theorem seg_raw_sound : forall (M : Type) (G : M -> ctree -> Prop) ev (rw : M -> bit) s cells i,
  (forall m c, G m c -> leaves_sat (gamma_bit (rw m)) c) ->
  sgm_sat G ev s cells -> leaves_sat (gamma_bit (seg_raw rw s)) (cells i).
Proof.
  intros M G ev rw s cells i Hrw [Hs Hp]. unfold seg_raw.
  destruct (Z_lt_dec i (ev (fst (sg_start s)))) as [Hlt|Hge].
  - apply raw_fold_pad. apply Hp. left. exact Hlt.
  - apply (segs_raw_gen_sound M G ev rw (sg_segs s) (sg_pad s) cells (ev (fst (sg_start s))) i Hrw);
      [lia | exact Hs | intros H; apply Hp; right; exact H].
Qed.

(** [weak_erase]. *)
Definition seg_map {M N : Type} (h : M -> N) (s : sgm M) : sgm N :=
  mk_sgm (sg_start s) (map (fun x => (h (fst x), snd x)) (sg_segs s)) (sg_pad s).

Definition seg_weak_erase {M : Type} (we : M -> M) (b : bit) (s : sgm M) : sgm M :=
  mk_sgm (sg_start s) (map (fun x => (we (fst x), snd x)) (sg_segs s)) (bit_join b (sg_pad s)).

Theorem seg_map_sound : forall (M N : Type) (G : M -> ctree -> Prop) (G' : N -> ctree -> Prop)
    ev (h : M -> N) s cells,
  (forall v i, G v (cells i) -> G' (h v) (cells i)) ->
  sgm_sat G ev s cells -> sgm_sat G' ev (seg_map h s) cells.
Proof.
  intros M N G G' ev h s cells Hh [Hs Hp]. unfold sgm_sat, seg_map, seg_sat. simpl. split.
  - eapply segs_sat_map; eassumption.
  - rewrite segs_last_map. exact Hp.
Qed.

Theorem seg_weak_erase_sound : forall (M : Type) (G G' : M -> ctree -> Prop) ev we b s cells cells',
  (forall v i, G v (cells i) -> G' (we v) (cells' i)) ->
  (forall i, leaves_sat (gamma_bit (sg_pad s)) (cells i) ->
             leaves_sat (gamma_bit (bit_join b (sg_pad s))) (cells' i)) ->
  sgm_sat G ev s cells -> sgm_sat G' ev (seg_weak_erase we b s) cells'.
Proof.
  intros M G G' ev we b s cells cells' Hh Hpad [Hs Hp].
  unfold sgm_sat, seg_weak_erase, seg_sat. simpl. split.
  - eapply segs_sat_map; eassumption.
  - rewrite segs_last_map. intros i Hi. apply Hpad. apply Hp. exact Hi.
Qed.

(** [is_included]. *)
Fixpoint segs_included {M : Type} (inc : M -> M -> bool) (s1 s2 : list (M * abound)) : bool :=
  match s1, s2 with
  | [], [] => true
  | x1 :: q1, x2 :: q2 =>
    inc (fst x1) (fst x2) && b_eq o_top (fst (snd x1)) (fst (snd x2)) && segs_included inc q1 q2
  | _, _ => false
  end.

Definition seg_is_included {M : Type} (inc : M -> M -> bool) (s1 s2 : sgm M) : bool :=
  b_eq o_top (fst (sg_start s1)) (fst (sg_start s2)) &&
  bit_is_included (sg_pad s1) (sg_pad s2) &&
  segs_included inc (sg_segs s1) (sg_segs s2).

Lemma segs_included_sound : forall (M : Type) (G : M -> ctree -> Prop) e inc s1 s2 l cells,
  (forall v1 v2 c, inc v1 v2 = true -> G v1 c -> G v2 c) ->
  segs_included inc s1 s2 = true ->
  segs_sat G (eval_bound e) l s1 cells ->
  segs_sat G (eval_bound e) l s2 cells /\
  segs_last (eval_bound e) l s2 = segs_last (eval_bound e) l s1.
Proof.
  intros M G e inc s1. induction s1 as [|x1 q1 IH]; intros [|x2 q2] l cells Hinc; simpl;
    try discriminate; [auto |].
  intros H [H1 [H2 H3]]. apply andb_true_iff in H. destruct H as [H Hq].
  apply andb_true_iff in H. destruct H as [Hv Hb].
  apply (b_eq_top_sound e) in Hb. rewrite <- Hb.
  destruct (IH _ _ _ Hinc Hq H3) as [I1 I2]. repeat split; auto.
  intros i Hi. eapply Hinc; [exact Hv |]. apply H2. exact Hi.
Qed.

Theorem seg_is_included_sound : forall (M : Type) (G : M -> ctree -> Prop) e inc s1 s2 cells,
  (forall v1 v2 c, inc v1 v2 = true -> G v1 c -> G v2 c) ->
  seg_is_included inc s1 s2 = true ->
  sgm_sat G (eval_bound e) s1 cells -> sgm_sat G (eval_bound e) s2 cells.
Proof.
  intros M G e inc s1 s2 cells Hinc H [Hs Hp]. unfold seg_is_included in H.
  apply andb_true_iff in H. destruct H as [H Hq]. apply andb_true_iff in H. destruct H as [Hb Hpad].
  apply (b_eq_top_sound e) in Hb. unfold sgm_sat, seg_sat. rewrite <- Hb.
  destruct (segs_included_sound _ G e inc _ _ _ _ Hinc Hq Hs) as [I1 I2]. split; [exact I1 |].
  rewrite I2. intros i Hi. eapply leaves_sat_impl; [| apply Hp; exact Hi].
  intros c. apply bit_is_included_sound. exact Hpad.
Qed.

(** [read]: the reduction of the contents of every segment that may meet
    [lindex .. uindex] (both included).  [None] is upstream's failed
    assertion (no segment met). *)
Definition opt_red {A : Type} (red : A -> A -> A) (acc : option A) (x : A) : option A :=
  match acc with
  | None => Some x
  | Some a => Some (red a x)
  end.

Fixpoint seg_read_segs {M A : Type} (o : oracle) (mp : M -> A) (red : A -> A -> A)
    (lindex uindex : mbound) (l : mbound) (acc : option A) (segs : list (M * abound)) :
    mbound * option A :=
  match segs with
  | [] => (l, acc)
  | x :: t =>
    seg_read_segs o mp red lindex uindex (fst (snd x))
      (if b_gt o l uindex || b_le o (fst (snd x)) lindex then acc
       else opt_red red acc (mp (fst x))) t
  end.

Definition seg_read {M A : Type} (o : oracle) (ofr : bit -> M) (mp : M -> A)
    (red : A -> A -> A) (s : sgm M) (lindex uindex : mbound) : option A :=
  let acc0 :=
    if b_le o (fst (sg_start s)) lindex then None else Some (mp (ofr (sg_pad s))) in
  let r := seg_read_segs o mp red lindex uindex (fst (sg_start s)) acc0 (sg_segs s) in
  if b_gt o (fst r) uindex then snd r else opt_red red (snd r) (mp (ofr (sg_pad s))).

Definition acc_ok {A : Type} (P : A -> ctree -> Prop) (c : ctree) (acc : option A) : Prop :=
  exists r, acc = Some r /\ P r c.

Lemma acc_ok_keep : forall (A : Type) (P : A -> ctree -> Prop) red c acc x,
  (forall a b c, P a c -> P (red a b) c) ->
  acc_ok P c acc -> acc_ok P c (opt_red red acc x).
Proof.
  intros A P red c acc x Hl [r [-> Hr]]. simpl. eexists. split; [reflexivity | apply Hl; exact Hr].
Qed.

Lemma acc_ok_add : forall (A : Type) (P : A -> ctree -> Prop) red c acc x,
  (forall a b c, P b c -> P (red a b) c) ->
  P x c -> acc_ok P c (opt_red red acc x).
Proof.
  intros A P red c acc x Hr Hx. destruct acc as [a|]; simpl; eexists; split;
    try reflexivity; [apply Hr; exact Hx | exact Hx].
Qed.

Lemma seg_read_segs_sound : forall (M A : Type) (G : M -> ctree -> Prop)
    (P : A -> ctree -> Prop) e o mp red lindex uindex cells i segs l acc,
  oracle_sound o e ->
  (forall v c, G v c -> P (mp v) c) ->
  (forall a b c, P a c -> P (red a b) c) -> (forall a b c, P b c -> P (red a b) c) ->
  eval_bound e lindex <= i <= eval_bound e uindex ->
  segs_sat G (eval_bound e) (eval_bound e l) segs cells ->
  (i < eval_bound e l -> acc_ok P (cells i) acc) ->
  eval_bound e (fst (seg_read_segs o mp red lindex uindex l acc segs)) =
    segs_last (eval_bound e) (eval_bound e l) segs /\
  (i < segs_last (eval_bound e) (eval_bound e l) segs ->
   acc_ok P (cells i) (snd (seg_read_segs o mp red lindex uindex l acc segs))).
Proof.
  intros M A G P e o mp red lindex uindex cells i segs.
  induction segs as [|x t IH]; intros l acc Ho Hmp Hl Hr Hi Hs Hacc; simpl in *.
  - split; [reflexivity | exact Hacc].
  - destruct Hs as [H1 [H2 H3]]. apply IH; auto.
    intros Hlt. destruct (b_gt o l uindex || b_le o (fst (snd x)) lindex) eqn:E.
    + apply orb_true_iff in E. destruct E as [E|E].
      * apply (b_gt_sound o e _ _ Ho) in E. apply Hacc. lia.
      * apply (b_le_sound o e _ _ Ho) in E. lia.
    + destruct (Z_lt_dec i (eval_bound e l)) as [Hb|Hb].
      * apply acc_ok_keep; [exact Hl | apply Hacc; exact Hb].
      * apply acc_ok_add; [exact Hr |]. apply Hmp. apply H2. lia.
Qed.

Theorem seg_read_sound : forall (M A : Type) (G : M -> ctree -> Prop)
    (P : A -> ctree -> Prop) e o ofr mp red s lindex uindex cells i,
  oracle_sound o e ->
  (forall v c, G v c -> P (mp v) c) ->
  (forall a b c, P a c -> P (red a b) c) -> (forall a b c, P b c -> P (red a b) c) ->
  (forall p c, leaves_sat (gamma_bit p) c -> G (ofr p) c) ->
  sgm_sat G (eval_bound e) s cells ->
  eval_bound e lindex <= i <= eval_bound e uindex ->
  exists r, seg_read o ofr mp red s lindex uindex = Some r /\ P r (cells i).
Proof.
  intros M A G P e o ofr mp red s lindex uindex cells i Ho Hmp Hl Hr Hofr [Hs Hp] Hi.
  unfold seg_read.
  set (acc0 := if b_le o (fst (sg_start s)) lindex then None else Some (mp (ofr (sg_pad s)))).
  assert (H0 : i < eval_bound e (fst (sg_start s)) -> acc_ok P (cells i) acc0).
  { intros Hlt. unfold acc0. destruct (b_le o (fst (sg_start s)) lindex) eqn:E.
    - apply (b_le_sound o e _ _ Ho) in E. lia.
    - eexists. split; [reflexivity |]. apply Hmp. apply Hofr. apply Hp. left. exact Hlt. }
  destruct (seg_read_segs_sound M A G P e o mp red lindex uindex cells i (sg_segs s)
              (fst (sg_start s)) acc0 Ho Hmp Hl Hr Hi Hs H0) as [R1 R2].
  destruct (b_gt o (fst (seg_read_segs o mp red lindex uindex (fst (sg_start s)) acc0 (sg_segs s)))
              uindex) eqn:E.
  - apply (b_gt_sound o e _ _ Ho) in E. apply R2. lia.
  - destruct (Z_lt_dec i (segs_last (eval_bound e) (eval_bound e (fst (sg_start s))) (sg_segs s)))
      as [Hb|Hb].
    + apply acc_ok_keep; [exact Hl | apply R2; exact Hb].
    + apply acc_ok_add; [exact Hr |]. apply Hmp. apply Hofr. apply Hp. right. lia.
Qed.

(** [read_any]. *)
Definition seg_read_any {M A : Type} (ofr : bit -> M) (mp : M -> A) (red : A -> A -> A)
    (s : sgm M) : A :=
  fold_left (fun acc x => red acc (mp (fst x))) (sg_segs s) (mp (ofr (sg_pad s))).

Lemma read_any_fold_sound : forall (M A : Type) (P : A -> ctree -> Prop) (mp : M -> A) red c
    (segs : list (M * abound)) acc,
  (forall a b c, P a c -> P (red a b) c) -> (forall a b c, P b c -> P (red a b) c) ->
  P acc c \/ (exists x, In x segs /\ P (mp (fst x)) c) ->
  P (fold_left (fun acc x => red acc (mp (fst x))) segs acc) c.
Proof.
  intros M A P mp red c segs. induction segs as [|y q IH]; intros acc Hl Hr H; simpl.
  - destruct H as [H | [x [[] _]]]. exact H.
  - apply IH; auto. destruct H as [H | [x [[<- | Hin] Hx]]].
    + left. apply Hl. exact H.
    + left. apply Hr. exact Hx.
    + right. exists x. split; assumption.
Qed.

Theorem seg_read_any_sound : forall (M A : Type) (G : M -> ctree -> Prop)
    (P : A -> ctree -> Prop) ev ofr mp red s cells i,
  (forall v c, G v c -> P (mp v) c) ->
  (forall a b c, P a c -> P (red a b) c) -> (forall a b c, P b c -> P (red a b) c) ->
  (forall p c, leaves_sat (gamma_bit p) c -> G (ofr p) c) ->
  sgm_sat G ev s cells ->
  P (seg_read_any ofr mp red s) (cells i).
Proof.
  intros M A G P ev ofr mp red s cells i Hmp Hl Hr Hofr [Hs Hp]. unfold seg_read_any.
  apply read_any_fold_sound; auto.
  destruct (Z_lt_dec i (ev (fst (sg_start s)))) as [H1|H1].
  { left. apply Hmp. apply Hofr. apply Hp. left. exact H1. }
  destruct (Z_lt_dec i (segs_last ev (ev (fst (sg_start s))) (sg_segs s))) as [H2|H2].
  - right. destruct (segs_sat_in _ G ev _ _ _ i Hs) as [x [Hx1 Hx2]]; [lia |].
    exists x. split; [exact Hx1 | apply Hmp; exact Hx2].
  - left. apply Hmp. apply Hofr. apply Hp. right. lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** 4. Normalisation and merging of segments                                  *)
(** ------------------------------------------------------------------------- *)

(** [remove_empty_segments].  Upstream removes a segment that the oracle
    proves empty and gives its age to the previous bound; [absorb_age] is
    that age, computed ahead. *)
Fixpoint absorb_age {M : Type} (o : oracle) (u : abound) (t : list (M * abound)) : abound :=
  match t with
  | x :: t' =>
    if b_eq o (fst u) (fst (snd x)) then absorb_age o (ab_unify_age (snd x) u) t' else u
  | [] => u
  end.

Fixpoint res_aux {M : Type} (o : oracle) (l : abound) (segs : list (M * abound)) :
    list (M * abound) :=
  match segs with
  | [] => []
  | x :: t =>
    if b_eq o (fst l) (fst (snd x)) then res_aux o l t
    else (fst x, absorb_age o (snd x) t) :: res_aux o (snd x) t
  end.

Definition seg_remove_empty {M : Type} (o : oracle) (s : sgm M) : sgm M :=
  mk_sgm (sg_start s) (res_aux o (sg_start s) (sg_segs s)) (sg_pad s).

Lemma absorb_age_fst : forall (M : Type) o (t : list (M * abound)) u,
  fst (absorb_age o u t) = fst u.
Proof.
  intros M o t. induction t as [|x t IH]; intros u; simpl; [reflexivity |].
  destruct (b_eq o (fst u) (fst (snd x))); [| reflexivity]. rewrite IH. reflexivity.
Qed.

Lemma res_aux_sound : forall (M : Type) (G : M -> ctree -> Prop) e o cells
    (segs : list (M * abound)) l,
  oracle_sound o e ->
  segs_sat G (eval_bound e) (eval_bound e (fst l)) segs cells ->
  segs_sat G (eval_bound e) (eval_bound e (fst l)) (res_aux o l segs) cells /\
  segs_last (eval_bound e) (eval_bound e (fst l)) (res_aux o l segs) =
    segs_last (eval_bound e) (eval_bound e (fst l)) segs.
Proof.
  intros M G e o cells segs. induction segs as [|x t IH]; intros l Ho; simpl; [auto |].
  intros [H1 [H2 H3]]. destruct (b_eq o (fst l) (fst (snd x))) eqn:E.
  - apply (b_eq_sound o e _ _ Ho) in E. rewrite <- E in H3 |- *. apply IH; assumption.
  - simpl. rewrite absorb_age_fst. destruct (IH (snd x) Ho H3) as [I1 I2].
    repeat split; assumption.
Qed.

Theorem seg_remove_empty_sound : forall (M : Type) (G : M -> ctree -> Prop) e o s cells,
  oracle_sound o e ->
  sgm_sat G (eval_bound e) s cells -> sgm_sat G (eval_bound e) (seg_remove_empty o s) cells.
Proof.
  intros M G e o s cells Ho [Hs Hp]. unfold sgm_sat, seg_remove_empty, seg_sat. simpl.
  destruct (res_aux_sound _ G e o cells (sg_segs s) (sg_start s) Ho Hs) as [I1 I2].
  split; [exact I1 |]. rewrite I2. exact Hp.
Qed.

(** [smash_head]: merge the two first segments.  [smash2] is the merged
    segment, [None] when the oracle proves both empty. *)
Definition smash2 {M : Type} (o : oracle) (sm : M -> M -> M) (l : abound)
    (s1 s2 : M * abound) : option (M * abound) :=
  if b_ge o (fst l) (fst (snd s1)) then
    (if b_ge o (fst (snd s1)) (fst (snd s2)) then None else Some s2)
  else if b_ge o (fst (snd s1)) (fst (snd s2)) then Some (fst s1, snd s2)
  else Some (sm (fst s1) (fst s2), snd s2).

Definition smash_head {M : Type} (o : oracle) (sm : M -> M -> M) (l : abound)
    (segs : list (M * abound)) : option (list (M * abound)) :=
  match segs with
  | s1 :: s2 :: tail => Some (ocons (smash2 o sm l s1 s2) tail)
  | _ => None
  end.

Lemma smash2_sound : forall (M : Type) (G : M -> ctree -> Prop) e o sm l s1 s2 tail cells,
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  segs_sat G (eval_bound e) (eval_bound e (fst l)) (s1 :: s2 :: tail) cells ->
  segs_sat G (eval_bound e) (eval_bound e (fst l)) (ocons (smash2 o sm l s1 s2) tail) cells /\
  segs_last (eval_bound e) (eval_bound e (fst l)) (ocons (smash2 o sm l s1 s2) tail) =
    segs_last (eval_bound e) (eval_bound e (fst l)) (s1 :: s2 :: tail).
Proof.
  intros M G e o sm l [v1 m] [v2 u] tail cells Ho Hl Hr. simpl.
  intros [H1 [H2 [H3 [H4 H5]]]]. unfold smash2. simpl.
  destruct (b_ge o (fst l) (fst m)) eqn:E1; destruct (b_ge o (fst m) (fst u)) eqn:E2;
    try (apply (b_ge_sound o e _ _ Ho) in E1); try (apply (b_ge_sound o e _ _ Ho) in E2); simpl.
  - replace (eval_bound e (fst l)) with (eval_bound e (fst u)) by lia. split; [exact H5 | reflexivity].
  - repeat split; try lia; try assumption. intros i Hi. apply H4. lia.
  - repeat split; try lia; try assumption. intros i Hi. apply H2. lia.
  - repeat split; try lia; try assumption. intros i Hi.
    destruct (Z_lt_dec i (eval_bound e (fst m))); [apply Hl; apply H2; lia | apply Hr; apply H4; lia].
Qed.

Lemma smash_head_sound : forall (M : Type) (G : M -> ctree -> Prop) e o sm l segs segs' cells,
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  smash_head o sm l segs = Some segs' ->
  segs_sat G (eval_bound e) (eval_bound e (fst l)) segs cells ->
  segs_sat G (eval_bound e) (eval_bound e (fst l)) segs' cells /\
  segs_last (eval_bound e) (eval_bound e (fst l)) segs' =
    segs_last (eval_bound e) (eval_bound e (fst l)) segs.
Proof.
  intros M G e o sm l segs segs' cells Ho Hl Hr. destruct segs as [|s1 [|s2 tail]]; simpl;
    try discriminate. intros [= <-] Hs. apply smash2_sound; assumption.
Qed.

(** [smash_all]: the join of every segment, and the last bound. *)
Fixpoint smash_all_aux {M : Type} (o : oracle) (sm : M -> M -> M) (l : abound)
    (cur : option (M * abound)) (rest : list (M * abound)) : option M * abound :=
  match rest with
  | [] =>
    match cur with
    | Some c => (Some (fst c), snd c)
    | None => (None, l)
    end
  | s :: q =>
    match cur with
    | None => smash_all_aux o sm l (Some s) q
    | Some c => smash_all_aux o sm l (smash2 o sm l c s) q
    end
  end.

Definition smash_all {M : Type} (o : oracle) (sm : M -> M -> M) (l : abound)
    (segs : list (M * abound)) : option M * abound :=
  smash_all_aux o sm l None segs.

Definition covers {M : Type} (G : M -> ctree -> Prop) (cells : Z -> ctree) (lo hi : Z)
    (v : option M) : Prop :=
  match v with
  | Some w => forall i, lo <= i < hi -> G w (cells i)
  | None => hi = lo
  end.

Lemma smash_all_aux_sound : forall (M : Type) (G : M -> ctree -> Prop) e o sm l cells rest cur,
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  segs_sat G (eval_bound e) (eval_bound e (fst l)) (ocons cur rest) cells ->
  eval_bound e (fst (snd (smash_all_aux o sm l cur rest))) =
    segs_last (eval_bound e) (eval_bound e (fst l)) (ocons cur rest) /\
  covers G cells (eval_bound e (fst l)) (eval_bound e (fst (snd (smash_all_aux o sm l cur rest))))
    (fst (smash_all_aux o sm l cur rest)).
Proof.
  intros M G e o sm l cells rest. induction rest as [|s q IH]; intros cur Ho Hl Hr Hs.
  - destruct cur as [c|]; simpl in *.
    + split; [reflexivity |]. destruct Hs as [_ [H2 _]]. exact H2.
    + split; reflexivity.
  - destruct cur as [c|]; simpl.
    + destruct (smash2_sound _ G e o sm l c s q cells Ho Hl Hr Hs) as [I1 I2].
      simpl in I2. rewrite <- I2. apply IH; assumption.
    + apply (IH (Some s)); assumption.
Qed.

Lemma smash_all_sound : forall (M : Type) (G : M -> ctree -> Prop) e o sm l cells segs,
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  segs_sat G (eval_bound e) (eval_bound e (fst l)) segs cells ->
  eval_bound e (fst (snd (smash_all o sm l segs))) =
    segs_last (eval_bound e) (eval_bound e (fst l)) segs /\
  covers G cells (eval_bound e (fst l)) (eval_bound e (fst (snd (smash_all o sm l segs))))
    (fst (smash_all o sm l segs)).
Proof.
  intros M G e o sm l cells segs Ho Hl Hr Hs.
  apply (smash_all_aux_sound _ G e o sm l cells segs None); assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** 5. Unification of two segmentations                                       *)
(** ------------------------------------------------------------------------- *)

Definition bjoin {M : Type} (f : M -> M -> M) (a b : option M) : option M :=
  match a, b with
  | None, x => x
  | Some x, None => Some x
  | Some x, Some y => Some (f x y)
  end.

(** A bound equivalent to [u] on its own side and equal to [l] on the other
    side: the segment that ends at [u] is empty on the other side. *)
Definition find_emerge (o_self o_other : oracle) (l u : abound) : option abound :=
  match find (fun b => b_eq o_other (fst l) b) (b_equivalent_bounds o_self (fst u)) with
  | Some b => Some (b, snd u)
  | None => None
  end.

Lemma find_emerge_sound_self : forall o_self o_other e l u u',
  oracle_sound o_self e -> find_emerge o_self o_other l u = Some u' ->
  eval_bound e (fst u') = eval_bound e (fst u).
Proof.
  intros o1 o2 e l u u' Ho. unfold find_emerge.
  destruct (find (fun b => b_eq o2 (fst l) b) (b_equivalent_bounds o1 (fst u))) as [b|] eqn:E;
    [| discriminate].
  intros [= <-]. simpl. apply find_some in E. destruct E as [E1 _].
  eapply b_equivalent_bounds_sound; eassumption.
Qed.

Lemma find_emerge_sound_other : forall o_self o_other e l u u',
  oracle_sound o_other e -> find_emerge o_self o_other l u = Some u' ->
  eval_bound e (fst u') = eval_bound e (fst l).
Proof.
  intros o1 o2 e l u u' Ho. unfold find_emerge.
  destruct (find (fun b => b_eq o2 (fst l) b) (b_equivalent_bounds o1 (fst u))) as [b|] eqn:E;
    [| discriminate].
  intros [= <-]. simpl. apply find_some in E. destruct E as [_ E2].
  symmetry. eapply b_eq_sound; eassumption.
Qed.

Definition emerge_one {M : Type} (o_self o_other : oracle) (l : abound)
    (s : list (M * abound)) : option (M * abound * list (M * abound)) :=
  match s with
  | x :: t =>
    match find_emerge o_self o_other l (snd x) with
    | Some u => Some (fst x, u, t)
    | None => None
    end
  | [] => None
  end.

Lemma emerge_one_sound : forall (M : Type) o1 o2 l (s : list (M * abound)) v u t,
  emerge_one o1 o2 l s = Some (v, u, t) ->
  exists u1, s = (v, u1) :: t /\ find_emerge o1 o2 l u1 = Some u.
Proof.
  intros M o1 o2 l [|[v1 u1] t1] v u t; simpl; [discriminate |].
  destruct (find_emerge o1 o2 l u1) as [u'|] eqn:E; [| discriminate].
  intros [= <- <- <-]. exists u1. split; [reflexivity | exact E].
Qed.

Inductive emerge (M : Type) : Type :=
| ELeft (v : M) (u : abound) (t : list (M * abound))
| ERight (v : M) (u : abound) (t : list (M * abound))
| ENone.

Arguments ELeft {M} _ _ _.
Arguments ERight {M} _ _ _.
Arguments ENone {M}.

Definition emerging {M : Type} (bo : bioracle) (l : abound) (s1 s2 : list (M * abound)) :
    emerge M :=
  match emerge_one (bo SLeft) (bo SRight) l s1, emerge_one (bo SRight) (bo SLeft) l s2 with
  | Some x, None => ELeft (fst (fst x)) (snd (fst x)) (snd x)
  | None, Some y => ERight (fst (fst y)) (snd (fst y)) (snd y)
  | _, _ => ENone
  end.

Lemma emerging_left : forall (M : Type) bo l (s1 s2 : list (M * abound)) v u t,
  emerging bo l s1 s2 = ELeft v u t ->
  emerge_one (bo SLeft) (bo SRight) l s1 = Some (v, u, t).
Proof.
  intros M bo l s1 s2 v u t. unfold emerging.
  destruct (emerge_one (bo SLeft) (bo SRight) l s1) as [[[a b] c]|];
    destruct (emerge_one (bo SRight) (bo SLeft) l s2) as [[[a' b'] c']|]; simpl;
    intros H; inversion H; reflexivity.
Qed.

Lemma emerging_right : forall (M : Type) bo l (s1 s2 : list (M * abound)) v u t,
  emerging bo l s1 s2 = ERight v u t ->
  emerge_one (bo SRight) (bo SLeft) l s2 = Some (v, u, t).
Proof.
  intros M bo l s1 s2 v u t. unfold emerging.
  destruct (emerge_one (bo SLeft) (bo SRight) l s1) as [[[a b] c]|];
    destruct (emerge_one (bo SRight) (bo SLeft) l s2) as [[[a' b'] c']|]; simpl;
    intros H; inversion H; reflexivity.
Qed.

(** What to do with the two next bounds [u1] (left) and [u2] (right). *)
Inductive uchoice : Type :=
| UUse1
| UUse2
| UMergeR
| UMergeL
| UMergeLR.

Definition unify_choice (cl cr : bcmp) (ev1 ev2 : bool) : uchoice :=
  match cr with
  | CEqual => UUse1
  | _ =>
    match cl with
    | CEqual => UUse2
    | _ =>
      if ev1 && negb ev2 then UMergeR
      else if ev2 && negb ev1 then UMergeL
      else
        match cl, cr with
        | (CGreater | CGreaterOrEqual), (CGreater | CGreaterOrEqual | CUncomparable) => UMergeR
        | (CLower | CLowerOrEqual | CUncomparable), (CLower | CLowerOrEqual) => UMergeL
        | _, _ => UMergeLR
        end
    end
  end.

Lemma unify_choice_use1 : forall cl cr a b, unify_choice cl cr a b = UUse1 -> cr = CEqual.
Proof. intros cl cr a b. destruct cl, cr, a, b; simpl; intros H; try discriminate; reflexivity. Qed.

Lemma unify_choice_use2 : forall cl cr a b, unify_choice cl cr a b = UUse2 -> cl = CEqual.
Proof. intros cl cr a b. destruct cl, cr, a, b; simpl; intros H; try discriminate; reflexivity. Qed.

Lemma b_cmp_equal_sound : forall o e b1 b2,
  oracle_sound o e -> b_cmp o b1 b2 = CEqual -> eval_bound e b1 = eval_bound e b2.
Proof.
  intros o e b1 b2 Ho H. pose proof (b_cmp_sound o e b1 b2 Ho) as Hc. rewrite H in Hc. exact Hc.
Qed.

Definition uend_w {M : Type} (o : oracle) (sm : M -> M -> M) (ofr : bit -> M) (p : bit)
    (u : abound) (r : option M * abound) : option M :=
  if b_eq o (fst u) (fst (snd r)) then fst r else bjoin sm (Some (ofr p)) (fst r).

Definition unify_end {M : Type} (bo : bioracle) (sm : side -> M -> M -> M) (ofr : bit -> M)
    (f : M -> M -> M) (p1 p2 : bit) (l : abound) (s1 s2 acc : list (M * abound)) :
    option (list (M * abound)) :=
  let r1 := smash_all (bo SLeft) (sm SLeft) l s1 in
  let r2 := smash_all (bo SRight) (sm SRight) l s2 in
  match ab_upper_bound bo (snd r1) (snd r2) with
  | None => None
  | Some u =>
    Some (ocons (option_map (fun w => (w, u))
                   (bjoin f (uend_w (bo SLeft) (sm SLeft) ofr p1 u r1)
                            (uend_w (bo SRight) (sm SRight) ofr p2 u r2))) acc)
  end.

Fixpoint unify_aux {M : Type} (fuel : nat) (bo : bioracle) (sm : side -> M -> M -> M)
    (ofr : bit -> M) (f : M -> M -> M) (p1 p2 : bit) (l : abound)
    (s1 s2 acc : list (M * abound)) {struct fuel} : option (list (M * abound)) :=
  match fuel with
  | O => None
  | S n =>
    match emerging bo l s1 s2 with
    | ELeft v u t =>
      if b_eq (bo SLeft) (fst l) (fst u) then unify_aux n bo sm ofr f p1 p2 l t s2 acc
      else unify_aux n bo sm ofr f p1 p2 u t s2 ((v, u) :: acc)
    | ERight v u t =>
      if b_eq (bo SRight) (fst l) (fst u) then unify_aux n bo sm ofr f p1 p2 l s1 t acc
      else unify_aux n bo sm ofr f p1 p2 u s1 t ((v, u) :: acc)
    | ENone =>
      match s1, s2 with
      | [], [] => Some acc
      | x1 :: t1, x2 :: t2 =>
        match unify_choice (b_cmp (bo SLeft) (fst (snd x1)) (fst (snd x2)))
                (b_cmp (bo SRight) (fst (snd x1)) (fst (snd x2)))
                (ab_is_everlasting (snd x1)) (ab_is_everlasting (snd x2)) with
        | UUse1 =>
          unify_aux n bo sm ofr f p1 p2 (snd x1) t1 t2 ((f (fst x1) (fst x2), snd x1) :: acc)
        | UUse2 =>
          unify_aux n bo sm ofr f p1 p2 (snd x2) t1 t2 ((f (fst x1) (fst x2), snd x2) :: acc)
        | UMergeR =>
          match smash_head (bo SRight) (sm SRight) l s2 with
          | Some s2' => unify_aux n bo sm ofr f p1 p2 l s1 s2' acc
          | None => unify_end bo sm ofr f p1 p2 l s1 s2 acc
          end
        | UMergeL =>
          match smash_head (bo SLeft) (sm SLeft) l s1 with
          | Some s1' => unify_aux n bo sm ofr f p1 p2 l s1' s2 acc
          | None => unify_end bo sm ofr f p1 p2 l s1 s2 acc
          end
        | UMergeLR =>
          match smash_head (bo SLeft) (sm SLeft) l s1, smash_head (bo SRight) (sm SRight) l s2 with
          | Some s1', Some s2' => unify_aux n bo sm ofr f p1 p2 l s1' s2' acc
          | _, _ => unify_end bo sm ofr f p1 p2 l s1 s2 acc
          end
        end
      | _, _ => unify_end bo sm ofr f p1 p2 l s1 s2 acc
      end
    end
  end.

(** [unify]; [None] is upstream's [`Top]. *)
Definition seg_unify {M : Type} (bo : bioracle) (sm : side -> M -> M -> M) (ofr : bit -> M)
    (f : M -> M -> M) (m1 m2 : sgm M) : option (sgm M) :=
  let n1 := seg_remove_empty (bo SLeft) m1 in
  let n2 := seg_remove_empty (bo SRight) m2 in
  match ab_lower_bound bo (sg_start n1) (sg_start n2) with
  | None => None
  | Some start =>
    let s1 :=
      if b_eq (bo SLeft) (fst start) (fst (sg_start n1)) then sg_segs n1
      else (ofr (sg_pad n1), sg_start n1) :: sg_segs n1 in
    let s2 :=
      if b_eq (bo SRight) (fst start) (fst (sg_start n2)) then sg_segs n2
      else (ofr (sg_pad n2), sg_start n2) :: sg_segs n2 in
    match unify_aux (S (length s1 + length s2)) bo sm ofr f (sg_pad n1) (sg_pad n2)
            start s1 s2 [] with
    | None => None
    | Some racc => Some (mk_sgm start (rev racc) (bit_join (sg_pad n1) (sg_pad n2)))
    end
  end.

(** The view of one side: the segments built so far end at [l], and the
    remaining segments [s] of that side start at [l] and end at [E]. *)
Definition uinv {M : Type} (G : M -> ctree -> Prop) (ev : mbound -> Z) (S0 : Z)
    (acc : list (M * abound)) (l : abound) (s : list (M * abound)) (E : Z)
    (cells : Z -> ctree) : Prop :=
  segs_sat G ev S0 (rev acc) cells /\ segs_last ev S0 (rev acc) = ev (fst l) /\
  segs_sat G ev (ev (fst l)) s cells /\ segs_last ev (ev (fst l)) s = E.

Lemma rev_push_sound : forall (M : Type) (G : M -> ctree -> Prop) ev S0 acc Lz w u E cells,
  segs_sat G ev S0 (rev acc) cells -> segs_last ev S0 (rev acc) = Lz ->
  Lz <= ev (fst u) -> (forall i, Lz <= i < ev (fst u) -> G w (cells i)) -> E <= ev (fst u) ->
  segs_sat G ev S0 (rev ((w, u) :: acc)) cells /\
  segs_last ev S0 (rev ((w, u) :: acc)) = ev (fst u) /\
  E <= segs_last ev S0 (rev ((w, u) :: acc)).
Proof.
  intros M G ev S0 acc Lz w u E cells A1 A2 H1 H2 H3. subst Lz. simpl rev.
  rewrite segs_last_app. simpl. split; [| split; [reflexivity | exact H3]].
  apply segs_sat_app. split; [exact A1 |]. simpl. repeat split; assumption.
Qed.

Lemma uinv_push_adv : forall (M : Type) (G : M -> ctree -> Prop) ev S0 acc l x t E cells w u,
  uinv G ev S0 acc l (x :: t) E cells ->
  ev (fst u) = ev (fst (snd x)) -> (forall c, G (fst x) c -> G w c) ->
  uinv G ev S0 ((w, u) :: acc) u t E cells.
Proof.
  intros M G ev S0 acc l x t E cells w u [A1 [A2 [A3 A4]]] Hu Hw. simpl in A3, A4.
  destruct A3 as [B1 [B2 B3]].
  destruct (rev_push_sound M G ev S0 acc (ev (fst l)) w u (ev (fst u)) cells A1 A2) as [C1 [C2 _]];
    try lia.
  { intros i Hi. apply Hw. apply B2. lia. }
  unfold uinv. rewrite Hu in *. repeat split; assumption.
Qed.

Lemma uinv_drop : forall (M : Type) (G : M -> ctree -> Prop) ev S0 acc l x t E cells,
  uinv G ev S0 acc l (x :: t) E cells -> ev (fst (snd x)) = ev (fst l) ->
  uinv G ev S0 acc l t E cells.
Proof.
  intros M G ev S0 acc l x t E cells [A1 [A2 [A3 A4]]] Hx. simpl in A3, A4.
  destruct A3 as [B1 [B2 B3]]. rewrite Hx in *. unfold uinv. repeat split; assumption.
Qed.

Lemma uinv_push_empty : forall (M : Type) (G : M -> ctree -> Prop) ev S0 acc l s E cells w u,
  uinv G ev S0 acc l s E cells -> ev (fst u) = ev (fst l) ->
  uinv G ev S0 ((w, u) :: acc) u s E cells.
Proof.
  intros M G ev S0 acc l s E cells w u [A1 [A2 [A3 A4]]] Hu.
  destruct (rev_push_sound M G ev S0 acc (ev (fst l)) w u (ev (fst u)) cells A1 A2) as [C1 [C2 _]];
    try lia.
  unfold uinv. rewrite Hu in *. repeat split; assumption.
Qed.

Lemma uinv_smash : forall (M : Type) (G : M -> ctree -> Prop) e o sm S0 acc l s s' E cells,
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  smash_head o sm l s = Some s' ->
  uinv G (eval_bound e) S0 acc l s E cells -> uinv G (eval_bound e) S0 acc l s' E cells.
Proof.
  intros M G e o sm S0 acc l s s' E cells Ho Hl Hr Hs [A1 [A2 [A3 A4]]].
  destruct (smash_head_sound M G e o sm l s s' cells Ho Hl Hr Hs A3) as [I1 I2].
  unfold uinv. rewrite I2. repeat split; assumption.
Qed.

Lemma uend_w_sound : forall (M : Type) (G : M -> ctree -> Prop) e o sm ofr p u l s E cells,
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  segs_sat G (eval_bound e) (eval_bound e (fst l)) s cells ->
  segs_last (eval_bound e) (eval_bound e (fst l)) s = E ->
  (forall i, E <= i -> leaves_sat (gamma_bit p) (cells i)) ->
  covers G cells (eval_bound e (fst l)) (eval_bound e (fst u))
    (uend_w o sm ofr p u (smash_all o sm l s)).
Proof.
  intros M G e o sm ofr p u l s E cells Ho Hl Hr Hofr Hs HE Hp.
  pose proof (smash_all_sound M G e o sm l cells s Ho Hl Hr Hs) as R. revert R.
  unfold uend_w. generalize (smash_all o sm l s). intros [ov us] [R1 R2]. simpl in *.
  rewrite HE in R1.
  destruct (b_eq o (fst u) (fst us)) eqn:EB.
  - apply (b_eq_sound o e _ _ Ho) in EB. rewrite EB. exact R2.
  - destruct ov as [v|]; simpl in *.
    + intros i Hi. destruct (Z_lt_dec i E) as [Hlt|Hge].
      * apply Hr. apply R2. lia.
      * apply Hl. apply Hofr. apply Hp. lia.
    + intros i Hi. apply Hofr. apply Hp. lia.
Qed.

Lemma unify_end_sound_l : forall (M : Type) (G : M -> ctree -> Prop) e bo sm ofr f p1 p2 S0 E
    cells l s1 s2 acc racc,
  oracle_sound (bo SLeft) e ->
  (forall a b c, G a c -> G (f a b) c) ->
  (forall a b c, G a c -> G (sm SLeft a b) c) -> (forall a b c, G b c -> G (sm SLeft a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  (forall i, E <= i -> leaves_sat (gamma_bit p1) (cells i)) ->
  uinv G (eval_bound e) S0 acc l s1 E cells ->
  unify_end bo sm ofr f p1 p2 l s1 s2 acc = Some racc ->
  segs_sat G (eval_bound e) S0 (rev racc) cells /\
  E <= segs_last (eval_bound e) S0 (rev racc).
Proof.
  intros M G e bo sm ofr f p1 p2 S0 E cells l s1 s2 acc racc Ho Hf Hl Hr Hofr Hp
    [A1 [A2 [A3 A4]]]. unfold unify_end.
  destruct (ab_upper_bound bo (snd (smash_all (bo SLeft) (sm SLeft) l s1))
              (snd (smash_all (bo SRight) (sm SRight) l s2))) as [u|] eqn:EU; [| discriminate].
  intros [= <-].
  pose proof (ab_upper_bound_sound_l bo e _ _ _ Ho EU) as HU.
  destruct (smash_all_sound M G e _ _ l cells s1 Ho Hl Hr A3) as [R1 _].
  rewrite R1, A4 in HU.
  pose proof (segs_sat_last_ge _ _ _ _ _ _ A3) as HLE. rewrite A4 in HLE.
  pose proof (uend_w_sound M G e _ _ ofr p1 u l s1 E cells Ho Hl Hr Hofr A3 A4 Hp) as HW.
  revert HW.
  destruct (uend_w (bo SLeft) (sm SLeft) ofr p1 u (smash_all (bo SLeft) (sm SLeft) l s1)) as [a|];
    intros HW;
    destruct (uend_w (bo SRight) (sm SRight) ofr p2 u (smash_all (bo SRight) (sm SRight) l s2))
      as [b|]; simpl in HW; simpl bjoin; simpl option_map; simpl ocons.
  - destruct (rev_push_sound M G (eval_bound e) S0 acc _ (f a b) u E cells A1 A2) as [C1 [_ C3]];
      try lia; [intros i Hi; apply Hf; apply HW; lia |]. split; assumption.
  - destruct (rev_push_sound M G (eval_bound e) S0 acc _ a u E cells A1 A2) as [C1 [_ C3]];
      try lia; [intros i Hi; apply HW; lia |]. split; assumption.
  - destruct (rev_push_sound M G (eval_bound e) S0 acc _ b u E cells A1 A2) as [C1 [_ C3]];
      try lia. split; assumption.
  - split; [exact A1 | rewrite A2; lia].
Qed.

Lemma unify_end_sound_r : forall (M : Type) (G : M -> ctree -> Prop) e bo sm ofr f p1 p2 S0 E
    cells l s1 s2 acc racc,
  oracle_sound (bo SRight) e ->
  (forall a b c, G b c -> G (f a b) c) ->
  (forall a b c, G a c -> G (sm SRight a b) c) -> (forall a b c, G b c -> G (sm SRight a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  (forall i, E <= i -> leaves_sat (gamma_bit p2) (cells i)) ->
  uinv G (eval_bound e) S0 acc l s2 E cells ->
  unify_end bo sm ofr f p1 p2 l s1 s2 acc = Some racc ->
  segs_sat G (eval_bound e) S0 (rev racc) cells /\
  E <= segs_last (eval_bound e) S0 (rev racc).
Proof.
  intros M G e bo sm ofr f p1 p2 S0 E cells l s1 s2 acc racc Ho Hf Hl Hr Hofr Hp
    [A1 [A2 [A3 A4]]]. unfold unify_end.
  destruct (ab_upper_bound bo (snd (smash_all (bo SLeft) (sm SLeft) l s1))
              (snd (smash_all (bo SRight) (sm SRight) l s2))) as [u|] eqn:EU; [| discriminate].
  intros [= <-].
  pose proof (ab_upper_bound_sound_r bo e _ _ _ Ho EU) as HU.
  destruct (smash_all_sound M G e _ _ l cells s2 Ho Hl Hr A3) as [R1 _].
  rewrite R1, A4 in HU.
  pose proof (segs_sat_last_ge _ _ _ _ _ _ A3) as HLE. rewrite A4 in HLE.
  pose proof (uend_w_sound M G e _ _ ofr p2 u l s2 E cells Ho Hl Hr Hofr A3 A4 Hp) as HW.
  revert HW.
  destruct (uend_w (bo SRight) (sm SRight) ofr p2 u (smash_all (bo SRight) (sm SRight) l s2))
    as [b|]; intros HW;
    destruct (uend_w (bo SLeft) (sm SLeft) ofr p1 u (smash_all (bo SLeft) (sm SLeft) l s1)) as [a|];
    simpl in HW; simpl bjoin; simpl option_map; simpl ocons.
  - destruct (rev_push_sound M G (eval_bound e) S0 acc _ (f a b) u E cells A1 A2) as [C1 [_ C3]];
      try lia; [intros i Hi; apply Hf; apply HW; lia |]. split; assumption.
  - destruct (rev_push_sound M G (eval_bound e) S0 acc _ b u E cells A1 A2) as [C1 [_ C3]];
      try lia; [intros i Hi; apply HW; lia |]. split; assumption.
  - destruct (rev_push_sound M G (eval_bound e) S0 acc _ a u E cells A1 A2) as [C1 [_ C3]];
      try lia. split; assumption.
  - split; [exact A1 | rewrite A2; lia].
Qed.

Lemma unify_aux_sound_l : forall (M : Type) (G : M -> ctree -> Prop) e bo sm ofr f p1 p2 S0 E
    cells,
  oracle_sound (bo SLeft) e ->
  (forall a b c, G a c -> G (f a b) c) ->
  (forall a b c, G a c -> G (sm SLeft a b) c) -> (forall a b c, G b c -> G (sm SLeft a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  (forall i, E <= i -> leaves_sat (gamma_bit p1) (cells i)) ->
  forall fuel l s1 s2 acc racc,
  uinv G (eval_bound e) S0 acc l s1 E cells ->
  unify_aux fuel bo sm ofr f p1 p2 l s1 s2 acc = Some racc ->
  segs_sat G (eval_bound e) S0 (rev racc) cells /\
  E <= segs_last (eval_bound e) S0 (rev racc).
Proof.
  intros M G e bo sm ofr f p1 p2 S0 E cells Ho Hf Hl Hr Hofr Hp.
  induction fuel as [|n IH]; intros l s1 s2 acc racc Hinv H; simpl in H; [discriminate |].
  destruct (emerging bo l s1 s2) as [v u t|v u t|] eqn:EM.
  - apply emerging_left in EM. apply emerge_one_sound in EM. destruct EM as [u1 [-> EF]].
    pose proof (find_emerge_sound_self _ _ e _ _ _ Ho EF) as Hu.
    destruct (b_eq (bo SLeft) (fst l) (fst u)) eqn:EB.
    + apply (b_eq_sound _ e _ _ Ho) in EB. eapply IH; [| exact H].
      eapply uinv_drop; [exact Hinv | simpl; lia].
    + eapply IH; [| exact H]. eapply uinv_push_adv; [exact Hinv | exact Hu | auto].
  - apply emerging_right in EM. apply emerge_one_sound in EM. destruct EM as [u2 [-> EF]].
    pose proof (find_emerge_sound_other _ _ e _ _ _ Ho EF) as Hu.
    destruct (b_eq (bo SRight) (fst l) (fst u)) eqn:EB.
    + eapply IH; [exact Hinv | exact H].
    + eapply IH; [| exact H]. eapply uinv_push_empty; [exact Hinv | exact Hu].
  - destruct s1 as [|x1 t1]; destruct s2 as [|x2 t2].
    + inversion H; subst. destruct Hinv as [A1 [A2 [A3 A4]]]. simpl in A4.
      split; [exact A1 | lia].
    + eapply unify_end_sound_l with (f := f) (sm := sm); eassumption.
    + eapply unify_end_sound_l with (f := f) (sm := sm); eassumption.
    + destruct (unify_choice (b_cmp (bo SLeft) (fst (snd x1)) (fst (snd x2)))
                  (b_cmp (bo SRight) (fst (snd x1)) (fst (snd x2)))
                  (ab_is_everlasting (snd x1)) (ab_is_everlasting (snd x2))) eqn:EC.
      * eapply IH; [| exact H].
        eapply uinv_push_adv; [exact Hinv | reflexivity | intros c Hc; apply Hf; exact Hc].
      * apply unify_choice_use2 in EC. apply (b_cmp_equal_sound _ e _ _ Ho) in EC.
        eapply IH; [| exact H].
        eapply uinv_push_adv; [exact Hinv | simpl; lia | intros c Hc; apply Hf; exact Hc].
      * destruct (smash_head (bo SRight) (sm SRight) l (x2 :: t2)) as [s2'|].
        -- eapply IH; eassumption.
        -- eapply unify_end_sound_l with (f := f) (sm := sm); eassumption.
      * destruct (smash_head (bo SLeft) (sm SLeft) l (x1 :: t1)) as [s1'|] eqn:ES.
        -- eapply IH; [| exact H]. eapply uinv_smash; eassumption.
        -- eapply unify_end_sound_l with (f := f) (sm := sm); eassumption.
      * destruct (smash_head (bo SLeft) (sm SLeft) l (x1 :: t1)) as [s1'|] eqn:ES;
          [destruct (smash_head (bo SRight) (sm SRight) l (x2 :: t2)) as [s2'|] |].
        -- eapply IH; [| exact H]. eapply uinv_smash; eassumption.
        -- eapply unify_end_sound_l with (f := f) (sm := sm); eassumption.
        -- eapply unify_end_sound_l with (f := f) (sm := sm); eassumption.
Qed.

Lemma unify_aux_sound_r : forall (M : Type) (G : M -> ctree -> Prop) e bo sm ofr f p1 p2 S0 E
    cells,
  oracle_sound (bo SRight) e ->
  (forall a b c, G b c -> G (f a b) c) ->
  (forall a b c, G a c -> G (sm SRight a b) c) -> (forall a b c, G b c -> G (sm SRight a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  (forall i, E <= i -> leaves_sat (gamma_bit p2) (cells i)) ->
  forall fuel l s1 s2 acc racc,
  uinv G (eval_bound e) S0 acc l s2 E cells ->
  unify_aux fuel bo sm ofr f p1 p2 l s1 s2 acc = Some racc ->
  segs_sat G (eval_bound e) S0 (rev racc) cells /\
  E <= segs_last (eval_bound e) S0 (rev racc).
Proof.
  intros M G e bo sm ofr f p1 p2 S0 E cells Ho Hf Hl Hr Hofr Hp.
  induction fuel as [|n IH]; intros l s1 s2 acc racc Hinv H; simpl in H; [discriminate |].
  destruct (emerging bo l s1 s2) as [v u t|v u t|] eqn:EM.
  - apply emerging_left in EM. apply emerge_one_sound in EM. destruct EM as [u1 [-> EF]].
    pose proof (find_emerge_sound_other _ _ e _ _ _ Ho EF) as Hu.
    destruct (b_eq (bo SLeft) (fst l) (fst u)) eqn:EB.
    + eapply IH; [exact Hinv | exact H].
    + eapply IH; [| exact H]. eapply uinv_push_empty; [exact Hinv | exact Hu].
  - apply emerging_right in EM. apply emerge_one_sound in EM. destruct EM as [u2 [-> EF]].
    pose proof (find_emerge_sound_self _ _ e _ _ _ Ho EF) as Hu.
    destruct (b_eq (bo SRight) (fst l) (fst u)) eqn:EB.
    + apply (b_eq_sound _ e _ _ Ho) in EB. eapply IH; [| exact H].
      eapply uinv_drop; [exact Hinv | simpl; lia].
    + eapply IH; [| exact H]. eapply uinv_push_adv; [exact Hinv | exact Hu | auto].
  - destruct s1 as [|x1 t1]; destruct s2 as [|x2 t2].
    + inversion H; subst. destruct Hinv as [A1 [A2 [A3 A4]]]. simpl in A4.
      split; [exact A1 | lia].
    + eapply unify_end_sound_r with (f := f) (sm := sm); eassumption.
    + eapply unify_end_sound_r with (f := f) (sm := sm); eassumption.
    + destruct (unify_choice (b_cmp (bo SLeft) (fst (snd x1)) (fst (snd x2)))
                  (b_cmp (bo SRight) (fst (snd x1)) (fst (snd x2)))
                  (ab_is_everlasting (snd x1)) (ab_is_everlasting (snd x2))) eqn:EC.
      * apply unify_choice_use1 in EC. apply (b_cmp_equal_sound _ e _ _ Ho) in EC.
        eapply IH; [| exact H].
        eapply uinv_push_adv; [exact Hinv | simpl; lia | intros c Hc; apply Hf; exact Hc].
      * eapply IH; [| exact H].
        eapply uinv_push_adv; [exact Hinv | reflexivity | intros c Hc; apply Hf; exact Hc].
      * destruct (smash_head (bo SRight) (sm SRight) l (x2 :: t2)) as [s2'|] eqn:ES.
        -- eapply IH; [| exact H]. eapply uinv_smash; eassumption.
        -- eapply unify_end_sound_r with (f := f) (sm := sm); eassumption.
      * destruct (smash_head (bo SLeft) (sm SLeft) l (x1 :: t1)) as [s1'|].
        -- eapply IH; eassumption.
        -- eapply unify_end_sound_r with (f := f) (sm := sm); eassumption.
      * destruct (smash_head (bo SLeft) (sm SLeft) l (x1 :: t1)) as [s1'|];
          [destruct (smash_head (bo SRight) (sm SRight) l (x2 :: t2)) as [s2'|] eqn:ES |].
        -- eapply IH; [| exact H]. eapply uinv_smash; eassumption.
        -- eapply unify_end_sound_r with (f := f) (sm := sm); eassumption.
        -- eapply unify_end_sound_r with (f := f) (sm := sm); eassumption.
Qed.

Theorem seg_unify_sound_l : forall (M : Type) (G : M -> ctree -> Prop) e bo sm ofr f m1 m2 r
    cells,
  oracle_sound (bo SLeft) e ->
  (forall a b c, G a c -> G (f a b) c) ->
  (forall a b c, G a c -> G (sm SLeft a b) c) -> (forall a b c, G b c -> G (sm SLeft a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  sgm_sat G (eval_bound e) m1 cells ->
  seg_unify bo sm ofr f m1 m2 = Some r ->
  sgm_sat G (eval_bound e) r cells.
Proof.
  intros M G e bo sm ofr f m1 m2 r cells Ho Hf Hl Hr Hofr Hm.
  destruct (seg_remove_empty_sound M G e (bo SLeft) m1 cells Ho Hm) as [Hs Hp].
  unfold seg_unify. revert Hs Hp.
  generalize (seg_remove_empty (bo SLeft) m1). generalize (seg_remove_empty (bo SRight) m2).
  intros n2 n1 Hs Hp.
  destruct (ab_lower_bound bo (sg_start n1) (sg_start n2)) as [start|] eqn:EL; [| discriminate].
  pose proof (ab_lower_bound_sound_l bo e _ _ _ Ho EL) as HL.
  match goal with
  | |- context [unify_aux ?n bo sm ofr f ?q1 ?q2 start ?a ?b []] =>
    destruct (unify_aux n bo sm ofr f q1 q2 start a b []) as [racc|] eqn:EU; [| discriminate];
    assert (Hinv : uinv G (eval_bound e) (eval_bound e (fst start)) [] start a
                     (segs_last (eval_bound e) (eval_bound e (fst (sg_start n1))) (sg_segs n1))
                     cells)
  end.
  { unfold uinv. simpl. split; [exact I |]. split; [reflexivity |].
    destruct (b_eq (bo SLeft) (fst start) (fst (sg_start n1))) eqn:EB.
    - apply (b_eq_sound _ e _ _ Ho) in EB. rewrite EB. split; [exact Hs | reflexivity].
    - simpl. repeat split; try lia; try assumption.
      intros i Hi. apply Hofr. apply Hp. left. lia. }
  intros [= <-].
  destruct (unify_aux_sound_l M G e bo sm ofr f _ _ _ _ cells Ho Hf Hl Hr Hofr
              (fun i Hi => Hp i (or_intror Hi)) _ _ _ _ _ _ Hinv EU) as [C1 C2].
  unfold sgm_sat, seg_sat. simpl. split; [exact C1 |].
  intros i [Hi|Hi]; apply leaves_sat_join_l; apply Hp; [left; lia | right; lia].
Qed.

Theorem seg_unify_sound_r : forall (M : Type) (G : M -> ctree -> Prop) e bo sm ofr f m1 m2 r
    cells,
  oracle_sound (bo SRight) e ->
  (forall a b c, G b c -> G (f a b) c) ->
  (forall a b c, G a c -> G (sm SRight a b) c) -> (forall a b c, G b c -> G (sm SRight a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  sgm_sat G (eval_bound e) m2 cells ->
  seg_unify bo sm ofr f m1 m2 = Some r ->
  sgm_sat G (eval_bound e) r cells.
Proof.
  intros M G e bo sm ofr f m1 m2 r cells Ho Hf Hl Hr Hofr Hm.
  destruct (seg_remove_empty_sound M G e (bo SRight) m2 cells Ho Hm) as [Hs Hp].
  unfold seg_unify. revert Hs Hp.
  generalize (seg_remove_empty (bo SRight) m2). generalize (seg_remove_empty (bo SLeft) m1).
  intros n1 n2 Hs Hp.
  destruct (ab_lower_bound bo (sg_start n1) (sg_start n2)) as [start|] eqn:EL; [| discriminate].
  pose proof (ab_lower_bound_sound_r bo e _ _ _ Ho EL) as HL.
  match goal with
  | |- context [unify_aux ?n bo sm ofr f ?q1 ?q2 start ?a ?b []] =>
    destruct (unify_aux n bo sm ofr f q1 q2 start a b []) as [racc|] eqn:EU; [| discriminate];
    assert (Hinv : uinv G (eval_bound e) (eval_bound e (fst start)) [] start b
                     (segs_last (eval_bound e) (eval_bound e (fst (sg_start n2))) (sg_segs n2))
                     cells)
  end.
  { unfold uinv. simpl. split; [exact I |]. split; [reflexivity |].
    destruct (b_eq (bo SRight) (fst start) (fst (sg_start n2))) eqn:EB.
    - apply (b_eq_sound _ e _ _ Ho) in EB. rewrite EB. split; [exact Hs | reflexivity].
    - simpl. repeat split; try lia; try assumption.
      intros i Hi. apply Hofr. apply Hp. left. lia. }
  intros [= <-].
  destruct (unify_aux_sound_r M G e bo sm ofr f _ _ _ _ cells Ho Hf Hl Hr Hofr
              (fun i Hi => Hp i (or_intror Hi)) _ _ _ _ _ _ Hinv EU) as [C1 C2].
  unfold sgm_sat, seg_sat. simpl. split; [exact C1 |].
  intros i [Hi|Hi]; apply leaves_sat_join_r; apply Hp; [left; lia | right; lia].
Qed.

(** ------------------------------------------------------------------------- *)
(** 6. Update of a range of cells                                             *)
(** ------------------------------------------------------------------------- *)

(** The segment [l, u) of content [v] contains the written range
    [lindex, uindex): it is cut in at most three segments.  The result is the
    bound that replaces [l] (it is [lindex] when the first part is empty) and
    the new segments. *)
Definition upd_end {M : Type} (o : oracle) (f : M -> option M) (same : bool)
    (lindex uindex l : abound) (v : M) (u : abound) (tail : list (M * abound)) :
    tb (abound * list (M * abound)) :=
  match f v with
  | None => TBBot
  | Some nv =>
    TBVal (if b_ge o (fst l) (fst lindex) then lindex else l,
           (if b_ge o (fst l) (fst lindex) then [] else [(v, lindex)]) ++
           (if same then [] else [(nv, uindex)]) ++
           (if b_ge o (fst uindex) (fst u) then [] else [(v, u)]) ++ tail)
  end.

Fixpoint upd_over {M : Type} (o : oracle) (sm : M -> M -> M) (ofr : bit -> M)
    (f : M -> option M) (same : bool) (pad : bit) (lindex uindex l : abound) (v : M)
    (u : abound) (s : list (M * abound)) {struct s} : tb (abound * list (M * abound)) :=
  if b_le o (fst uindex) (fst u) then upd_end o f same lindex uindex l v u s
  else
    match s with
    | [] =>
      match ab_upper_bound (fun _ => o) u uindex with
      | Some u' => upd_end o f same lindex uindex l (sm v (ofr pad)) u' []
      | None => TBTop
      end
    | x :: t => upd_over o sm ofr f same pad lindex uindex l (sm v (fst x)) (snd x) t
    end.

Fixpoint upd_below {M : Type} (o : oracle) (sm : M -> M -> M) (ofr : bit -> M)
    (f : M -> option M) (same : bool) (pad : bit) (lindex uindex l : abound)
    (t : list (M * abound)) {struct t} : tb (abound * list (M * abound)) :=
  match t with
  | [] => upd_end o f same lindex uindex l (ofr pad) uindex []
  | x :: t' =>
    if b_ge o (fst lindex) (fst (snd x)) then
      match upd_below o sm ofr f same pad lindex uindex (snd x) t' with
      | TBVal p => TBVal (l, (fst x, fst p) :: snd p)
      | TBTop => TBTop
      | TBBot => TBBot
      end
    else upd_over o sm ofr f same pad lindex uindex l (fst x) (snd x) t'
  end.

Definition seg_update_core {M : Type} (o : oracle) (sm : M -> M -> M) (ofr : bit -> M)
    (f : M -> option M) (same : bool) (lindex uindex : abound) (m : sgm M) : tb (sgm M) :=
  match
    (if b_ge o (fst lindex) (fst (sg_start m)) then
       upd_below o sm ofr f same (sg_pad m) lindex uindex (sg_start m) (sg_segs m)
     else
       match ab_lower_bound (fun _ => o) lindex (sg_start m) with
       | Some l' =>
         upd_over o sm ofr f same (sg_pad m) lindex uindex l' (ofr (sg_pad m)) (sg_start m)
           (sg_segs m)
       | None => TBTop
       end)
  with
  | TBVal p => TBVal (mk_sgm (fst p) (snd p) (sg_pad m))
  | TBTop => TBTop
  | TBBot => TBBot
  end.

Lemma upd_end_sound : forall (M : Type) (G : M -> ctree -> Prop) e o f same lindex uindex l v u
    tail cells cells' l' r,
  oracle_sound o e ->
  eval_bound e (fst l) <= eval_bound e (fst lindex) ->
  eval_bound e (fst lindex) <= eval_bound e (fst uindex) ->
  eval_bound e (fst uindex) <= eval_bound e (fst u) ->
  (same = true -> eval_bound e (fst lindex) = eval_bound e (fst uindex)) ->
  (forall i, eval_bound e (fst l) <= i < eval_bound e (fst u) -> G v (cells i)) ->
  segs_sat G (eval_bound e) (eval_bound e (fst u)) tail cells ->
  (forall w nv i, f w = Some nv ->
     eval_bound e (fst lindex) <= i < eval_bound e (fst uindex) ->
     G w (cells i) -> G nv (cells' i)) ->
  (forall i, ~ (eval_bound e (fst lindex) <= i < eval_bound e (fst uindex)) ->
     cells' i = cells i) ->
  upd_end o f same lindex uindex l v u tail = TBVal (l', r) ->
  eval_bound e (fst l') = eval_bound e (fst l) /\
  segs_sat G (eval_bound e) (eval_bound e (fst l)) r cells' /\
  segs_last (eval_bound e) (eval_bound e (fst l)) r =
    segs_last (eval_bound e) (eval_bound e (fst u)) tail.
Proof.
  intros M G e o f same lindex uindex l v u tail cells cells' l' r Ho H1 H2 H3 Hsame Hv Ht
    Hf Hout. unfold upd_end.
  destruct (f v) as [nv|] eqn:Ef; [| discriminate]. intros [= <- <-].
  assert (A1 : forall i, eval_bound e (fst l) <= i < eval_bound e (fst lindex) -> G v (cells' i)).
  { intros i Hi. rewrite Hout by lia. apply Hv. lia. }
  assert (A2 : forall i, eval_bound e (fst lindex) <= i < eval_bound e (fst uindex) ->
                         G nv (cells' i)).
  { intros i Hi. eapply Hf; [exact Ef | exact Hi | apply Hv; lia]. }
  assert (A3 : forall i, eval_bound e (fst uindex) <= i < eval_bound e (fst u) -> G v (cells' i)).
  { intros i Hi. rewrite Hout by lia. apply Hv. lia. }
  assert (A4 : forall X, X = eval_bound e (fst u) -> segs_sat G (eval_bound e) X tail cells').
  { intros X ->. eapply segs_sat_ext; [| exact Ht]. intros i Hi. apply Hout. lia. }
  assert (A5 : forall X, X = eval_bound e (fst u) ->
                 segs_last (eval_bound e) X tail = segs_last (eval_bound e) (eval_bound e (fst u)) tail).
  { intros X ->. reflexivity. }
  destruct (b_ge o (fst l) (fst lindex)) eqn:E1; destruct (b_ge o (fst uindex) (fst u)) eqn:E2;
    destruct same;
    try (apply (b_ge_sound o e _ _ Ho) in E1); try (apply (b_ge_sound o e _ _ Ho) in E2);
    try (specialize (Hsame eq_refl)); simpl;
    (split; [lia |
      split; [repeat split; try lia;
              try (intros i Hi; first [apply A1; lia | apply A2; lia | apply A3; lia]);
              try (apply A4; lia)
             | try (apply A5; lia)]]).
Qed.

Lemma upd_over_sound : forall (M : Type) (G : M -> ctree -> Prop) e o sm ofr f same pad
    lindex uindex l cells cells',
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  eval_bound e (fst l) <= eval_bound e (fst lindex) ->
  eval_bound e (fst lindex) <= eval_bound e (fst uindex) ->
  (same = true -> eval_bound e (fst lindex) = eval_bound e (fst uindex)) ->
  (forall w nv i, f w = Some nv ->
     eval_bound e (fst lindex) <= i < eval_bound e (fst uindex) ->
     G w (cells i) -> G nv (cells' i)) ->
  (forall i, ~ (eval_bound e (fst lindex) <= i < eval_bound e (fst uindex)) ->
     cells' i = cells i) ->
  forall s v u l' r,
  (forall i, eval_bound e (fst l) <= i < eval_bound e (fst u) -> G v (cells i)) ->
  segs_sat G (eval_bound e) (eval_bound e (fst u)) s cells ->
  (forall i, segs_last (eval_bound e) (eval_bound e (fst u)) s <= i ->
     leaves_sat (gamma_bit pad) (cells i)) ->
  upd_over o sm ofr f same pad lindex uindex l v u s = TBVal (l', r) ->
  eval_bound e (fst l') = eval_bound e (fst l) /\
  segs_sat G (eval_bound e) (eval_bound e (fst l)) r cells' /\
  segs_last (eval_bound e) (eval_bound e (fst u)) s <=
    segs_last (eval_bound e) (eval_bound e (fst l)) r /\
  eval_bound e (fst uindex) <= segs_last (eval_bound e) (eval_bound e (fst l)) r.
Proof.
  intros M G e o sm ofr f same pad lindex uindex l cells cells' Ho Hsl Hsr Hofr H1 H2 Hsame
    Hf Hout.
  induction s as [|x t IH]; intros v u l' r Hv Hs Hp; cbn [upd_over];
    destruct (b_le o (fst uindex) (fst u)) eqn:EL.
  - intros H. apply (b_le_sound o e _ _ Ho) in EL.
    destruct (upd_end_sound M G e o f same lindex uindex l v u [] cells cells' l' r
                Ho H1 H2 EL Hsame Hv Hs Hf Hout H) as [C1 [C2 C3]].
    simpl in C3. simpl. rewrite C3. repeat split; try assumption; lia.
  - destruct (ab_upper_bound (fun _ => o) u uindex) as [u'|] eqn:EU; [| discriminate].
    intros H.
    pose proof (ab_upper_bound_sound_l (fun _ => o) e _ _ _ Ho EU) as HU1.
    pose proof (ab_upper_bound_sound_r (fun _ => o) e _ _ _ Ho EU) as HU2.
    assert (Hv' : forall i, eval_bound e (fst l) <= i < eval_bound e (fst u') ->
                            G (sm v (ofr pad)) (cells i)).
    { intros i Hi. destruct (Z_lt_dec i (eval_bound e (fst u))) as [Hlt|Hge].
      - apply Hsl. apply Hv. lia.
      - apply Hsr. apply Hofr. apply Hp. simpl. lia. }
    destruct (upd_end_sound M G e o f same lindex uindex l _ u' [] cells cells' l' r
                Ho H1 H2 HU2 Hsame Hv' I Hf Hout H) as [C1 [C2 C3]].
    simpl in C3. simpl. rewrite C3. repeat split; try assumption; lia.
  - intros H. apply (b_le_sound o e _ _ Ho) in EL.
    destruct (upd_end_sound M G e o f same lindex uindex l v u (x :: t) cells cells' l' r
                Ho H1 H2 EL Hsame Hv Hs Hf Hout H) as [C1 [C2 C3]].
    pose proof (segs_sat_last_ge _ _ _ _ _ _ Hs) as HG.
    rewrite C3. repeat split; try assumption; lia.
  - intros H. destruct Hs as [B1 [B2 B3]]. simpl in Hp.
    apply IH in H; [exact H | | exact B3 | exact Hp].
    intros i Hi. destruct (Z_lt_dec i (eval_bound e (fst u))) as [Hlt|Hge].
    + apply Hsl. apply Hv. lia.
    + apply Hsr. apply B2. lia.
Qed.

Lemma upd_below_sound : forall (M : Type) (G : M -> ctree -> Prop) e o sm ofr f same pad
    lindex uindex cells cells',
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  eval_bound e (fst lindex) <= eval_bound e (fst uindex) ->
  (same = true -> eval_bound e (fst lindex) = eval_bound e (fst uindex)) ->
  (forall w nv i, f w = Some nv ->
     eval_bound e (fst lindex) <= i < eval_bound e (fst uindex) ->
     G w (cells i) -> G nv (cells' i)) ->
  (forall i, ~ (eval_bound e (fst lindex) <= i < eval_bound e (fst uindex)) ->
     cells' i = cells i) ->
  forall t l l' r,
  eval_bound e (fst l) <= eval_bound e (fst lindex) ->
  segs_sat G (eval_bound e) (eval_bound e (fst l)) t cells ->
  (forall i, segs_last (eval_bound e) (eval_bound e (fst l)) t <= i ->
     leaves_sat (gamma_bit pad) (cells i)) ->
  upd_below o sm ofr f same pad lindex uindex l t = TBVal (l', r) ->
  eval_bound e (fst l') = eval_bound e (fst l) /\
  segs_sat G (eval_bound e) (eval_bound e (fst l)) r cells' /\
  segs_last (eval_bound e) (eval_bound e (fst l)) t <=
    segs_last (eval_bound e) (eval_bound e (fst l)) r /\
  eval_bound e (fst uindex) <= segs_last (eval_bound e) (eval_bound e (fst l)) r.
Proof.
  intros M G e o sm ofr f same pad lindex uindex cells cells' Ho Hsl Hsr Hofr H2 Hsame Hf Hout.
  induction t as [|x t IH]; intros l l' r H1 Hs Hp; cbn [upd_below].
  - intros H.
    assert (Hv : forall i, eval_bound e (fst l) <= i < eval_bound e (fst uindex) ->
                           G (ofr pad) (cells i)).
    { intros i Hi. apply Hofr. apply Hp. simpl. lia. }
    assert (H3 : eval_bound e (fst uindex) <= eval_bound e (fst uindex)) by lia.
    destruct (upd_end_sound M G e o f same lindex uindex l _ uindex [] cells cells' l' r
                Ho H1 H2 H3 Hsame Hv I Hf Hout H) as [C1 [C2 C3]].
    simpl in C3. simpl. rewrite C3. repeat split; try assumption; lia.
  - destruct Hs as [B1 [B2 B3]]. simpl in Hp.
    destruct (b_ge o (fst lindex) (fst (snd x))) eqn:EG.
    + destruct (upd_below o sm ofr f same pad lindex uindex (snd x) t) as [| |[u' r']] eqn:EB;
        try discriminate.
      intros [= <- <-]. apply (b_ge_sound o e _ _ Ho) in EG.
      destruct (IH (snd x) u' r') as [C1 [C2 [C3 C4]]]; [lia | exact B3 | exact Hp | exact EB |].
      simpl. rewrite C1. repeat split; try assumption; try lia.
      intros i Hi. rewrite Hout by lia. apply B2. lia.
    + intros H. simpl.
      apply (upd_over_sound M G e o sm ofr f same pad lindex uindex l cells cells'
               Ho Hsl Hsr Hofr H1 H2 Hsame Hf Hout t (fst x) (snd x) l' r B2 B3 Hp H).
Qed.

Lemma seg_update_core_sound : forall (M : Type) (G : M -> ctree -> Prop) e o sm ofr f same
    lindex uindex m r cells cells',
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  eval_bound e (fst lindex) <= eval_bound e (fst uindex) ->
  (same = true -> eval_bound e (fst lindex) = eval_bound e (fst uindex)) ->
  (forall w nv i, f w = Some nv ->
     eval_bound e (fst lindex) <= i < eval_bound e (fst uindex) ->
     G w (cells i) -> G nv (cells' i)) ->
  (forall i, ~ (eval_bound e (fst lindex) <= i < eval_bound e (fst uindex)) ->
     cells' i = cells i) ->
  sgm_sat G (eval_bound e) m cells ->
  seg_update_core o sm ofr f same lindex uindex m = TBVal r ->
  sgm_sat G (eval_bound e) r cells'.
Proof.
  intros M G e o sm ofr f same lindex uindex m r cells cells' Ho Hsl Hsr Hofr H2 Hsame Hf Hout
    [Hs Hp]. unfold seg_update_core.
  destruct (b_ge o (fst lindex) (fst (sg_start m))) eqn:EG.
  - destruct (upd_below o sm ofr f same (sg_pad m) lindex uindex (sg_start m) (sg_segs m))
      as [| |[l' sg]] eqn:EB; try discriminate.
    intros [= <-]. apply (b_ge_sound o e _ _ Ho) in EG.
    destruct (upd_below_sound M G e o sm ofr f same (sg_pad m) lindex uindex cells cells'
                Ho Hsl Hsr Hofr H2 Hsame Hf Hout (sg_segs m) (sg_start m) l' sg) as [C1 [C2 [C3 C4]]];
      [lia | exact Hs | intros i Hi; apply Hp; right; exact Hi | exact EB |].
    unfold sgm_sat, seg_sat. simpl. rewrite C1. split; [exact C2 |].
    intros i Hi. rewrite Hout by lia. apply Hp. destruct Hi; [left | right]; lia.
  - destruct (ab_lower_bound (fun _ => o) lindex (sg_start m)) as [l0|] eqn:EL; [| discriminate].
    destruct (upd_over o sm ofr f same (sg_pad m) lindex uindex l0 (ofr (sg_pad m)) (sg_start m)
                (sg_segs m)) as [| |[l' sg]] eqn:EB; try discriminate.
    intros [= <-].
    pose proof (ab_lower_bound_sound_l (fun _ => o) e _ _ _ Ho EL) as HL1.
    pose proof (ab_lower_bound_sound_r (fun _ => o) e _ _ _ Ho EL) as HL2.
    destruct (upd_over_sound M G e o sm ofr f same (sg_pad m) lindex uindex l0 cells cells'
                Ho Hsl Hsr Hofr HL1 H2 Hsame Hf Hout (sg_segs m) (ofr (sg_pad m)) (sg_start m)
                l' sg) as [C1 [C2 [C3 C4]]];
      [intros i Hi; apply Hofr; apply Hp; left; lia | exact Hs
       | intros i Hi; apply Hp; right; exact Hi | exact EB |].
    unfold sgm_sat, seg_sat. simpl. rewrite C1. split; [exact C2 |].
    intros i Hi. rewrite Hout by lia. apply Hp. destruct Hi; [left | right]; lia.
Qed.

(** Aging: every bound but the last one gets older. *)
Fixpoint segs_aging {M : Type} (segs : list (M * abound)) : list (M * abound) :=
  match segs with
  | [] => []
  | x :: t =>
    match t with
    | [] => [x]
    | _ :: _ => (fst x, ab_aging (snd x)) :: segs_aging t
    end
  end.

Definition seg_aging {M : Type} (m : sgm M) : sgm M :=
  mk_sgm (sg_start m) (segs_aging (sg_segs m)) (sg_pad m).

Lemma segs_aging_sound : forall (M : Type) (G : M -> ctree -> Prop) ev cells
    (segs : list (M * abound)) l,
  segs_sat G ev l segs cells ->
  segs_sat G ev l (segs_aging segs) cells /\ segs_last ev l (segs_aging segs) = segs_last ev l segs.
Proof.
  intros M G ev cells segs. induction segs as [|x t IH]; intros l Hs; [simpl; auto |].
  destruct t as [|y t'].
  - simpl. split; [exact Hs | reflexivity].
  - change (segs_aging (x :: y :: t')) with ((fst x, ab_aging (snd x)) :: segs_aging (y :: t')).
    destruct Hs as [H1 [H2 H3]]. destruct (IH _ H3) as [I1 I2].
    split; [split; [exact H1 | split; [exact H2 | exact I1]] | exact I2].
Qed.

(** [limit_size]: while there are too many segments, the oldest inner
    bounds are removed. *)
Fixpoint seg_age_aux {M : Type} (acc : Z) (t : list (M * abound)) : option Z :=
  match t with
  | [] => None
  | x :: t' =>
    match t' with
    | [] => Some acc
    | _ :: _ => seg_age_aux (Z.max acc (ab_age (snd x))) t'
    end
  end.

Definition seg_age {M : Type} (segs : list (M * abound)) : option Z :=
  match segs with
  | [] => None
  | x :: t => seg_age_aux (ab_age (snd x)) t
  end.

Fixpoint rem_eld {M : Type} (n : nat) (o : oracle) (sm : M -> M -> M) (limit : Z)
    (l : abound) (segs : list (M * abound)) {struct n} : list (M * abound) :=
  match n with
  | O => segs
  | S n' =>
    match segs with
    | [] => segs
    | x :: t =>
      match t with
      | [] => segs
      | _ :: _ =>
        if Z.leb limit (ab_age (snd x)) then
          match smash_head o sm l segs with
          | Some s' => rem_eld n' o sm limit l s'
          | None => segs
          end
        else x :: rem_eld n' o sm limit (snd x) t
      end
    end
  end.

Fixpoint limit_aux {M : Type} (n : nat) (o : oracle) (sm : M -> M -> M) (limit : nat)
    (start : abound) (segs : list (M * abound)) {struct n} : list (M * abound) :=
  match n with
  | O => segs
  | S n' =>
    if Nat.leb (length segs) limit then segs
    else
      match seg_age segs with
      | Some oldest =>
        if Z.ltb 0 oldest then
          limit_aux n' o sm limit start (rem_eld (length segs) o sm oldest start segs)
        else segs
      | None => segs
      end
  end.

Definition seg_limit_size {M : Type} (o : oracle) (sm : M -> M -> M) (limit : nat)
    (m : sgm M) : sgm M :=
  mk_sgm (sg_start m)
    (limit_aux (length (sg_segs m)) o sm (Nat.max 1 limit) (sg_start m) (sg_segs m)) (sg_pad m).

Lemma rem_eld_sound : forall (M : Type) (G : M -> ctree -> Prop) e o sm limit cells,
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  forall n l segs,
  segs_sat G (eval_bound e) (eval_bound e (fst l)) segs cells ->
  segs_sat G (eval_bound e) (eval_bound e (fst l)) (rem_eld n o sm limit l segs) cells /\
  segs_last (eval_bound e) (eval_bound e (fst l)) (rem_eld n o sm limit l segs) =
    segs_last (eval_bound e) (eval_bound e (fst l)) segs.
Proof.
  intros M G e o sm limit cells Ho Hsl Hsr. induction n as [|n IH]; intros l segs Hs;
    cbn [rem_eld]; [auto |].
  destruct segs as [|x t]; [auto |]. destruct t as [|y t']; [auto |].
  destruct (Z.leb limit (ab_age (snd x))).
  - destruct (smash_head o sm l (x :: y :: t')) as [s'|] eqn:ES; [| auto].
    destruct (smash_head_sound M G e o sm l _ _ cells Ho Hsl Hsr ES Hs) as [I1 I2].
    destruct (IH l s' I1) as [J1 J2]. split; [exact J1 | rewrite J2; exact I2].
  - destruct Hs as [H1 [H2 H3]]. destruct (IH (snd x) _ H3) as [J1 J2].
    split; [split; [exact H1 | split; [exact H2 | exact J1]] | exact J2].
Qed.

Lemma limit_aux_sound : forall (M : Type) (G : M -> ctree -> Prop) e o sm limit start cells,
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  forall n segs,
  segs_sat G (eval_bound e) (eval_bound e (fst start)) segs cells ->
  segs_sat G (eval_bound e) (eval_bound e (fst start)) (limit_aux n o sm limit start segs) cells /\
  segs_last (eval_bound e) (eval_bound e (fst start)) (limit_aux n o sm limit start segs) =
    segs_last (eval_bound e) (eval_bound e (fst start)) segs.
Proof.
  intros M G e o sm limit start cells Ho Hsl Hsr. induction n as [|n IH]; intros segs Hs;
    cbn [limit_aux]; [auto |].
  destruct (Nat.leb (length segs) limit); [auto |].
  destruct (seg_age segs) as [oldest|]; [| auto].
  destruct (Z.ltb 0 oldest); [| auto].
  destruct (rem_eld_sound M G e o sm oldest cells Ho Hsl Hsr (length segs) start segs Hs)
    as [I1 I2].
  destruct (IH _ I1) as [J1 J2]. split; [exact J1 | rewrite J2; exact I2].
Qed.

(** [update].  [same] is upstream's physical equality of the two indexes: it
    is how a partitioning hint is added. *)
Definition seg_update {M : Type} (o : oracle) (sm : M -> M -> M) (ofr : bit -> M)
    (limit : nat) (f : M -> option M) (same : bool) (m : sgm M) (lidx uidx : mbound) :
    tb (sgm M) :=
  match seg_update_core o sm ofr f same
          (if same then ab_everlasting lidx else ab_birth lidx)
          (if same then ab_everlasting uidx else ab_birth uidx)
          (if same then m else seg_remove_empty o m) with
  | TBVal r => TBVal (seg_limit_size o sm limit (seg_aging r))
  | TBTop => TBTop
  | TBBot => TBBot
  end.

Theorem seg_update_sound : forall (M : Type) (G : M -> ctree -> Prop) e o sm ofr limit f same
    m lidx uidx r cells cells',
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  eval_bound e lidx <= eval_bound e uidx ->
  (same = true -> eval_bound e lidx = eval_bound e uidx) ->
  (forall w nv i, f w = Some nv -> eval_bound e lidx <= i < eval_bound e uidx ->
     G w (cells i) -> G nv (cells' i)) ->
  (forall i, ~ (eval_bound e lidx <= i < eval_bound e uidx) -> cells' i = cells i) ->
  sgm_sat G (eval_bound e) m cells ->
  seg_update o sm ofr limit f same m lidx uidx = TBVal r ->
  sgm_sat G (eval_bound e) r cells'.
Proof.
  intros M G e o sm ofr limit f same m lidx uidx r cells cells' Ho Hsl Hsr Hofr H2 Hsame Hf Hout
    Hm. unfold seg_update.
  assert (Hm' : sgm_sat G (eval_bound e) (if same then m else seg_remove_empty o m) cells).
  { destruct same; [exact Hm | apply seg_remove_empty_sound; assumption]. }
  destruct same;
  (match goal with
   | |- context [seg_update_core o sm ofr f ?s ?li ?ui ?mm] =>
     destruct (seg_update_core o sm ofr f s li ui mm) as [| |r0] eqn:EC; try discriminate;
     intros [= <-];
     destruct (seg_update_core_sound M G e o sm ofr f s li ui mm r0 cells cells'
                 Ho Hsl Hsr Hofr H2 Hsame Hf Hout Hm' EC) as [Hs Hp]
   end);
  destruct (segs_aging_sound M G (eval_bound e) cells' _ _ Hs) as [I1 I2];
  destruct (limit_aux_sound M G e o sm (Nat.max 1 limit) (sg_start r0) cells' Ho Hsl Hsr
              (length (segs_aging (sg_segs r0))) _ I1) as [J1 J2];
  unfold sgm_sat, seg_sat, seg_limit_size, seg_aging; cbn [sg_start sg_segs sg_pad];
  (split; [exact J1 |]);
  rewrite J2, I2; exact Hp.
Qed.

(** [add_segmentation_bounds]. *)
Definition seg_add_bounds {M : Type} (o : oracle) (sm : M -> M -> M) (ofr : bit -> M)
    (limit : nat) (bounds : list mbound) (m : sgm M) : sgm M :=
  fold_left
    (fun acc b =>
       match seg_update o sm ofr limit (fun x => Some x) true acc b b with
       | TBVal m' => m'
       | TBTop => acc
       | TBBot => acc
       end) bounds m.

Theorem seg_add_bounds_sound : forall (M : Type) (G : M -> ctree -> Prop) e o sm ofr limit
    bounds m cells,
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  sgm_sat G (eval_bound e) m cells ->
  sgm_sat G (eval_bound e) (seg_add_bounds o sm ofr limit bounds m) cells.
Proof.
  intros M G e o sm ofr limit bounds. induction bounds as [|b q IH]; intros m cells Ho Hsl Hsr
    Hofr Hm; simpl; [exact Hm |].
  apply IH; auto.
  destruct (seg_update o sm ofr limit (fun x => Some x) true m b b) as [| |m'] eqn:EU;
    try exact Hm.
  eapply (seg_update_sound M G e o sm ofr limit (fun x => Some x) true m b b m' cells cells);
    eauto; try lia; try (intros w nv i [= <-] _ Hw; exact Hw).
Qed.

(** [hull]: constant bounds of the segmentation. *)
Fixpoint segs_last_bound {M : Type} (l : abound) (segs : list (M * abound)) : abound :=
  match segs with
  | [] => l
  | x :: q => segs_last_bound (snd x) q
  end.

Lemma segs_last_bound_eval : forall (M : Type) ev (segs : list (M * abound)) l,
  ev (fst (segs_last_bound l segs)) = segs_last ev (ev (fst l)) segs.
Proof.
  intros M ev segs. induction segs as [|x q IH]; intros l; simpl; [reflexivity | apply IH].
Qed.

Definition seg_hull {M : Type} (o : oracle) (m : sgm M) : option (Z * Z) :=
  match sg_segs m with
  | [] => None
  | _ :: _ =>
    match b_lo o (fst (sg_start m)), b_hi o (fst (segs_last_bound (sg_start m) (sg_segs m))) with
    | Some a, Some b => Some (a, b)
    | _, _ => None
    end
  end.

Theorem seg_hull_sound : forall (M : Type) e o (m : sgm M) a b,
  oracle_sound o e -> seg_hull o m = Some (a, b) ->
  a <= eval_bound e (fst (sg_start m)) /\
  segs_last (eval_bound e) (eval_bound e (fst (sg_start m))) (sg_segs m) <= b.
Proof.
  intros M e o m a b Ho. unfold seg_hull. destruct (sg_segs m) as [|x q] eqn:Es; [discriminate |].
  destruct (b_lo o (fst (sg_start m))) as [a'|] eqn:E1; [| discriminate].
  destruct (b_hi o (fst (segs_last_bound (sg_start m) (x :: q)))) as [b'|] eqn:E2; [| discriminate].
  intros [= <- <-]. split; [eapply b_lo_sound; eassumption |].
  rewrite <- (segs_last_bound_eval M (eval_bound e)). eapply b_hi_sound; eassumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** 7. Assignment to a variable of the bounds                                 *)
(** ------------------------------------------------------------------------- *)

(** The inner bounds, from the last one to the first one.  [cur] is the
    segment whose upper bound is already converted; a bound that cannot be
    converted is removed and its two segments are joined. *)
Fixpoint ib_inner {M : Type} (inc : abound -> option abound) (sm : M -> M -> M) (p : bit)
    (l : abound) (acc : list (M * abound)) (cur : M * abound) (rest : list (M * abound)) :
    sgm M :=
  match rest with
  | [] => mk_sgm l (cur :: acc) p
  | x :: t =>
    match inc (snd x) with
    | Some m' => ib_inner inc sm p l (cur :: acc) (fst x, m') t
    | None => ib_inner inc sm p l acc (sm (fst cur) (fst x), snd cur) t
    end
  end.

(** The last bound; the segments are in reverse order. *)
Fixpoint ib_end {M : Type} (o : oracle) (inc : abound -> option abound) (sm : M -> M -> M)
    (ofr : bit -> M) (rw : M -> bit) (p : bit) (l : abound) (rs : list (M * abound)) :
    option (sgm M) :=
  match rs with
  | [] => None
  | x :: t =>
    match inc (snd x) with
    | Some u' => Some (ib_inner inc sm p l [] (fst x, u') t)
    | None =>
      match b_hi o (fst (snd x)) with
      | None => ib_end o inc sm ofr rw (bit_join p (rw (fst x))) l t
      | Some c => Some (ib_inner inc sm p l [] (sm (ofr p) (fst x), ab_birth (BConst c)) t)
      end
    end
  end.

(** The start bound. *)
Fixpoint ib_start {M : Type} (o : oracle) (inc : abound -> option abound) (sm : M -> M -> M)
    (ofr : bit -> M) (rw : M -> bit) (p : bit) (l : abound) (s : list (M * abound)) :
    option (sgm M) :=
  match s with
  | [] => None
  | x :: t =>
    match inc l with
    | Some l' => ib_end o inc sm ofr rw p l' (rev (x :: t))
    | None =>
      match b_lo o (fst l) with
      | None => ib_start o inc sm ofr rw (bit_join p (rw (fst x))) (snd x) t
      | Some c =>
        ib_end o inc sm ofr rw p (ab_birth (BConst c)) (rev ((sm (ofr p) (fst x), snd x) :: t))
      end
    end
  end.

(** [incr_bound]: the segmentation after the assignment [x := x + i]
    ([i = None]: any assignment to [x]); [None] is upstream's [`Top]. *)
Definition seg_incr_bound {M : Type} (o : oracle) (sm : M -> M -> M) (ofr : bit -> M)
    (rw : M -> bit) (x : var_id) (i : option Z) (m : sgm M) : option (sgm M) :=
  ib_start o (ab_incr_or_const o x i) sm ofr rw (sg_pad m) (sg_start m)
    (sg_segs (seg_remove_empty o m)).

Lemma sgm_sat_intro : forall (M : Type) (G : M -> ctree -> Prop) ev (r : sgm M) l p cells,
  sg_start r = l -> sg_pad r = p ->
  segs_sat G ev (ev (fst l)) (sg_segs r) cells ->
  (forall i, i < ev (fst l) \/ segs_last ev (ev (fst l)) (sg_segs r) <= i ->
     leaves_sat (gamma_bit p) (cells i)) ->
  sgm_sat G ev r cells.
Proof. intros M G ev r l p cells <- <- H1 H2. split; assumption. Qed.

Lemma ib_inner_sound : forall (M : Type) (G : M -> ctree -> Prop) (ev ev' : mbound -> Z) inc sm
    p l cells,
  (forall b b', inc b = Some b' -> ev' (fst b') = ev (fst b)) ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  forall rest cur acc,
  segs_sat G ev (ev' (fst l)) (rev rest) cells ->
  segs_last ev (ev' (fst l)) (rev rest) <= ev' (fst (snd cur)) ->
  (forall i, segs_last ev (ev' (fst l)) (rev rest) <= i < ev' (fst (snd cur)) ->
     G (fst cur) (cells i)) ->
  segs_sat G ev' (ev' (fst (snd cur))) acc cells ->
  sg_start (ib_inner inc sm p l acc cur rest) = l /\
  sg_pad (ib_inner inc sm p l acc cur rest) = p /\
  segs_sat G ev' (ev' (fst l)) (sg_segs (ib_inner inc sm p l acc cur rest)) cells /\
  segs_last ev' (ev' (fst l)) (sg_segs (ib_inner inc sm p l acc cur rest)) =
    segs_last ev' (ev' (fst (snd cur))) acc.
Proof.
  intros M G ev ev' inc sm p l cells Hinc Hsl Hsr.
  induction rest as [|x t IH]; intros cur acc Hs Hle Hc Ha.
  - simpl in *. repeat split; assumption.
  - simpl rev in Hs, Hle, Hc. apply segs_sat_app in Hs. destruct Hs as [S1 S2].
    rewrite segs_last_app in Hle, Hc. simpl in S2, Hle, Hc. destruct S2 as [T1 [T2 _]].
    cbn [ib_inner]. destruct (inc (snd x)) as [m'|] eqn:EI.
    + pose proof (Hinc _ _ EI) as Hm.
      destruct (IH (fst x, m') (cur :: acc)) as [R1 [R2 [R3 R4]]].
      * exact S1.
      * simpl. rewrite Hm. exact T1.
      * simpl. rewrite Hm. exact T2.
      * simpl. rewrite Hm. repeat split; assumption.
      * repeat split; assumption.
    + destruct (IH (sm (fst cur) (fst x), snd cur) acc) as [R1 [R2 [R3 R4]]].
      * exact S1.
      * simpl. lia.
      * simpl. intros i Hi. destruct (Z_lt_dec i (ev (fst (snd x)))) as [Hlt|Hge].
        -- apply Hsr. apply T2. lia.
        -- apply Hsl. apply Hc. lia.
      * exact Ha.
      * repeat split; assumption.
Qed.

Lemma ib_end_sound : forall (M : Type) (G : M -> ctree -> Prop) e e' o inc sm ofr rw l cells,
  oracle_sound o e ->
  (forall b b', inc b = Some b' -> eval_bound e' (fst b') = eval_bound e (fst b)) ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  (forall m c, G m c -> leaves_sat (gamma_bit (rw m)) c) ->
  forall rs p r,
  segs_sat G (eval_bound e) (eval_bound e' (fst l)) (rev rs) cells ->
  (forall i, i < eval_bound e' (fst l) -> leaves_sat (gamma_bit p) (cells i)) ->
  (forall i, segs_last (eval_bound e) (eval_bound e' (fst l)) (rev rs) <= i ->
     leaves_sat (gamma_bit p) (cells i)) ->
  ib_end o inc sm ofr rw p l rs = Some r ->
  sgm_sat G (eval_bound e') r cells.
Proof.
  intros M G e e' o inc sm ofr rw l cells Ho Hinc Hsl Hsr Hofr Hrw.
  induction rs as [|x t IH]; intros p r Hs Hlo Hhi; cbn [ib_end]; [discriminate |].
  simpl rev in Hs, Hhi. apply segs_sat_app in Hs. destruct Hs as [S1 S2].
  rewrite segs_last_app in Hhi. simpl in S2, Hhi. destruct S2 as [T1 [T2 _]].
  destruct (inc (snd x)) as [u'|] eqn:EI.
  - intros [= <-]. pose proof (Hinc _ _ EI) as Hu.
    destruct (ib_inner_sound M G (eval_bound e) (eval_bound e') inc sm p l cells Hinc Hsl Hsr
                t (fst x, u') [] S1) as [R1 [R2 [R3 R4]]].
    + simpl. rewrite Hu. exact T1.
    + simpl. rewrite Hu. exact T2.
    + exact I.
    + apply (sgm_sat_intro M G (eval_bound e') _ _ _ cells R1 R2 R3). rewrite R4. simpl.
      rewrite Hu. intros i [Hi|Hi]; [apply Hlo; exact Hi | apply Hhi; exact Hi].
  - destruct (b_hi o (fst (snd x))) as [c|] eqn:EH.
    + intros [= <-]. pose proof (b_hi_sound o e _ _ Ho EH) as Hc.
      destruct (ib_inner_sound M G (eval_bound e) (eval_bound e') inc sm p l cells Hinc Hsl Hsr
                  t (sm (ofr p) (fst x), ab_birth (BConst c)) [] S1) as [R1 [R2 [R3 R4]]].
      * simpl. lia.
      * simpl. intros i Hi. destruct (Z_lt_dec i (eval_bound e (fst (snd x)))) as [Hlt|Hge].
        -- apply Hsr. apply T2. lia.
        -- apply Hsl. apply Hofr. apply Hhi. lia.
      * exact I.
      * apply (sgm_sat_intro M G (eval_bound e') _ _ _ cells R1 R2 R3). rewrite R4. simpl.
        intros i [Hi|Hi]; [apply Hlo; exact Hi | apply Hhi; lia].
    + intros H. eapply IH; [exact S1 | | | exact H].
      * intros i Hi. apply leaves_sat_join_l. apply Hlo. exact Hi.
      * intros i Hi. destruct (Z_lt_dec i (eval_bound e (fst (snd x)))) as [Hlt|Hge].
        -- apply leaves_sat_join_r. apply Hrw. apply T2. lia.
        -- apply leaves_sat_join_l. apply Hhi. lia.
Qed.

Lemma ib_start_sound : forall (M : Type) (G : M -> ctree -> Prop) e e' o inc sm ofr rw cells,
  oracle_sound o e ->
  (forall b b', inc b = Some b' -> eval_bound e' (fst b') = eval_bound e (fst b)) ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  (forall m c, G m c -> leaves_sat (gamma_bit (rw m)) c) ->
  forall s p l r,
  segs_sat G (eval_bound e) (eval_bound e (fst l)) s cells ->
  (forall i, i < eval_bound e (fst l) -> leaves_sat (gamma_bit p) (cells i)) ->
  (forall i, segs_last (eval_bound e) (eval_bound e (fst l)) s <= i ->
     leaves_sat (gamma_bit p) (cells i)) ->
  ib_start o inc sm ofr rw p l s = Some r ->
  sgm_sat G (eval_bound e') r cells.
Proof.
  intros M G e e' o inc sm ofr rw cells Ho Hinc Hsl Hsr Hofr Hrw.
  induction s as [|x t IH]; intros p l r Hs Hlo Hhi; cbn [ib_start]; [discriminate |].
  destruct (inc l) as [l'|] eqn:EI.
  - intros H. pose proof (Hinc _ _ EI) as Hl.
    apply (ib_end_sound M G e e' o inc sm ofr rw l' cells Ho Hinc Hsl Hsr Hofr Hrw
             (rev (x :: t)) p r); try exact H; rewrite ?rev_involutive, ?Hl; assumption.
  - destruct (b_lo o (fst l)) as [c|] eqn:EL.
    + intros H. pose proof (b_lo_sound o e _ _ Ho EL) as Hc.
      destruct Hs as [B1 [B2 B3]]. simpl in Hhi.
      apply (ib_end_sound M G e e' o inc sm ofr rw (ab_birth (BConst c)) cells Ho Hinc Hsl Hsr
               Hofr Hrw (rev ((sm (ofr p) (fst x), snd x) :: t)) p r); try exact H;
        rewrite ?rev_involutive; simpl.
      * repeat split; [lia | | exact B3]. intros i Hi.
        destruct (Z_lt_dec i (eval_bound e (fst l))) as [Hlt|Hge].
        -- apply Hsl. apply Hofr. apply Hlo. lia.
        -- apply Hsr. apply B2. lia.
      * intros i Hi. apply Hlo. lia.
      * exact Hhi.
    + intros H. destruct Hs as [B1 [B2 B3]]. simpl in Hhi.
      eapply IH; [exact B3 | | | exact H].
      * intros i Hi. destruct (Z_lt_dec i (eval_bound e (fst l))) as [Hlt|Hge].
        -- apply leaves_sat_join_l. apply Hlo. lia.
        -- apply leaves_sat_join_r. apply Hrw. apply B2. lia.
      * intros i Hi. apply leaves_sat_join_l. apply Hhi. exact Hi.
Qed.

Theorem seg_incr_bound_sound : forall (M : Type) (G : M -> ctree -> Prop) e e' o sm ofr rw x i
    m r cells,
  oracle_sound o e -> env_incr e e' x i ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  (forall m c, G m c -> leaves_sat (gamma_bit (rw m)) c) ->
  sgm_sat G (eval_bound e) m cells ->
  seg_incr_bound o sm ofr rw x i m = Some r ->
  sgm_sat G (eval_bound e') r cells.
Proof.
  intros M G e e' o sm ofr rw x i m r cells Ho He Hsl Hsr Hofr Hrw Hm H.
  destruct (seg_remove_empty_sound M G e o m cells Ho Hm) as [Hs Hp]. simpl in Hs, Hp.
  unfold seg_incr_bound in H.
  apply (ib_start_sound M G e e' o (ab_incr_or_const o x i) sm ofr rw cells Ho
           (fun b b' Hb => ab_incr_or_const_sound o e e' x i b b' Ho He Hb) Hsl Hsr Hofr Hrw
           (res_aux o (sg_start m) (sg_segs m)) (sg_pad m) (sg_start m) r Hs); [| | exact H].
  - intros j Hj. apply Hp. left. exact Hj.
  - intros j Hj. apply Hp. right. exact Hj.
Qed.

(** ------------------------------------------------------------------------- *)
(** 8. An update is bottom only when the function is                          *)
(** ------------------------------------------------------------------------- *)

Lemma upd_end_bot : forall (M : Type) (G : M -> ctree -> Prop) e o (f : M -> option M) same
    lindex uindex l v u tail cells,
  eval_bound e (fst l) <= eval_bound e (fst lindex) ->
  eval_bound e (fst uindex) <= eval_bound e (fst u) ->
  (forall i, eval_bound e (fst l) <= i < eval_bound e (fst u) -> G v (cells i)) ->
  upd_end o f same lindex uindex l v u tail = TBBot ->
  exists w, f w = None /\
    forall i, eval_bound e (fst lindex) <= i < eval_bound e (fst uindex) -> G w (cells i).
Proof.
  intros M G e o f same lindex uindex l v u tail cells H1 H3 Hv. unfold upd_end.
  destruct (f v) as [nv|] eqn:Ef; [discriminate |]. intros _. exists v. split; [exact Ef |].
  intros i Hi. apply Hv. lia.
Qed.

Lemma upd_over_bot : forall (M : Type) (G : M -> ctree -> Prop) e o sm ofr (f : M -> option M)
    same pad lindex uindex l cells,
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  eval_bound e (fst l) <= eval_bound e (fst lindex) ->
  forall s v u,
  (forall i, eval_bound e (fst l) <= i < eval_bound e (fst u) -> G v (cells i)) ->
  segs_sat G (eval_bound e) (eval_bound e (fst u)) s cells ->
  (forall i, segs_last (eval_bound e) (eval_bound e (fst u)) s <= i ->
     leaves_sat (gamma_bit pad) (cells i)) ->
  upd_over o sm ofr f same pad lindex uindex l v u s = TBBot ->
  exists w, f w = None /\
    forall i, eval_bound e (fst lindex) <= i < eval_bound e (fst uindex) -> G w (cells i).
Proof.
  intros M G e o sm ofr f same pad lindex uindex l cells Ho Hsl Hsr Hofr H1.
  induction s as [|x t IH]; intros v u Hv Hs Hp; cbn [upd_over];
    destruct (b_le o (fst uindex) (fst u)) eqn:EL.
  - intros H. apply (b_le_sound o e _ _ Ho) in EL.
    exact (upd_end_bot M G e o f same lindex uindex l v u [] cells H1 EL Hv H).
  - destruct (ab_upper_bound (fun _ => o) u uindex) as [u'|] eqn:EU; [| discriminate].
    intros H.
    pose proof (ab_upper_bound_sound_l (fun _ => o) e _ _ _ Ho EU) as HU1.
    pose proof (ab_upper_bound_sound_r (fun _ => o) e _ _ _ Ho EU) as HU2.
    refine (upd_end_bot M G e o f same lindex uindex l _ u' [] cells H1 HU2 _ H).
    intros i Hi. destruct (Z_lt_dec i (eval_bound e (fst u))) as [Hlt|Hge].
    + apply Hsl. apply Hv. lia.
    + apply Hsr. apply Hofr. apply Hp. simpl. lia.
  - intros H. apply (b_le_sound o e _ _ Ho) in EL.
    exact (upd_end_bot M G e o f same lindex uindex l v u (x :: t) cells H1 EL Hv H).
  - intros H. destruct Hs as [B1 [B2 B3]]. simpl in Hp.
    apply IH in H; [exact H | | exact B3 | exact Hp].
    intros i Hi. destruct (Z_lt_dec i (eval_bound e (fst u))) as [Hlt|Hge].
    + apply Hsl. apply Hv. lia.
    + apply Hsr. apply B2. lia.
Qed.

Lemma upd_below_bot : forall (M : Type) (G : M -> ctree -> Prop) e o sm ofr (f : M -> option M)
    same pad lindex uindex cells,
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  forall t l,
  eval_bound e (fst l) <= eval_bound e (fst lindex) ->
  segs_sat G (eval_bound e) (eval_bound e (fst l)) t cells ->
  (forall i, segs_last (eval_bound e) (eval_bound e (fst l)) t <= i ->
     leaves_sat (gamma_bit pad) (cells i)) ->
  upd_below o sm ofr f same pad lindex uindex l t = TBBot ->
  exists w, f w = None /\
    forall i, eval_bound e (fst lindex) <= i < eval_bound e (fst uindex) -> G w (cells i).
Proof.
  intros M G e o sm ofr f same pad lindex uindex cells Ho Hsl Hsr Hofr.
  induction t as [|x t IH]; intros l H1 Hs Hp; cbn [upd_below].
  - intros H.
    refine (upd_end_bot M G e o f same lindex uindex l _ uindex [] cells H1 _ _ H); [lia |].
    intros i Hi. apply Hofr. apply Hp. simpl. lia.
  - destruct Hs as [B1 [B2 B3]]. simpl in Hp.
    destruct (b_ge o (fst lindex) (fst (snd x))) eqn:EG.
    + destruct (upd_below o sm ofr f same pad lindex uindex (snd x) t) as [| |p] eqn:EB;
        try discriminate.
      intros _. apply (b_ge_sound o e _ _ Ho) in EG.
      apply (IH (snd x)); [lia | exact B3 | exact Hp | exact EB].
    + intros H.
      exact (upd_over_bot M G e o sm ofr f same pad lindex uindex l cells Ho Hsl Hsr Hofr H1
               t (fst x) (snd x) B2 B3 Hp H).
Qed.

Theorem seg_update_not_bot : forall (M : Type) (G : M -> ctree -> Prop) e o sm ofr limit
    (f : M -> option M) same m lidx uidx cells,
  oracle_sound o e ->
  (forall a b c, G a c -> G (sm a b) c) -> (forall a b c, G b c -> G (sm a b) c) ->
  (forall q c, leaves_sat (gamma_bit q) c -> G (ofr q) c) ->
  sgm_sat G (eval_bound e) m cells ->
  seg_update o sm ofr limit f same m lidx uidx = TBBot ->
  exists w, f w = None /\
    forall i, eval_bound e lidx <= i < eval_bound e uidx -> G w (cells i).
Proof.
  intros M G e o sm ofr limit f same m lidx uidx cells Ho Hsl Hsr Hofr Hm. unfold seg_update.
  assert (Hm' : sgm_sat G (eval_bound e) (if same then m else seg_remove_empty o m) cells).
  { destruct same; [exact Hm | apply seg_remove_empty_sound; assumption]. }
  set (li := if same then ab_everlasting lidx else ab_birth lidx).
  set (ui := if same then ab_everlasting uidx else ab_birth uidx).
  assert (Hl : eval_bound e (fst li) = eval_bound e lidx) by (unfold li; destruct same; reflexivity).
  assert (Hu : eval_bound e (fst ui) = eval_bound e uidx) by (unfold ui; destruct same; reflexivity).
  clearbody li ui. revert Hm'. generalize (if same then m else seg_remove_empty o m).
  intros mm [Hs Hp].
  destruct (seg_update_core o sm ofr f same li ui mm) as [| |r0] eqn:EC; try discriminate.
  intros _. rewrite <- Hl, <- Hu. unfold seg_update_core in EC.
  destruct (b_ge o (fst li) (fst (sg_start mm))) eqn:EG.
  - destruct (upd_below o sm ofr f same (sg_pad mm) li ui (sg_start mm) (sg_segs mm))
      as [| |p] eqn:EB; try discriminate.
    apply (b_ge_sound o e _ _ Ho) in EG.
    apply (upd_below_bot M G e o sm ofr f same (sg_pad mm) li ui cells Ho Hsl Hsr Hofr
             (sg_segs mm) (sg_start mm)); [lia | exact Hs | | exact EB].
    intros i Hi. apply Hp. right. exact Hi.
  - destruct (ab_lower_bound (fun _ => o) li (sg_start mm)) as [l0|] eqn:EL; [| discriminate].
    destruct (upd_over o sm ofr f same (sg_pad mm) li ui l0 (ofr (sg_pad mm)) (sg_start mm)
                (sg_segs mm)) as [| |p] eqn:EB; try discriminate.
    pose proof (ab_lower_bound_sound_l (fun _ => o) e _ _ _ Ho EL) as HL1.
    pose proof (ab_lower_bound_sound_r (fun _ => o) e _ _ _ Ho EL) as HL2.
    apply (upd_over_bot M G e o sm ofr f same (sg_pad mm) li ui l0 cells Ho Hsl Hsr Hofr HL1
             (sg_segs mm) (ofr (sg_pad mm)) (sg_start mm)); [| exact Hs | | exact EB].
    + intros i Hi. apply Hofr. apply Hp. left. lia.
    + intros i Hi. apply Hp. right. exact Hi.
Qed.
