(** * ModelTypes: frozen foundation of [Model_core].

    Shared types, well-formedness predicates and concretizations for the
    whole-program abstract memory layer of Frama-C 34.0~beta
    ([Memory_zone] / [Locations.Zone], [Locations] + [Addresses.Bits],
    [Lmap_bitwise], generic [Lmap] and [Cvalue.Model]).

    The layer composes directly on top of the verified sibling theories:
    - [OffsetmapVerified]: bit-level periodic offsetmaps over
      [V_Or_Uninitialized] scalar values ([BitVal], [IntIntervals],
      [TrOffset], [VOrUninit], [OffsetmapSpec]);
    - [CvalueVerified]: base identifiers, base sets and origins
      ([CvalTypes.base_id], [CvalTypes.base_set], [CvalTypes.origin]) and the
      strictly-sorted key invariant ([CvalTypes.sorted_strict]).

    Every type below is non-dependent, so OCaml extraction produces no
    [Obj.magic] and no [assert false].

    Naming convention for the modules built on this file: import the
    [OffsetmapVerified] modules listed below, but only [Require] (never
    [Import]) [CvalTypes] and always qualify its names, to avoid the clash
    between [VOrUninit.cval] and [CvalTypes.cval]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit OffsetmapSpec.
From CvalueVerified Require CvalTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Base identifiers, base sets and origins (from CvalueVerified)  *)
(** ========================================================================= *)

(** Base identifiers are non-negative integers; [0] is the [NULL] base. *)
Definition base_id : Type := CvalTypes.base_id.
Definition base_null : base_id := CvalTypes.base_null.
Definition origin : Type := CvalTypes.origin.
Definition base_set : Type := CvalTypes.base_set.

(** Base-set membership for memory zones and bit addresses.  Unlike
    [CvalTypes.base_set_mem] (which describes the garbled mixes of
    [Cvalue.V] and excludes [NULL]), a zone or an address set may contain
    every base, including [NULL]. *)
Definition bs_mem (b : base_id) (bs : base_set) : Prop :=
  match bs with
  | CvalTypes.BSTop => 0 <= b
  | CvalTypes.BSFin l => In b l
  end.

Definition bs_memb (b : base_id) (bs : base_set) : bool :=
  match bs with
  | CvalTypes.BSTop => Z.leb 0 b
  | CvalTypes.BSFin l => existsb (Z.eqb b) l
  end.

Definition wf_bs (bs : base_set) : Prop :=
  match bs with
  | CvalTypes.BSTop => True
  | CvalTypes.BSFin l => CvalTypes.sorted_strict l /\ Forall (fun b => 0 <= b) l
  end.

Lemma bs_memb_spec : forall b bs, bs_memb b bs = true <-> bs_mem b bs.
Proof.
  intros b [| l]; simpl.
  - rewrite Z.leb_le. tauto.
  - rewrite existsb_exists. split.
    + intros [x [Hin Heq]]. apply Z.eqb_eq in Heq. subst. exact Hin.
    + intros Hin. exists b. split; [exact Hin | apply Z.eqb_refl].
Qed.

(** ========================================================================= *)
(** Section 2: Strictly sorted association maps keyed by base identifiers    *)
(** ========================================================================= *)

Definition sorted_keys {A : Type} (m : list (Z * A)) : Prop :=
  CvalTypes.sorted_strict (map fst m).

Fixpoint am_find {A : Type} (k : Z) (m : list (Z * A)) : option A :=
  match m with
  | [] => None
  | (k', v) :: r =>
      if Z.eqb k' k then Some v
      else if Z.ltb k k' then None
      else am_find k r
  end.

(** Linear lookup without early exit; equal to [am_find] on sorted maps. *)
Fixpoint am_find_lin {A : Type} (k : Z) (m : list (Z * A)) : option A :=
  match m with
  | [] => None
  | (k', v) :: r => if Z.eqb k' k then Some v else am_find_lin k r
  end.

Fixpoint am_add {A : Type} (k : Z) (v : A) (m : list (Z * A)) : list (Z * A) :=
  match m with
  | [] => [(k, v)]
  | (k', v') :: r =>
      if Z.ltb k k' then (k, v) :: m
      else if Z.eqb k k' then (k, v) :: r
      else (k', v') :: am_add k v r
  end.

Fixpoint am_remove {A : Type} (k : Z) (m : list (Z * A)) : list (Z * A) :=
  match m with
  | [] => []
  | (k', v) :: r => if Z.eqb k k' then r else (k', v) :: am_remove k r
  end.

Fixpoint am_filter_map {A B : Type} (f : Z -> A -> option B) (m : list (Z * A))
  : list (Z * B) :=
  match m with
  | [] => []
  | (k, v) :: r =>
      match f k v with
      | Some w => (k, w) :: am_filter_map f r
      | None => am_filter_map f r
      end
  end.

Definition am_filter {A : Type} (f : Z -> A -> bool) (m : list (Z * A)) : list (Z * A) :=
  am_filter_map (fun k v => if f k v then Some v else None) m.

Definition am_map {A B : Type} (f : Z -> A -> B) (m : list (Z * A)) : list (Z * B) :=
  am_filter_map (fun k v => Some (f k v)) m.

Definition opt_cons {C : Type} (k : Z) (o : option C) (l : list (Z * C)) : list (Z * C) :=
  match o with
  | Some c => (k, c) :: l
  | None => l
  end.

(** Generic sorted merge with per-key decisions for keys bound on both
    sides ([fb]), only on the left ([fl]) or only on the right ([fr]). *)
Fixpoint am_merge {A B C : Type}
  (fb : Z -> A -> B -> option C) (fl : Z -> A -> option C) (fr : Z -> B -> option C)
  (m1 : list (Z * A)) (m2 : list (Z * B)) {struct m1} : list (Z * C) :=
  match m1 with
  | [] => am_filter_map fr m2
  | (k1, a) :: r1 =>
      (fix merge_r (m2' : list (Z * B)) : list (Z * C) :=
         match m2' with
         | [] => am_filter_map fl m1
         | (k2, b) :: r2 =>
             if Z.ltb k1 k2 then opt_cons k1 (fl k1 a) (am_merge fb fl fr r1 m2')
             else if Z.ltb k2 k1 then opt_cons k2 (fr k2 b) (merge_r r2)
             else opt_cons k1 (fb k1 a b) (am_merge fb fl fr r1 r2)
         end) m2
  end.

Definition merge_opt {A B C : Type}
  (fb : Z -> A -> B -> option C) (fl : Z -> A -> option C) (fr : Z -> B -> option C)
  (k : Z) (o1 : option A) (o2 : option B) : option C :=
  match o1, o2 with
  | Some a, Some b => fb k a b
  | Some a, None => fl k a
  | None, Some b => fr k b
  | None, None => None
  end.

(** Boolean universal predicate over the union of the keys of two maps. *)
Definition am_forall2 {A B : Type}
  (pb : Z -> A -> B -> bool) (pl : Z -> A -> bool) (pr : Z -> B -> bool)
  (m1 : list (Z * A)) (m2 : list (Z * B)) : bool :=
  forallb (fun kc => snd kc)
    (am_merge (fun k a b => Some (pb k a b)) (fun k a => Some (pl k a))
       (fun k b => Some (pr k b)) m1 m2).

Definition forall2_prop {A B : Type}
  (pb : Z -> A -> B -> bool) (pl : Z -> A -> bool) (pr : Z -> B -> bool)
  (k : Z) (o1 : option A) (o2 : option B) : Prop :=
  match o1, o2 with
  | Some a, Some b => pb k a b = true
  | Some a, None => pl k a = true
  | None, Some b => pr k b = true
  | None, None => True
  end.

(** ------------------------------------------------------------------------- *)
(** Association-map lemmas                                                    *)
(** ------------------------------------------------------------------------- *)

Lemma sorted_cons_iff : forall x l,
  CvalTypes.sorted_strict (x :: l) <->
  (forall y, In y l -> x < y) /\ CvalTypes.sorted_strict l.
Proof.
  intros x l. split.
  - intros H. split.
    + intros y Hy. exact (CvalTypes.sorted_strict_hd_lt x l y H Hy).
    + exact (CvalTypes.sorted_strict_tail x l H).
  - intros [H1 H2]. destruct l as [| y ys]; [exact I |].
    change (x < y /\ CvalTypes.sorted_strict (y :: ys)).
    split; [apply H1; left; reflexivity | exact H2].
Qed.

Lemma sorted_keys_nil : forall A, @sorted_keys A [].
Proof. intros A. exact I. Qed.

Lemma sorted_keys_cons_iff : forall A k (v : A) m,
  sorted_keys ((k, v) :: m) <->
  (forall y, In y (map fst m) -> k < y) /\ sorted_keys m.
Proof.
  intros A k v m. unfold sorted_keys. cbn [map fst]. apply sorted_cons_iff.
Qed.

Lemma am_find_lin_none : forall A k (m : list (Z * A)),
  (forall x, In x (map fst m) -> k < x) -> am_find_lin k m = None.
Proof.
  intros A k m H. induction m as [| [k' v] r IH]; simpl; [reflexivity |].
  destruct (Z.eqb_spec k' k) as [E | E].
  - specialize (H k' (or_introl eq_refl)). lia.
  - apply IH. intros x Hx. apply H. right. exact Hx.
Qed.

Lemma am_find_lin_not_in : forall A k (m : list (Z * A)),
  ~ In k (map fst m) -> am_find_lin k m = None.
Proof.
  intros A k m H. induction m as [| [k' v] r IH]; simpl; [reflexivity |].
  destruct (Z.eqb_spec k' k) as [E | E].
  - exfalso. apply H. left. exact E.
  - apply IH. intro Hin. apply H. right. exact Hin.
Qed.

Lemma am_find_lin_eq : forall A k (m : list (Z * A)),
  sorted_keys m -> am_find k m = am_find_lin k m.
Proof.
  intros A k m. induction m as [| [k' v] r IH]; intros Hs; simpl; [reflexivity |].
  apply sorted_keys_cons_iff in Hs. destruct Hs as [Hlt Hr].
  destruct (Z.eqb k' k) eqn:E; [reflexivity |].
  destruct (Z.ltb k k') eqn:L.
  - symmetry. apply am_find_lin_none. intros x Hx.
    apply Z.ltb_lt in L. specialize (Hlt x Hx). lia.
  - apply IH. exact Hr.
Qed.

Lemma am_find_lin_some_in : forall A k v (m : list (Z * A)),
  am_find_lin k m = Some v -> In (k, v) m.
Proof.
  intros A k v m. induction m as [| [k' v'] r IH]; simpl; [discriminate |].
  destruct (Z.eqb_spec k' k) as [E | E].
  - intros H. inversion H; subst. left. reflexivity.
  - intros H. right. apply IH. exact H.
Qed.

Lemma am_find_lin_in_key : forall A k (m : list (Z * A)),
  In k (map fst m) -> exists v, am_find_lin k m = Some v.
Proof.
  intros A k m. induction m as [| [k' v'] r IH]; simpl; [contradiction |].
  intros [E | Hin].
  - subst. exists v'. rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb k' k); [exists v'; reflexivity | apply IH; exact Hin].
Qed.

Lemma am_find_In : forall A k (v : A) m,
  sorted_keys m -> (am_find k m = Some v <-> In (k, v) m).
Proof.
  intros A k v m Hs. rewrite am_find_lin_eq by exact Hs.
  split; [apply am_find_lin_some_in |].
  induction m as [| [k' v'] r IH]; simpl; [contradiction |].
  apply sorted_keys_cons_iff in Hs. destruct Hs as [Hlt Hr].
  intros [Heq | Hin].
  - inversion Heq; subst. rewrite Z.eqb_refl. reflexivity.
  - destruct (Z.eqb_spec k' k) as [E | E].
    + exfalso. subst k'.
      assert (Hk : In k (map fst r)) by (apply in_map_iff; exists (k, v); auto).
      specialize (Hlt k Hk). lia.
    + apply IH; assumption.
Qed.

Lemma am_find_some_key : forall A k (v : A) m,
  sorted_keys m -> am_find k m = Some v -> In k (map fst m).
Proof.
  intros A k v m Hs H. apply am_find_In in H; [| exact Hs].
  apply in_map_iff. exists (k, v). auto.
Qed.

Lemma am_find_none_iff : forall A k (m : list (Z * A)),
  sorted_keys m -> (am_find k m = None <-> ~ In k (map fst m)).
Proof.
  intros A k m Hs. rewrite am_find_lin_eq by exact Hs. split.
  - intros H Hin. destruct (am_find_lin_in_key A k m Hin) as [v Hv]. congruence.
  - apply am_find_lin_not_in.
Qed.

(** [am_add] *)

Lemma am_add_keys : forall A k (v : A) m y,
  In y (map fst (am_add k v m)) -> y = k \/ In y (map fst m).
Proof.
  intros A k v m y. induction m as [| [k' v'] r IH]; simpl.
  - intros [H | []]. left. symmetry. exact H.
  - destruct (Z.ltb k k').
    + simpl. intros [H | H]; [left; symmetry; exact H | right; exact H].
    + destruct (Z.eqb_spec k k') as [E | E].
      * simpl. intros [H | H]; [left; symmetry; exact H | right; right; exact H].
      * simpl. intros [H | H]; [right; left; exact H |].
        destruct (IH H) as [H1 | H1]; [left; exact H1 | right; right; exact H1].
Qed.

Lemma am_add_sorted : forall A k (v : A) m,
  sorted_keys m -> sorted_keys (am_add k v m).
Proof.
  intros A k v m. induction m as [| [k' v'] r IH]; intros Hs; simpl.
  - exact I.
  - pose proof Hs as Hs0. apply sorted_keys_cons_iff in Hs. destruct Hs as [Hlt Hr].
    destruct (Z.ltb_spec k k') as [L | L].
    + apply sorted_keys_cons_iff. split; [| exact Hs0].
      cbn [map fst]. intros y [Hy | Hy]; [lia | specialize (Hlt y Hy); lia].
    + destruct (Z.eqb_spec k k') as [E | E].
      * subst k'. apply sorted_keys_cons_iff. split; [exact Hlt | exact Hr].
      * apply sorted_keys_cons_iff. split; [| apply IH; exact Hr].
        intros y Hy. destruct (am_add_keys A k v r y Hy) as [Hy1 | Hy1];
          [lia | apply Hlt; exact Hy1].
Qed.

Lemma am_find_lin_add : forall A k (v : A) m k2,
  am_find_lin k2 (am_add k v m) = if Z.eqb k k2 then Some v else am_find_lin k2 m.
Proof.
  intros A k v m k2. induction m as [| [k' v'] r IH]; simpl.
  - destruct (Z.eqb k k2); reflexivity.
  - destruct (Z.ltb k k').
    + simpl. reflexivity.
    + destruct (Z.eqb_spec k k') as [E | E].
      * subst k'. simpl. destruct (Z.eqb k k2); reflexivity.
      * simpl. destruct (Z.eqb_spec k' k2) as [E2 | E2].
        -- subst k2. destruct (Z.eqb_spec k k') as [E3 | E3]; [contradiction | reflexivity].
        -- exact IH.
Qed.

Lemma am_find_add : forall A k (v : A) m k2,
  sorted_keys m ->
  am_find k2 (am_add k v m) = if Z.eqb k k2 then Some v else am_find k2 m.
Proof.
  intros A k v m k2 Hs.
  rewrite (am_find_lin_eq _ _ _ (am_add_sorted A k v m Hs)), (am_find_lin_eq _ _ _ Hs).
  apply am_find_lin_add.
Qed.

(** [am_remove] *)

Lemma am_remove_keys : forall A k (m : list (Z * A)) y,
  In y (map fst (am_remove k m)) -> In y (map fst m).
Proof.
  intros A k m y. induction m as [| [k' v'] r IH]; simpl; [contradiction |].
  destruct (Z.eqb k k').
  - intros H. right. exact H.
  - simpl. intros [H | H]; [left; exact H | right; apply IH; exact H].
Qed.

Lemma am_remove_sorted : forall A k (m : list (Z * A)),
  sorted_keys m -> sorted_keys (am_remove k m).
Proof.
  intros A k m. induction m as [| [k' v'] r IH]; intros Hs; simpl; [exact I |].
  pose proof Hs as Hs0. apply sorted_keys_cons_iff in Hs. destruct Hs as [Hlt Hr].
  destruct (Z.eqb k k'); [exact Hr |].
  apply sorted_keys_cons_iff. split; [| apply IH; exact Hr].
  intros y Hy. apply Hlt. eapply am_remove_keys. exact Hy.
Qed.

Lemma am_find_remove : forall A k (m : list (Z * A)) k2,
  sorted_keys m ->
  am_find k2 (am_remove k m) = if Z.eqb k k2 then None else am_find k2 m.
Proof.
  intros A k m k2 Hs.
  rewrite (am_find_lin_eq _ _ _ (am_remove_sorted A k m Hs)), (am_find_lin_eq _ _ _ Hs).
  induction m as [| [k' v'] r IH]; simpl.
  - destruct (Z.eqb k k2); reflexivity.
  - apply sorted_keys_cons_iff in Hs. destruct Hs as [Hlt Hr].
    destruct (Z.eqb_spec k k') as [E | E].
    + subst k'. destruct (Z.eqb_spec k k2) as [E2 | E2].
      * subst k2. apply am_find_lin_none. intros x Hx. apply Hlt. exact Hx.
      * reflexivity.
    + simpl. destruct (Z.eqb_spec k' k2) as [E2 | E2].
      * subst k2. destruct (Z.eqb_spec k k') as [E3 | E3]; [contradiction | reflexivity].
      * apply IH. exact Hr.
Qed.

(** [am_filter_map], [am_filter], [am_map] *)

Lemma am_filter_map_keys : forall A B (f : Z -> A -> option B) m y,
  In y (map fst (am_filter_map f m)) -> In y (map fst m).
Proof.
  intros A B f m y. induction m as [| [k v] r IH]; simpl; [contradiction |].
  destruct (f k v) as [w |].
  - simpl. intros [H | H]; [left; exact H | right; apply IH; exact H].
  - intros H. right. apply IH. exact H.
Qed.

Lemma am_filter_map_sorted : forall A B (f : Z -> A -> option B) m,
  sorted_keys m -> sorted_keys (am_filter_map f m).
Proof.
  intros A B f m. induction m as [| [k v] r IH]; intros Hs; simpl; [exact I |].
  apply sorted_keys_cons_iff in Hs. destruct Hs as [Hlt Hr].
  destruct (f k v) as [w |].
  - apply sorted_keys_cons_iff. split; [| apply IH; exact Hr].
    intros y Hy. apply Hlt. eapply am_filter_map_keys. exact Hy.
  - apply IH. exact Hr.
Qed.

Lemma am_find_lin_filter_map : forall A B (f : Z -> A -> option B) m k,
  sorted_keys m ->
  am_find_lin k (am_filter_map f m) =
  match am_find_lin k m with Some v => f k v | None => None end.
Proof.
  intros A B f m k. induction m as [| [k' v] r IH]; intros Hs; simpl; [reflexivity |].
  apply sorted_keys_cons_iff in Hs. destruct Hs as [Hlt Hr].
  destruct (f k' v) as [w |] eqn:Hf.
  - simpl. destruct (Z.eqb_spec k' k) as [E | E].
    + subst. rewrite Hf. reflexivity.
    + apply IH. exact Hr.
  - destruct (Z.eqb_spec k' k) as [E | E].
    + subst k'. rewrite Hf. rewrite IH by exact Hr.
      rewrite (am_find_lin_none A k r Hlt). reflexivity.
    + apply IH. exact Hr.
Qed.

Lemma am_find_filter_map : forall A B (f : Z -> A -> option B) m k,
  sorted_keys m ->
  am_find k (am_filter_map f m) =
  match am_find k m with Some v => f k v | None => None end.
Proof.
  intros A B f m k Hs.
  rewrite (am_find_lin_eq _ _ _ (am_filter_map_sorted A B f m Hs)), (am_find_lin_eq _ _ _ Hs).
  apply am_find_lin_filter_map. exact Hs.
Qed.

Lemma am_filter_sorted : forall A (f : Z -> A -> bool) m,
  sorted_keys m -> sorted_keys (am_filter f m).
Proof. intros. apply am_filter_map_sorted. assumption. Qed.

Lemma am_find_filter : forall A (f : Z -> A -> bool) m k,
  sorted_keys m ->
  am_find k (am_filter f m) =
  match am_find k m with Some v => if f k v then Some v else None | None => None end.
Proof. intros. unfold am_filter. apply am_find_filter_map. assumption. Qed.

Lemma am_map_sorted : forall A B (f : Z -> A -> B) m,
  sorted_keys m -> sorted_keys (am_map f m).
Proof. intros. apply am_filter_map_sorted. assumption. Qed.

Lemma am_find_map : forall A B (f : Z -> A -> B) m k,
  sorted_keys m ->
  am_find k (am_map f m) = match am_find k m with Some v => Some (f k v) | None => None end.
Proof. intros. unfold am_map. apply am_find_filter_map. assumption. Qed.

(** [am_merge] *)

Lemma am_merge_nil_l : forall A B C fb fl fr (m2 : list (Z * B)),
  @am_merge A B C fb fl fr [] m2 = am_filter_map fr m2.
Proof. reflexivity. Qed.

Lemma am_merge_cons_nil : forall A B C fb fl fr k1 (a : A) r1,
  @am_merge A B C fb fl fr ((k1, a) :: r1) [] = am_filter_map fl ((k1, a) :: r1).
Proof. reflexivity. Qed.

Lemma am_merge_cons_cons : forall A B C fb fl fr k1 (a : A) r1 k2 (b : B) r2,
  @am_merge A B C fb fl fr ((k1, a) :: r1) ((k2, b) :: r2) =
  if Z.ltb k1 k2 then opt_cons k1 (fl k1 a) (am_merge fb fl fr r1 ((k2, b) :: r2))
  else if Z.ltb k2 k1 then opt_cons k2 (fr k2 b) (am_merge fb fl fr ((k1, a) :: r1) r2)
  else opt_cons k1 (fb k1 a b) (am_merge fb fl fr r1 r2).
Proof. reflexivity. Qed.

Lemma opt_cons_keys : forall C k (o : option C) l y,
  In y (map fst (opt_cons k o l)) -> y = k \/ In y (map fst l).
Proof.
  intros C k [c |] l y; simpl.
  - intros [H | H]; [left; symmetry; exact H | right; exact H].
  - intros H. right. exact H.
Qed.

Lemma opt_cons_sorted : forall C k (o : option C) l,
  (forall y, In y (map fst l) -> k < y) -> sorted_keys l -> sorted_keys (opt_cons k o l).
Proof.
  intros C k [c |] l Hlt Hs; simpl; [| exact Hs].
  apply sorted_keys_cons_iff. split; assumption.
Qed.

Lemma am_find_lin_opt_cons : forall C k (o : option C) l k2,
  am_find_lin k2 (opt_cons k o l) =
  if Z.eqb k k2 then match o with Some c => Some c | None => am_find_lin k2 l end
  else am_find_lin k2 l.
Proof.
  intros C k [c |] l k2; simpl; destruct (Z.eqb k k2); reflexivity.
Qed.

Lemma am_merge_keys : forall A B C fb fl fr (m1 : list (Z * A)) (m2 : list (Z * B)) y,
  In y (map fst (@am_merge A B C fb fl fr m1 m2)) ->
  In y (map fst m1) \/ In y (map fst m2).
Proof.
  intros A B C fb fl fr m1. induction m1 as [| [k1 a] r1 IH1]; intros m2 y.
  - rewrite am_merge_nil_l. intros H. right. eapply am_filter_map_keys. exact H.
  - induction m2 as [| [k2 b] r2 IH2].
    + rewrite am_merge_cons_nil. intros H. left. eapply am_filter_map_keys. exact H.
    + rewrite am_merge_cons_cons.
      destruct (Z.ltb k1 k2); [| destruct (Z.ltb k2 k1)]; intros H;
        destruct (opt_cons_keys _ _ _ _ _ H) as [Hy | Hy]; cbn [map fst In].
      * left. left. symmetry. exact Hy.
      * destruct (IH1 _ _ Hy) as [H1 | H1]; [left; right; exact H1 | right; exact H1].
      * right. left. symmetry. exact Hy.
      * destruct (IH2 Hy) as [H1 | H1]; [left; exact H1 | right; right; exact H1].
      * left. left. symmetry. exact Hy.
      * destruct (IH1 _ _ Hy) as [H1 | H1]; [left; right; exact H1 | right; right; exact H1].
Qed.

Lemma am_merge_sorted : forall A B C fb fl fr (m1 : list (Z * A)) (m2 : list (Z * B)),
  sorted_keys m1 -> sorted_keys m2 -> sorted_keys (@am_merge A B C fb fl fr m1 m2).
Proof.
  intros A B C fb fl fr m1. induction m1 as [| [k1 a] r1 IH1]; intros m2 Hs1 Hs2.
  - rewrite am_merge_nil_l. apply am_filter_map_sorted. exact Hs2.
  - induction m2 as [| [k2 b] r2 IH2].
    + rewrite am_merge_cons_nil. apply am_filter_map_sorted. exact Hs1.
    + pose proof Hs1 as Hs1'. pose proof Hs2 as Hs2'.
      apply sorted_keys_cons_iff in Hs1'. destruct Hs1' as [Hlt1 Hr1].
      apply sorted_keys_cons_iff in Hs2'. destruct Hs2' as [Hlt2 Hr2].
      rewrite am_merge_cons_cons.
      destruct (Z.ltb_spec k1 k2) as [L | L]; [| destruct (Z.ltb_spec k2 k1) as [L2 | L2]].
      * apply opt_cons_sorted; [| apply IH1; assumption].
        intros y Hy. destruct (am_merge_keys _ _ _ _ _ _ _ _ y Hy) as [H | H];
          [apply Hlt1; exact H |].
        cbn [map fst In] in H. destruct H as [H | H]; [lia | specialize (Hlt2 y H); lia].
      * apply opt_cons_sorted; [| apply IH2; assumption].
        intros y Hy. destruct (am_merge_keys _ _ _ _ _ _ _ _ y Hy) as [H | H];
          [| apply Hlt2; exact H].
        cbn [map fst In] in H. destruct H as [H | H]; [lia | specialize (Hlt1 y H); lia].
      * assert (k1 = k2) by lia. subst k2.
        apply opt_cons_sorted; [| apply IH1; assumption].
        intros y Hy. destruct (am_merge_keys _ _ _ _ _ _ _ _ y Hy) as [H | H];
          [apply Hlt1; exact H | apply Hlt2; exact H].
Qed.

Lemma am_find_lin_merge : forall A B C fb fl fr (m1 : list (Z * A)) (m2 : list (Z * B)) k,
  sorted_keys m1 -> sorted_keys m2 ->
  am_find_lin k (@am_merge A B C fb fl fr m1 m2) =
  merge_opt fb fl fr k (am_find_lin k m1) (am_find_lin k m2).
Proof.
  intros A B C fb fl fr m1. induction m1 as [| [k1 a] r1 IH1]; intros m2 k Hs1 Hs2.
  - rewrite am_merge_nil_l. rewrite am_find_lin_filter_map by exact Hs2.
    simpl. destruct (am_find_lin k m2); reflexivity.
  - induction m2 as [| [k2 b] r2 IH2].
    + rewrite am_merge_cons_nil. rewrite am_find_lin_filter_map by exact Hs1.
      simpl am_find_lin at 3. destruct (am_find_lin k ((k1, a) :: r1)); reflexivity.
    + pose proof Hs1 as Hs1'. pose proof Hs2 as Hs2'.
      apply sorted_keys_cons_iff in Hs1'. destruct Hs1' as [Hlt1 Hr1].
      apply sorted_keys_cons_iff in Hs2'. destruct Hs2' as [Hlt2 Hr2].
      rewrite am_merge_cons_cons. cbn [am_find_lin].
      destruct (Z.ltb_spec k1 k2) as [L | L]; [| destruct (Z.ltb_spec k2 k1) as [L2 | L2]].
      * rewrite am_find_lin_opt_cons. rewrite IH1 by assumption. cbn [am_find_lin].
        destruct (Z.eqb_spec k1 k) as [E | E].
        -- subst k. destruct (Z.eqb_spec k2 k1) as [E2 | E2]; [lia |].
           rewrite (am_find_lin_none A k1 r1 Hlt1).
           rewrite (am_find_lin_none B k1 r2) by (intros x Hx; specialize (Hlt2 x Hx); lia).
           simpl. destruct (fl k1 a); reflexivity.
        -- reflexivity.
      * rewrite am_find_lin_opt_cons. rewrite IH2 by assumption. cbn [am_find_lin].
        destruct (Z.eqb_spec k2 k) as [E | E].
        -- subst k. destruct (Z.eqb_spec k1 k2) as [E2 | E2]; [lia |].
           rewrite (am_find_lin_none A k2 r1) by (intros x Hx; specialize (Hlt1 x Hx); lia).
           rewrite (am_find_lin_none B k2 r2 Hlt2).
           simpl. destruct (fr k2 b); reflexivity.
        -- reflexivity.
      * assert (k1 = k2) by lia. subst k2.
        rewrite am_find_lin_opt_cons. rewrite IH1 by assumption. cbn [am_find_lin].
        destruct (Z.eqb_spec k1 k) as [E | E].
        -- subst k. rewrite (am_find_lin_none A k1 r1 Hlt1).
           rewrite (am_find_lin_none B k1 r2 Hlt2).
           simpl. destruct (fb k1 a b); reflexivity.
        -- reflexivity.
Qed.

Lemma am_find_merge : forall A B C fb fl fr (m1 : list (Z * A)) (m2 : list (Z * B)) k,
  sorted_keys m1 -> sorted_keys m2 ->
  am_find k (@am_merge A B C fb fl fr m1 m2) =
  merge_opt fb fl fr k (am_find k m1) (am_find k m2).
Proof.
  intros A B C fb fl fr m1 m2 k Hs1 Hs2.
  rewrite (am_find_lin_eq _ _ _ (am_merge_sorted A B C fb fl fr m1 m2 Hs1 Hs2)).
  rewrite (am_find_lin_eq _ _ _ Hs1), (am_find_lin_eq _ _ _ Hs2).
  apply am_find_lin_merge; assumption.
Qed.

Lemma am_forall2_spec : forall A B pb pl pr (m1 : list (Z * A)) (m2 : list (Z * B)),
  sorted_keys m1 -> sorted_keys m2 ->
  (am_forall2 pb pl pr m1 m2 = true <->
   forall k, forall2_prop pb pl pr k (am_find k m1) (am_find k m2)).
Proof.
  intros A B pb pl pr m1 m2 Hs1 Hs2. unfold am_forall2.
  set (mm := am_merge (fun k a b => Some (pb k a b)) (fun k a => Some (pl k a))
               (fun k b => Some (pr k b)) m1 m2).
  assert (Hsm : sorted_keys mm) by (apply am_merge_sorted; assumption).
  assert (Hf : forall k, am_find k mm =
             merge_opt (fun k a b => Some (pb k a b)) (fun k a => Some (pl k a))
               (fun k b => Some (pr k b)) k (am_find k m1) (am_find k m2))
    by (intros k; apply am_find_merge; assumption).
  rewrite forallb_forall. split.
  - intros H k. specialize (Hf k).
    destruct (am_find k m1) as [a |], (am_find k m2) as [b |]; simpl in *;
      try exact I;
      apply (H (k, _)); apply (proj1 (am_find_In _ _ _ _ Hsm)); exact Hf.
  - intros H [k c] Hin. simpl. apply (am_find_In _ _ _ _ Hsm) in Hin.
    specialize (H k). specialize (Hf k). rewrite Hin in Hf.
    destruct (am_find k m1) as [a |], (am_find k m2) as [b |]; simpl in *;
      try discriminate; inversion Hf; subst; exact H.
Qed.

(** ========================================================================= *)
(** Section 3: Base environment                                               *)
(** ========================================================================= *)

(** Classification of Frama-C [Base.t]:
    - [BKNull]: [Base.Null] (base [0]);
    - [BKGlobal]: [Base.Var] of a global variable;
    - [BKLocal] / [BKFormal]: [Base.Var] of a stack local / formal;
    - [BKLogic]: [Base.CLogic_Var];
    - [BKAllocated]: [Base.Allocated] (dynamic allocation, possibly weak);
    - [BKAbsolute]: [Base.Absolute] (absolute address ranges). *)
Inductive base_kind : Type :=
| BKNull
| BKGlobal
| BKLocal
| BKFormal
| BKLogic
| BKAllocated
| BKAbsolute.

Record base_info : Type := mk_base_info {
  bi_kind : base_kind;
  bi_validity : base_validity;
  bi_read_only : bool
}.

(** The base environment maps every base identifier to its classification,
    bit validity and read-only flag (Frama-C [Base.validity],
    [Base.is_read_only]). *)
Definition model_env : Type := base_id -> base_info.

Definition env_validity (env : model_env) (b : base_id) : base_validity :=
  bi_validity (env b).

Definition bi_is_weak (bi : base_info) : bool :=
  match bi_kind bi with
  | BKAllocated => is_weak_validity (bi_validity bi)
  | _ => false
  end.

Definition bi_is_stack (bi : base_info) : bool :=
  match bi_kind bi with
  | BKLocal | BKFormal => true
  | _ => false
  end.

Definition bi_is_global (bi : base_info) : bool :=
  match bi_kind bi with
  | BKGlobal => true
  | _ => false
  end.

Definition bi_is_null (bi : base_info) : bool :=
  match bi_kind bi with
  | BKNull => true
  | _ => false
  end.

(** A base is static when it always exists in every concrete state: every
    valid base that is not dynamically allocated. *)
Definition bi_is_static (bi : base_info) : bool :=
  match bi_kind bi with
  | BKAllocated => false
  | _ => match bi_validity bi with VInvalid => false | _ => true end
  end.

Definition validity_is_variable (val : base_validity) : bool :=
  match val with
  | VVariable _ _ _ => true
  | _ => false
  end.

Definition wf_base_info (b : base_id) (bi : base_info) : Prop :=
  wf_validity (bi_validity bi) /\
  (b = base_null <-> bi_kind bi = BKNull) /\
  (validity_is_variable (bi_validity bi) = true -> bi_kind bi = BKAllocated).

Definition wf_env (env : model_env) : Prop :=
  forall b, 0 <= b -> wf_base_info b (env b).

(** Default contents of an unbound base ([Cvalue.Default_offsetmap]):
    variables are uninitialized; allocated, [NULL] and absolute bases are
    bound to bottom. *)
Definition default_value (k : base_kind) : v_or_uninit :=
  match k with
  | BKGlobal | BKLocal | BKFormal | BKLogic => vou_uninitialized
  | BKNull | BKAllocated | BKAbsolute => vou_bottom
  end.

Definition default_offsetmap (bi : base_info) : or_bottom offsetmap :=
  match size_from_validity (bi_validity bi) with
  | Bottom => Bottom
  | Value size => Value (om_create_isotropic size (default_value (bi_kind bi)))
  end.

Lemma default_value_wf : forall k, wf_vou (default_value k).
Proof. intros []; exact I. Qed.

Lemma default_value_isotropic : forall k, vou_is_isotropic (default_value k) = true.
Proof. intros []; reflexivity. Qed.

Lemma default_offsetmap_wf : forall bi om,
  default_offsetmap bi = Value om ->
  wf_offsetmap om /\ size_from_validity (bi_validity bi) = Value (om_size om).
Proof.
  intros bi om H. unfold default_offsetmap in H.
  destruct (size_from_validity (bi_validity bi)) as [| size] eqn:Hsz; [discriminate |].
  inversion H; subst om. split.
  - apply om_create_isotropic_wf. apply default_value_wf.
  - f_equal. unfold om_create_isotropic, om_size.
    destruct (Z.leb_spec size 0) as [Hle | Hgt].
    + simpl. pose proof (size_from_validity_nonneg _ _ Hsz). lia.
    + simpl. lia.
Qed.

(** ========================================================================= *)
(** Section 4: Concrete multi-block bit memory                                *)
(** ========================================================================= *)

(** Concrete memory: one bit-addressed block per base ([BitVal.mem]), plus
    the set of live bases (allocated blocks).  Static bases are always live;
    an allocated base may be dead (not yet allocated, or freed). *)
Definition multi_mem : Type := base_id -> mem.

Record cstate : Type := mk_cstate {
  cs_live : base_id -> bool;
  cs_mem : multi_mem
}.

Definition cs_set_mem (cs : cstate) (b : base_id) (M : mem) : cstate :=
  mk_cstate (cs_live cs) (fun b' => if Z.eqb b' b then M else cs_mem cs b').

Definition cs_set_live (cs : cstate) (b : base_id) (l : bool) : cstate :=
  mk_cstate (fun b' => if Z.eqb b' b then l else cs_live cs b') (cs_mem cs).

Definition cs_read (cs : cstate) (b : base_id) (o : Z) : cword :=
  mem_read_slice (cs_mem cs b) o.

Definition cs_write (cs : cstate) (b : base_id) (o w : Z) (cw : cword) : cstate :=
  cs_set_mem cs b (mem_write_slice (cs_mem cs b) o w cw).

(** ========================================================================= *)
(** Section 5: Whole-program memory state ([Lmap] / [Cvalue.Model])           *)
(** ========================================================================= *)

Inductive model : Type :=
| MBottom
| MTop
| MMap (m : list (base_id * offsetmap)).

(** [Lmap.M.find_or_default]: the bound offsetmap, or the default one. *)
Definition find_or_default (env : model_env) (b : base_id)
  (m : list (base_id * offsetmap)) : or_bottom offsetmap :=
  match am_find b m with
  | Some om => Value om
  | None => default_offsetmap (env b)
  end.

Definition wf_binding (env : model_env) (b : base_id) (om : offsetmap) : Prop :=
  0 <= b /\ wf_offsetmap om /\
  size_from_validity (bi_validity (env b)) = Value (om_size om).

Definition wf_model (env : model_env) (st : model) : Prop :=
  match st with
  | MBottom | MTop => True
  | MMap m => sorted_keys m /\ Forall (fun kv => wf_binding env (fst kv) (snd kv)) m
  end.

(** Concretization of one base: invalid bases carry no memory; static
    bases are always live; a live base must be described by its (bound or
    default) offsetmap.  A dead allocated base is unconstrained. *)
Definition gamma_base (le : bool) (bi : base_info) (ob : or_bottom offsetmap)
  (live : bool) (M : mem) : Prop :=
  match bi_validity bi with
  | VInvalid => True
  | _ =>
      (bi_kind bi <> BKAllocated -> live = true) /\
      (live = true -> exists om, ob = Value om /\ gamma_offsetmap le om M)
  end.

Definition gamma_model (env : model_env) (le : bool) (st : model) (cs : cstate) : Prop :=
  match st with
  | MBottom => False
  | MTop => True
  | MMap m =>
      forall b, 0 <= b ->
        gamma_base le (env b) (find_or_default env b m) (cs_live cs b) (cs_mem cs b)
  end.

Lemma gamma_model_bottom : forall env le cs, ~ gamma_model env le MBottom cs.
Proof. intros env le cs H. exact H. Qed.

Lemma gamma_model_top : forall env le cs, gamma_model env le MTop cs.
Proof. intros. exact I. Qed.

(** ========================================================================= *)
(** Section 6: Memory zones ([Memory_zone] / [Locations.Zone])                *)
(** ========================================================================= *)

(** [ZTop bs org]: every bit of every base of [bs]; [ZMap m]: canonical map
    from bases to non-bottom bit-interval sets, sorted by base. *)
Inductive zone : Type :=
| ZTop (bs : base_set) (org : origin)
| ZMap (m : list (base_id * int_intervals)).

Definition wf_zone (z : zone) : Prop :=
  match z with
  | ZTop bs _ => wf_bs bs
  | ZMap m =>
      sorted_keys m /\
      Forall (fun kv => 0 <= fst kv /\ wf_itvs (snd kv) /\ snd kv <> IItvBot) m
  end.

Definition gamma_zone (z : zone) (b : base_id) (p : Z) : Prop :=
  match z with
  | ZTop bs _ => bs_mem b bs
  | ZMap m => exists s, am_find b m = Some s /\ gamma_itvs s p
  end.

(** ========================================================================= *)
(** Section 7: Bit addresses ([Addresses.Bits]) and locations ([Locations])  *)
(** ========================================================================= *)

(** [ABTop bs org]: any offset in any base of [bs] (garbled mix);
    [ABMap m]: canonical map from bases to non-bottom offset sets.  The
    same type, read in byte units, represents [Addresses.Bytes]. *)
Inductive addr_bits : Type :=
| ABTop (bs : base_set) (org : origin)
| ABMap (m : list (base_id * ival_in)).

Definition addr_bytes : Type := addr_bits.

Definition wf_addr (a : addr_bits) : Prop :=
  match a with
  | ABTop bs _ => wf_bs bs
  | ABMap m =>
      sorted_keys m /\
      Forall (fun kv => 0 <= fst kv /\ wf_ival_in (snd kv) /\ snd kv <> IBot) m
  end.

Definition gamma_addr (a : addr_bits) (b : base_id) (o : Z) : Prop :=
  match a with
  | ABTop bs _ => bs_mem b bs
  | ABMap m => exists iv, am_find b m = Some iv /\ gamma_ival_in iv o
  end.

Inductive size_or_top : Type :=
| SValue (n : Z)
| STop.

Record location : Type := mk_loc {
  loc_addr : addr_bits;
  loc_size : size_or_top
}.

Definition wf_loc (l : location) : Prop :=
  wf_addr (loc_addr l) /\
  match loc_size l with
  | SValue n => 0 <= n
  | STop => True
  end.

(** [gamma_loc l b o]: [l] may designate the access starting at bit [o] of
    base [b] (its size is [loc_size l]). *)
Definition gamma_loc (l : location) (b : base_id) (o : Z) : Prop :=
  gamma_addr (loc_addr l) b o.

(** [Locations.access]. *)
Inductive access_kind : Type :=
| AKRead
| AKWrite
| AKObjectPointer
| AKAnyPointer.

(** ========================================================================= *)
(** Section 8: Lmap_bitwise value lattices                                    *)
(** ========================================================================= *)

(** Operations of the join-semilattice [V] parameterizing [Lmap_bitwise]
    ([Lmap_bitwise.With_default]).  Passed explicitly (no section variables,
    no module-type parameters) so extraction yields plain polymorphic OCaml. *)
Record lat_ops (V : Type) : Type := mk_lat_ops {
  lo_join : V -> V -> V;
  lo_is_included : V -> V -> bool;
  lo_eqb : V -> V -> bool;
  lo_top : V;
  lo_bottom : V;
  lo_default : V;
  lo_default_is_bottom : bool
}.

Arguments mk_lat_ops {V} _ _ _ _ _ _ _.
Arguments lo_join {V} _ _ _.
Arguments lo_is_included {V} _ _ _.
Arguments lo_eqb {V} _ _ _.
Arguments lo_top {V} _.
Arguments lo_bottom {V} _.
Arguments lo_default {V} _.
Arguments lo_default_is_bottom {V} _.

(** Laws relating the operations to a preorder [vle] ("is approximated by"). *)
Record lat_laws {V : Type} (ops : lat_ops V) (vle : V -> V -> Prop) : Prop := mk_lat_laws {
  ll_refl : forall x, vle x x;
  ll_trans : forall x y z, vle x y -> vle y z -> vle x z;
  ll_join_l : forall x y, vle x (lo_join ops x y);
  ll_join_r : forall x y, vle y (lo_join ops x y);
  ll_join_lub : forall x y z, vle x z -> vle y z -> vle (lo_join ops x y) z;
  ll_incl_sound : forall x y, lo_is_included ops x y = true -> vle x y;
  ll_eqb_sound : forall x y, lo_eqb ops x y = true -> x = y;
  ll_top : forall x, vle x (lo_top ops);
  ll_bottom : forall x, vle (lo_bottom ops) x;
  ll_default_bottom : lo_default_is_bottom ops = true -> forall x, vle (lo_default ops) x
}.

(** Bitwise offsetmap ([Offsetmap.Make_bitwise]): contiguous inclusive bit
    intervals [(lo, hi, v)] covering [0 .. size - 1] in increasing order. *)
Definition bit_offsetmap (V : Type) : Type := list (Z * Z * V).

Inductive lmap_bitwise (V : Type) : Type :=
| LMBBottom
| LMBTop
| LMBMap (m : list (base_id * bit_offsetmap V)).

Arguments LMBBottom {V}.
Arguments LMBTop {V}.
Arguments LMBMap {V} _.
