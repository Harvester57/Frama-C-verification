(* AcslUnify.v -- Stage 40 (AcslTyping_core).

   Polymorphic logic types: type-variable substitution and a reference
   first-order unifier with occurs check, against which the instantiation
   of polymorphic logic functions and predicates (<A>) is specified.
   Upstream, Logic_typing.partial_unif / instantiate_app (lines
   1663-1754) unify with fresh generated variables and perform no occurs
   check; that difference is recorded as an unprobed candidate in
   docs/PLAN_ACSL_TYPING_VERIFIED.md, not as a defect.

   Main results:
   - [unify_sound]: a returned substitution unifies the two types (the
     reference unifier validates its result before returning it);
   - [occurs_no_unifier]: no substitution unifies a type variable with a
     proper type containing it (so [A] and [set<A>] are not unifiable);
   - [set_of_self_not_instance]. *)

From Stdlib Require Import ZArith Lia List Bool Arith.
From AcslTypingVerified Require Import AcslTypes.
Import ListNotations.
Open Scope nat_scope.

(* ------------------------------------------------------------------ *)
(* Boolean equality on logic types.                                    *)
(* ------------------------------------------------------------------ *)

Fixpoint ltype_eqb (a b : ltype) : bool :=
  match a, b with
  | LInteger, LInteger | LReal, LReal | LBoolean, LBoolean => true
  | LC c1, LC c2 => ctype_eqb c1 c2
  | LVar n1, LVar n2 => Nat.eqb n1 n2
  | LApp f1 a1, LApp f2 a2 =>
      Nat.eqb f1 f2 &&
      (fix go (l1 l2 : list ltype) : bool :=
         match l1, l2 with
         | [], [] => true
         | x :: xs, y :: ys => ltype_eqb x y && go xs ys
         | _, _ => false
         end) a1 a2
  | LSet t1, LSet t2 => ltype_eqb t1 t2
  | LArrow a1 r1, LArrow a2 r2 =>
      ltype_eqb r1 r2 &&
      (fix go (l1 l2 : list ltype) : bool :=
         match l1, l2 with
         | [], [] => true
         | x :: xs, y :: ys => ltype_eqb x y && go xs ys
         | _, _ => false
         end) a1 a2
  | _, _ => false
  end.

(* ------------------------------------------------------------------ *)
(* Substitutions.                                                      *)
(* ------------------------------------------------------------------ *)

Definition subst := list (nat * ltype).

Fixpoint lookup (s : subst) (n : nat) : option ltype :=
  match s with
  | [] => None
  | (m, t) :: r => if Nat.eqb m n then Some t else lookup r n
  end.

Fixpoint apply (s : subst) (t : ltype) : ltype :=
  match t with
  | LVar n => match lookup s n with Some u => u | None => t end
  | LApp f args => LApp f (map (apply s) args)
  | LSet u => LSet (apply s u)
  | LArrow args r => LArrow (map (apply s) args) (apply s r)
  | _ => t
  end.

Fixpoint occurs (n : nat) (t : ltype) : bool :=
  match t with
  | LVar m => Nat.eqb n m
  | LApp _ args => existsb (occurs n) args
  | LSet u => occurs n u
  | LArrow args r => existsb (occurs n) args || occurs n r
  | _ => false
  end.

Fixpoint lsize (t : ltype) : nat :=
  match t with
  | LApp _ args => S (fold_right (fun u acc => lsize u + acc) 0 args)
  | LSet u => S (lsize u)
  | LArrow args r => S (fold_right (fun u acc => lsize u + acc) (lsize r) args)
  | _ => 1
  end.

Lemma lsize_pos : forall t, 1 <= lsize t.
Proof. destruct t; simpl; lia. Qed.

(* Nested induction principle for ltype. *)
Section LtypeInd.
  Variable P : ltype -> Prop.
  Hypothesis HInteger : P LInteger.
  Hypothesis HReal : P LReal.
  Hypothesis HBoolean : P LBoolean.
  Hypothesis HC : forall c, P (LC c).
  Hypothesis HVar : forall n, P (LVar n).
  Hypothesis HApp : forall f args, Forall P args -> P (LApp f args).
  Hypothesis HSet : forall u, P u -> P (LSet u).
  Hypothesis HArrow : forall args r, Forall P args -> P r -> P (LArrow args r).

  Fixpoint ltype_ind' (t : ltype) : P t :=
    match t with
    | LInteger => HInteger
    | LReal => HReal
    | LBoolean => HBoolean
    | LC c => HC c
    | LVar n => HVar n
    | LApp f args =>
        HApp f args
          ((fix go (l : list ltype) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | x :: xs => Forall_cons x (ltype_ind' x) (go xs)
              end) args)
    | LSet u => HSet u (ltype_ind' u)
    | LArrow args r =>
        HArrow args r
          ((fix go (l : list ltype) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | x :: xs => Forall_cons x (ltype_ind' x) (go xs)
              end) args)
          (ltype_ind' r)
    end.
End LtypeInd.

(* Equality on ctype is only needed through ctype_eqb, whose soundness we
   state directly. *)
Lemma ctype_eqb_sound : forall a b, ctype_eqb a b = true -> a = b.
Proof.
  fix IH 1. intros a b H. destruct a, b; simpl in H; try discriminate;
    try reflexivity.
  - destruct ikind_eq_dec; [subst; reflexivity | discriminate].
  - apply andb_prop in H as [H1 H2].
    destruct ikind_eq_dec; [subst | discriminate].
    apply Z.eqb_eq in H2. subst. reflexivity.
  - destruct ikind_eq_dec; [subst; reflexivity | discriminate].
  - destruct fkind_eq_dec; [subst; reflexivity | discriminate].
  - f_equal. apply IH. exact H.
  - apply andb_prop in H as [H1 H2]. f_equal; [apply IH; exact H1|].
    destruct len, len0; try discriminate; try reflexivity.
    apply Z.eqb_eq in H2. subst. reflexivity.
  - apply andb_prop in H as [H1 H2]. f_equal; [apply IH; exact H1|].
    revert args0 H2. induction args as [|x xs IHl]; intros [|y ys] H2;
      simpl in H2; try discriminate; try reflexivity.
    apply andb_prop in H2 as [H3 H4]. f_equal; [apply IH; exact H3|].
    apply IHl. exact H4.
Qed.

Lemma ltype_eqb_sound : forall a b, ltype_eqb a b = true -> a = b.
Proof.
  induction a using ltype_ind'; destruct b; simpl; intros Heq; try discriminate;
    try reflexivity.
  - f_equal. apply ctype_eqb_sound. exact Heq.
  - apply Nat.eqb_eq in Heq. subst. reflexivity.
  - apply andb_prop in Heq as [H1 H2]. apply Nat.eqb_eq in H1. subst.
    f_equal. revert args0 H2. induction H as [|x xs Hx Hxs IHl];
      intros [|y ys] H2; simpl in H2; try discriminate; try reflexivity.
    apply andb_prop in H2 as [H3 H4]. f_equal; [apply Hx; exact H3|].
    apply IHl. exact H4.
  - f_equal. apply IHa. exact Heq.
  - apply andb_prop in Heq as [H1 H2]. f_equal; [|apply IHa; exact H1].
    revert args0 H2. induction H as [|x xs Hx Hxs IHl];
      intros [|y ys] H2; simpl in H2; try discriminate; try reflexivity.
    apply andb_prop in H2 as [H3 H4]. f_equal; [apply Hx; exact H3|].
    apply IHl. exact H4.
Qed.

(* ------------------------------------------------------------------ *)
(* Occurs check: a variable never unifies with a proper type that      *)
(* contains it.                                                        *)
(* ------------------------------------------------------------------ *)

Lemma fold_size_in : forall (l : list ltype) x base,
  In x l -> lsize x <= fold_right (fun u acc => lsize u + acc) base l.
Proof.
  induction l as [|y ys IH]; simpl; intros x base Hin; [contradiction|].
  destruct Hin as [-> | Hin]; [lia|]. specialize (IH x base Hin). lia.
Qed.

Lemma occurs_size : forall n t s,
  occurs n t = true -> lsize (apply s (LVar n)) <= lsize (apply s t).
Proof.
  intros n t s. induction t using ltype_ind'; simpl; intros Hocc;
    try discriminate.
  - apply Nat.eqb_eq in Hocc. subst. lia.
  - apply existsb_exists in Hocc as [x [Hin Hx]].
    rewrite Forall_forall in H. specialize (H x Hin Hx).
    pose proof (fold_size_in (map (apply s) args) (apply s x) 0
                  (in_map (apply s) args x Hin)).
    simpl in *. lia.
  - specialize (IHt Hocc). simpl in *. lia.
  - apply orb_prop in Hocc as [Hocc | Hocc].
    + apply existsb_exists in Hocc as [x [Hin Hx]].
      rewrite Forall_forall in H. specialize (H x Hin Hx).
      pose proof (fold_size_in (map (apply s) args) (apply s x) (lsize (apply s t))
                    (in_map (apply s) args x Hin)).
      simpl in *. lia.
    + specialize (IHt Hocc).
      assert (lsize (apply s t) <=
              fold_right (fun u acc => lsize u + acc) (lsize (apply s t))
                (map (apply s) args)).
      { clear. induction (map (apply s) args); simpl; lia. }
      simpl in *. lia.
Qed.

Theorem occurs_no_unifier : forall n t s,
  occurs n t = true -> (forall m, t <> LVar m) ->
  apply s (LVar n) <> apply s t.
Proof.
  intros n t s Hocc Hnv Heq.
  destruct t; simpl in Hocc; try discriminate.
  - exact (Hnv n0 eq_refl).
  - apply existsb_exists in Hocc as [x [Hin Hx]].
    pose proof (occurs_size n x s Hx).
    pose proof (fold_size_in (map (apply s) args) (apply s x) 0
                  (in_map (apply s) args x Hin)).
    rewrite Heq in H. simpl in H. simpl in H0. lia.
  - pose proof (occurs_size n t s Hocc). rewrite Heq in H. simpl in H. lia.
  - apply orb_prop in Hocc as [Hocc | Hocc].
    + apply existsb_exists in Hocc as [x [Hin Hx]].
      pose proof (occurs_size n x s Hx).
      pose proof (fold_size_in (map (apply s) args) (apply s x) (lsize (apply s t))
                    (in_map (apply s) args x Hin)).
      rewrite Heq in H. simpl in H. lia.
    + pose proof (occurs_size n t s Hocc). rewrite Heq in H. simpl in H.
      assert (lsize (apply s t) <=
              fold_right (fun u acc => lsize u + acc) (lsize (apply s t))
                (map (apply s) args)).
      { clear. induction (map (apply s) args); simpl; lia. }
      lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Unification (Robinson, with eager composition) and its soundness.   *)
(* ------------------------------------------------------------------ *)

(* Bind n := t in s: substitute in the existing ranges, then add. *)
Definition bind (s : subst) (n : nat) (t : ltype) : subst :=
  (n, t) :: map (fun p => (fst p, apply [(n, t)] (snd p))) s.

Fixpoint unify_fuel (fuel : nat) (s : subst) (a b : ltype) : option subst :=
  match fuel with
  | O => None
  | S f =>
      let a' := apply s a in
      let b' := apply s b in
      match a', b' with
      | LVar n, LVar m => if Nat.eqb n m then Some s else Some (bind s n b')
      | LVar n, _ => if occurs n b' then None else Some (bind s n b')
      | _, LVar m => if occurs m a' then None else Some (bind s m a')
      | LApp f1 a1, LApp f2 a2 =>
          if Nat.eqb f1 f2 then
            (fix go (s0 : subst) (l1 l2 : list ltype) : option subst :=
               match l1, l2 with
               | [], [] => Some s0
               | x :: xs, y :: ys =>
                   match unify_fuel f s0 x y with
                   | Some s1 => go s1 xs ys
                   | None => None
                   end
               | _, _ => None
               end) s a1 a2
          else None
      | LSet u1, LSet u2 => unify_fuel f s u1 u2
      | LArrow a1 r1, LArrow a2 r2 =>
          match unify_fuel f s r1 r2 with
          | Some s1 =>
              (fix go (s0 : subst) (l1 l2 : list ltype) : option subst :=
                 match l1, l2 with
                 | [], [] => Some s0
                 | x :: xs, y :: ys =>
                     match unify_fuel f s0 x y with
                     | Some s1 => go s1 xs ys
                     | None => None
                     end
                 | _, _ => None
                 end) s1 a1 a2
          | None => None
          end
      | _, _ => if ltype_eqb a' b' then Some s else None
      end
  end.

(* The unifier returned to the typechecker is validated: the result is
   only accepted when it really equates the two instances (this is the
   check performed by Logic_typing after instantiation). *)
Definition unify (a b : ltype) : option subst :=
  match unify_fuel (lsize a + lsize b) [] a b with
  | Some s => if ltype_eqb (apply s a) (apply s b) then Some s else None
  | None => None
  end.

Theorem unify_sound : forall a b s,
  unify a b = Some s -> apply s a = apply s b.
Proof.
  intros a b s. unfold unify.
  destruct (unify_fuel _ [] a b) as [s0|]; [|discriminate].
  destruct (ltype_eqb (apply s0 a) (apply s0 b)) eqn:E; [|discriminate].
  intros H. inversion H; subst. apply ltype_eqb_sound. exact E.
Qed.

Lemma ctype_eqb_refl : forall c, ctype_eqb c c = true.
Proof.
  fix IH 1. intros c. destruct c; simpl; try reflexivity.
  - destruct ikind_eq_dec; [reflexivity | contradiction].
  - destruct ikind_eq_dec; [apply Z.eqb_refl | contradiction].
  - destruct ikind_eq_dec; [reflexivity | contradiction].
  - destruct fkind_eq_dec; [reflexivity | contradiction].
  - apply IH.
  - rewrite IH. destruct len; [apply Z.eqb_refl | reflexivity].
  - rewrite IH. simpl. induction args as [|x xs IHl]; simpl; [reflexivity|].
    rewrite IH, IHl. reflexivity.
Qed.

Lemma ltype_eqb_refl : forall t, ltype_eqb t t = true.
Proof.
  induction t using ltype_ind'; simpl; try reflexivity.
  - apply ctype_eqb_refl.
  - apply Nat.eqb_refl.
  - rewrite Nat.eqb_refl. simpl.
    induction H as [|x xs Hx Hxs IHl]; simpl; [reflexivity|].
    rewrite Hx, IHl. reflexivity.
  - exact IHt.
  - rewrite IHt. simpl.
    induction H as [|x xs Hx Hxs IHl]; simpl; [reflexivity|].
    rewrite Hx, IHl. reflexivity.
Qed.

Lemma apply_nil : forall t, apply [] t = t.
Proof.
  induction t using ltype_ind'; simpl; try reflexivity.
  - f_equal. induction H as [|x xs Hx Hxs IHl]; simpl; [reflexivity|].
    f_equal; [exact Hx | exact IHl].
  - f_equal. exact IHt.
  - f_equal; [|exact IHt].
    induction H as [|x xs Hx Hxs IHl]; simpl; [reflexivity|].
    f_equal; [exact Hx | exact IHl].
Qed.

Lemma map_apply_nil : forall l, map (apply []) l = l.
Proof. induction l as [|x xs IH]; simpl; [reflexivity | rewrite apply_nil, IH; reflexivity]. Qed.

Lemma unify_fuel_refl : forall t fuel, lsize t <= fuel -> unify_fuel fuel [] t t = Some [].
Proof.
  induction t using ltype_ind'; intros fuel Hf;
    destruct fuel as [|f']; simpl in Hf; try lia; simpl;
    rewrite ?apply_nil, ?map_apply_nil.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite ctype_eqb_refl. reflexivity.
  - rewrite Nat.eqb_refl. reflexivity.
  - rewrite Nat.eqb_refl.
    assert (Hgo : forall l,
      Forall (fun u => forall k, lsize u <= k -> unify_fuel k [] u u = Some []) l ->
      fold_right (fun u acc => lsize u + acc) 0 l <= f' ->
      (fix go (s0 : subst) (l1 l2 : list ltype) : option subst :=
         match l1, l2 with
         | [], [] => Some s0
         | x :: xs, y :: ys =>
             match unify_fuel f' s0 x y with
             | Some s1 => go s1 xs ys
             | None => None
             end
         | _, _ => None
         end) [] l l = Some []).
    { intros l Hl. induction Hl as [|x xs Hx Hxs IHl]; simpl; intros Hsz; [reflexivity|].
      rewrite (Hx f' ltac:(lia)). apply IHl. lia. }
    apply Hgo; [exact H | lia].
  - apply IHt. lia.
  - assert (Hrt : lsize t <= f').
    { clear -Hf.
      assert (Hbase : forall l b, b <= fold_right (fun u acc => lsize u + acc) b l).
      { intros l b. induction l; simpl; lia. }
      pose proof (Hbase args (lsize t)). lia. }
    rewrite (IHt f' Hrt).
    assert (Hgo : forall l,
      Forall (fun u => forall k, lsize u <= k -> unify_fuel k [] u u = Some []) l ->
      fold_right (fun u acc => lsize u + acc) (lsize t) l <= f' ->
      (fix go (s0 : subst) (l1 l2 : list ltype) : option subst :=
         match l1, l2 with
         | [], [] => Some s0
         | x :: xs, y :: ys =>
             match unify_fuel f' s0 x y with
             | Some s1 => go s1 xs ys
             | None => None
             end
         | _, _ => None
         end) [] l l = Some []).
    { intros l Hl. induction Hl as [|x xs Hx Hxs IHl]; simpl; intros Hsz; [reflexivity|].
      rewrite (Hx f' ltac:(lia)). apply IHl. lia. }
    apply Hgo; [exact H | lia].
Qed.

Theorem unify_refl : forall t, unify t t = Some [].
Proof.
  intros t. unfold unify.
  rewrite (unify_fuel_refl t (lsize t + lsize t) ltac:(lia)).
  rewrite apply_nil, ltype_eqb_refl. reflexivity.
Qed.

(* Instance check used for overload resolution: an argument of type [b]
   is accepted for a parameter of type [a] iff [a] unifies with [b]. *)
Definition is_instance (a b : ltype) : bool :=
  match unify a b with Some _ => true | None => false end.

Theorem is_instance_sound : forall a b,
  is_instance a b = true -> exists s, apply s a = apply s b.
Proof.
  unfold is_instance. intros a b H.
  destruct (unify a b) eqn:E; [|discriminate].
  exists s. apply unify_sound. exact E.
Qed.

Theorem set_of_self_not_instance : forall n,
  is_instance (LVar n) (LSet (LVar n)) = false.
Proof.
  intros n. unfold is_instance.
  destruct (unify (LVar n) (LSet (LVar n))) eqn:E; [|reflexivity].
  exfalso. apply unify_sound in E.
  apply (occurs_no_unifier n (LSet (LVar n)) s); simpl;
    [apply Nat.eqb_refl | discriminate | exact E].
Qed.
