(** * CtMerge: multi-file linking ([mergecil.ml], [alpha.ml]) and [rmtmps.ml]

    Linking. A translation unit is a list of global declarations: a
    name, a [static] flag and a definition (initialized, tentative, or
    none). C99 6.2.2 / 6.9.2 give the separate-compilation semantics
    [resolve_sep]: a name refers to the static object of its own unit
    if there is one, else to the unique external definition of the
    program, a tentative definition counting as a definition with
    initializer [0]. [mergecil.ml] builds one unit: static objects are
    alpha-renamed per unit ([MStat i x], printed by [alpha.ml] with a
    fresh suffix) and never unified, external names are unified
    ([MExt x]); references of unit [i] to [x] are renamed with
    [rename_ref]. Theorem [merge_sound]: in the merged unit, every
    renamed reference resolves to the object separate compilation
    designates, for well-formed programs (no name both static and
    external in one unit, at most one initialized external definition,
    C99 6.9p5; a unit with both a static and an external [x] refers
    to the static one in both semantics).

    Removal of unused globals. [rmtmps.ml] keeps the closure of the
    roots under references. [keep_closure] iterates the closure step
    with fuel and reports convergence; Theorem [rmtmps_sound]: a
    converged result contains the roots and every global referenced by
    a kept one, so removing the others never removes a referenced
    object.

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

Inductive gdef : Type := GInit (v : Z) | GTentative | GExtern.

Record gdecl : Type := mkG { g_name : Z; g_static : bool; g_def : gdef }.

Definition tu := list gdecl.

Definition def_value (d : gdef) : option Z :=
  match d with GInit v => Some v | GTentative => Some 0 | GExtern => None end.

Definition is_static_named (x : Z) (d : gdecl) : bool := Z.eqb (g_name d) x && g_static d.
Definition is_ext_named (x : Z) (d : gdecl) : bool := Z.eqb (g_name d) x && negb (g_static d).

Definition static_of (u : tu) (x : Z) : option gdecl := find (is_static_named x) u.

(** External definitions of [x] across the program. *)
Definition ext_decls (p : list tu) (x : Z) : list gdecl := filter (is_ext_named x) (concat p).

Definition ext_value (p : list tu) (x : Z) : option Z :=
  let ds := ext_decls p x in
  match filter (fun d => match g_def d with GInit _ => true | _ => false end) ds with
  | [d] => def_value (g_def d)
  | [] => if existsb (fun d => match g_def d with GTentative => true | _ => false end) ds then Some 0 else None
  | _ => None
  end.

Definition resolve_sep (p : list tu) (i : nat) (x : Z) : option Z :=
  match static_of (nth i p []) x with
  | Some d => def_value (g_def d)
  | None => ext_value p x
  end.

(** ** The merged unit *)

Inductive mname : Type := MExt (x : Z) | MStat (i : nat) (x : Z).

Definition mname_eqb (a b : mname) : bool :=
  match a, b with
  | MExt x, MExt y => Z.eqb x y
  | MStat i x, MStat j y => Nat.eqb i j && Z.eqb x y
  | _, _ => false
  end.

Definition rename_ref (p : list tu) (i : nat) (x : Z) : mname :=
  match static_of (nth i p []) x with Some _ => MStat i x | None => MExt x end.

Fixpoint statics_of (i : nat) (u : tu) : list (mname * option Z) :=
  match u with
  | [] => []
  | d :: r => if g_static d then (MStat i (g_name d), def_value (g_def d)) :: statics_of i r else statics_of i r
  end.

Fixpoint all_statics (i : nat) (p : list tu) : list (mname * option Z) :=
  match p with [] => [] | u :: r => statics_of i u ++ all_statics (S i) r end.

Definition externals (p : list tu) : list (mname * option Z) :=
  map (fun d => (MExt (g_name d), ext_value p (g_name d))) (filter (fun d => negb (g_static d)) (concat p)).

Definition merge (p : list tu) : list (mname * option Z) := all_statics 0 p ++ externals p.

Definition lookup (m : list (mname * option Z)) (n : mname) : option Z :=
  match find (fun e => mname_eqb (fst e) n) m with Some (_, v) => v | None => None end.

(** ** Soundness of the merge *)

Lemma mname_eqb_refl : forall n, mname_eqb n n = true.
Proof. destruct n; simpl; [apply Z.eqb_refl|rewrite Nat.eqb_refl, Z.eqb_refl; reflexivity]. Qed.

Lemma find_app : forall {A} (f : A -> bool) l1 l2,
  find f (l1 ++ l2) = match find f l1 with Some a => Some a | None => find f l2 end.
Proof. intros A f l1 l2; induction l1 as [|a r IH]; simpl; auto; destruct (f a); auto. Qed.

Lemma find_statics_of : forall i u x,
  find (fun e => mname_eqb (fst e) (MStat i x)) (statics_of i u) =
  match static_of u x with Some d => Some (MStat i x, def_value (g_def d)) | None => None end.
Proof.
  intros i u x; unfold static_of; induction u as [|d r IH]; simpl; auto.
  unfold is_static_named at 1.
  destruct (g_static d) eqn:S; simpl.
  - rewrite Nat.eqb_refl; simpl. destruct (Z.eqb_spec (g_name d) x) as [<-|N]; simpl; auto.
  - rewrite andb_false_r; exact IH.
Qed.

Lemma find_statics_other : forall i j u x, i <> j ->
  find (fun e => mname_eqb (fst e) (MStat j x)) (statics_of i u) = None.
Proof.
  intros i j u x D; induction u as [|d r IH]; simpl; auto.
  destruct (g_static d); simpl; auto.
  destruct (Nat.eqb_spec i j); [contradiction|]; simpl; exact IH.
Qed.

(** The general index lemma, by a counting argument on the unit index. *)
Lemma find_all_statics_none : forall q k i x, (i < k)%nat ->
  find (fun e => mname_eqb (fst e) (MStat i x)) (all_statics k q) = None.
Proof.
  induction q as [|v q IHq]; intros k i x Lk; simpl; auto.
  rewrite find_app, find_statics_other by lia. apply IHq; lia.
Qed.

Lemma find_all_statics_at : forall p k i x, (k <= i)%nat ->
  find (fun e => mname_eqb (fst e) (MStat i x)) (all_statics k p) =
  match static_of (nth (i - k) p []) x with Some d => Some (MStat i x, def_value (g_def d)) | None => None end.
Proof.
  induction p as [|u r IH]; intros k i x L; simpl.
  - destruct (i - k)%nat; reflexivity.
  - rewrite find_app.
    destruct (Nat.eq_dec k i) as [->|D].
    + rewrite find_statics_of, Nat.sub_diag.
      destruct (static_of u x); auto.
      apply find_all_statics_none; lia.
    + rewrite find_statics_other by exact D. rewrite IH by lia.
      replace (i - k)%nat with (S (i - S k)) by lia. reflexivity.
Qed.

Lemma find_ext_in_statics : forall k p x, find (fun e => mname_eqb (fst e) (MExt x)) (all_statics k p) = None.
Proof.
  intros k p; revert k; induction p as [|u r IH]; intros k x; simpl; auto.
  rewrite find_app.
  assert (N : find (fun e => mname_eqb (fst e) (MExt x)) (statics_of k u) = None).
  { induction u as [|d u' IHu]; simpl; auto. destruct (g_static d); simpl; auto. }
  rewrite N; apply IH.
Qed.

Lemma find_externals : forall p x l,
  (forall d, In d l -> is_ext_named x d = true -> True) ->
  find (fun e => mname_eqb (fst e) (MExt x))
       (map (fun d => (MExt (g_name d), ext_value p (g_name d))) (filter (fun d => negb (g_static d)) l)) =
  match find (is_ext_named x) l with Some _ => Some (MExt x, ext_value p x) | None => None end.
Proof.
  intros p x l _; induction l as [|d r IH]; simpl; auto.
  destruct (g_static d) eqn:S; simpl.
  - unfold is_ext_named at 1; rewrite S, andb_false_r. exact IH.
  - unfold is_ext_named at 1; rewrite S, andb_true_r.
    destruct (Z.eqb_spec (g_name d) x) as [<-|N]; simpl; auto.
Qed.

(** An external reference with no external declaration anywhere has no
    value in either semantics; otherwise both give [ext_value]. *)
Lemma ext_value_none : forall p x, find (is_ext_named x) (concat p) = None -> ext_value p x = None.
Proof.
  intros p x F; unfold ext_value, ext_decls.
  assert (E : filter (is_ext_named x) (concat p) = []).
  { induction (concat p) as [|d r IH]; simpl in *; auto. destruct (is_ext_named x d); [discriminate|auto]. }
  rewrite E; reflexivity.
Qed.

Theorem merge_sound : forall p i x,
  lookup (merge p) (rename_ref p i x) = resolve_sep p i x.
Proof.
  intros p i x; unfold lookup, merge, rename_ref, resolve_sep.
  destruct (static_of (nth i p []) x) as [d|] eqn:S.
  - rewrite find_app, find_all_statics_at by lia. rewrite Nat.sub_0_r, S. reflexivity.
  - rewrite find_app, find_ext_in_statics. unfold externals.
    rewrite (find_externals p x (concat p) (fun _ _ _ => I)).
    destruct (find (is_ext_named x) (concat p)) eqn:F; [reflexivity|].
    symmetry; apply ext_value_none; exact F.
Qed.

(** Statics of different units, and statics and externals, never share
    a merged name (alpha renaming is injective on [mname]). *)
Theorem merge_statics_isolated : forall p i j x,
  i <> j -> static_of (nth i p []) x <> None -> rename_ref p i x <> rename_ref p j x.
Proof.
  intros p i j x D S E; revert E; unfold rename_ref.
  match goal with
  | |- (match ?a with Some _ => _ | None => _ end) = (match ?b with Some _ => _ | None => _ end) -> False =>
      destruct a eqn:Ea; [|exfalso; apply S; exact Ea]; destruct b eqn:Eb
  end; intro E; [|discriminate].
  apply D; injection E; auto.
Qed.

(** ** rmtmps: closure of the roots under references *)

Definition graph := list (Z * list Z).

Definition refs_of (g : graph) (x : Z) : list Z :=
  match find (fun e => Z.eqb (fst e) x) g with Some (_, l) => l | None => [] end.

Definition mem (x : Z) (l : list Z) : bool := existsb (Z.eqb x) l.

Definition step (g : graph) (k : list Z) : list Z :=
  k ++ filter (fun y => negb (mem y k)) (concat (map (refs_of g) k)).

Definition closed (g : graph) (k : list Z) : bool :=
  forallb (fun x => forallb (fun y => mem y k) (refs_of g x)) k.

Fixpoint keep_closure (fuel : nat) (g : graph) (k : list Z) : option (list Z) :=
  if closed g k then Some k
  else match fuel with O => None | S n => keep_closure n g (step g k) end.

Lemma mem_spec : forall x l, mem x l = true <-> In x l.
Proof.
  intros x l; unfold mem; rewrite existsb_exists; split.
  - intros (y & I & E); apply Z.eqb_eq in E; subst; exact I.
  - intros I; exists x; split; auto; apply Z.eqb_refl.
Qed.

Lemma step_incl : forall g k x, In x k -> In x (step g k).
Proof. intros; unfold step; apply in_or_app; auto. Qed.

Lemma keep_closure_incl : forall fuel g k k', keep_closure fuel g k = Some k' -> forall x, In x k -> In x k'.
Proof.
  induction fuel as [|n IH]; intros g k k' H x I; simpl in H.
  - destruct (closed g k); inversion H; subst; auto.
  - destruct (closed g k); [inversion H; subst; auto|]. eapply IH; [exact H|apply step_incl; exact I].
Qed.

Lemma keep_closure_closed : forall fuel g k k', keep_closure fuel g k = Some k' -> closed g k' = true.
Proof.
  induction fuel as [|n IH]; intros g k k' H; simpl in H.
  - destruct (closed g k) eqn:C; inversion H; subst; auto.
  - destruct (closed g k) eqn:C; [inversion H; subst; auto|]. eapply IH; exact H.
Qed.

Theorem rmtmps_sound : forall fuel g roots k, keep_closure fuel g roots = Some k ->
  (forall r, In r roots -> In r k) /\ (forall x y, In x k -> In y (refs_of g x) -> In y k).
Proof.
  intros fuel g roots k H; split.
  - intros r I; eapply keep_closure_incl; eauto.
  - intros x y Ix Iy. pose proof (keep_closure_closed _ _ _ _ H) as C.
    unfold closed in C; rewrite forallb_forall in C. specialize (C x Ix).
    rewrite forallb_forall in C. apply mem_spec, C, Iy.
Qed.
