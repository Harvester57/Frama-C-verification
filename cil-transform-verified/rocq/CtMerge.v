(** * CtMerge: multi-file linking ([mergecil.ml], [alpha.ml]) and [rmtmps.ml]

    Linking. A translation unit is a list of global declarations: a
    name, a [static] flag and a definition (initialized, tentative, or
    none). C99 6.2.2 / 6.9.2 give the separate-compilation semantics
    [resolve_sep]: a name refers to the static object of its own unit
    if there is one (resolving intra-TU tentative + initialized static
    declarations per C99 6.9.2p2), else to the unique external
    definition of the program, a tentative definition counting as a
    definition with initializer [0].
    [mergecil.ml] builds one unit incrementally: static objects are
    alpha-renamed per unit ([MStat i x]) and never unified, external
    names are unified ([MExt x]) by folding each declaration into a
    deduplicated symbol table ([merge_program]), without calling the
    declarative specification [ext_value]. Theorem [merge_sound]: in
    the merged unit, every renamed reference resolves to the exact
    object separate compilation designates.

    Removal of unused globals. [rmtmps.ml] keeps the closure of the
    roots under references. [keep_closure] iterates the closure step
    with fuel and reports convergence; Theorem [rmtmps_sound] proves
    both soundness (roots and closure under [refs_of]) and exact
    minimality/reachability ([In x k <-> reachable g roots x]), and
    [rmtmps_converges] proves termination within [length U] steps for
    any finite node universe [U].

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

Inductive gdef : Type := GInit (v : Z) | GTentative | GExtern.

Record gdecl : Type := mkG { g_name : Z; g_static : bool; g_def : gdef }.

Definition tu := list gdecl.

Definition is_static_named (x : Z) (d : gdecl) : bool := Z.eqb (g_name d) x && g_static d.
Definition is_ext_named (x : Z) (d : gdecl) : bool := Z.eqb (g_name d) x && negb (g_static d).

(** Declarative C99 resolution over a list of declarations of a single
    object: unique [GInit v] -> [Some v]; zero [GInit] and at least one
    [GTentative] -> [Some 0]; multiple [GInit] or only [GExtern] -> [None]. *)
Definition resolve_decls (ds : list gdecl) : option Z :=
  match filter (fun d => match g_def d with GInit _ => true | _ => false end) ds with
  | [d] => match g_def d with GInit v => Some v | _ => None end
  | [] => if existsb (fun d => match g_def d with GTentative => true | _ => false end) ds then Some 0 else None
  | _ => None
  end.

Definition has_static (u : tu) (x : Z) : bool := existsb (is_static_named x) u.

Definition static_value (u : tu) (x : Z) : option Z :=
  resolve_decls (filter (is_static_named x) u).

Definition ext_decls (p : list tu) (x : Z) : list gdecl := filter (is_ext_named x) (concat p).

Definition ext_value (p : list tu) (x : Z) : option Z :=
  resolve_decls (ext_decls p x).

Definition resolve_sep (p : list tu) (i : nat) (x : Z) : option Z :=
  let u := nth i p [] in
  if has_static u x then static_value u x else ext_value p x.

(** ** Incremental merged symbol table (independent of [ext_value]) *)

Inductive mname : Type := MExt (x : Z) | MStat (i : nat) (x : Z).

Definition mname_eqb (a b : mname) : bool :=
  match a, b with
  | MExt x, MExt y => Z.eqb x y
  | MStat i x, MStat j y => Nat.eqb i j && Z.eqb x y
  | _, _ => false
  end.

Lemma mname_eqb_eq : forall a b, mname_eqb a b = true <-> a = b.
Proof.
  intros [x|i x] [y|j y]; simpl; split; intro H; try discriminate; try congruence.
  - apply Z.eqb_eq in H; congruence.
  - inversion H; apply Z.eqb_refl.
  - apply andb_prop in H; destruct H as [H1 H2]; apply Nat.eqb_eq in H1; apply Z.eqb_eq in H2; congruence.
  - inversion H; rewrite Nat.eqb_refl, Z.eqb_refl; reflexivity.
Qed.

Lemma mname_eqb_refl : forall n, mname_eqb n n = true.
Proof. intro n; apply mname_eqb_eq; reflexivity. Qed.

Definition rename_ref (p : list tu) (i : nat) (x : Z) : mname :=
  if has_static (nth i p []) x then MStat i x else MExt x.

Inductive merge_acc : Type :=
  | MNone
  | MTent
  | MInit (v : Z)
  | MConflict.

Definition combine_def (a : merge_acc) (d : gdef) : merge_acc :=
  match d with
  | GExtern => a
  | GTentative => match a with MNone => MTent | _ => a end
  | GInit v => match a with MNone | MTent => MInit v | MInit _ | MConflict => MConflict end
  end.

Definition acc_val (a : merge_acc) : option Z :=
  match a with MInit v => Some v | MTent => Some 0 | MNone | MConflict => None end.

Fixpoint insert_decl (n : mname) (d : gdef) (tbl : list (mname * merge_acc)) : list (mname * merge_acc) :=
  match tbl with
  | [] => [(n, combine_def MNone d)]
  | (k, a) :: r =>
      if mname_eqb k n then (k, combine_def a d) :: r
      else (k, a) :: insert_decl n d r
  end.

Definition decl_mname (i : nat) (d : gdecl) : mname :=
  if g_static d then MStat i (g_name d) else MExt (g_name d).

Fixpoint merge_tu (i : nat) (u : tu) (tbl : list (mname * merge_acc)) : list (mname * merge_acc) :=
  match u with
  | [] => tbl
  | d :: r => merge_tu i r (insert_decl (decl_mname i d) (g_def d) tbl)
  end.

Fixpoint merge_tus (i : nat) (p : list tu) (tbl : list (mname * merge_acc)) : list (mname * merge_acc) :=
  match p with
  | [] => tbl
  | u :: r => merge_tus (S i) r (merge_tu i u tbl)
  end.

Definition merge (p : list tu) : list (mname * option Z) :=
  map (fun e => (fst e, acc_val (snd e))) (merge_tus 0 p []).

Definition lookup (m : list (mname * option Z)) (n : mname) : option Z :=
  match find (fun e => mname_eqb (fst e) n) m with Some (_, v) => v | None => None end.

(** ** Equivalence of incremental folding and declarative C99 resolution *)

Definition tbl_get (tbl : list (mname * merge_acc)) (n : mname) : merge_acc :=
  match find (fun e => mname_eqb (fst e) n) tbl with Some (_, a) => a | None => MNone end.

Lemma lookup_map_acc : forall tbl n,
  lookup (map (fun e => (fst e, acc_val (snd e))) tbl) n = acc_val (tbl_get tbl n).
Proof.
  intros tbl n; unfold lookup, tbl_get; induction tbl as [|[k a] r IH]; simpl; auto.
  destruct (mname_eqb k n); simpl; auto.
Qed.

Lemma tbl_get_insert_same : forall tbl n d,
  tbl_get (insert_decl n d tbl) n = combine_def (tbl_get tbl n) d.
Proof.
  intros tbl n d; unfold tbl_get; induction tbl as [|[k a] r IH]; simpl.
  - rewrite mname_eqb_refl; reflexivity.
  - destruct (mname_eqb k n) eqn:E; simpl; rewrite E; auto.
Qed.

Lemma tbl_get_insert_other : forall tbl n n' d,
  n <> n' -> tbl_get (insert_decl n d tbl) n' = tbl_get tbl n'.
Proof.
  intros tbl n n' d Ne; unfold tbl_get; induction tbl as [|[k a] r IH]; simpl.
  - destruct (mname_eqb n n') eqn:E; [apply mname_eqb_eq in E; congruence|reflexivity].
  - destruct (mname_eqb k n) eqn:Ek; simpl.
    + destruct (mname_eqb k n') eqn:Ek'; auto.
      apply mname_eqb_eq in Ek; apply mname_eqb_eq in Ek'; congruence.
    + destruct (mname_eqb k n') eqn:Ek'; auto.
Qed.

Fixpoint fold_defs (a : merge_acc) (ds : list gdecl) : merge_acc :=
  match ds with
  | [] => a
  | d :: r => fold_defs (combine_def a (g_def d)) r
  end.

Lemma fold_defs_app : forall a l1 l2, fold_defs a (l1 ++ l2) = fold_defs (fold_defs a l1) l2.
Proof. intros a l1 l2; revert a; induction l1 as [|d r IH]; simpl; auto. Qed.

Lemma fold_defs_conflict : forall ds, fold_defs MConflict ds = MConflict.
Proof. induction ds as [|d r IH]; simpl; auto; destruct (g_def d); simpl; auto. Qed.

Lemma fold_defs_inits : forall a ds,
  match a with
  | MNone => acc_val (fold_defs a ds) = resolve_decls ds
  | MTent =>
      acc_val (fold_defs a ds) =
      match filter (fun d => match g_def d with GInit _ => true | _ => false end) ds with
      | [d] => match g_def d with GInit v => Some v | _ => None end
      | [] => Some 0
      | _ => None
      end
  | MInit v =>
      acc_val (fold_defs a ds) =
      match filter (fun d => match g_def d with GInit _ => true | _ => false end) ds with
      | [] => Some v
      | _ => None
      end
  | MConflict => acc_val (fold_defs a ds) = None
  end.
Proof.
  intros a ds; revert a; induction ds as [|d r IH]; intros a; simpl.
  - destruct a; reflexivity.
  - destruct a as [| |v0|]; destruct (g_def d) as [v| |] eqn:Ed; simpl; try (rewrite fold_defs_conflict; reflexivity).
    + specialize (IH (MInit v)); simpl in IH. unfold resolve_decls; simpl; rewrite Ed; simpl. rewrite IH.
      destruct (filter (fun d0 => match g_def d0 with GInit _ => true | _ => false end) r); [rewrite Ed; reflexivity|reflexivity].
    + specialize (IH MTent); simpl in IH. unfold resolve_decls; simpl; rewrite Ed; simpl. rewrite IH.
      destruct (filter (fun d0 => match g_def d0 with GInit _ => true | _ => false end) r); reflexivity.
    + unfold resolve_decls; simpl; rewrite Ed; simpl. apply (IH MNone).
    + specialize (IH (MInit v)); simpl in IH. rewrite IH.
      destruct (filter (fun d0 => match g_def d0 with GInit _ => true | _ => false end) r); [rewrite Ed; reflexivity|reflexivity].
    + apply (IH MTent).
    + apply (IH MTent).
    + apply (IH (MInit v0)).
    + apply (IH (MInit v0)).
Qed.

Lemma acc_val_fold_defs : forall ds, acc_val (fold_defs MNone ds) = resolve_decls ds.
Proof. intro ds; exact (fold_defs_inits MNone ds). Qed.

Lemma tbl_get_merge_tu_ext : forall i u tbl x,
  tbl_get (merge_tu i u tbl) (MExt x) = fold_defs (tbl_get tbl (MExt x)) (filter (is_ext_named x) u).
Proof.
  intros i u; induction u as [|d r IH]; intros tbl x; simpl; auto.
  rewrite IH. unfold is_ext_named, decl_mname.
  destruct (g_static d) eqn:Hs; simpl.
  - rewrite andb_false_r; simpl. rewrite tbl_get_insert_other by discriminate; reflexivity.
  - rewrite andb_true_r. destruct (Z.eqb_spec (g_name d) x) as [->|Ne]; simpl.
    + rewrite tbl_get_insert_same; reflexivity.
    + rewrite tbl_get_insert_other by congruence; reflexivity.
Qed.

Lemma tbl_get_merge_tus_ext : forall k p tbl x,
  tbl_get (merge_tus k p tbl) (MExt x) = fold_defs (tbl_get tbl (MExt x)) (filter (is_ext_named x) (concat p)).
Proof.
  intros k p; revert k; induction p as [|u r IH]; intros k tbl x; simpl; auto.
  rewrite filter_app, fold_defs_app, IH, tbl_get_merge_tu_ext; reflexivity.
Qed.

Lemma tbl_get_merge_tu_stat_same : forall i u tbl x,
  tbl_get (merge_tu i u tbl) (MStat i x) = fold_defs (tbl_get tbl (MStat i x)) (filter (is_static_named x) u).
Proof.
  intros i u; induction u as [|d r IH]; intros tbl x; simpl; auto.
  rewrite IH. unfold is_static_named, decl_mname.
  destruct (g_static d) eqn:Hs; simpl.
  - rewrite andb_true_r. destruct (Z.eqb_spec (g_name d) x) as [->|Ne]; simpl.
    + rewrite tbl_get_insert_same; reflexivity.
    + rewrite tbl_get_insert_other by congruence; reflexivity.
  - rewrite andb_false_r; simpl. rewrite tbl_get_insert_other by discriminate; reflexivity.
Qed.

Lemma tbl_get_merge_tu_stat_other : forall i j u tbl x,
  i <> j -> tbl_get (merge_tu i u tbl) (MStat j x) = tbl_get tbl (MStat j x).
Proof.
  intros i j u; induction u as [|d r IH]; intros tbl x Ne; simpl; auto.
  rewrite IH by exact Ne. unfold decl_mname.
  destruct (g_static d); rewrite tbl_get_insert_other; try congruence; try discriminate.
Qed.

Lemma tbl_get_merge_tus_stat_lt : forall k p tbl i x,
  (i < k)%nat -> tbl_get (merge_tus k p tbl) (MStat i x) = tbl_get tbl (MStat i x).
Proof.
  intros k p; revert k; induction p as [|u r IH]; intros k tbl i x Hlt; simpl; auto.
  rewrite IH by lia. rewrite tbl_get_merge_tu_stat_other by lia. reflexivity.
Qed.

Lemma tbl_get_merge_tus_stat : forall k p tbl i x,
  (k <= i)%nat ->
  tbl_get (merge_tus k p tbl) (MStat i x) =
  fold_defs (tbl_get tbl (MStat i x)) (filter (is_static_named x) (nth (i - k) p [])).
Proof.
  intros k p; revert k; induction p as [|u r IH]; intros k tbl i x Hle; simpl.
  - destruct (i - k)%nat; reflexivity.
  - destruct (Nat.eq_dec k i) as [->|Ne].
    + rewrite Nat.sub_diag, tbl_get_merge_tus_stat_lt by lia.
      apply tbl_get_merge_tu_stat_same.
    + replace (i - k)%nat with (S (i - S k)) by lia; simpl.
      rewrite IH by lia. rewrite tbl_get_merge_tu_stat_other by exact Ne. reflexivity.
Qed.

Theorem merge_sound : forall p i x,
  lookup (merge p) (rename_ref p i x) = resolve_sep p i x.
Proof.
  intros p i x; unfold merge, rename_ref, resolve_sep.
  rewrite lookup_map_acc.
  destruct (has_static (nth i p []) x).
  - rewrite tbl_get_merge_tus_stat by lia. rewrite Nat.sub_0_r.
    apply acc_val_fold_defs.
  - rewrite tbl_get_merge_tus_ext. apply acc_val_fold_defs.
Qed.

(** Statics of different units, and statics and externals, never share
    a merged name (alpha renaming is injective on [mname]). *)
Theorem merge_statics_isolated : forall p i j x,
  i <> j -> has_static (nth i p []) x = true -> rename_ref p i x <> rename_ref p j x.
Proof.
  intros p i j x D Hs E; unfold rename_ref in E; unfold tu in *.
  rewrite Hs in E; destruct (has_static (nth j p []) x); [injection E; congruence|discriminate].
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

Inductive reachable (g : graph) (roots : list Z) : Z -> Prop :=
  | reach_root : forall r, In r roots -> reachable g roots r
  | reach_step : forall x y, reachable g roots x -> In y (refs_of g x) -> reachable g roots y.

Lemma mem_spec : forall x l, mem x l = true <-> In x l.
Proof.
  intros x l; unfold mem; rewrite existsb_exists; split.
  - intros (y & I & E); apply Z.eqb_eq in E; subst; exact I.
  - intros I; exists x; split; auto; apply Z.eqb_refl.
Qed.

Lemma step_incl : forall g k x, In x k -> In x (step g k).
Proof. intros; unfold step; apply in_or_app; auto. Qed.

Lemma step_reachable : forall g roots k,
  (forall x, In x k -> reachable g roots x) ->
  forall y, In y (step g k) -> reachable g roots y.
Proof.
  intros g roots k Hk y I; unfold step in I; apply in_app_iff in I; destruct I as [I|I]; [apply Hk; exact I|].
  apply filter_In in I; destruct I as [I _]; apply in_concat in I; destruct I as (l & Il & Iy).
  apply in_map_iff in Il; destruct Il as (x & <- & Ix).
  eapply reach_step; [apply Hk; exact Ix|exact Iy].
Qed.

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

Lemma keep_closure_reachable : forall fuel g roots k k',
  keep_closure fuel g k = Some k' ->
  (forall x, In x k -> reachable g roots x) ->
  forall x, In x k' -> reachable g roots x.
Proof.
  induction fuel as [|n IH]; intros g roots k k' H Hk x Ix; simpl in H.
  - destruct (closed g k); inversion H; subst; apply Hk; exact Ix.
  - destruct (closed g k); [inversion H; subst; apply Hk; exact Ix|].
    eapply IH; [exact H|apply step_reachable; exact Hk|exact Ix].
Qed.

(** Soundness AND exact minimality: a converged [keep_closure] keeps
    precisely the nodes reachable from [roots] (neither drops any
    referenced global nor keeps any unreachable one). *)
Theorem rmtmps_sound : forall fuel g roots k, keep_closure fuel g roots = Some k ->
  (forall r, In r roots -> In r k) /\
  (forall x y, In x k -> In y (refs_of g x) -> In y k) /\
  (forall x, In x k <-> reachable g roots x).
Proof.
  intros fuel g roots k H.
  assert (HR : forall r, In r roots -> In r k) by (intros r I; eapply keep_closure_incl; eauto).
  assert (HC : forall x y, In x k -> In y (refs_of g x) -> In y k).
  { intros x y Ix Iy; pose proof (keep_closure_closed _ _ _ _ H) as C.
    unfold closed in C; rewrite forallb_forall in C; specialize (C x Ix).
    rewrite forallb_forall in C; apply mem_spec, C, Iy. }
  repeat split; auto.
  - intro Ix; eapply keep_closure_reachable; [exact H|intros r Ir; apply reach_root; exact Ir|exact Ix].
  - intro R; induction R; auto. eapply HC; eauto.
Qed.

(** Convergence: whenever every neighbor of a node lies in a finite
    universe [U], [keep_closure (length U) g k] always terminates. *)
Lemma filter_strict_drop : forall {A} (p q : A -> bool) l,
  (forall x, In x l -> p x = true -> q x = true) ->
  (exists x, In x l /\ p x = false /\ q x = true) ->
  (length (filter p l) < length (filter q l))%nat.
Proof.
  intros A p q l; induction l as [|a r IH]; intros Hsub [x [Ix [Hpx Hqx]]]; [contradiction|].
  simpl. destruct Ix as [<-|Ir].
  - rewrite Hpx, Hqx; simpl.
    assert (Hle : (length (filter p r) <= length (filter q r))%nat).
    { clear - Hsub. induction r as [|b t IHr]; simpl; [lia|].
      assert (Hsub' : forall y, In y t -> p y = true -> q y = true) by (intros; apply Hsub; simpl; auto).
      destruct (p b) eqn:Ep.
      - rewrite (Hsub b (or_intror (or_introl eq_refl)) Ep); simpl; specialize (IHr ltac:(intros; apply Hsub; simpl in *; intuition)); lia.
      - destruct (q b); simpl; specialize (IHr ltac:(intros; apply Hsub; simpl in *; intuition)); lia. }
    lia.
  - assert (Hlt : (length (filter p r) < length (filter q r))%nat).
    { apply IH; [intros y Iy; apply Hsub; right; exact Iy|exists x; auto]. }
    destruct (p a) eqn:Epa.
    + rewrite (Hsub a (or_introl eq_refl) Epa); simpl; lia.
    + destruct (q a); simpl; lia.
Qed.

Lemma find_false_forallb : forall {A} (f : A -> bool) l,
  forallb f l = false -> exists x, In x l /\ f x = false.
Proof.
  intros A f l; induction l as [|a r IH]; simpl; intros H; [discriminate|].
  destruct (f a) eqn:Fa; simpl in H.
  - destruct (IH H) as (x & Ix & Fx); exists x; auto.
  - exists a; auto.
Qed.

Lemma not_closed_witness : forall g k,
  closed g k = false -> exists x y, In x k /\ In y (refs_of g x) /\ mem y k = false.
Proof.
  intros g k H; unfold closed in H.
  destruct (find_false_forallb _ _ H) as (x & Ix & Hx).
  destruct (find_false_forallb _ _ Hx) as (y & Iy & Hy).
  exists x, y; auto.
Qed.

Lemma keep_closure_converges_aux : forall fuel U g k,
  (forall x y, In y (refs_of g x) -> In y U) ->
  (length (filter (fun y => negb (mem y k)) U) <= fuel)%nat ->
  exists k', keep_closure fuel g k = Some k'.
Proof.
  induction fuel as [|n IH]; intros U g k HU Hle; simpl.
  - destruct (closed g k) eqn:C; [exists k; reflexivity|].
    destruct (not_closed_witness _ _ C) as (x & y & Ix & Iy & Hy).
    assert (InU : In y U) by (eapply HU; exact Iy).
    assert (InF : In y (filter (fun z => negb (mem z k)) U)) by (apply filter_In; rewrite Hy; auto).
    destruct (filter (fun z => negb (mem z k)) U) eqn:Ef; [contradiction|simpl in Hle; lia].
  - destruct (closed g k) eqn:C; [exists k; reflexivity|].
    destruct (not_closed_witness _ _ C) as (x & y & Ix & Iy & Hy).
    assert (Hy_step : mem y (step g k) = true).
    { apply mem_spec; unfold step; apply in_or_app; right; apply filter_In; split; [|rewrite Hy; reflexivity].
      apply in_concat; exists (refs_of g x); split; [apply in_map; exact Ix|exact Iy]. }
    assert (Hdrop : (length (filter (fun z => negb (mem z (step g k))) U) <
                     length (filter (fun z => negb (mem z k)) U))%nat).
    { apply filter_strict_drop.
      - intros z _ Hz; destruct (mem z k) eqn:Mz; [|reflexivity].
        apply mem_spec in Mz; apply step_incl with (g := g) in Mz; apply mem_spec in Mz; rewrite Mz in Hz; discriminate.
      - exists y; repeat split; [eapply HU; exact Iy|rewrite Hy_step; reflexivity|rewrite Hy; reflexivity]. }
    apply (IH U g (step g k) HU); lia.
Qed.

Theorem rmtmps_converges : forall U g roots,
  (forall x y, In y (refs_of g x) -> In y U) ->
  exists k, keep_closure (length U) g roots = Some k.
Proof.
  intros U g roots HU; apply (keep_closure_converges_aux (length U) U g roots HU).
  clear; induction U as [|a r IH]; simpl; [lia|destruct (negb (mem a roots)); simpl; lia].
Qed.
