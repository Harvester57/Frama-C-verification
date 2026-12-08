(** * CilInit: initializer elaboration, [const] substitution, VLA [sizeof]

    - Designated initializers ([cabs2cil.ml]: [setOneInit] 2810-2928,
      [doInit] 7945-8290, [collectInitializer] 2944-3110): an object is a
      tree of scalars, arrays, structs and unions; an initializer is a
      scalar or a brace list of designated items.  The verified
      elaboration resets the designated subobject before applying a brace
      list (C11 6.7.9p19 as implemented by gcc and clang: an initializer for
      a subobject overrides every previous initializer of that subobject),
      and a union takes the last designated member.  Upstream applies the
      brace list on top of the previous partial initializer
      ([cabs2cil.ml:8200-8222] arrays, [8262-8278] structs) and rejects a
      second designated union member ([cabs2cil.ml:3084-3105]).
    - [substitute_const_globals.ml] (active under [-constfold]): reads of
      [const] arithmetic globals are replaced by their initializer.  The
      verified substitution only replaces non-[volatile] reads at a constant
      in-bounds index; upstream replaces any other index (variable or out of
      bounds) by [0] ([substitute_const_globals.ml:66-95]) and ignores
      [volatile] ([substitute_const_globals.ml:45-58]).
    - [sizeof] of a variable-length array type whose size calls a function:
      C99 6.5.3.4p2 evaluates the size; upstream aborts with "Call to f in
      constant." ([cabs2cil.ml:7062-7071]). *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.
Local Set Warnings "-register-all".

(** ------------------------------------------------------------------------- *)
(** Objects and initializers                                                  *)
(** ------------------------------------------------------------------------- *)

Inductive otype : Type :=
  | OScalar
  | OArr (n : nat) (t : otype)
  | OStruct (ts : list otype)
  | OUnion (ts : list otype).

(** Union values record the explicitly initialized member, if any. *)
Inductive oval : Type :=
  | VScalar (z : Z)
  | VAgg (vs : list oval)
  | VUnion (active : option nat) (v : oval).

Fixpoint zero (t : otype) : oval :=
  match t with
  | OScalar => VScalar 0
  | OArr n te => VAgg (repeat (zero te) n)
  | OStruct ts => VAgg (map zero ts)
  | OUnion ts => VUnion None (match ts with t1 :: _ => zero t1 | [] => VAgg [] end)
  end.

Inductive init : Type :=
  | IExpr (z : Z)
  | IBrace (items : list (list nat * init)).

Fixpoint replace_nth {A} (l : list A) (i : nat) (x : A) : list A :=
  match l, i with
  | [], _ => []
  | _ :: r, O => x :: r
  | y :: r, S i' => y :: replace_nth r i' x
  end.

(** Children of a value / type along one designator step. *)
Definition child_type (t : otype) (i : nat) : option otype :=
  match t with
  | OScalar => None
  | OArr n te => if Nat.ltb i n then Some te else None
  | OStruct ts | OUnion ts => nth_error ts i
  end.

(** [set_at strict t v p f]: apply [f] to the subobject at path [p].
    [strict = true] is the upstream union rule: designating a member other
    than the one already initialized is an error. *)
Fixpoint set_at (strict : bool) (t : otype) (v : oval) (p : list nat)
         (f : otype -> oval -> option oval) {struct p} : option oval :=
  match p with
  | [] => f t v
  | i :: r =>
      match t, v with
      | OArr _ _, VAgg vs | OStruct _, VAgg vs =>
          match child_type t i, nth_error vs i with
          | Some ti, Some vi =>
              match set_at strict ti vi r f with
              | Some vi' => Some (VAgg (replace_nth vs i vi'))
              | None => None
              end
          | _, _ => None
          end
      | OUnion ts, VUnion act u =>
          match nth_error ts i with
          | Some ti =>
              match act with
              | Some j =>
                  if Nat.eqb i j then
                    match set_at strict ti u r f with
                    | Some u' => Some (VUnion (Some i) u')
                    | None => None
                    end
                  else if strict then None
                  else match set_at strict ti (zero ti) r f with
                       | Some u' => Some (VUnion (Some i) u')
                       | None => None
                       end
              | None =>
                  match set_at strict ti (zero ti) r f with
                  | Some u' => Some (VUnion (Some i) u')
                  | None => None
                  end
              end
          | None => None
          end
      | _, _ => None
      end
  end.

Fixpoint get_at (t : otype) (v : oval) (p : list nat) {struct p} : option oval :=
  match p with
  | [] => Some v
  | i :: r =>
      match t, v with
      | OArr _ _, VAgg vs | OStruct _, VAgg vs =>
          match child_type t i, nth_error vs i with
          | Some ti, Some vi => get_at ti vi r
          | _, _ => None
          end
      | OUnion ts, VUnion (Some j) u =>
          if Nat.eqb i j then match nth_error ts i with Some ti => get_at ti u r | None => None end
          else None
      | _, _ => None
      end
  end.

(** [reset = true]: the verified rule (a brace list starts from zero);
    [reset = false]: the upstream merge. *)
Fixpoint elab (reset strict : bool) (t : otype) (v : oval) (it : init) {struct it} : option oval :=
  match it with
  | IExpr z => match t with OScalar => Some (VScalar z) | _ => None end
  | IBrace items =>
      let fix go (acc : oval) (l : list (list nat * init)) : option oval :=
        match l with
        | [] => Some acc
        | (p, it') :: r =>
            match set_at strict t acc p (fun ts vs => elab reset strict ts vs it') with
            | Some acc' => go acc' r
            | None => None
            end
        end
      in go (if reset then zero t else v) items
  end.

(** Initialization of a whole object. *)
Definition initialize (t : otype) (items : list (list nat * init)) : option oval :=
  elab true false t (zero t) (IBrace items).

Definition initialize_upstream (t : otype) (items : list (list nat * init)) : option oval :=
  elab false true t (zero t) (IBrace items).

(** ------------------------------------------------------------------------- *)
(** Properties                                                                *)
(** ------------------------------------------------------------------------- *)

Lemma nth_error_replace_same : forall {A} (l : list A) i x y,
  nth_error l i = Some y -> nth_error (replace_nth l i x) i = Some x.
Proof.
  intros A l; induction l as [|a r IH]; intros [|i] x y H; simpl in *; try discriminate; eauto.
Qed.

Lemma nth_error_replace_other : forall {A} (l : list A) i j x,
  i <> j -> nth_error (replace_nth l j x) i = nth_error l i.
Proof.
  intros A l; induction l as [|a r IH]; intros [|i] [|j] x H; simpl in *; try reflexivity; try lia.
  apply IH. lia.
Qed.

Fixpoint path_type (t : otype) (p : list nat) : option otype :=
  match p with
  | [] => Some t
  | i :: r => match child_type t i with Some ti => path_type ti r | None => None end
  end.

Lemma get_set_same_typed : forall p strict t v f v',
  set_at strict t v p f = Some v' ->
  exists t' old new, path_type t p = Some t' /\ f t' old = Some new /\ get_at t v' p = Some new.
Proof.
  induction p as [|i r IH]; intros strict t v f v' H; simpl in H.
  - exists t, v, v'. repeat split; assumption.
  - destruct t as [|n te|ts|ts]; destruct v as [z|vs|act u]; try discriminate.
    + cbn [set_at child_type] in H. destruct (Nat.ltb i n) eqn:L; [|discriminate].
      destruct (nth_error vs i) as [vi|] eqn:Ni; [|discriminate].
      destruct (set_at strict te vi r f) as [vi'|] eqn:S; [|discriminate].
      inversion H; subst. destruct (IH strict te vi f vi' S) as [t' [o [nw [Hp [Hf Hg]]]]].
      exists t', o, nw. repeat split; [simpl; rewrite L; exact Hp | exact Hf|].
      cbn [get_at child_type]. rewrite L, (nth_error_replace_same vs i vi' vi Ni). exact Hg.
    + cbn [set_at child_type] in H. destruct (nth_error ts i) as [ti|] eqn:Ti; [|discriminate].
      destruct (nth_error vs i) as [vi|] eqn:Ni; [|discriminate].
      destruct (set_at strict ti vi r f) as [vi'|] eqn:S; [|discriminate].
      inversion H; subst. destruct (IH strict ti vi f vi' S) as [t' [o [nw [Hp [Hf Hg]]]]].
      exists t', o, nw. repeat split; [simpl; rewrite Ti; exact Hp | exact Hf|].
      cbn [get_at child_type]. rewrite Ti, (nth_error_replace_same vs i vi' vi Ni). exact Hg.
    + destruct (nth_error ts i) as [ti|] eqn:Ti; [|discriminate].
      destruct act as [j|].
      * destruct (Nat.eqb i j).
        -- destruct (set_at strict ti u r f) as [u'|] eqn:S; [|discriminate].
           inversion H; subst. destruct (IH strict ti u f u' S) as [t' [o [nw [Hp [Hf Hg]]]]].
           exists t', o, nw. repeat split; [simpl; rewrite Ti; exact Hp | exact Hf|].
           cbn [get_at]. rewrite Nat.eqb_refl, Ti. exact Hg.
        -- destruct strict; [discriminate|].
           destruct (set_at false ti (zero ti) r f) as [u'|] eqn:S; [|discriminate].
           inversion H; subst. destruct (IH false ti (zero ti) f u' S) as [t' [o [nw [Hp [Hf Hg]]]]].
           exists t', o, nw. repeat split; [simpl; rewrite Ti; exact Hp | exact Hf|].
           simpl. rewrite Nat.eqb_refl, Ti. exact Hg.
      * destruct (set_at strict ti (zero ti) r f) as [u'|] eqn:S; [|discriminate].
        inversion H; subst. destruct (IH strict ti (zero ti) f u' S) as [t' [o [nw [Hp [Hf Hg]]]]].
        exists t', o, nw. repeat split; [simpl; rewrite Ti; exact Hp | exact Hf|].
        simpl. rewrite Nat.eqb_refl, Ti. exact Hg.
Qed.

(** Reading back what was just written. *)
Theorem get_set_same : forall p strict t v f v',
  set_at strict t v p f = Some v' ->
  exists t' old new, f t' old = Some new /\ get_at t v' p = Some new.
Proof.
  intros p strict t v f v' H.
  destruct (get_set_same_typed p strict t v f v' H) as [t' [o [nw [_ [Hf Hg]]]]].
  exists t', o, nw. split; assumption.
Qed.

(** The item loop of [elab], as a standalone function. *)
Definition go_items (reset strict : bool) (t : otype) :=
  fix go (acc : oval) (l : list (list nat * init)) : option oval :=
    match l with
    | [] => Some acc
    | (p, it') :: r =>
        match set_at strict t acc p (fun ts vs => elab reset strict ts vs it') with
        | Some acc' => go acc' r
        | None => None
        end
    end.

Lemma elab_brace_go : forall reset strict t v items,
  elab reset strict t v (IBrace items) = go_items reset strict t (if reset then zero t else v) items.
Proof. reflexivity. Qed.

Lemma go_items_app : forall reset strict t pre x acc,
  go_items reset strict t acc (pre ++ [x]) =
  match go_items reset strict t acc pre with Some a => go_items reset strict t a [x] | None => None end.
Proof.
  intros reset strict t pre x. induction pre as [|[p it] r IH]; intro acc; [reflexivity|].
  change (((p, it) :: r) ++ [x]) with ((p, it) :: (r ++ [x])).
  assert (E : forall l, go_items reset strict t acc ((p, it) :: l) =
              match set_at strict t acc p (fun ts vs => elab reset strict ts vs it) with
              | Some a => go_items reset strict t a l
              | None => None
              end) by reflexivity.
  rewrite !E.
  destruct (set_at strict t acc p (fun ts vs => elab reset strict ts vs it)); [apply IH | reflexivity].
Qed.

Lemma go_items_single : forall reset strict t acc p it,
  go_items reset strict t acc [(p, it)] = set_at strict t acc p (fun ts vs => elab reset strict ts vs it).
Proof.
  intros. unfold go_items. destruct (set_at strict t acc p (fun ts vs => elab reset strict ts vs it)); reflexivity.
Qed.

Lemma set_struct_step : forall strict ts vs i f v',
  set_at strict (OStruct ts) (VAgg vs) [i] f = Some v' ->
  exists ti old new, nth_error ts i = Some ti /\ f ti old = Some new /\
                     get_at (OStruct ts) v' [i] = Some new.
Proof.
  intros strict ts vs i f v' H. cbn [set_at child_type] in H.
  destruct (nth_error ts i) as [ti|] eqn:Ti; [|discriminate].
  destruct (nth_error vs i) as [vi|] eqn:Ni; [|discriminate].
  destruct (f ti vi) as [nw|] eqn:F; [|discriminate].
  inversion H; subst. exists ti, vi, nw. split; [reflexivity|]. split; [exact F|].
  cbn [get_at child_type]. rewrite Ti. rewrite (nth_error_replace_same vs i nw vi Ni). reflexivity.
Qed.

(** Under the verified rule, the value produced for a brace list does not
    depend on the previous content of the subobject: a later brace
    initializer fully overrides earlier ones. *)
Theorem elab_brace_independent : forall strict t v1 v2 items,
  elab true strict t v1 (IBrace items) = elab true strict t v2 (IBrace items).
Proof. reflexivity. Qed.

(** The worked case of the brief: [struct I { int a; int b[3]; }] with
    [{ .b[1] = 5, .b = { 7 } }]: gcc and clang give [b = {7, 0, 0}]; upstream
    keeps the stale [b[1] = 5]. *)
Definition t_I : otype := OStruct [OScalar; OArr 3 OScalar].
Definition items_I : list (list nat * init) :=
  [([1; 1]%nat, IExpr 5); ([1]%nat, IBrace [([0]%nat, IExpr 7)])].

Definition v_I (a b0 b1 b2 : Z) : oval :=
  VAgg [VScalar a; VAgg [VScalar b0; VScalar b1; VScalar b2]].

Theorem desig_reinit_example :
  initialize t_I items_I = Some (v_I 0 7 0 0) /\
  initialize_upstream t_I items_I = Some (v_I 0 7 5 0).
Proof. split; reflexivity. Qed.

(** Unions: [union U { int i; char c; } u = { .c = 1, .i = 9 }] is valid
    C99 (the last designator wins); upstream rejects it. *)
Definition t_U : otype := OUnion [OScalar; OScalar].
Definition items_U : list (list nat * init) := [([1]%nat, IExpr 1); ([0]%nat, IExpr 9)].

Theorem union_last_wins_example :
  initialize t_U items_U = Some (VUnion (Some 0%nat) (VScalar 9)) /\
  initialize_upstream t_U items_U = None.
Proof. split; reflexivity. Qed.

(** The verified union rule never fails on a well-designated member. *)
Theorem union_set_total : forall ts i ti act u f u',
  nth_error ts i = Some ti ->
  f ti (match act with Some j => if Nat.eqb i j then u else zero ti | None => zero ti end) = Some u' ->
  set_at false (OUnion ts) (VUnion act u) [i] f = Some (VUnion (Some i) u').
Proof.
  intros ts i ti act u f u' Ti Hf. simpl. rewrite Ti.
  destruct act as [j|]; [destruct (Nat.eqb i j)|]; rewrite Hf; reflexivity.
Qed.

(** An initializer without overrides: at every array or struct level each
    direct member/element is designated at most once (pairwise-distinct
    indices), and at every union level at most one member is designated. *)
Inductive no_override_init : otype -> init -> Prop :=
  | NOI_Expr : forall t z, no_override_init t (IExpr z)
  | NOI_Scalar : no_override_init OScalar (IBrace [])
  | NOI_Arr : forall n te items,
      Forall (fun pit => exists i, fst pit = [i] /\ (i < n)%nat /\ no_override_init te (snd pit)) items ->
      NoDup (map fst items) ->
      no_override_init (OArr n te) (IBrace items)
  | NOI_Struct : forall ts items,
      Forall (fun pit => exists i ti, fst pit = [i] /\ nth_error ts i = Some ti /\ no_override_init ti (snd pit)) items ->
      NoDup (map fst items) ->
      no_override_init (OStruct ts) (IBrace items)
  | NOI_Union_nil : forall ts, no_override_init (OUnion ts) (IBrace [])
  | NOI_Union_one : forall ts i ti it',
      nth_error ts i = Some ti -> no_override_init ti it' ->
      no_override_init (OUnion ts) (IBrace [([i], it')]).

Lemma nth_error_repeat_lt : forall {A} (x : A) n i,
  (i < n)%nat -> nth_error (repeat x n) i = Some x.
Proof.
  intros A x n; induction n as [|n IH]; intros [|i] Hi; simpl in *; try lia; [reflexivity | apply IH; lia].
Qed.

Lemma nth_error_map_some : forall {A B} (f : A -> B) l i a,
  nth_error l i = Some a -> nth_error (map f l) i = Some (f a).
Proof.
  intros A B f l; induction l as [|x r IH]; intros [|i] a H; simpl in *; try discriminate.
  - inversion H; subst; reflexivity.
  - apply IH; exact H.
Qed.

Lemma elab_no_override_agree : forall t it,
  no_override_init t it ->
  elab true false t (zero t) it = elab false true t (zero t) it.
Proof.
  fix IH 3. intros t it Hno.
  destruct Hno as [t z | | n te items Hall Hnd | ts items Hall Hnd | ts | ts i ti it' Hti Hsub].
  - reflexivity.
  - reflexivity.
  - rewrite !elab_brace_go. simpl.
    assert (Gen : forall l,
      Forall (fun pit => exists i, fst pit = [i] /\ (i < n)%nat /\ no_override_init te (snd pit)) l ->
      forall vs,
      (forall p it', In (p, it') l -> forall i, p = [i] -> nth_error vs i = Some (zero te)) ->
      NoDup (map fst l) ->
      go_items true false (OArr n te) (VAgg vs) l =
      go_items false true (OArr n te) (VAgg vs) l).
    { clear -IH. intros l Hl; induction Hl as [|[p it'] r Hhd Htl IHr]; intros vs Hvs Hnd; [reflexivity|].
      simpl in Hhd. destruct Hhd as [i [Hp [Hlt Hno]]]. subst p.
      inversion Hnd as [|? ? Hni Hndr]; subst.
      change (go_items true false (OArr n te) (VAgg vs) (([i], it') :: r))
        with (match set_at false (OArr n te) (VAgg vs) [i] (fun ts0 vs0 => elab true false ts0 vs0 it') with
              | Some acc' => go_items true false (OArr n te) acc' r | None => None end).
      change (go_items false true (OArr n te) (VAgg vs) (([i], it') :: r))
        with (match set_at true (OArr n te) (VAgg vs) [i] (fun ts0 vs0 => elab false true ts0 vs0 it') with
              | Some acc' => go_items false true (OArr n te) acc' r | None => None end).
      cbn [set_at child_type]. rewrite (proj2 (Nat.ltb_lt i n) Hlt).
      rewrite (Hvs [i] it' (or_introl eq_refl) i eq_refl).
      rewrite (IH te it' Hno).
      destruct (elab false true te (zero te) it') as [vi'|]; [|reflexivity].
      apply IHr; [|exact Hndr].
      intros p' it'' Hr j ->.
      rewrite nth_error_replace_other.
      - apply (Hvs [j] it'' (or_intror Hr) j eq_refl).
      - intro E; subst j. apply Hni. apply (in_map fst _ ([i], it'') Hr). }
    apply (Gen items Hall); [|exact Hnd].
    intros p it' Hin i ->.
    rewrite Forall_forall in Hall. destruct (Hall (([i], it')) Hin) as [j [Hj [Hlt _]]].
    simpl in Hj. inversion Hj; subst j. apply nth_error_repeat_lt; exact Hlt.
  - rewrite !elab_brace_go. simpl.
    assert (Gen : forall l,
      Forall (fun pit => exists i ti, fst pit = [i] /\ nth_error ts i = Some ti /\ no_override_init ti (snd pit)) l ->
      forall vs,
      (forall p it', In (p, it') l -> forall i ti, p = [i] -> nth_error ts i = Some ti ->
         nth_error vs i = Some (zero ti)) ->
      NoDup (map fst l) ->
      go_items true false (OStruct ts) (VAgg vs) l =
      go_items false true (OStruct ts) (VAgg vs) l).
    { clear -IH. intros l Hl; induction Hl as [|[p it'] r Hhd Htl IHr]; intros vs Hvs Hnd; [reflexivity|].
      simpl in Hhd. destruct Hhd as [i [ti [Hp [Hti Hno]]]]. subst p.
      inversion Hnd as [|? ? Hni Hndr]; subst.
      change (go_items true false (OStruct ts) (VAgg vs) (([i], it') :: r))
        with (match set_at false (OStruct ts) (VAgg vs) [i] (fun ts0 vs0 => elab true false ts0 vs0 it') with
              | Some acc' => go_items true false (OStruct ts) acc' r | None => None end).
      change (go_items false true (OStruct ts) (VAgg vs) (([i], it') :: r))
        with (match set_at true (OStruct ts) (VAgg vs) [i] (fun ts0 vs0 => elab false true ts0 vs0 it') with
              | Some acc' => go_items false true (OStruct ts) acc' r | None => None end).
      cbn [set_at child_type]. rewrite Hti.
      rewrite (Hvs [i] it' (or_introl eq_refl) i ti eq_refl Hti).
      rewrite (IH ti it' Hno).
      destruct (elab false true ti (zero ti) it') as [vi'|]; [|reflexivity].
      apply IHr; [|exact Hndr].
      intros p' it'' Hr j tj -> Htj.
      rewrite nth_error_replace_other.
      - apply (Hvs [j] it'' (or_intror Hr) j tj eq_refl Htj).
      - intro E; subst j. apply Hni. apply (in_map fst _ ([i], it'') Hr). }
    apply (Gen items Hall); [|exact Hnd].
    intros p it' _ i ti _ Hti. apply nth_error_map_some; exact Hti.
  - reflexivity.
  - rewrite !elab_brace_go.
    change (if true then zero (OUnion ts) else zero (OUnion ts)) with (zero (OUnion ts)).
    change (if false then zero (OUnion ts) else zero (OUnion ts)) with (zero (OUnion ts)).
    rewrite !go_items_single. simpl. rewrite Hti, (IH ti it' Hsub). reflexivity.
Qed.

(** Upstream and verified rules agree on every initializer tree without
    subobject overrides or multi-member union designators. *)
Theorem init_agree_no_override : forall t items,
  no_override_init t (IBrace items) ->
  initialize t items = initialize_upstream t items.
Proof.
  intros t items Hno. unfold initialize, initialize_upstream.
  apply elab_no_override_agree. exact Hno.
Qed.

(** Worked instance: [{ .a = 1, .b = { 2, 3 } }] on [struct I]. *)
Theorem init_agree_no_override_example :
  initialize t_I [([0]%nat, IExpr 1); ([1]%nat, IBrace [([0]%nat, IExpr 2); ([1]%nat, IExpr 3)])] =
  initialize_upstream t_I [([0]%nat, IExpr 1); ([1]%nat, IBrace [([0]%nat, IExpr 2); ([1]%nat, IExpr 3)])].
Proof. reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** [const] global substitution                                               *)
(** ------------------------------------------------------------------------- *)

Record cglobal : Type := mk_cglobal {
  cg_const : bool;
  cg_volatile : bool;
  cg_init : list Z        (** a scalar is a one-element list *)
}.

Inductive rexp : Type :=
  | RConst (z : Z)
  | RVar (x : nat)
  | RRead (g : nat) (idx : rexp)   (** [g[idx]]; a scalar read is [g[0]] *)
  | RAdd (a b : rexp).

(** A [volatile] read may return any value: the oracle [vol] gives it. *)
Fixpoint eval_r (gs : list cglobal) (vol : nat -> Z) (rho : nat -> Z) (e : rexp) : option Z :=
  match e with
  | RConst z => Some z
  | RVar x => Some (rho x)
  | RRead g i =>
      match eval_r gs vol rho i, nth_error gs g with
      | Some iv, Some gl =>
          if cg_volatile gl then Some (vol g)
          else if (0 <=? iv) && (iv <? Z.of_nat (length (cg_init gl)))
               then Some (nth (Z.to_nat iv) (cg_init gl) 0)
               else None
      | _, _ => None
      end
  | RAdd a b =>
      match eval_r gs vol rho a, eval_r gs vol rho b with
      | Some x, Some y => Some (x + y)
      | _, _ => None
      end
  end.

(** The globals are [const]: their content is their initializer. *)
Fixpoint subst (gs : list cglobal) (e : rexp) : rexp :=
  match e with
  | RConst _ | RVar _ => e
  | RRead g i =>
      let i' := subst gs i in
      match i', nth_error gs g with
      | RConst iv, Some gl =>
          if cg_const gl && negb (cg_volatile gl) &&
             (0 <=? iv) && (iv <? Z.of_nat (length (cg_init gl)))
          then RConst (nth (Z.to_nat iv) (cg_init gl) 0)
          else RRead g i'
      | _, _ => RRead g i'
      end
  | RAdd a b => RAdd (subst gs a) (subst gs b)
  end.

(** Upstream: a [const] global (volatile or not) read at an offset that is
    not one of the initializer's constant offsets is replaced by [0]. *)
Fixpoint subst_upstream (gs : list cglobal) (e : rexp) : rexp :=
  match e with
  | RConst _ | RVar _ => e
  | RRead g i =>
      let i' := subst_upstream gs i in
      match nth_error gs g with
      | Some gl =>
          if cg_const gl then
            match i' with
            | RConst iv =>
                if (0 <=? iv) && (iv <? Z.of_nat (length (cg_init gl)))
                then RConst (nth (Z.to_nat iv) (cg_init gl) 0)
                else RConst 0
            | _ => RConst 0
            end
          else RRead g i'
      | None => RRead g i'
      end
  | RAdd a b => RAdd (subst_upstream gs a) (subst_upstream gs b)
  end.

Theorem subst_sound : forall gs vol rho e,
  eval_r gs vol rho (subst gs e) = eval_r gs vol rho e.
Proof.
  intros gs vol rho e. induction e as [z|x|g i IH|a IHa b IHb]; try reflexivity.
  - assert (Keep : eval_r gs vol rho (RRead g (subst gs i)) = eval_r gs vol rho (RRead g i))
      by (cbn [eval_r]; rewrite IH; reflexivity).
    cbn [subst].
    destruct (subst gs i) as [iv| | |] eqn:Si; try exact Keep.
    destruct (nth_error gs g) as [gl|] eqn:G; [|exact Keep].
    destruct (cg_const gl && negb (cg_volatile gl) && (0 <=? iv) &&
              (iv <? Z.of_nat (length (cg_init gl)))) eqn:C; [|exact Keep].
    rewrite <- Keep. cbn [eval_r]. rewrite G.
    apply andb_prop in C as [C C4]. apply andb_prop in C as [C C3].
    apply andb_prop in C as [_ C2]. apply negb_true_iff in C2.
    rewrite C2, C3, C4. reflexivity.
  - cbn [subst eval_r]. rewrite IHa, IHb. reflexivity.
Qed.

(** Witnesses: [const int tab[3] = {10, 20, 30}], [tab[j]] with [j == 1];
    [const volatile int hw = 5] read as a device register. *)
Definition gs_tab : list cglobal := [mk_cglobal true false [10; 20; 30]; mk_cglobal true true [5]].

Theorem subst_examples :
  eval_r gs_tab (fun _ => 7) (fun _ => 1) (RRead 0 (RVar 0)) = Some 20 /\
  eval_r gs_tab (fun _ => 7) (fun _ => 1) (subst_upstream gs_tab (RRead 0 (RVar 0))) = Some 0 /\
  eval_r gs_tab (fun _ => 7) (fun _ => 1) (RRead 0 (RConst 5)) = None /\
  eval_r gs_tab (fun _ => 7) (fun _ => 1) (subst_upstream gs_tab (RRead 0 (RConst 5))) = Some 0 /\
  eval_r gs_tab (fun _ => 7) (fun _ => 1) (RRead 1 (RConst 0)) = Some 7 /\
  eval_r gs_tab (fun _ => 7) (fun _ => 1) (subst_upstream gs_tab (RRead 1 (RConst 0))) = Some 5 /\
  subst gs_tab (RRead 0 (RConst 1)) = RConst 20 /\
  subst_upstream gs_tab (RRead 0 (RConst 1)) = RConst 20.
Proof. repeat split; reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** [sizeof] of a variable-length array type                                  *)
(** ------------------------------------------------------------------------- *)

(** Elaboration of [sizeof(T[n])] where [n] is [f()]: the result is the
    size and the number of calls performed (C99 6.5.3.4p2: the operand of
    [sizeof] is evaluated when its type is a VLA, not otherwise). *)
Definition sizeof_array (elem : Z) (vla : bool) (n_value : Z) : option (Z * nat) :=
  Some (elem * n_value, if vla then 1%nat else 0%nat).

(** Upstream: a call in the size of a VLA type under [sizeof] aborts
    elaboration. *)
Definition sizeof_array_upstream (elem : Z) (vla has_call : bool) (n_value : Z) : option (Z * nat) :=
  if vla && has_call then None else Some (elem * n_value, if vla then 1%nat else 0%nat).

Theorem sizeof_vla_evaluates_once : forall elem n,
  sizeof_array elem true n = Some (elem * n, 1%nat) /\ sizeof_array elem false n = Some (elem * n, 0%nat).
Proof. split; reflexivity. Qed.

Theorem sizeof_vla_call_upstream_rejects : forall elem n,
  sizeof_array_upstream elem true true n = None.
Proof. intros; reflexivity. Qed.
