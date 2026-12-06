From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec IvalLattice IvalArith.
From MultidimVerified Require Import MultidimTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Abstract offsets of Multidim_core.                                        *)
(** Mirrors Frama-C 34.0~beta                                                 *)
(** [src/plugins/eva/domains/multidim/abstract_offset.ml]:                    *)
(** [append], [add_index], [is_singleton], [references], [of_var_address],    *)
(** [of_int_val] / [of_ival].                                                 *)
(**                                                                           *)
(** The types [aoffset], [pstep] and the concretization [gamma_off] are those *)
(** of [MultidimTypes.v].  Every function is executable and non-dependent.    *)
(** [None] models upstream's [`Top].                                          *)
(** ========================================================================= *)

(** ------------------------------------------------------------------------- *)
(** 1. Structural equality                                                    *)
(** ------------------------------------------------------------------------- *)

Lemma opt_z_eqb_sound : forall a b, opt_z_eqb a b = true -> a = b.
Proof.
  intros [a|] [b|]; simpl; intros H; try discriminate; [| reflexivity].
  apply Z.eqb_eq in H. subst. reflexivity.
Qed.

Lemma typ_eqb_sound : forall t1 t2, typ_eqb t1 t2 = true -> t1 = t2.
Proof.
  induction t1 as [|b1 s1|b1| |e1 IH l1|c1 s1 b1];
    intros [|b2 s2|b2| |e2 l2|c2 s2 b2]; simpl; intros H;
    try discriminate; try reflexivity.
  - apply andb_true_iff in H. destruct H as [H1 H2].
    apply Z.eqb_eq in H1. apply Bool.eqb_prop in H2. subst. reflexivity.
  - apply Z.eqb_eq in H. subst. reflexivity.
  - apply andb_true_iff in H. destruct H as [H1 H2].
    apply IH in H1. apply opt_z_eqb_sound in H2. subst. reflexivity.
  - rewrite !andb_true_iff in H. destruct H as [[H1 H2] H3].
    apply Z.eqb_eq in H1. apply Bool.eqb_prop in H2. apply opt_z_eqb_sound in H3.
    subst. reflexivity.
Qed.

(** [Eva_ast.Exp.equal] on the bounds of the model. *)
Definition mb_eqb (a b : mbound) : bool :=
  match a, b with
  | BConst x, BConst y => Z.eqb x y
  | BVar x c, BVar y d => Z.eqb x y && Z.eqb c d
  | _, _ => false
  end.

Lemma mb_eqb_sound : forall a b, mb_eqb a b = true -> a = b.
Proof.
  intros [x|x c] [y|y d]; simpl; intros H; try discriminate.
  - apply Z.eqb_eq in H. subst. reflexivity.
  - apply andb_true_iff in H. destruct H as [H1 H2].
    apply Z.eqb_eq in H1. apply Z.eqb_eq in H2. subst. reflexivity.
Qed.

(** [Abstract_offset.equal] (upstream: [compare] = 0). *)
Fixpoint ao_eqb (a b : aoffset) : bool :=
  match a, b with
  | ANoOffset t1, ANoOffset t2 => typ_eqb t1 t2
  | AIndex l1 u1 t1 s1, AIndex l2 u2 t2 s2 =>
    mb_eqb l1 l2 && mb_eqb u1 u2 && typ_eqb t1 t2 && ao_eqb s1 s2
  | AField c1 b1 f1 s1, AField c2 b2 f2 s2 =>
    Z.eqb c1 c2 && Bool.eqb b1 b2 && Z.eqb f1 f2 && ao_eqb s1 s2
  | _, _ => false
  end.

Theorem ao_eqb_sound : forall a b, ao_eqb a b = true -> a = b.
Proof.
  induction a as [t1|l1 u1 t1 s1 IH|c1 b1 f1 s1 IH];
    intros [t2|l2 u2 t2 s2|c2 b2 f2 s2]; simpl; intros H; try discriminate.
  - apply typ_eqb_sound in H. subst. reflexivity.
  - rewrite !andb_true_iff in H. destruct H as [[[H1 H2] H3] H4].
    apply mb_eqb_sound in H1. apply mb_eqb_sound in H2. apply typ_eqb_sound in H3.
    apply IH in H4. subst. reflexivity.
  - rewrite !andb_true_iff in H. destruct H as [[[H1 H2] H3] H4].
    apply Z.eqb_eq in H1. apply Bool.eqb_prop in H2. apply Z.eqb_eq in H3.
    apply IH in H4. subst. reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 2. [append]                                                               *)
(** ------------------------------------------------------------------------- *)

Fixpoint ao_append (o1 o2 : aoffset) : aoffset :=
  match o1 with
  | ANoOffset _ => o2
  | AField ci s fi sub => AField ci s fi (ao_append sub o2)
  | AIndex l u t sub => AIndex l u t (ao_append sub o2)
  end.

Theorem ao_append_sound : forall e o1 o2 p1 p2,
  gamma_off e o1 p1 -> gamma_off e o2 p2 -> gamma_off e (ao_append o1 o2) (p1 ++ p2).
Proof.
  induction o1 as [t|l u t sub IH|ci s fi sub IH]; intros o2 p1 p2 H1 H2; simpl in *.
  - subst p1. exact H2.
  - destruct p1 as [|[i|fj|fj] q]; try contradiction. simpl.
    destruct H1 as [Hi Hq]. split; [exact Hi | apply IH; assumption].
  - destruct p1 as [|[i|fj|fj] q]; try contradiction; simpl;
      destruct H1 as [Hs [Hf Hq]]; (split; [exact Hs | split; [exact Hf | apply IH; assumption]]).
Qed.

(** The converse: every path of [ao_append o1 o2] splits. *)
Theorem ao_append_complete : forall e o1 o2 p,
  gamma_off e (ao_append o1 o2) p ->
  exists p1 p2, p = p1 ++ p2 /\ gamma_off e o1 p1 /\ gamma_off e o2 p2.
Proof.
  induction o1 as [t|l u t sub IH|ci s fi sub IH]; intros o2 p H; simpl in *.
  - exists [], p. split; [reflexivity | split; [reflexivity | exact H]].
  - destruct p as [|[i|fj|fj] q]; try contradiction.
    destruct H as [Hi Hq]. destruct (IH _ _ Hq) as [p1 [p2 [-> [G1 G2]]]].
    exists (PIdx i :: p1), p2. split; [reflexivity | split; [split; assumption | exact G2]].
  - destruct p as [|[i|fj|fj] q]; try contradiction.
    + destruct H as [Hs [Hf Hq]]. destruct (IH _ _ Hq) as [p1 [p2 [-> [G1 G2]]]].
      exists (PFld fj :: p1), p2.
      split; [reflexivity | split; [split; [exact Hs | split; assumption] | exact G2]].
    + destruct H as [Hs [Hf Hq]]. destruct (IH _ _ Hq) as [p1 [p2 [-> [G1 G2]]]].
      exists (PUFld fj :: p1), p2.
      split; [reflexivity | split; [split; [exact Hs | split; assumption] | exact G2]].
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Bounds: addition and what an oracle proves about them                  *)
(** ------------------------------------------------------------------------- *)

(** [Eva_ast.Build.add] restricted to the bounds of the model: the sum of two
    [BVar] bounds is not a bound. *)
Definition mb_add (a b : mbound) : option mbound :=
  match a, b with
  | BConst x, BConst y => Some (BConst (x + y))
  | BVar v x, BConst y => Some (BVar v (x + y))
  | BConst x, BVar v y => Some (BVar v (x + y))
  | BVar _ _, BVar _ _ => None
  end.

Theorem mb_add_sound : forall e a b c,
  mb_add a b = Some c -> eval_bound e c = eval_bound e a + eval_bound e b.
Proof.
  intros e [x|v x] [y|w y] c; simpl; intros H; inversion H; subst; simpl; lia.
Qed.

(** The single value that the oracle gives to a bound, if any. *)
Definition mb_value (o : oracle) (b : mbound) : option Z :=
  match b with
  | BConst c => Some c
  | BVar x c =>
    match itv_singleton (o x) with
    | Some v => Some (v + c)
    | None => None
    end
  end.

Lemma mb_value_sound : forall o e b v,
  oracle_sound o e -> mb_value o b = Some v -> eval_bound e b = v.
Proof.
  intros o e [c|x c] v Hs; simpl.
  - intros H. inversion H. reflexivity.
  - destruct (itv_singleton (o x)) as [w|] eqn:E; intros H; inversion H.
    rewrite (itv_singleton_sound _ _ _ E (Hs x)). reflexivity.
Qed.

(** [Int_val.is_zero (oracle exp)]. *)
Definition mb_is_zero (o : oracle) (b : mbound) : bool :=
  match mb_value o b with
  | Some v => Z.eqb v 0
  | None => false
  end.

Lemma mb_is_zero_sound : forall o e b,
  oracle_sound o e -> mb_is_zero o b = true -> eval_bound e b = 0.
Proof.
  intros o e b Hs. unfold mb_is_zero.
  destruct (mb_value o b) as [v|] eqn:E; [| discriminate].
  intros H. apply Z.eqb_eq in H. subst v. eapply mb_value_sound; eassumption.
Qed.

(** [Int_val.is_zero (oracle (l - u))]: an interval oracle proves that a
    difference is zero exactly when both operands have the same single
    value. *)
Definition mb_same_value (o : oracle) (l u : mbound) : bool :=
  match mb_value o l, mb_value o u with
  | Some a, Some b => Z.eqb a b
  | _, _ => false
  end.

Lemma mb_single_sound : forall o e l u,
  oracle_sound o e -> mb_eqb l u || mb_same_value o l u = true ->
  eval_bound e l = eval_bound e u.
Proof.
  intros o e l u Hs H. apply orb_true_iff in H. destruct H as [H | H].
  - apply mb_eqb_sound in H. subst. reflexivity.
  - unfold mb_same_value in H.
    destruct (mb_value o l) as [a|] eqn:El; [| discriminate].
    destruct (mb_value o u) as [b|] eqn:Eu; [| discriminate].
    apply Z.eqb_eq in H. subst b.
    rewrite (mb_value_sound _ _ _ _ Hs El), (mb_value_sound _ _ _ _ Hs Eu). reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 4. [add_index]                                                            *)
(** ------------------------------------------------------------------------- *)

(** Adds [d] to both bounds of the innermost index whose rest is [ANoOffset].
    Without any such index, the offset is kept when the oracle proves that
    [d] is zero. *)
Fixpoint ao_add_index (o : oracle) (base : aoffset) (d : mbound) : option aoffset :=
  match base with
  | ANoOffset _ => if mb_is_zero o d then Some base else None
  | AField ci s fi sub =>
    match ao_add_index o sub d with
    | Some sub' => Some (AField ci s fi sub')
    | None => None
    end
  | AIndex l u t sub =>
    match sub with
    | ANoOffset _ =>
      match mb_add l d, mb_add u d with
      | Some l', Some u' => Some (AIndex l' u' t sub)
      | _, _ => None
      end
    | _ =>
      match ao_add_index o sub d with
      | Some sub' => Some (AIndex l u t sub')
      | None => None
      end
    end
  end.

(** The path where [delta] is added to the array index of the step that
    [ao_add_index] changes in an offset of the shape [base].  A path that
    has no such step is unchanged. *)
Fixpoint path_add_index (base : aoffset) (delta : Z) (p : list pstep) : list pstep :=
  match base with
  | ANoOffset _ => p
  | AField _ _ _ sub =>
    match p with
    | s :: q => s :: path_add_index sub delta q
    | [] => []
    end
  | AIndex _ _ _ sub =>
    match sub with
    | ANoOffset _ =>
      match p with
      | PIdx i :: q => PIdx (i + delta) :: q
      | _ => p
      end
    | _ =>
      match p with
      | s :: q => s :: path_add_index sub delta q
      | [] => []
      end
    end
  end.

Lemma ao_add_index_cases : forall o l u t sub d,
  (exists t', sub = ANoOffset t') \/
  (ao_add_index o (AIndex l u t sub) d =
     match ao_add_index o sub d with
     | Some s' => Some (AIndex l u t s')
     | None => None
     end /\
   forall delta s q,
     path_add_index (AIndex l u t sub) delta (s :: q) = s :: path_add_index sub delta q).
Proof.
  intros o l u t sub d. destruct sub as [t'|l2 u2 t2 sub2|ci2 s2 fi2 sub2].
  - left. exists t'. reflexivity.
  - right. split; [reflexivity | intros; reflexivity].
  - right. split; [reflexivity | intros; reflexivity].
Qed.

(** Every path of the base offset, moved by the value of [d], is a path of
    the result.  When the offset has no index to move, the oracle has proved
    that [d] is zero and the path is unchanged. *)
Theorem ao_add_index_sound : forall o e base d o' p,
  ao_add_index o base d = Some o' ->
  oracle_sound o e ->
  gamma_off e base p ->
  gamma_off e o' (path_add_index base (eval_bound e d) p).
Proof.
  intros o e. induction base as [t|l u t sub IH|ci s fi sub IH]; intros d o' p H Hs Hg.
  - simpl in H. destruct (mb_is_zero o d); [| discriminate].
    inversion H; subst o'. simpl. exact Hg.
  - destruct (ao_add_index_cases o l u t sub d) as [[t' ->] | [E1 E2]].
    + simpl in H. destruct (mb_add l d) as [l'|] eqn:El; [| discriminate].
      destruct (mb_add u d) as [u'|] eqn:Eu; [| discriminate].
      inversion H; subst o'; clear H.
      destruct p as [|[i|fj|fj] q]; simpl in Hg; try contradiction.
      destruct Hg as [Hi Hq]. simpl.
      rewrite (mb_add_sound e _ _ _ El), (mb_add_sound e _ _ _ Eu).
      split; [lia | exact Hq].
    + rewrite E1 in H. destruct (ao_add_index o sub d) as [s'|] eqn:Es; [| discriminate].
      inversion H; subst o'; clear H.
      destruct p as [|[i|fj|fj] q]; simpl in Hg; try contradiction.
      destruct Hg as [Hi Hq]. rewrite E2. simpl.
      split; [exact Hi | eapply IH; eassumption].
  - simpl in H. destruct (ao_add_index o sub d) as [s'|] eqn:Es; [| discriminate].
    inversion H; subst o'; clear H.
    destruct p as [|[i|fj|fj] q]; simpl in Hg; try contradiction; simpl;
      destruct Hg as [Ha [Hb Hq]];
      (split; [exact Ha | split; [exact Hb | eapply IH; eassumption]]).
Qed.

(** The converse: the result has no other path. *)
Theorem ao_add_index_complete : forall o e base d o' p',
  ao_add_index o base d = Some o' ->
  oracle_sound o e ->
  gamma_off e o' p' ->
  exists p, gamma_off e base p /\ p' = path_add_index base (eval_bound e d) p.
Proof.
  intros o e. induction base as [t|l u t sub IH|ci s fi sub IH]; intros d o' p' H Hs Hg.
  - simpl in H. destruct (mb_is_zero o d); [| discriminate].
    inversion H; subst o'. exists p'. split; [exact Hg | reflexivity].
  - destruct (ao_add_index_cases o l u t sub d) as [[t' ->] | [E1 E2]].
    + simpl in H. destruct (mb_add l d) as [l'|] eqn:El; [| discriminate].
      destruct (mb_add u d) as [u'|] eqn:Eu; [| discriminate].
      inversion H; subst o'; clear H.
      destruct p' as [|[j|fj|fj] q]; simpl in Hg; try contradiction.
      destruct Hg as [Hj Hq].
      rewrite (mb_add_sound e _ _ _ El), (mb_add_sound e _ _ _ Eu) in Hj.
      exists (PIdx (j - eval_bound e d) :: q). split.
      * simpl. split; [lia | exact Hq].
      * simpl. replace (j - eval_bound e d + eval_bound e d) with j by lia. reflexivity.
    + rewrite E1 in H. destruct (ao_add_index o sub d) as [s'|] eqn:Es; [| discriminate].
      inversion H; subst o'; clear H.
      destruct p' as [|[j|fj|fj] q']; simpl in Hg; try contradiction.
      destruct Hg as [Hj Hq]. destruct (IH _ _ _ Es Hs Hq) as [q [G ->]].
      exists (PIdx j :: q). rewrite E2. split; [| reflexivity].
      simpl. split; assumption.
  - simpl in H. destruct (ao_add_index o sub d) as [s'|] eqn:Es; [| discriminate].
    inversion H; subst o'; clear H.
    destruct p' as [|[j|fj|fj] q']; simpl in Hg; try contradiction.
    + destruct Hg as [Ha [Hb Hq]]. destruct (IH _ _ _ Es Hs Hq) as [q [G ->]].
      exists (PFld fj :: q). split; [| reflexivity].
      simpl. split; [exact Ha | split; assumption].
    + destruct Hg as [Ha [Hb Hq]]. destruct (IH _ _ _ Es Hs Hq) as [q [G ->]].
      exists (PUFld fj :: q). split; [| reflexivity].
      simpl. split; [exact Ha | split; assumption].
Qed.

(** ------------------------------------------------------------------------- *)
(** 5. [is_singleton]                                                         *)
(** ------------------------------------------------------------------------- *)

Fixpoint ao_is_singleton (o : oracle) (off : aoffset) : bool :=
  match off with
  | ANoOffset _ => true
  | AField _ _ _ sub => ao_is_singleton o sub
  | AIndex l u _ sub => (mb_eqb l u || mb_same_value o l u) && ao_is_singleton o sub
  end.

Theorem ao_is_singleton_sound : forall o e off p1 p2,
  ao_is_singleton o off = true ->
  oracle_sound o e ->
  gamma_off e off p1 -> gamma_off e off p2 -> p1 = p2.
Proof.
  intros o e. induction off as [t|l u t sub IH|ci s fi sub IH];
    intros p1 p2 H Hs H1 H2; simpl in *.
  - subst. reflexivity.
  - apply andb_true_iff in H. destruct H as [Hlu Hsub].
    pose proof (mb_single_sound o e l u Hs Hlu) as Heq.
    destruct p1 as [|[i|fi1|fi1] q1]; try contradiction.
    destruct p2 as [|[j|fi2|fi2] q2]; try contradiction.
    destruct H1 as [Hi G1]. destruct H2 as [Hj G2].
    rewrite (IH q1 q2 Hsub Hs G1 G2). replace j with i by lia. reflexivity.
  - destruct p1 as [|[i|fi1|fi1] q1]; try contradiction;
      destruct p2 as [|[j|fi2|fi2] q2]; try contradiction;
      destruct H1 as [Ha1 [Hb1 G1]]; destruct H2 as [Ha2 [Hb2 G2]];
      try congruence;
      rewrite (IH q1 q2 H Hs G1 G2); subst; reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 6. [references]                                                           *)
(** ------------------------------------------------------------------------- *)

Definition mb_vars (b : mbound) : list var_id :=
  match b with
  | BConst _ => []
  | BVar x _ => [x]
  end.

Fixpoint ao_references (off : aoffset) : list var_id :=
  match off with
  | ANoOffset _ => []
  | AField _ _ _ sub => ao_references sub
  | AIndex l u _ sub => mb_vars l ++ mb_vars u ++ ao_references sub
  end.

Lemma eval_bound_agree : forall (e e' : env) b,
  (forall x, In x (mb_vars b) -> e x = e' x) -> eval_bound e b = eval_bound e' b.
Proof.
  intros e e' [c|x c] H; simpl; [reflexivity |].
  rewrite (H x); [reflexivity | left; reflexivity].
Qed.

Theorem ao_references_sound : forall (e e' : env) off p,
  (forall x, In x (ao_references off) -> e x = e' x) ->
  (gamma_off e off p <-> gamma_off e' off p).
Proof.
  intros e e'. induction off as [t|l u t sub IH|ci s fi sub IH]; intros p H; simpl in *.
  - tauto.
  - assert (Hl : eval_bound e l = eval_bound e' l).
    { apply eval_bound_agree. intros x Hx. apply H. apply in_or_app. left. exact Hx. }
    assert (Hu : eval_bound e u = eval_bound e' u).
    { apply eval_bound_agree. intros x Hx. apply H.
      apply in_or_app. right. apply in_or_app. left. exact Hx. }
    assert (Hsub : forall q, gamma_off e sub q <-> gamma_off e' sub q).
    { intros q. apply IH. intros x Hx. apply H.
      apply in_or_app. right. apply in_or_app. right. exact Hx. }
    destruct p as [|[i|fj|fj] q]; try tauto.
    rewrite Hl, Hu. pose proof (Hsub q). tauto.
  - destruct p as [|[i|fj|fj] q]; try tauto; pose proof (IH q H); tauto.
Qed.

(** ------------------------------------------------------------------------- *)
(** 7. [of_var_address]                                                       *)
(** ------------------------------------------------------------------------- *)

Definition ao_of_var_address : mtyp -> aoffset := ANoOffset.

Theorem ao_of_var_address_sound : forall e t, gamma_off e (ao_of_var_address t) [].
Proof. intros e t. reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** 8. Layout model                                                           *)
(** ------------------------------------------------------------------------- *)

(** What upstream reads in a [Cil_types.fieldinfo]: the type, the result of
    [Cil.fieldBitsOffset] (offset and width in bits; the width of a bit-field
    is its declared width) and the volatile qualifier of the type. *)
Record field_info : Type := mk_field_info {
  fd_id : field_id;
  fd_typ : mtyp;
  fd_off : Z;
  fd_width : Z;
  fd_volatile : bool
}.

(** A [Cil_types.compinfo]: [cstruct] and [cfields]. *)
Record comp_info : Type := mk_comp_info {
  cmp_id : comp_id;
  cmp_struct : bool;
  cmp_fields : list field_info
}.

(** The composites of the program; the first binding of an identifier wins. *)
Definition comp_env : Type := list comp_info.

Fixpoint comp_find (ce : comp_env) (ci : comp_id) : option comp_info :=
  match ce with
  | [] => None
  | c :: q => if Z.eqb (cmp_id c) ci then Some c else comp_find q ci
  end.

Fixpoint field_find (l : list field_info) (fi : field_id) : option field_info :=
  match l with
  | [] => None
  | fd :: q => if Z.eqb (fd_id fd) fi then Some fd else field_find q fi
  end.

(** The fields of composite [ci], when it is a struct ([is_struct = true]) or
    a union ([is_struct = false]) as asked. *)
Definition comp_fields (ce : comp_env) (ci : comp_id) (is_struct : bool) :
    option (list field_info) :=
  match comp_find ce ci with
  | Some c => if Bool.eqb (cmp_struct c) is_struct then Some (cmp_fields c) else None
  | None => None
  end.

Definition comp_field (ce : comp_env) (ci : comp_id) (is_struct : bool) (fi : field_id) :
    option field_info :=
  match comp_fields ce ci is_struct with
  | Some fl => field_find fl fi
  | None => None
  end.

(** The offset in bits of the cell that a concrete path reaches inside an
    object of type [t]: index times element size, plus field offsets.  [None]
    when the path does not fit the type or a size is unknown. *)
Fixpoint path_bit_offset (ce : comp_env) (t : mtyp) (p : list pstep) : option Z :=
  match p with
  | [] => Some 0
  | PIdx i :: q =>
    match t with
    | TArr elem _ =>
      match typ_size elem, path_bit_offset ce elem q with
      | Some s, Some o => Some (i * s + o)
      | _, _ => None
      end
    | _ => None
    end
  | PFld fi :: q =>
    match t with
    | TComp ci _ _ =>
      match comp_field ce ci true fi with
      | Some fd =>
        match path_bit_offset ce (fd_typ fd) q with
        | Some o => Some (fd_off fd + o)
        | None => None
        end
      | None => None
      end
    | _ => None
    end
  | PUFld fi :: q =>
    match t with
    | TComp ci _ _ =>
      match comp_field ce ci false fi with
      | Some fd =>
        match path_bit_offset ce (fd_typ fd) q with
        | Some o => Some (fd_off fd + o)
        | None => None
        end
      | None => None
      end
    | _ => None
    end
  end.

(** ------------------------------------------------------------------------- *)
(** 9. Splitting a set of bit offsets by an element size                      *)
(** ------------------------------------------------------------------------- *)

(** A set of offsets is kept as two bounds and a congruence:
    [lo <= z <= hi] and [z mod m = r].

    [rng_split s lo hi r m] is [Int_val.scale_div ~pos:true s] (the indices,
    [rs_qlo .. rs_qhi]) and [Int_val.scale_rem ~pos:true s] (the offsets
    inside one element, [rs_lo .. rs_hi] with congruence [rs_rem] modulo
    [rs_mod]) for a positive size [s].

    Precision: the congruence of the indices is dropped (upstream drops it
    too when it builds the two bounds of the [Index]).  The remainder keeps
    the congruence modulo [gcd m s].  When the two ends are in the same
    element its bounds are the remainders of the ends; otherwise they are the
    least and the greatest value of [0 .. s - 1] in the congruence class.  In
    particular, when [s] divides [m] the remainder is a single value. *)
Record rsplit : Type := mk_rsplit {
  rs_qlo : Z;
  rs_qhi : Z;
  rs_lo : Z;
  rs_hi : Z;
  rs_rem : Z;
  rs_mod : Z
}.

Definition rng_split (s lo hi r m : Z) : rsplit :=
  let g := Z.gcd m s in
  let r' := Z.modulo r g in
  let qlo := Z.div lo s in
  let qhi := Z.div hi s in
  if Z.eqb qlo qhi
  then mk_rsplit qlo qhi (Z.modulo lo s) (Z.modulo hi s) r' g
  else mk_rsplit qlo qhi r' (s - g + r') r' g.

Lemma cong_bounds : forall x g k r',
  0 < g -> 0 <= x < k * g -> Z.modulo x g = r' -> r' <= x <= k * g - g + r'.
Proof.
  intros x g k r' Hg Hx Hr.
  pose proof (Z.div_mod x g ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound x g Hg) as Hb.
  assert (Hq0 : 0 <= x / g) by (apply Z.div_pos; lia).
  assert (Hqk : x / g < k) by nia.
  nia.
Qed.

Lemma rng_split_sound : forall s lo hi r m z,
  0 < s -> 0 < m -> lo <= z <= hi -> Z.modulo z m = r ->
  rs_qlo (rng_split s lo hi r m) <= z / s <= rs_qhi (rng_split s lo hi r m) /\
  rs_lo (rng_split s lo hi r m) <= Z.modulo z s <= rs_hi (rng_split s lo hi r m) /\
  Z.modulo (Z.modulo z s) (rs_mod (rng_split s lo hi r m)) = rs_rem (rng_split s lo hi r m) /\
  0 < rs_mod (rng_split s lo hi r m).
Proof.
  intros s lo hi r m z Hs Hm Hz Hr. unfold rng_split.
  assert (Hg : 0 < Z.gcd m s) by (apply IvalSpec.gcd_pos_l; exact Hm).
  assert (Hq1 : lo / s <= z / s) by (apply Z.div_le_mono; lia).
  assert (Hq2 : z / s <= hi / s) by (apply Z.div_le_mono; lia).
  assert (Hmod : Z.modulo (Z.modulo z s) (Z.gcd m s) = Z.modulo r (Z.gcd m s)).
  { rewrite (IvalSpec.mod_of_mod_divide z s (Z.gcd m s) Hs Hg (Z.gcd_divide_r m s)).
    rewrite <- Hr. symmetry.
    apply (IvalSpec.mod_of_mod_divide z m (Z.gcd m s) Hm Hg (Z.gcd_divide_l m s)). }
  pose proof (Z.mod_pos_bound z s Hs) as Hzs.
  destruct (Z.eqb (lo / s) (hi / s)) eqn:E; simpl.
  - apply Z.eqb_eq in E.
    assert (Hzq : z / s = lo / s) by lia.
    pose proof (Z.div_mod z s ltac:(lia)) as Dz.
    pose proof (Z.div_mod lo s ltac:(lia)) as Dl.
    pose proof (Z.div_mod hi s ltac:(lia)) as Dh.
    rewrite Hzq in Dz. rewrite <- E in Dh.
    repeat split; try lia; exact Hmod.
  - destruct (Z.gcd_divide_r m s) as [k Hk].
    assert (Hx : 0 <= Z.modulo z s < k * Z.gcd m s) by lia.
    pose proof (cong_bounds _ _ _ _ Hg Hx Hmod) as Hcb.
    repeat split; try lia; exact Hmod.
Qed.

(** [assert_valid_index]: the array has a known positive length and the
    indices are inside. *)
Definition array_index_valid (len : option Z) (qlo qhi : Z) : bool :=
  match len with
  | Some n => Z.ltb 0 n && Z.leb 0 qlo && Z.leb qhi (n - 1)
  | None => false
  end.

(** Upstream [find_field]: a field of positive width matches when its bits
    contain all the offsets; a field of width zero matches its own offset
    only. *)
Definition field_matches (lo hi : Z) (fd : field_info) : bool :=
  if Z.eqb (fd_width fd) 0
  then Z.eqb lo (fd_off fd) && Z.eqb hi (fd_off fd)
  else Z.leb (fd_off fd) lo && Z.leb hi (fd_off fd + fd_width fd - 1).

Fixpoint field_search (lo hi : Z) (l : list field_info) : option field_info :=
  match l with
  | [] => None
  | fd :: q => if field_matches lo hi fd then Some fd else field_search lo hi q
  end.

(** ------------------------------------------------------------------------- *)
(** 10. [of_int_val] and [of_ival]                                            *)
(** ------------------------------------------------------------------------- *)

(** [of_int_val] on the offsets [lo <= z <= hi], [z mod m = r].  The
    recursion follows the type through the composite environment, so it is
    bounded by [fuel]; [None] when the fuel runs out.

    - Offset zero and equal types: [ANoOffset typ].  Upstream tests
      [Bit_utils.type_compatible base_typ typ]; the model uses [typ_eqb]
      (strict equality), which accepts fewer pairs.
    - Array: split by the element size, check the indices against the length,
      recurse on the remainder.  Elements of size zero: as upstream, offset
      zero designates every valid index.  Elements of unknown size
      ([Cil.SizeOfError]): [None] (upstream answers index 0 for offset zero).
    - Struct: the first field that matches, shifted.  The field is looked up
      again by its identifier, which is what [path_bit_offset] does; both
      lookups agree when the identifiers of the fields are distinct.
    - Union, scalar: [None]. *)
Fixpoint ao_of_rng (fuel : nat) (ce : comp_env) (base_typ typ : mtyp) (lo hi r m : Z) :
    option aoffset :=
  match fuel with
  | O => None
  | S fuel' =>
    if Z.eqb lo 0 && Z.eqb hi 0 && typ_eqb base_typ typ then Some (ANoOffset typ)
    else
      match base_typ with
      | TArr elem len =>
        match typ_size elem with
        | None => None
        | Some s =>
          if Z.eqb s 0 then
            if Z.eqb lo 0 && Z.eqb hi 0 then
              match len with
              | Some n =>
                if Z.ltb 0 n then
                  match ao_of_rng fuel' ce elem typ lo hi r m with
                  | Some sub => Some (AIndex (BConst 0) (BConst (n - 1)) elem sub)
                  | None => None
                  end
                else None
              | None => None
              end
            else None
          else if Z.ltb 0 s then
            if array_index_valid len (rs_qlo (rng_split s lo hi r m))
                 (rs_qhi (rng_split s lo hi r m)) then
              match ao_of_rng fuel' ce elem typ
                      (rs_lo (rng_split s lo hi r m)) (rs_hi (rng_split s lo hi r m))
                      (rs_rem (rng_split s lo hi r m)) (rs_mod (rng_split s lo hi r m)) with
              | Some sub =>
                Some (AIndex (BConst (rs_qlo (rng_split s lo hi r m)))
                        (BConst (rs_qhi (rng_split s lo hi r m))) elem sub)
              | None => None
              end
            else None
          else None
        end
      | TComp ci is_struct _ =>
        if is_struct then
          match comp_fields ce ci true with
          | Some fl =>
            match field_search lo hi fl with
            | Some fd0 =>
              if fd_volatile fd0 then None
              else
                match field_find fl (fd_id fd0) with
                | Some fd =>
                  if fd_volatile fd then None
                  else
                    match ao_of_rng fuel' ce (fd_typ fd) typ
                            (lo - fd_off fd) (hi - fd_off fd)
                            (Z.modulo (r - fd_off fd) m) m with
                    | Some sub => Some (AField ci true (fd_id fd0) sub)
                    | None => None
                    end
                | None => None
                end
            | None => None
            end
          | None => None
          end
        else None
      | _ => None
      end
  end.

Lemma ao_of_rng_sound : forall fuel ce typ e base_typ lo hi r m off z,
  0 < m ->
  ao_of_rng fuel ce base_typ typ lo hi r m = Some off ->
  lo <= z <= hi -> Z.modulo z m = r ->
  exists p, gamma_off e off p /\ path_bit_offset ce base_typ p = Some z.
Proof.
  induction fuel as [|fuel IH]; intros ce typ e base lo hi r m off z Hm H Hz Hr;
    [discriminate |].
  simpl in H.
  destruct (Z.eqb lo 0 && Z.eqb hi 0 && typ_eqb base typ) eqn:E0.
  { inversion H; subst off. rewrite !andb_true_iff in E0. destruct E0 as [[A B] C].
    apply Z.eqb_eq in A. apply Z.eqb_eq in B.
    exists []. split; [reflexivity |]. simpl. f_equal. lia. }
  clear E0. destruct base as [|b s|b| |elem len|ci st bits]; try discriminate.
  - destruct (typ_size elem) as [s|] eqn:Es; [| discriminate].
    destruct (Z.eqb s 0) eqn:Ez.
    + apply Z.eqb_eq in Ez. subst s.
      destruct (Z.eqb lo 0 && Z.eqb hi 0) eqn:E1; [| discriminate].
      destruct len as [n|]; [| discriminate].
      destruct (Z.ltb 0 n) eqn:En; [| discriminate].
      destruct (ao_of_rng fuel ce elem typ lo hi r m) as [sub|] eqn:Er; [| discriminate].
      inversion H; subst off; clear H.
      destruct (IH ce typ e elem lo hi r m sub z Hm Er Hz Hr) as [p [G P]].
      apply Z.ltb_lt in En.
      exists (PIdx 0 :: p). split.
      * simpl. split; [lia | exact G].
      * simpl. rewrite Es, P. f_equal.
    + destruct (Z.ltb 0 s) eqn:Ep; [| discriminate]. apply Z.ltb_lt in Ep.
      destruct (rng_split_sound s lo hi r m z Ep Hm Hz Hr) as [Q [R [M G]]].
      destruct (array_index_valid len (rs_qlo (rng_split s lo hi r m))
                  (rs_qhi (rng_split s lo hi r m))); [| discriminate].
      destruct (ao_of_rng fuel ce elem typ
                  (rs_lo (rng_split s lo hi r m)) (rs_hi (rng_split s lo hi r m))
                  (rs_rem (rng_split s lo hi r m)) (rs_mod (rng_split s lo hi r m)))
        as [sub|] eqn:Er; [| discriminate].
      inversion H; subst off; clear H.
      destruct (IH ce typ e elem _ _ _ _ sub (Z.modulo z s) G Er R M) as [p [Gp P]].
      exists (PIdx (z / s) :: p). split.
      * simpl. split; [exact Q | exact Gp].
      * simpl. rewrite Es, P. f_equal.
        pose proof (Z.div_mod z s ltac:(lia)) as D. lia.
  - destruct st; [| discriminate].
    destruct (comp_fields ce ci true) as [fl|] eqn:Ef; [| discriminate].
    destruct (field_search lo hi fl) as [fd0|]; [| discriminate].
    destruct (fd_volatile fd0); [discriminate |].
    destruct (field_find fl (fd_id fd0)) as [fd|] eqn:Eff; [| discriminate].
    destruct (fd_volatile fd); [discriminate |].
    destruct (ao_of_rng fuel ce (fd_typ fd) typ (lo - fd_off fd) (hi - fd_off fd)
                (Z.modulo (r - fd_off fd) m) m) as [sub|] eqn:Er; [| discriminate].
    inversion H; subst off; clear H.
    assert (Hmod : Z.modulo (z - fd_off fd) m = Z.modulo (r - fd_off fd) m).
    { rewrite <- Hr. symmetry. apply Zminus_mod_idemp_l. }
    assert (Hz' : lo - fd_off fd <= z - fd_off fd <= hi - fd_off fd) by lia.
    destruct (IH ce typ e (fd_typ fd) _ _ _ _ sub (z - fd_off fd) Hm Er Hz' Hmod)
      as [p [Gp P]].
    exists (PFld (fd_id fd0) :: p). split.
    + simpl. split; [reflexivity | split; [reflexivity | exact Gp]].
    + simpl. unfold comp_field. rewrite Ef, Eff, P. f_equal. lia.
Qed.

(** Enough fuel for every environment without a composite that contains
    itself: one step for each array and each leaf of the type, and for each
    composite one step more than the deepest of its fields. *)
Fixpoint typ_depth (t : mtyp) : nat :=
  match t with
  | TArr elem _ => S (typ_depth elem)
  | _ => 1%nat
  end.

Definition fields_depth (l : list field_info) : nat :=
  fold_right (fun fd acc => Nat.max (typ_depth (fd_typ fd)) acc) 0%nat l.

Definition ce_fuel (ce : comp_env) : nat :=
  fold_right (fun c acc => S (fields_depth (cmp_fields c) + acc)) 0%nat ce.

Definition ao_of_ival_fuel (ce : comp_env) (base_typ : mtyp) : nat :=
  S (typ_depth base_typ + ce_fuel ce).

(** [of_ival] / [of_int_val]: the offsets in bits [iv], inside an object of
    type [base_typ], read at type [typ].  An interval without a finite
    minimum and maximum gives [None], as upstream (no index range and no
    field can contain it). *)
Definition ao_of_ival (ce : comp_env) (base_typ typ : mtyp) (iv : IvalSpec.itv) :
    option aoffset :=
  match IvalSpec.min iv, IvalSpec.max iv with
  | Some lo, Some hi =>
    if Z.ltb 0 (IvalSpec.modu iv)
    then ao_of_rng (ao_of_ival_fuel ce base_typ) ce base_typ typ lo hi
           (IvalSpec.rem iv) (IvalSpec.modu iv)
    else None
  | _, _ => None
  end.

(** Every offset of the interval is the bit offset of a path of the abstract
    offset.  The bounds built are constants, hence any environment. *)
Theorem ao_of_ival_sound : forall ce base_typ typ iv off z (e : env),
  ao_of_ival ce base_typ typ iv = Some off ->
  IvalSpec.gamma iv z ->
  exists p, gamma_off e off p /\ path_bit_offset ce base_typ p = Some z.
Proof.
  intros ce base_typ typ [mn mx r m] off z e. unfold ao_of_ival, IvalSpec.gamma.
  cbn [IvalSpec.min IvalSpec.max IvalSpec.modu IvalSpec.rem].
  destruct mn as [lo|]; [| discriminate]. destruct mx as [hi|]; [| discriminate].
  destruct (Z.ltb 0 m) eqn:Em; [| discriminate]. apply Z.ltb_lt in Em.
  intros H [A [B C]].
  eapply ao_of_rng_sound; [exact Em | exact H | split; [exact A | exact B] | exact C].
Qed.

(** The offsets built by [ao_of_ival] have constant bounds only. *)
Lemma ao_of_rng_closed : forall fuel ce typ base_typ lo hi r m off,
  ao_of_rng fuel ce base_typ typ lo hi r m = Some off -> ao_references off = [].
Proof.
  induction fuel as [|fuel IH]; intros ce typ base lo hi r m off H; [discriminate |].
  simpl in H.
  destruct (Z.eqb lo 0 && Z.eqb hi 0 && typ_eqb base typ).
  { inversion H. reflexivity. }
  destruct base as [|b s|b| |elem len|ci st bits]; try discriminate.
  - destruct (typ_size elem) as [s|]; [| discriminate].
    destruct (Z.eqb s 0).
    + destruct (Z.eqb lo 0 && Z.eqb hi 0); [| discriminate].
      destruct len as [n|]; [| discriminate].
      destruct (Z.ltb 0 n); [| discriminate].
      destruct (ao_of_rng fuel ce elem typ lo hi r m) as [sub|] eqn:Er; [| discriminate].
      inversion H. simpl. eapply IH. exact Er.
    + destruct (Z.ltb 0 s); [| discriminate].
      destruct (array_index_valid len (rs_qlo (rng_split s lo hi r m))
                  (rs_qhi (rng_split s lo hi r m))); [| discriminate].
      destruct (ao_of_rng fuel ce elem typ
                  (rs_lo (rng_split s lo hi r m)) (rs_hi (rng_split s lo hi r m))
                  (rs_rem (rng_split s lo hi r m)) (rs_mod (rng_split s lo hi r m)))
        as [sub|] eqn:Er; [| discriminate].
      inversion H. simpl. eapply IH. exact Er.
  - destruct st; [| discriminate].
    destruct (comp_fields ce ci true) as [fl|]; [| discriminate].
    destruct (field_search lo hi fl) as [fd0|]; [| discriminate].
    destruct (fd_volatile fd0); [discriminate |].
    destruct (field_find fl (fd_id fd0)) as [fd|]; [| discriminate].
    destruct (fd_volatile fd); [discriminate |].
    destruct (ao_of_rng fuel ce (fd_typ fd) typ (lo - fd_off fd) (hi - fd_off fd)
                (Z.modulo (r - fd_off fd) m) m) as [sub|] eqn:Er; [| discriminate].
    inversion H. simpl. eapply IH. exact Er.
Qed.

Theorem ao_of_ival_closed : forall ce base_typ typ iv off,
  ao_of_ival ce base_typ typ iv = Some off -> ao_references off = [].
Proof.
  intros ce base_typ typ iv off. unfold ao_of_ival.
  destruct (IvalSpec.min iv); [| discriminate]. destruct (IvalSpec.max iv); [| discriminate].
  destruct (Z.ltb 0 (IvalSpec.modu iv)); [| discriminate].
  apply ao_of_rng_closed.
Qed.

(** ------------------------------------------------------------------------- *)
(** 11. Non-vacuity: the functions do answer                                  *)
(** ------------------------------------------------------------------------- *)

Definition ex_int : mtyp := TInt 32 true.

(** [int a[4][8]], every multiple of 32 bits: all the cells. *)
Example ex_of_ival_matrix :
  ao_of_ival [] (TArr (TArr ex_int (Some 8)) (Some 4)) ex_int
    (IvalSpec.mk_itv (Some 0) (Some 992) 0 32)
  = Some (AIndex (BConst 0) (BConst 3) (TArr ex_int (Some 8))
            (AIndex (BConst 0) (BConst 7) ex_int (ANoOffset ex_int))).
Proof. vm_compute. reflexivity. Qed.

(** The same without the congruence: the remainder is not a cell start. *)
Example ex_of_ival_matrix_unaligned :
  ao_of_ival [] (TArr (TArr ex_int (Some 8)) (Some 4)) ex_int
    (IvalSpec.mk_itv (Some 0) (Some 992) 0 1)
  = None.
Proof. vm_compute. reflexivity. Qed.

(** [struct T { char c; int v[3]; }] and
    [struct S { int x; struct T t[2]; }]: the offset of [s.t[1].v[2]]. *)
Definition ex_ce : comp_env :=
  [ mk_comp_info 1 true
      [ mk_field_info 10 (TInt 8 true) 0 8 false;
        mk_field_info 11 (TArr ex_int (Some 3)) 32 96 false ];
    mk_comp_info 2 true
      [ mk_field_info 20 ex_int 0 32 false;
        mk_field_info 21 (TArr (TComp 1 true (Some 128)) (Some 2)) 32 256 false ] ].

Example ex_of_ival_nested :
  ao_of_ival ex_ce (TComp 2 true (Some 288)) ex_int (IvalSpec.inject_singleton 256)
  = Some (AField 2 true 21
            (AIndex (BConst 1) (BConst 1) (TComp 1 true (Some 128))
               (AField 1 true 11
                  (AIndex (BConst 2) (BConst 2) ex_int (ANoOffset ex_int))))).
Proof. vm_compute. reflexivity. Qed.

Example ex_path_bit_offset_nested :
  path_bit_offset ex_ce (TComp 2 true (Some 288)) [PFld 21; PIdx 1; PFld 11; PIdx 2]
  = Some 256.
Proof. vm_compute. reflexivity. Qed.

(** [s.t[0..1].c]: a range of struct cells, first field. *)
Example ex_of_ival_field_range :
  ao_of_ival ex_ce (TComp 2 true (Some 288)) (TInt 8 true)
    (IvalSpec.mk_itv (Some 32) (Some 160) 32 128)
  = Some (AField 2 true 21
            (AIndex (BConst 0) (BConst 1) (TComp 1 true (Some 128))
               (AField 1 true 10 (ANoOffset (TInt 8 true))))).
Proof. vm_compute. reflexivity. Qed.

Example ex_add_index_var :
  ao_add_index (fun _ => IvalSpec.top)
    (AField 2 true 21 (AIndex (BVar 7 0) (BVar 7 1) ex_int (ANoOffset ex_int))) (BConst 3)
  = Some (AField 2 true 21 (AIndex (BVar 7 3) (BVar 7 4) ex_int (ANoOffset ex_int))).
Proof. vm_compute. reflexivity. Qed.

Example ex_add_index_no_array :
  ao_add_index (fun _ => IvalSpec.inject_singleton 0) (ANoOffset ex_int) (BVar 7 0)
  = Some (ANoOffset ex_int).
Proof. vm_compute. reflexivity. Qed.

Example ex_is_singleton_two_vars :
  ao_is_singleton (fun x => IvalSpec.inject_singleton (if Z.eqb x 1 then 5 else 4))
    (AIndex (BVar 1 0) (BVar 2 1) ex_int (ANoOffset ex_int))
  = true.
Proof. vm_compute. reflexivity. Qed.

Example ex_is_singleton_same_bound :
  ao_is_singleton (fun _ => IvalSpec.top)
    (AIndex (BVar 1 0) (BVar 1 0) ex_int (ANoOffset ex_int))
  = true.
Proof. vm_compute. reflexivity. Qed.
