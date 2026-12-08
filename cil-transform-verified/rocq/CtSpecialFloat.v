(** * CtSpecialFloat: special-float contract rewriting

    Model of [src/kernel/services/ast_transformations/contract_special_float.ml]
    (active by default, [-warn-special-float non-finite]). A contract
    has default [requires] / [assigns] and behaviors with [assumes],
    [requires], [assigns]; a behavior is *special* when one of its
    ensures states that the result is NaN or infinite. Under the
    warning, calls that would produce a special value are forbidden, so
    the rewritten contract must
    - only accept calls accepted by the original contract (ACSL: every
      behavior whose [assumes] holds has its [requires] satisfied),
      and none for which a special behavior applies;
    - allow at most the writes the original contract allows.
    [sf_fixed] removes the special behaviors and adds
    [requires !assumes_d] for each of them ([sf_fixed_sound]).
    [sf_upstream] adds [requires !req_d || !assumes_d]
    ([contract_special_float.ml:42-49,93-102], #248), and, when a
    single complete and disjoint behavior [b] remains, merges it into
    the default behavior by *replacing* the default [assigns] with
    [b]'s when [b] has an [assigns] clause
    ([contract_special_float.ml:80-88], #249; a [WritesAny] [b] keeps
    the default clause, lines 82-83).

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilTransformVerified Require Import CtTypes.
Import ListNotations.
Open Scope Z_scope.

Record bhv : Type := mkB {
  b_assumes : Z -> bool;
  b_requires : list (Z -> bool);
  b_special : bool;
  b_assigns : option (list ident)   (* None: no assigns clause *)
}.

Record ctr : Type := mkC {
  c_requires : list (Z -> bool);
  c_assigns : option (list ident);
  c_bhvs : list bhv;
  c_cd : bool   (* behaviors complete and disjoint *)
}.

Definition holds_all (rs : list (Z -> bool)) (x : Z) : bool := forallb (fun r => r x) rs.

Definition allows (a : option (list ident)) (y : ident) : bool :=
  match a with None => true | Some l => existsb (Z.eqb y) l end.

Definition pre (c : ctr) (x : Z) : bool :=
  holds_all (c_requires c) x &&
  forallb (fun b => negb (b_assumes b x) || holds_all (b_requires b) x) (c_bhvs c).

Definition allowed (c : ctr) (x : Z) (y : ident) : bool :=
  allows (c_assigns c) y &&
  forallb (fun b => negb (b_assumes b x) || allows (b_assigns b) y) (c_bhvs c).

Definition no_special (c : ctr) (x : Z) : bool :=
  forallb (fun b => negb (b_special b && b_assumes b x)) (c_bhvs c).

Definition kept (c : ctr) : list bhv := filter (fun b => negb (b_special b)) (c_bhvs c).
Definition removed (c : ctr) : list bhv := filter b_special (c_bhvs c).

Definition sf_fixed (c : ctr) : ctr :=
  mkC (c_requires c ++ map (fun d x => negb (b_assumes d x)) (removed c)) (c_assigns c) (kept c) (c_cd c).

Definition sf_upstream (c : ctr) : ctr :=
  let nonmerge :=
    mkC (c_requires c ++ map (fun d x => negb (holds_all (b_requires d) x) || negb (b_assumes d x)) (removed c))
        (c_assigns c) (kept c) (c_cd c) in
  match kept c with
  | [b] => if c_cd c then
             mkC (c_requires c ++ b_requires b ++ [b_assumes b])
               (match b_assigns b with None => c_assigns c | Some l => Some l end) [] true
           else nonmerge
  | _ => nonmerge
  end.

(** The contract the analyzers use is sound for the original one. *)
Definition sf_spec (c t : ctr) : Prop :=
  forall x, pre t x = true ->
    pre c x = true /\ no_special c x = true /\ (forall y, allowed t x y = true -> allowed c x y = true).

Lemma holds_all_app : forall a b x, holds_all (a ++ b) x = holds_all a x && holds_all b x.
Proof. intros; unfold holds_all; apply forallb_app. Qed.

Lemma forallb_filter_split : forall (f : bhv -> bool) (p : bhv -> bool) l,
  forallb f (filter (fun b => negb (p b)) l) = true ->
  (forall b, In b l -> p b = true -> f b = true) ->
  forallb f l = true.
Proof.
  intros f p l H1 H2; apply forallb_forall; intros b I.
  destruct (p b) eqn:E; [apply H2; auto|].
  rewrite forallb_forall in H1; apply H1, filter_In; rewrite E; auto.
Qed.

Theorem sf_fixed_sound : forall c, sf_spec c (sf_fixed c).
Proof.
  intros c x H; unfold pre in H; simpl in H.
  apply andb_prop in H; destruct H as [Hr Hk]; rewrite holds_all_app in Hr;
    apply andb_prop in Hr; destruct Hr as [Hd Hn].
  assert (Na : forall b, In b (c_bhvs c) -> b_special b = true -> b_assumes b x = false).
  { intros b I S. unfold holds_all in Hn; rewrite forallb_forall in Hn.
    assert (Ib : In (fun x => negb (b_assumes b x)) (map (fun d x => negb (b_assumes d x)) (removed c))).
    { apply in_map_iff; exists b; split; auto; apply filter_In; auto. }
    pose proof (Hn _ Ib) as Q; simpl in Q; apply negb_true_iff in Q; exact Q. }
  split; [|split].
  - unfold pre; rewrite Hd; simpl.
    apply (forallb_filter_split _ b_special); [exact Hk|].
    intros b I S; rewrite (Na b I S); reflexivity.
  - unfold no_special; apply forallb_forall; intros b I.
    destruct (b_special b) eqn:S; simpl; [rewrite (Na b I S)|]; reflexivity.
  - intros y A; unfold allowed in A |- *; simpl in A.
    apply andb_prop in A; destruct A as [A1 A2]; rewrite A1; simpl.
    apply (forallb_filter_split _ b_special); [exact A2|].
    intros b I S; rewrite (Na b I S); reflexivity.
Qed.
