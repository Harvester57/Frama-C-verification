(** * WrwRegion: Frama-C Region analysis ([-wp-model region], [-region])

    Frama-C 35.0~~dev (commit 438c6df4c2), [plugins/region/src] and
    [plugins/wp/src/{MemRegion,RegionAnalysis}.ml].

    - Section 1: the sub-object graph of regions. Each node lists its
      parents (a struct field's node has the struct's node as parent) and
      a depth with [depth parent < depth child]
      ([memory.ml:662], [cdepth <- succ parent.cdepth]). [included s t]
      must decide whether [t] is reachable from [s] through parents;
      [separated r1 r2] is [not (included r1 r2) && not (included r2 r1)]
      and makes [MemRegion.separated] return [true]. Upstream
      ([memory.ml:690-711]) only pushes nodes with [depth <= depth target]
      while walking up, the wrong direction; the fixed search prunes nodes
      with [depth < depth target]. The fixed search is proved equivalent
      to reachability.
    - Section 2: the constraint generator of [code.ml] over the points-to
      core [WrwPointsTo]: an integer-typed read yields no value
      ([code.ml:73]), so a pointer laundered through [uintptr_t] gets a
      fresh region; global initializers are never processed. The verified
      generator keeps the value through the round trip and starts from the
      initializers. *)

From Stdlib Require Import ZArith Lia Bool List.
From WpRegionWhy3Verified Require Import WrwPointsTo.
Import ListNotations.

Ltac splits := repeat match goal with |- _ /\ _ => split | |- _ <-> _ => split end.

(* ========================================================================= *)
(* Section 1: included / separated on the sub-object graph                   *)
(* ========================================================================= *)

Record rgraph : Type := mkrgraph { parents : nat -> list nat; depth : nat -> nat }.

Definition rg_wf (g : rgraph) : Prop :=
  forall n p, In p (parents g n) -> depth g p < depth g n.

Inductive reach (g : rgraph) : nat -> nat -> Prop :=
  | reach_refl : forall n, reach g n n
  | reach_up : forall n p t, In p (parents g n) -> reach g p t -> reach g n t.

Fixpoint incl_search (prune : nat -> nat -> bool) (g : rgraph) (fuel : nat) (t n : nat) : bool :=
  match fuel with
  | O => false
  | S f =>
    if Nat.eqb n t then true
    else if prune (depth g n) (depth g t) then existsb (incl_search prune g f t) (parents g n)
    else false
  end.

(** Upstream: [if d <= depth then Queue.push src queue]. *)
Definition prune_upstream (d dt : nat) : bool := Nat.leb d dt.
(** Fixed: a node shallower than the target cannot reach it upwards. *)
Definition prune_fixed (d dt : nat) : bool := Nat.leb dt d.

Definition included_upstream (g : rgraph) (s t : nat) : bool :=
  incl_search prune_upstream g (S (depth g s)) t s.
Definition included_fixed (g : rgraph) (s t : nat) : bool :=
  incl_search prune_fixed g (S (depth g s)) t s.

Definition separated_r (incl : rgraph -> nat -> nat -> bool) (g : rgraph) (r1 r2 : nat) : bool :=
  negb (incl g r1 r2) && negb (incl g r2 r1).

Lemma reach_depth : forall g n t, rg_wf g -> reach g n t -> depth g t <= depth g n.
Proof.
  intros g n t Hw H. induction H as [m|m p u Hp Hr IH]; [lia|]. specialize (Hw m p Hp). lia.
Qed.

Lemma incl_fixed_sound : forall g fuel t n, incl_search prune_fixed g fuel t n = true -> reach g n t.
Proof.
  intros g fuel. induction fuel as [|f IH]; intros t n H.
  - discriminate.
  - cbn in H. destruct (Nat.eqb_spec n t) as [E|Hne]; [subst; apply reach_refl|].
    destruct (prune_fixed (depth g n) (depth g t)); [|discriminate].
    apply existsb_exists in H as [p [Hp Hs]]. eapply reach_up; [exact Hp | apply IH, Hs].
Qed.

Lemma incl_fixed_complete : forall g fuel t n, rg_wf g -> depth g n < fuel -> reach g n t ->
  incl_search prune_fixed g fuel t n = true.
Proof.
  intros g fuel. induction fuel as [|f IH]; intros t n Hw Hf Hr; [lia|]. cbn.
  destruct (Nat.eqb_spec n t) as [E|Hne]; [reflexivity|].
  inversion Hr as [|n' p t' Hp Hr']; subst; [congruence|].
  pose proof (reach_depth g n t Hw Hr). unfold prune_fixed. replace (Nat.leb (depth g t) (depth g n)) with true
    by (symmetry; apply Nat.leb_le; exact H).
  apply existsb_exists. exists p. split; [exact Hp|]. apply IH; try assumption.
  specialize (Hw n p Hp). lia.
Qed.

Theorem included_fixed_spec : forall g s t, rg_wf g -> (included_fixed g s t = true <-> reach g s t).
Proof.
  intros g s t Hw. unfold included_fixed. split; [apply incl_fixed_sound|].
  intros H. apply incl_fixed_complete; [exact Hw | lia | exact H].
Qed.

(** [separated] is sound: neither region is a sub-region of the other. *)
Theorem separated_fixed_sound : forall g r1 r2, rg_wf g ->
  separated_r included_fixed g r1 r2 = true -> ~ reach g r1 r2 /\ ~ reach g r2 r1.
Proof.
  intros g r1 r2 Hw H. unfold separated_r in H. apply andb_true_iff in H as [H1 H2].
  apply negb_true_iff in H1, H2. split; intro R; apply (included_fixed_spec g _ _ Hw) in R; congruence.
Qed.

(** [struct S { int a; int b; } s;]: node 0 is [s] (depth 0), node 1 is
    [s.a] (field, parent 0, depth 1). *)
Definition g_field : rgraph :=
  mkrgraph (fun n => if Nat.eqb n 1 then [0] else []) (fun n => if Nat.eqb n 1 then 1 else 0).

Lemma g_field_wf : rg_wf g_field.
Proof.
  intros n p Hp. unfold g_field in *. cbn in *.
  destruct (Nat.eqb_spec n 1) as [->|_]; cbn in Hp; [destruct Hp as [<-|[]]; cbn; lia | contradiction].
Qed.

Lemma g_field_reach : reach g_field 1 0.
Proof. eapply reach_up; [cbn; left; reflexivity | apply reach_refl]. Qed.

(** Upstream: [&s.a] and [&s] are reported separated although [s.a] is a
    sub-object of [s]. *)
Lemma separated_upstream_g_field : separated_r included_upstream g_field 1 0 = true.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* Section 2: the constraint generator                                       *)
(* ========================================================================= *)

(** Upstream [code.ml]: the value of an integer-typed expression is
    [None]; a cast to a pointer of such a value creates a fresh node
    (no constraint). *)
Fixpoint enode_upstream (s : sol) (e : pexp) : option node :=
  match e with
  | EAddr c => Some (rg s c)
  | ERead c => Some (pt s (rg s c))
  | EDeref c => Some (pt s (pt s (rg s c)))
  | ERoundTrip _ => None
  | EInt _ => None
  end.

Definition sat_stmt_upstream (s : sol) (t : stmt) : Prop :=
  match t with
  | SAssign c e => oeq (pt s (rg s c)) (enode_upstream s e)
  | SStore c e => oeq (pt s (pt s (rg s c))) (enode_upstream s e)
  | SCopy dst src => sat_copy s dst src
  end.

Definition sat_upstream (s : sol) (p : list stmt) : Prop := Forall (sat_stmt_upstream s) p.

(** Region constraints for a program with global initializers: upstream
    ignores the initializers, the verified generator includes them. *)
Definition init_stmts (inits : list (cell * pexp)) : list stmt :=
  map (fun ce => SAssign (fst ce) (snd ce)) inits.

Definition region_sat_upstream (s : sol) (inits : list (cell * pexp)) (body : list stmt) : Prop :=
  sat_upstream s body.
Definition region_sat_fixed (s : sol) (inits : list (cell * pexp)) (body : list stmt) : Prop :=
  sat s (init_stmts inits ++ body).

(** The verified generator: from the initializers, every run keeps the
    invariant, so separated pointee regions are disjoint cells. *)
Theorem region_fixed_sound : forall s inits body p q a b,
  region_sat_fixed s inits body ->
  let st := exec (init_state inits) body in
  st p = VPtr a -> st q = VPtr b -> pt s (rg s p) <> pt s (rg s q) -> a <> b.
Proof.
  intros s inits body p q a b Hs st Ha Hb Hn.
  unfold region_sat_fixed, sat in Hs. apply Forall_app in Hs as [Hi Hb'].
  apply (separation_sound s body (init_state inits) p q a b Hb'); try assumption.
  apply init_sound, Hi.
Qed.

(** A cell [x] and the target of a pointer [p] in different regions are
    different cells (the form [x == 1 after *p = 2] takes in WP). *)
Theorem region_fixed_sound_cell : forall s inits body p x a,
  region_sat_fixed s inits body ->
  exec (init_state inits) body p = VPtr a -> pt s (rg s p) <> rg s x -> a <> x.
Proof.
  intros s inits body p x a Hs Ha Hn E. subst a.
  unfold region_sat_fixed, sat in Hs. apply Forall_app in Hs as [Hi Hb].
  pose proof (exec_sound s body _ Hb (init_sound s inits Hi)) as H. apply Hn, (H p x Ha).
Qed.
