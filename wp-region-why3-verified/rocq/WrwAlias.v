(** * WrwAlias: Frama-C Alias analysis ([-alias])

    Frama-C 35.0~~dev (commit 438c6df4c2), [plugins/alias/src].

    The may-alias sets printed by [-alias] (and answered by
    [API.Statement.are_aliased] / [alias_sets_lvals]) group pointer
    lvalues whose pointee vertex is the same: in the points-to core of
    [WrwPointsTo], [p] and [q] are reported aliased when
    [pt (rg p) = pt (rg q)]. Soundness (completeness of the may-alias
    relation): two pointer cells holding the same address at run time are
    reported aliased.

    Upstream [Abstract_state.assignment] ([abstract_state.ml:618-635])
    returns the state unchanged when the assigned expression is not of
    pointer type, so an aggregate assignment [s2 = s1] (and an aggregate
    [Local_init]) that copies pointer fields is dropped without a
    warning. The verified generator unifies the copied pointer fields. *)

From Stdlib Require Import ZArith Lia Bool List.
From WpRegionWhy3Verified Require Import WrwPointsTo.
Import ListNotations.

Definition may_alias (s : sol) (p q : cell) : bool := Nat.eqb (pt s (rg s p)) (pt s (rg s q)).

(** Upstream constraints: aggregate copies produce none. *)
Definition sat_stmt_alias_upstream (s : sol) (t : stmt) : Prop :=
  match t with
  | SCopy _ _ => True
  | _ => sat_stmt s t
  end.

Definition sat_alias_upstream (s : sol) (p : list stmt) : Prop := Forall (sat_stmt_alias_upstream s) p.

(** The verified generator is [WrwPointsTo.sat]. *)
Theorem alias_fixed_sound : forall s p st0 c1 c2 a,
  sat s p -> inv s st0 ->
  exec st0 p c1 = VPtr a -> exec st0 p c2 = VPtr a -> may_alias s c1 c2 = true.
Proof.
  intros s p st0 c1 c2 a Hs Hi H1 H2. pose proof (exec_sound s p st0 Hs Hi) as H.
  unfold may_alias. apply Nat.eqb_eq. rewrite (H c1 a H1), (H c2 a H2). reflexivity.
Qed.

(** The witness program of the defect: cells [0 = s1.f], [1 = s2.f],
    [2 = x], [3 = r];
    [s1.f = &x; s2 = s1; r = s2.f;]. *)
Definition prog_struct_copy : list stmt :=
  [SAssign 0 (EAddr 2); SCopy [1] [0]; SAssign 3 (ERead 1)].

Definition st_zero : state := fun _ => VInt 0.

(** An upstream solution: [s1.f] points to [x]'s vertex, [{s2.f; r}]
    share a separate pointee vertex. *)
Definition sol_struct_copy : sol :=
  mksol (fun c => c) (fun n => match n with 0 => 2 | 1 => 4 | 3 => 4 | _ => 5 end).

Lemma sol_struct_copy_upstream : sat_alias_upstream sol_struct_copy prog_struct_copy.
Proof. repeat constructor. Qed.

Lemma prog_struct_copy_runs :
  exec st_zero prog_struct_copy 0 = VPtr 2 /\ exec st_zero prog_struct_copy 3 = VPtr 2.
Proof. split; reflexivity. Qed.
