From Stdlib Require Import ZArith QArith Qreals Reals Lra Lia Bool List.
From NumerorsVerified Require Import NumScalar FieldInterval ErrorModel NumerorsValue NumerorsTransfer.
Import ListNotations.

(** * The Numerors domain: [Simple_memory.Make_Domain (Name) (Value)]
    (domain.ml:160-166, simple_memory.ml).

    A state maps the tracked floating-point variables to Numerors values; a
    missing variable is [top].  The concrete store maps each variable to the
    pair (real value, float value).  Assignment, scope exit
    ([leave_scope]), function entry (binding the formals) and the lattice
    operations are proved sound; [Mem_exec] reuses a cached call result only
    when the input state is equal, which [mem_exec_reuse_sound] covers.
    Recursion is handled by Eva's engine above the domain (the domain does
    not rename variables). *)

Open Scope R_scope.

Definition var := Z.
Definition env := list (var * value).
Definition store := var -> R * R.

Fixpoint find (x : var) (e : env) : option value :=
  match e with
  | [] => None
  | (y, v) :: t => if Z.eqb x y then Some v else find x t
  end.

Definition gamma_env (e : env) (s : store) : Prop :=
  forall x v, find x e = Some v -> gamma_value v (fst (s x)) (snd (s x)).

Fixpoint remove (x : var) (e : env) : env :=
  match e with
  | [] => []
  | (y, v) :: t => if Z.eqb x y then remove x t else (y, v) :: remove x t
  end.

Definition assign (x : var) (v : value) (e : env) : env := (x, v) :: remove x e.

Definition update (s : store) (x : var) (p : R * R) : store :=
  fun y => if Z.eqb y x then p else s y.

Lemma find_remove : forall x y e, find y (remove x e) =
  if Z.eqb y x then None else find y e.
Proof.
  intros x y e. induction e as [| [z v] t IH]; simpl.
  - destruct (Z.eqb y x); reflexivity.
  - destruct (Z.eqb x z) eqn:E1; simpl.
    + rewrite IH. apply Z.eqb_eq in E1. subst z.
      destruct (Z.eqb y x); reflexivity.
    + destruct (Z.eqb y z) eqn:E2.
      * apply Z.eqb_eq in E2. subst z. rewrite Z.eqb_sym in E1. rewrite E1. reflexivity.
      * rewrite IH. reflexivity.
Qed.

Theorem assign_sound : forall e s x v r f,
  gamma_env e s -> gamma_value v r f -> gamma_env (assign x v e) (update s x (r, f)).
Proof.
  intros e s x v r f He Hv y w Hy. unfold assign, update in *. simpl in Hy.
  destruct (Z.eqb y x) eqn:E.
  - inversion Hy. subst w. exact Hv.
  - rewrite find_remove, E in Hy. apply He. exact Hy.
Qed.

(** [leave_scope] / [kill]: the variable is forgotten. *)
Theorem remove_sound : forall e s x p, gamma_env e s -> gamma_env (remove x e) (update s x p).
Proof.
  intros e s x p He y w Hy. rewrite find_remove in Hy. unfold update.
  destruct (Z.eqb y x); [discriminate | apply He; exact Hy].
Qed.

(** Entering a function binds the formals to the values of the arguments. *)
Fixpoint bind_formals (fs : list (var * value)) (e : env) : env :=
  match fs with [] => e | (x, v) :: t => bind_formals t (assign x v e) end.

Fixpoint update_all (s : store) (ps : list (var * (R * R))) : store :=
  match ps with [] => s | (x, p) :: t => update_all (update s x p) t end.

Theorem bind_formals_sound : forall fs ps e s,
  gamma_env e s -> length fs = length ps ->
  (forall i x v y p, nth_error fs i = Some (x, v) -> nth_error ps i = Some (y, p) ->
     x = y /\ gamma_value v (fst p) (snd p)) ->
  gamma_env (bind_formals fs e) (update_all s ps).
Proof.
  induction fs as [| [x v] t IH]; intros [| [y p] ps] e s He L H; simpl in *; try discriminate.
  - exact He.
  - destruct (H 0%nat x v y p eq_refl eq_refl) as [Exy Hv]. subst y.
    apply IH; [destruct p; apply assign_sound; assumption | lia |].
    intros i x' v' y' p' A B. apply (H (S i)); assumption.
Qed.

(** Join: a variable is kept when both states bind it. *)
Fixpoint join_env (e1 e2 : env) : env :=
  match e1 with
  | [] => []
  | (x, v) :: t =>
      match find x e2 with
      | Some w => (x, join_v v w) :: join_env t e2
      | None => join_env t e2
      end
  end.

Lemma find_join_env : forall x e1 e2 v, find x (join_env e1 e2) = Some v ->
  exists v1 v2, find x e1 = Some v1 /\ find x e2 = Some v2 /\ v = join_v v1 v2.
Proof.
  intros x e1. induction e1 as [| [y w] t IH]; intros e2 v H; simpl in *; [discriminate |].
  destruct (find y e2) as [w2 |] eqn:F.
  - simpl in H. destruct (Z.eqb x y) eqn:E.
    + inversion H. apply Z.eqb_eq in E. subst. exists w, w2. repeat split; assumption.
    + apply IH. exact H.
  - destruct (Z.eqb x y) eqn:E.
    + apply Z.eqb_eq in E. subst y. destruct (IH e2 v H) as [v1 [v2 [_ [F2 _]]]]. congruence.
    + apply IH. exact H.
Qed.

Theorem join_env_sound_l : forall e1 e2 s, gamma_env e1 s -> gamma_env (join_env e1 e2) s.
Proof.
  intros e1 e2 s H x v Hx. destruct (find_join_env x e1 e2 v Hx) as [v1 [v2 [F1 [_ E]]]].
  subst v. apply join_v_sound_l. apply H. exact F1.
Qed.

Theorem join_env_sound_r : forall e1 e2 s, gamma_env e2 s -> gamma_env (join_env e1 e2) s.
Proof.
  intros e1 e2 s H x v Hx. destruct (find_join_env x e1 e2 v Hx) as [v1 [v2 [_ [F2 E]]]].
  subst v. apply join_v_sound_r. apply H. exact F2.
Qed.

(** Inclusion: every binding of the larger state is implied by the smaller. *)
Definition is_included_env (e1 e2 : env) : bool :=
  forallb (fun '(x, w) => match find x e1 with
                          | Some v => is_included_v v w
                          | None => match w with VTop => true | _ => false end
                          end) e2.

Lemma find_in : forall x e v, find x e = Some v -> In (x, v) e.
Proof.
  intros x e. induction e as [| [y w] t IH]; intros v H; simpl in *; [discriminate |].
  destruct (Z.eqb x y) eqn:E.
  - inversion H. apply Z.eqb_eq in E. subst. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Theorem is_included_env_sound : forall e1 e2 s,
  is_included_env e1 e2 = true -> gamma_env e1 s -> gamma_env e2 s.
Proof.
  intros e1 e2 s Hinc H x w Hx. unfold is_included_env in Hinc. rewrite forallb_forall in Hinc.
  specialize (Hinc (x, w) (find_in x e2 w Hx)). simpl in Hinc.
  destruct (find x e1) as [v |] eqn:F.
  - apply (is_included_v_sound v w). exact Hinc. apply H. exact F.
  - destruct w; try discriminate. exact I.
Qed.

(** [Mem_exec]: a cached result is reused for an equal input state. *)
Theorem mem_exec_reuse_sound : forall (call : env -> env) (sem : store -> store -> Prop) e_in e_cached s s',
  (forall e s0 s1, gamma_env e s0 -> sem s0 s1 -> gamma_env (call e) s1) ->
  e_in = e_cached -> gamma_env e_in s -> sem s s' -> gamma_env (call e_cached) s'.
Proof. intros call sem e_in e_cached s s' Hc E H Hs. subst. apply (Hc e_cached s s'); assumption. Qed.
