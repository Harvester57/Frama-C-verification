(** * WrwPointsTo: unification-based (Steensgaard) region / points-to core

    The common core of Frama-C's Region analysis ([plugins/region/src],
    used by [-wp-model region]) and Alias analysis ([plugins/alias/src],
    [-alias]): every memory cell is mapped to an abstract node ([rg]) and
    every node has a single pointee node ([pt]); assignments unify nodes.

    - A small pointer language over memory cells (variables and struct
      fields): [&c], reads of a cell, dereferences, pointer/integer
      round trips, stores through pointers, aggregate copies ([SCopy]),
      and byte-wise pointer copies ([SByteCopy]).
    - Its concrete semantics ([exec]).
    - The constraints a solution must satisfy ([sat_stmt]) and a boolean
      checker ([checkb]) proved equivalent.
    - Soundness: a solution satisfying the constraints of a program and of
      its entry state keeps the invariant "a cell holding [&d] maps to a
      node whose pointee is [rg d]" ([exec_sound]); hence two
      dereferences in different pointee nodes denote different cells
      ([separation_sound]), the property WP relies on when it gives each
      region its own memory variable.
    - A union-find solver ([solve]) whose fresh-node base is strictly
      above all cells referenced in the program and whose result is
      accepted only if the checker validates it ([solve_sound]). *)

From Stdlib Require Import ZArith Lia Bool List.
Import ListNotations.

Ltac splits := repeat match goal with |- _ /\ _ => split | |- _ <-> _ => split end.

(* ========================================================================= *)
(* Section 1: language and concrete semantics                                *)
(* ========================================================================= *)

Definition cell := nat.

Inductive value : Type := VPtr (c : cell) | VInt (z : Z).

Inductive pexp : Type :=
  | EAddr (c : cell)          (** [&c] *)
  | ERead (c : cell)          (** the value of cell [c] *)
  | EDeref (c : cell)         (** [*c] *)
  | ERoundTrip (e : pexp)     (** [(T* )(uintptr_t) e] *)
  | EInt (z : Z).             (** an integer constant *)

Inductive stmt : Type :=
  | SAssign (c : cell) (e : pexp)               (** [c = e] *)
  | SStore (c : cell) (e : pexp)                (** [*c = e] *)
  | SCopy (dst src : list cell)                 (** aggregate copy, field by field *)
  | SByteCopy (dst src : cell).                 (** byte-wise copy of cell [src] into [dst] *)

Definition state : Type := cell -> value.

Definition upd (st : state) (c : cell) (v : value) : state :=
  fun d => if Nat.eqb d c then v else st d.

Fixpoint eval (st : state) (e : pexp) : value :=
  match e with
  | EAddr c => VPtr c
  | ERead c => st c
  | EDeref c => match st c with VPtr d => st d | VInt _ => VInt 0 end
  | ERoundTrip e' => eval st e'
  | EInt z => VInt z
  end.

Fixpoint copy (st0 st : state) (dst src : list cell) : state :=
  match dst, src with
  | d :: dl, s :: sl => copy st0 (upd st d (st0 s)) dl sl
  | _, _ => st
  end.

(** A store through a non-pointer is undefined behavior: the model
    leaves the state unchanged (such runs are outside the C semantics). *)
Definition exec_stmt (st : state) (s : stmt) : state :=
  match s with
  | SAssign c e => upd st c (eval st e)
  | SStore c e => match st c with VPtr d => upd st d (eval st e) | VInt _ => st end
  | SCopy dst src => copy st st dst src
  | SByteCopy dst src => upd st dst (st src)
  end.

Definition exec (st : state) (p : list stmt) : state := fold_left exec_stmt p st.

(* ========================================================================= *)
(* Section 2: solutions, constraints, invariant                              *)
(* ========================================================================= *)

Definition node := nat.
Record sol : Type := mksol { rg : cell -> node; pt : node -> node }.

(** The node an expression's pointer value belongs to ([None]: no
    pointer). *)
Fixpoint enode (s : sol) (e : pexp) : option node :=
  match e with
  | EAddr c => Some (rg s c)
  | ERead c => Some (pt s (rg s c))
  | EDeref c => Some (pt s (pt s (rg s c)))
  | ERoundTrip e' => enode s e'
  | EInt _ => None
  end.

Definition oeq (a : node) (b : option node) : Prop := match b with None => True | Some n => a = n end.
Definition oeqb (a : node) (b : option node) : bool := match b with None => true | Some n => Nat.eqb a n end.

Fixpoint sat_copy (s : sol) (dst src : list cell) : Prop :=
  match dst, src with
  | d :: dl, c :: cl => pt s (rg s d) = pt s (rg s c) /\ sat_copy s dl cl
  | _, _ => True
  end.

Definition sat_stmt (s : sol) (st : stmt) : Prop :=
  match st with
  | SAssign c e => oeq (pt s (rg s c)) (enode s e)
  | SStore c e => oeq (pt s (pt s (rg s c))) (enode s e)
  | SCopy dst src => sat_copy s dst src
  | SByteCopy dst src => pt s (rg s dst) = pt s (rg s src)
  end.

Definition sat (s : sol) (p : list stmt) : Prop := Forall (sat_stmt s) p.

Fixpoint sat_copyb (s : sol) (dst src : list cell) : bool :=
  match dst, src with
  | d :: dl, c :: cl => Nat.eqb (pt s (rg s d)) (pt s (rg s c)) && sat_copyb s dl cl
  | _, _ => true
  end.

Definition sat_stmtb (s : sol) (st : stmt) : bool :=
  match st with
  | SAssign c e => oeqb (pt s (rg s c)) (enode s e)
  | SStore c e => oeqb (pt s (pt s (rg s c))) (enode s e)
  | SCopy dst src => sat_copyb s dst src
  | SByteCopy dst src => Nat.eqb (pt s (rg s dst)) (pt s (rg s src))
  end.

Definition checkb (s : sol) (p : list stmt) : bool := forallb (sat_stmtb s) p.

Lemma oeqb_spec : forall a b, oeqb a b = true <-> oeq a b.
Proof. intros a [n|]; cbn; [apply Nat.eqb_eq | tauto]. Qed.

Lemma sat_copyb_spec : forall s dst src, sat_copyb s dst src = true <-> sat_copy s dst src.
Proof.
  intros s dst. induction dst as [|d dl IH]; intros [|c cl]; cbn; try tauto.
  rewrite andb_true_iff, Nat.eqb_eq, IH. reflexivity.
Qed.

Theorem checkb_spec : forall s p, checkb s p = true <-> sat s p.
Proof.
  intros s p. unfold checkb, sat. rewrite forallb_forall, Forall_forall.
  split; intros H x Hx; specialize (H x Hx); destruct x; cbn in *;
    first [apply oeqb_spec; exact H | apply (proj1 (oeqb_spec _ _)); exact H
          | apply sat_copyb_spec; exact H | apply (proj1 (sat_copyb_spec _ _ _)); exact H
          | apply Nat.eqb_eq; exact H | apply (proj2 (Nat.eqb_eq _ _)); exact H].
Qed.

(** The invariant: a cell holding [&d] maps to a node whose pointee is the
    node of [d]. *)
Definition inv (s : sol) (st : state) : Prop :=
  forall c d, st c = VPtr d -> pt s (rg s c) = rg s d.

Lemma eval_node : forall s st e d, inv s st -> eval st e = VPtr d -> enode s e = Some (rg s d).
Proof.
  intros s st e. induction e as [c|c|c|e IH|z]; intros d Hi He; cbn in *.
  - injection He as ->. reflexivity.
  - rewrite (Hi c d He). reflexivity.
  - destruct (st c) as [m|] eqn:Ec; [|discriminate].
    rewrite (Hi c m Ec), (Hi m d He). reflexivity.
  - apply IH; assumption.
  - discriminate.
Qed.

Lemma inv_upd : forall s st c v, inv s st ->
  (forall d, v = VPtr d -> pt s (rg s c) = rg s d) -> inv s (upd st c v).
Proof.
  intros s st c v Hi Hv c' d. unfold upd. destruct (Nat.eqb_spec c' c) as [->|_]; [apply Hv | apply Hi].
Qed.

Lemma copy_sound : forall s st0 dst src st, inv s st0 -> inv s st -> sat_copy s dst src ->
  inv s (copy st0 st dst src).
Proof.
  intros s st0 dst. induction dst as [|d dl IH]; intros [|c cl] st H0 H Hs; cbn in *; try exact H.
  destruct Hs as [E Hs]. apply IH; try assumption. apply inv_upd; [exact H|].
  intros m Hm. rewrite E. apply H0, Hm.
Qed.

Theorem exec_stmt_sound : forall s st t, sat_stmt s t -> inv s st -> inv s (exec_stmt st t).
Proof.
  intros s st [c e|c e|dst src|dst src] Hs Hi; cbn in *.
  - apply inv_upd; [exact Hi|]. intros d Hd. rewrite (eval_node s st e d Hi Hd) in Hs. exact Hs.
  - destruct (st c) as [m|] eqn:Ec; [|exact Hi]. apply inv_upd; [exact Hi|].
    intros d Hd. rewrite (eval_node s st e d Hi Hd) in Hs. rewrite <- (Hi c m Ec). exact Hs.
  - apply copy_sound; assumption.
  - apply inv_upd; [exact Hi|]. intros d Hd. rewrite Hs. apply Hi, Hd.
Qed.

Theorem exec_sound : forall s p st, sat s p -> inv s st -> inv s (exec st p).
Proof.
  intros s p. induction p as [|t p IH]; intros st Hs Hi; cbn; [exact Hi|].
  inversion Hs; subst. apply IH; [assumption|]. apply exec_stmt_sound; assumption.
Qed.

(** What WP uses: two dereferences [*p] and [*q] whose pointee nodes
    differ never denote the same cell. *)
Theorem separation_sound : forall s p0 st0 p q a b,
  sat s p0 -> inv s st0 ->
  let st := exec st0 p0 in
  st p = VPtr a -> st q = VPtr b -> pt s (rg s p) <> pt s (rg s q) -> a <> b.
Proof.
  intros s p0 st0 p q a b Hs Hi st Ha Hb Hn E. subst b.
  pose proof (exec_sound s p0 st0 Hs Hi) as H. apply Hn. rewrite (H p a Ha), (H q a Hb). reflexivity.
Qed.

(** Entry states: global initializers [(c, e)] executed in order. *)
Definition init_state (inits : list (cell * pexp)) : state :=
  exec (fun _ => VInt 0) (map (fun ce => SAssign (fst ce) (snd ce)) inits).

Theorem init_sound : forall s inits,
  sat s (map (fun ce => SAssign (fst ce) (snd ce)) inits) -> inv s (init_state inits).
Proof.
  intros s inits Hs. apply exec_sound; [exact Hs|]. intros c d H. discriminate.
Qed.

(* ========================================================================= *)
(* Section 3: a union-find solver validated by the checker                   *)
(* ========================================================================= *)

Fixpoint max_cell_exp (e : pexp) : nat :=
  match e with
  | EAddr c | ERead c | EDeref c => S c
  | ERoundTrip e' => max_cell_exp e'
  | EInt _ => 0%nat
  end.

Definition max_cell_stmt (t : stmt) : nat :=
  match t with
  | SAssign c e | SStore c e => Nat.max (S c) (max_cell_exp e)
  | SCopy dst src =>
    Nat.max (fold_left (fun acc x => Nat.max acc (S x)) dst 0%nat)
            (fold_left (fun acc x => Nat.max acc (S x)) src 0%nat)
  | SByteCopy dst src => Nat.max (S dst) (S src)
  end.

Definition max_cell_prog (p : list stmt) : nat :=
  fold_left (fun acc t => Nat.max acc (max_cell_stmt t)) p 0%nat.

(** Solver state: representative map, pointee of a representative (by
    construction always a representative), next fresh node. Cells are
    nodes [0 .. base-1]. *)
Record ufs : Type := mkufs { uf_rep : node -> node; uf_pt : node -> option node; uf_next : node }.

Definition uf_merge (u : ufs) (a b : node) : ufs :=
  let ra := uf_rep u a in let rb := uf_rep u b in
  mkufs (fun x => let r := uf_rep u x in if Nat.eqb r ra then rb else r)
        (fun x => if Nat.eqb x rb then
                    match uf_pt u rb with Some p => Some p | None => uf_pt u ra end
                  else uf_pt u x)
        (uf_next u).

Fixpoint uf_union (fuel : nat) (u : ufs) (a b : node) : ufs :=
  match fuel with
  | O => u
  | S f =>
    let ra := uf_rep u a in let rb := uf_rep u b in
    if Nat.eqb ra rb then u else
    let pa := uf_pt u ra in let pb := uf_pt u rb in
    let u1 := uf_merge u ra rb in
    match pa, pb with
    | Some x, Some y => uf_union f u1 x y
    | _, _ => u1
    end
  end.

(** The pointee of [a], created fresh when missing. *)
Definition uf_pointee (u : ufs) (a : node) : ufs * node :=
  let ra := uf_rep u a in
  match uf_pt u ra with
  | Some p => (u, uf_rep u p)
  | None =>
    let n := uf_next u in
    (mkufs (uf_rep u) (fun x => if Nat.eqb x ra then Some n else uf_pt u x) (S n), n)
  end.

Fixpoint uf_enode (u : ufs) (e : pexp) : ufs * option node :=
  match e with
  | EAddr c => (u, Some c)
  | ERead c => let '(u1, n) := uf_pointee u c in (u1, Some n)
  | EDeref c =>
    let '(u1, n) := uf_pointee u c in let '(u2, m) := uf_pointee u1 n in (u2, Some m)
  | ERoundTrip e' => uf_enode u e'
  | EInt _ => (u, None)
  end.

Definition uf_stmt (fuel : nat) (u : ufs) (t : stmt) : ufs :=
  match t with
  | SAssign c e =>
    let '(u1, n) := uf_pointee u c in
    let '(u2, m) := uf_enode u1 e in
    match m with Some k => uf_union fuel u2 n k | None => u2 end
  | SStore c e =>
    let '(u1, n) := uf_pointee u c in let '(u2, n2) := uf_pointee u1 n in
    let '(u3, m) := uf_enode u2 e in
    match m with Some k => uf_union fuel u3 n2 k | None => u3 end
  | SCopy dst src =>
    fold_left (fun u0 dc => let '(u1, n) := uf_pointee u0 (fst dc) in
                            let '(u2, m) := uf_pointee u1 (snd dc) in uf_union fuel u2 n m)
              (combine dst src) u
  | SByteCopy dst src =>
    let '(u1, n) := uf_pointee u dst in
    let '(u2, m) := uf_pointee u1 src in
    uf_union fuel u2 n m
  end.

(** Read the solution off the final solver state; missing pointees are a
    sink node. *)
Definition uf_sol (u : ufs) : sol :=
  mksol (fun c => uf_rep u c)
        (fun n => match uf_pt u (uf_rep u n) with Some p => uf_rep u p | None => uf_next u end).

Definition solve_raw (ncells fuel rounds : nat) (p : list stmt) : ufs :=
  let base := Nat.max ncells (max_cell_prog p) in
  let u0 := mkufs (fun x => x) (fun _ => None) base in
  let fix iter (r : nat) (u : ufs) := match r with O => u | S r' => iter r' (fold_left (uf_stmt fuel) p u) end in
  iter rounds u0.

Definition solve (ncells : nat) (p : list stmt) : option sol :=
  let base := Nat.max ncells (max_cell_prog p) in
  let fuel := S (base + 4 * length p) in
  let s := uf_sol (solve_raw base (4 * fuel) (S (length p)) p) in
  if checkb s p then Some s else None.

Theorem solve_sound : forall ncells p s, solve ncells p = Some s -> sat s p.
Proof.
  intros ncells p s H. unfold solve in H. cbv zeta in H.
  match type of H with (if ?b then _ else _) = _ => destruct b eqn:E end; [|discriminate].
  injection H as <-. apply checkb_spec. exact E.
Qed.
