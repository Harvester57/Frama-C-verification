(** * CtUnrollAnnot: annotations, names and labels under [-ulevel]

    Complements [CtUnroll] (statement semantics) with the parts of
    [unfold_loops.ml] that the statement semantics does not see:

    - [LoopEntry]: an iteration [k] of a loop evaluates its annotations
      against the state at loop entry. After unrolling [N] copies, the
      copies evaluate [LoopEntry] at the label before the first copy,
      but the residual loop keeps [LoopEntry], i.e. the state after [N]
      iterations ([unfold_loops.ml:259-272,645-648], #246).
      [entry_fixed] rebinds it everywhere ([loopentry_sound]).
    - invariants: the proof obligations of [loop invariant I] are [I]
      at every loop-head state. Upstream keeps the invariant on the
      residual loop only, so states [0 .. N-1] are never checked
      ([unfold_loops.ml:603-609], #250); [inv_obligations_fixed] checks
      every head state ([invariant_sound]).
    - names of copied locals: [vname_unfold_k] from a global counter
      with no freshness check ([unfold_loops.ml:87-100], #251);
      [copy_name_fixed] is fresh against the scope ([copy_name_fresh]).
    - gotos to the labelled loop: the loop's labels move to the new
      block but copied gotos keep the loop statement as target
      ([unfold_loops.ml:376,529-552,653-657], #252);
      [retarget_fixed] retargets them ([retarget_labelled]).

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(** ** [LoopEntry] *)

(** [trace k] is the state at the [k]-th visit of the annotated point
    (head of iteration [k]); [P entry cur] is an annotation. *)
Definition ann := Z -> Z -> bool.

Definition entry_fixed (trace : nat -> Z) (n k : nat) : Z := trace O.
Definition entry_upstream (trace : nat -> Z) (n k : nat) : Z := if (k <? n)%nat then trace O else trace n.

(** Obligations of the annotation for the iterations [0 .. len-1]. *)
Definition obligations (entry : (nat -> Z) -> nat -> nat -> Z) (P : ann) (trace : nat -> Z)
  (n len : nat) : bool :=
  forallb (fun k => P (entry trace n k) (trace k)) (seq 0 len).

Definition original_obligations (P : ann) (trace : nat -> Z) (len : nat) : bool :=
  forallb (fun k => P (trace O) (trace k)) (seq 0 len).

Theorem loopentry_sound : forall P trace n len,
  obligations entry_fixed P trace n len = original_obligations P trace len.
Proof. reflexivity. Qed.

(** ** Invariants *)

Definition inv_obligations_fixed (I : Z -> bool) (trace : nat -> Z) (n len : nat) : bool :=
  forallb (fun k => I (trace k)) (seq 0 len).

Definition inv_obligations_upstream (I : Z -> bool) (trace : nat -> Z) (n len : nat) : bool :=
  forallb (fun k => (k <? n)%nat || I (trace k)) (seq 0 len).

Definition inv_holds (I : Z -> bool) (trace : nat -> Z) (len : nat) : Prop :=
  forall k, (k < len)%nat -> I (trace k) = true.

Theorem invariant_sound : forall I trace n len,
  inv_obligations_fixed I trace n len = true <-> inv_holds I trace len.
Proof.
  intros I trace n len; unfold inv_obligations_fixed, inv_holds; rewrite forallb_forall; split.
  - intros H k Hk; apply H; apply in_seq; lia.
  - intros H k Hk; apply in_seq in Hk; apply H; lia.
Qed.

(** ** Names of copied locals *)

(** A name is a base and an optional numeric suffix: [(x, Some 4)] is
    [x_unfold_4]. *)
Definition name := (Z * option Z)%type.

Definition name_eqb (a b : name) : bool :=
  Z.eqb (fst a) (fst b) &&
  match snd a, snd b with
  | Some i, Some j => Z.eqb i j
  | None, None => true
  | _, _ => false
  end.

Definition copy_name_upstream (scope : list name) (base k : Z) : name := (base, Some k).

Definition max_suffix (scope : list name) (base : Z) : Z :=
  fold_right (fun nm acc => if Z.eqb (fst nm) base then
                              match snd nm with Some j => Z.max j acc | None => acc end
                            else acc) 0 scope.

Definition copy_name_fixed (scope : list name) (base k : Z) : name :=
  (base, Some (Z.max k (max_suffix scope base + 1))).

Lemma max_suffix_ge : forall scope base j, In (base, Some j) scope -> j <= max_suffix scope base.
Proof.
  induction scope as [|[b s] r IH]; simpl; intros base j I; [contradiction|].
  destruct I as [E|I].
  - inversion E; subst. rewrite Z.eqb_refl. lia.
  - pose proof (IH base j I). destruct (Z.eqb b base); [destruct s|]; lia.
Qed.

Theorem copy_name_fresh : forall scope base k, ~ In (copy_name_fixed scope base k) scope.
Proof.
  intros scope base k I; unfold copy_name_fixed in I.
  pose proof (max_suffix_ge _ _ _ I); lia.
Qed.

(** ** Gotos to a labelled loop *)

(** Statements carry ids; [labels id] is the label list of statement
    [id]; gotos are given by their target id. Unrolling the loop [lid]
    creates the block [bid]; the loop's labels move to [bid]. *)
Record lab_state : Type := mkLab {
  ls_labels : list (Z * list Z);
  ls_gotos : list Z
}.

Definition labels_of_id (s : lab_state) (id : Z) : list Z :=
  match find (fun p => Z.eqb (fst p) id) (ls_labels s) with Some (_, l) => l | None => [] end.

Definition move_labels (s : lab_state) (lid bid : Z) : list (Z * list Z) :=
  (bid, labels_of_id s lid) :: map (fun p => if Z.eqb (fst p) lid then (lid, []) else p) (ls_labels s).

(** [copies] gotos from the copied bodies, retargeted or not. *)
Definition retarget_upstream (s : lab_state) (lid bid : Z) (copies : list Z) : lab_state :=
  mkLab (move_labels s lid bid) (ls_gotos s ++ copies).

Definition retarget_fixed (s : lab_state) (lid bid : Z) (copies : list Z) : lab_state :=
  mkLab (move_labels s lid bid)
        (map (fun t => if Z.eqb t lid then bid else t) (ls_gotos s ++ copies)).

Definition labelled (s : lab_state) : Prop :=
  forall t, In t (ls_gotos s) -> labels_of_id s t <> [].

Lemma labels_move_bid : forall s lid bid, labels_of_id (mkLab (move_labels s lid bid) []) bid = labels_of_id s lid.
Proof. intros; unfold labels_of_id, move_labels; simpl; rewrite Z.eqb_refl; reflexivity. Qed.

Lemma labels_move_other : forall s lid bid t, t <> lid -> t <> bid ->
  labels_of_id (mkLab (move_labels s lid bid) []) t = labels_of_id s t.
Proof.
  intros s lid bid t D1 D2; unfold labels_of_id, move_labels; simpl.
  destruct (Z.eqb_spec bid t); [congruence|].
  induction (ls_labels s) as [|[i l] r IH]; simpl; auto.
  destruct (Z.eqb_spec i lid) as [->|Di]; simpl.
  - destruct (Z.eqb_spec lid t); [congruence|]. exact IH.
  - destruct (Z.eqb_spec i t); auto.
Qed.

(** Every goto of the input and of the copies targets either the loop
    (labelled) or another labelled statement distinct from [bid]. *)
Theorem retarget_labelled : forall s lid bid copies,
  lid <> bid -> labels_of_id s lid <> [] ->
  (forall t, In t (ls_gotos s ++ copies) -> t <> bid /\ labels_of_id s t <> []) ->
  labelled (retarget_fixed s lid bid copies).
Proof.
  intros s lid bid copies D Ll H t I; simpl in I.
  apply in_map_iff in I; destruct I as (t0 & E & I0).
  change (labels_of_id (mkLab (move_labels s lid bid) []) t <> []).
  destruct (Z.eqb t0 lid) eqn:Et.
  - apply Z.eqb_eq in Et. rewrite <- E. rewrite labels_move_bid; exact Ll.
  - apply Z.eqb_neq in Et. rewrite <- E. destruct (H t0 I0) as [Nb Lt]; rewrite labels_move_other; auto.
Qed.
