(** * CtUnrollAnnot: annotations, names and labels under [-ulevel]

    Complements [CtUnroll] (statement semantics) with the parts of
    [unfold_loops.ml] that the statement semantics does not see:

    - [LoopEntry] and loop invariants: modeled over an explicit
      unrolled-loop annotation structure ([unrolled_loop]) carrying
      [n] unrolled copies (each with rebound logic labels and per-copy
      invariant assertions) plus a residual loop (whose own [ULoopEntry]
      denotes the state at iteration [n]).
      - [unroll_annot_fixed] rebinds [ULoopEntry] to the pre-unroll
        entry label [linit] in every copy AND in the residual loop, and
        emits loop invariants as assertions on every unrolled copy as
        well as on the residual loop ([loopentry_sound],
        [invariant_sound]).
      - [unroll_annot_upstream] skips the residual loop during
        [update_loop_entry] ([unfold_loops.ml:259-272,645-648], #246)
        and keeps loop invariants only on the residual loop
        ([unfold_loops.ml:603-609], #250).
    - names of copied locals: [vname_unfold_k] from a global counter
      with no freshness check ([unfold_loops.ml:87-100], #251);
      [copy_name_fixed] is fresh against the scope ([copy_name_fresh]).
    - gotos to the labelled loop: the loop's labels move to the new
      block but copied gotos keep the loop statement as target
      ([unfold_loops.ml:376,529-552,653-657], #252);
      [retarget_fixed] retargets them while preserving both label
      validity and exact target label sets ([retarget_labelled]).

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.

(** ** [LoopEntry] and loop invariants over unrolled-loop annotations *)

(** [trace k] is the state at the [k]-th visit of the annotated point
    (head of iteration [k]); [P entry cur] is an annotation. *)
Definition ann := Z -> Z -> bool.

Inductive ulab : Type :=
  | ULoopEntry
  | UHere
  | ULab (l : Z).

Record loop_annot : Type := mkLA {
  la_lab : ulab;
  la_pred : ann
}.

Record unrolled_loop : Type := mkUL {
  ul_copies : list (list loop_annot * list (Z -> bool));
  ul_res_annots : list loop_annot;
  ul_res_invs : list (Z -> bool)
}.

Definition rebind_ulab (linit : Z) (u : ulab) : ulab :=
  match u with ULoopEntry => ULab linit | u => u end.

Definition rebind_la (linit : Z) (a : loop_annot) : loop_annot :=
  mkLA (rebind_ulab linit (la_lab a)) (la_pred a).

(** Verified unrolling pass on annotations: rebinds [ULoopEntry] in
    every copy AND in the residual loop, and duplicates invariants as
    per-copy assertions. *)
Definition unroll_annot_fixed (linit : Z) (n : nat) (annots : list loop_annot) (invs : list (Z -> bool)) : unrolled_loop :=
  let rebound := map (rebind_la linit) annots in
  mkUL (repeat (rebound, invs) n) rebound invs.

(** Faithful upstream pass ([unfold_loops.ml:259-272,603-609,645-648]):
    rebinds [ULoopEntry] in copies only (residual [Loop] is skipped by
    [vstmt_aux]), and keeps invariants on the residual loop only. *)
Definition unroll_annot_upstream (linit : Z) (n : nat) (annots : list loop_annot) (invs : list (Z -> bool)) : unrolled_loop :=
  let rebound := map (rebind_la linit) annots in
  mkUL (repeat (rebound, []) n) annots invs.

(** Evaluate a logic label reference at iteration [k] given the loop's
    entry iteration [loop_entry_k] and the pre-unroll label [linit]. *)
Definition eval_ulab (linit : Z) (trace : nat -> Z) (loop_entry_k k : nat) (u : ulab) : Z :=
  match u with
  | ULoopEntry => trace loop_entry_k
  | UHere => trace k
  | ULab l => if Z.eqb l linit then trace O else trace k
  end.

Definition eval_la (linit : Z) (trace : nat -> Z) (loop_entry_k k : nat) (a : loop_annot) : bool :=
  la_pred a (eval_ulab linit trace loop_entry_k k (la_lab a)) (trace k).

(** Obligations of an [unrolled_loop] over iterations [0 .. len-1]. *)
Definition eval_ul_annots (linit : Z) (ul : unrolled_loop) (trace : nat -> Z) (len : nat) : bool :=
  let n := length (ul_copies ul) in
  forallb (fun k =>
    match nth_error (ul_copies ul) k with
    | Some (ans, _) => forallb (eval_la linit trace O k) ans
    | None => forallb (eval_la linit trace n k) (ul_res_annots ul)
    end) (seq 0 len).

Definition eval_ul_invs (ul : unrolled_loop) (trace : nat -> Z) (len : nat) : bool :=
  forallb (fun k =>
    match nth_error (ul_copies ul) k with
    | Some (_, invs) => forallb (fun I => I (trace k)) invs
    | None => forallb (fun I => I (trace k)) (ul_res_invs ul)
    end) (seq 0 len).

Definition orig_annots (linit : Z) (annots : list loop_annot) (trace : nat -> Z) (len : nat) : bool :=
  forallb (fun k => forallb (eval_la linit trace O k) annots) (seq 0 len).

Definition linit_fresh_la (linit : Z) (a : loop_annot) : Prop := la_lab a <> ULab linit.

Lemma eval_rebind_la : forall linit trace loop_entry_k k a,
  linit_fresh_la linit a ->
  eval_la linit trace loop_entry_k k (rebind_la linit a) = eval_la linit trace O k a.
Proof.
  intros linit trace loop_entry_k k [u P] F; unfold eval_la, rebind_la, eval_ulab; simpl in *.
  destruct u as [| |l]; simpl; [rewrite Z.eqb_refl; reflexivity|reflexivity|].
  destruct (Z.eqb_spec l linit); [subst; exfalso; apply F; reflexivity|reflexivity].
Qed.

Lemma forallb_rebind_la : forall linit trace loop_entry_k k annots,
  (forall a, In a annots -> linit_fresh_la linit a) ->
  forallb (eval_la linit trace loop_entry_k k) (map (rebind_la linit) annots) =
  forallb (eval_la linit trace O k) annots.
Proof.
  intros linit trace loop_entry_k k annots; induction annots as [|a r IH]; intros F; [reflexivity|].
  cbn [map forallb].
  rewrite eval_rebind_la by (apply F; left; reflexivity).
  rewrite IH by (intros a0 I; apply F; right; exact I).
  reflexivity.
Qed.

Lemma nth_error_repeat_some : forall {A} (x : A) n k,
  (k < n)%nat -> nth_error (repeat x n) k = Some x.
Proof.
  intros A x n; induction n as [|n IH]; intros k Hk; [lia|].
  destruct k as [|k]; simpl; [reflexivity|apply IH; lia].
Qed.

Lemma nth_error_repeat_none : forall {A} (x : A) n k,
  (n <= k)%nat -> nth_error (repeat x n) k = None.
Proof.
  intros A x n; induction n as [|n IH]; intros k Hk; simpl; [destruct k; reflexivity|].
  destruct k as [|k]; [lia|apply IH; lia].
Qed.

Lemma forallb_ext : forall {A} (f g : A -> bool) l,
  (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof.
  intros A f g l; induction l as [|a r IH]; intros H; simpl; [reflexivity|].
  rewrite H by (left; reflexivity); rewrite IH by (intros; apply H; right; assumption); reflexivity.
Qed.

Theorem unroll_annot_loopentry_sound : forall linit n annots invs trace len,
  (forall a, In a annots -> linit_fresh_la linit a) ->
  eval_ul_annots linit (unroll_annot_fixed linit n annots invs) trace len =
  orig_annots linit annots trace len.
Proof.
  intros linit n annots invs trace len F; unfold eval_ul_annots, orig_annots, unroll_annot_fixed; simpl.
  apply forallb_ext; intros k _.
  destruct (Nat.ltb_spec k n) as [Hk|Hk].
  - rewrite nth_error_repeat_some by exact Hk. apply forallb_rebind_la; exact F.
  - rewrite nth_error_repeat_none by exact Hk. apply forallb_rebind_la; exact F.
Qed.

(** Entry-state lookup induced by the verified and upstream passes on a
    single [ULoopEntry] annotation (keeps flat API compatibility). *)
Definition entry_of_ul (linit : Z) (ul : unrolled_loop) (trace : nat -> Z) (k : nat) : Z :=
  let n := length (ul_copies ul) in
  match nth_error (ul_copies ul) k with
  | Some (a :: _, _) => eval_ulab linit trace O k (la_lab a)
  | _ => match ul_res_annots ul with
         | a :: _ => eval_ulab linit trace n k (la_lab a)
         | [] => trace n
         end
  end.

Definition dummy_la : loop_annot := mkLA ULoopEntry (fun _ _ => true).

Definition entry_fixed (trace : nat -> Z) (n k : nat) : Z :=
  entry_of_ul 0 (unroll_annot_fixed 0 n [dummy_la] []) trace k.

Definition entry_upstream (trace : nat -> Z) (n k : nat) : Z :=
  entry_of_ul 0 (unroll_annot_upstream 0 n [dummy_la] []) trace k.

(** Obligations of the annotation for the iterations [0 .. len-1]. *)
Definition obligations (entry : (nat -> Z) -> nat -> nat -> Z) (P : ann) (trace : nat -> Z)
  (n len : nat) : bool :=
  forallb (fun k => P (entry trace n k) (trace k)) (seq 0 len).

Definition original_obligations (P : ann) (trace : nat -> Z) (len : nat) : bool :=
  forallb (fun k => P (trace O) (trace k)) (seq 0 len).

Lemma entry_fixed_eq : forall trace n k, entry_fixed trace n k = trace O.
Proof.
  intros trace n k; unfold entry_fixed, entry_of_ul, unroll_annot_fixed; simpl.
  destruct (Nat.ltb_spec k n) as [Hk|Hk].
  - rewrite nth_error_repeat_some by exact Hk; reflexivity.
  - rewrite nth_error_repeat_none by exact Hk; reflexivity.
Qed.

Theorem loopentry_sound : forall P trace n len,
  obligations entry_fixed P trace n len = original_obligations P trace len.
Proof.
  intros P trace n len; unfold obligations, original_obligations.
  apply forallb_ext; intros k _; rewrite entry_fixed_eq; reflexivity.
Qed.

(** ** Invariants *)

Definition inv_obligations_fixed (I : Z -> bool) (trace : nat -> Z) (n len : nat) : bool :=
  eval_ul_invs (unroll_annot_fixed 0 n [] [I]) trace len.

Definition inv_obligations_upstream (I : Z -> bool) (trace : nat -> Z) (n len : nat) : bool :=
  eval_ul_invs (unroll_annot_upstream 0 n [] [I]) trace len.

Definition inv_holds (I : Z -> bool) (trace : nat -> Z) (len : nat) : Prop :=
  forall k, (k < len)%nat -> I (trace k) = true.

Lemma eval_ul_invs_fixed : forall I trace n len,
  eval_ul_invs (unroll_annot_fixed 0 n [] [I]) trace len = forallb (fun k => I (trace k)) (seq 0 len).
Proof.
  intros I trace n len; unfold eval_ul_invs, unroll_annot_fixed; simpl.
  apply forallb_ext; intros k _.
  destruct (Nat.ltb_spec k n) as [Hk|Hk].
  - rewrite nth_error_repeat_some by exact Hk; simpl; rewrite andb_true_r; reflexivity.
  - rewrite nth_error_repeat_none by exact Hk; simpl; rewrite andb_true_r; reflexivity.
Qed.

Theorem invariant_sound : forall I trace n len,
  inv_obligations_fixed I trace n len = true <-> inv_holds I trace len.
Proof.
  intros I trace n len; unfold inv_obligations_fixed, inv_holds.
  rewrite eval_ul_invs_fixed, forallb_forall; split.
  - intros H k Hk; apply H; apply in_seq; lia.
  - intros H k Hk; apply in_seq in Hk; apply H; lia.
Qed.

(** ** Names of copied locals *)

(** A name is a base and an optional numeric suffix: [(x, Some 4)] is
    [x_unfold_4]. *)
Definition name := (Z * option Z)%type.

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

(** Statements carry ids; [labels_of_id s id] is the label list of
    statement [id]; gotos are given by their target id. Unrolling the
    loop [lid] creates the block [bid]; the loop's labels move to [bid]. *)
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

(** Strengthened specification: every goto still targets a labelled
    statement AND the list of labels reached by every goto (position by
    position) is preserved identically. *)
Definition retarget_preserves (s : lab_state) (copies : list Z) (s' : lab_state) : Prop :=
  labelled s' /\
  map (labels_of_id s') (ls_gotos s') = map (labels_of_id s) (ls_gotos s ++ copies).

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
    (labelled) or another labelled statement distinct from [bid];
    [retarget_fixed] preserves both validity and exact target labels. *)
Theorem retarget_labelled : forall s lid bid copies,
  lid <> bid -> labels_of_id s lid <> [] ->
  (forall t, In t (ls_gotos s ++ copies) -> t <> bid /\ labels_of_id s t <> []) ->
  retarget_preserves s copies (retarget_fixed s lid bid copies).
Proof.
  intros s lid bid copies D Ll H; split.
  - intros t I; simpl in I.
    apply in_map_iff in I; destruct I as (t0 & E & I0).
    change (labels_of_id (mkLab (move_labels s lid bid) []) t <> []).
    destruct (Z.eqb t0 lid) eqn:Et.
    + apply Z.eqb_eq in Et. rewrite <- E. rewrite labels_move_bid; exact Ll.
    + apply Z.eqb_neq in Et. rewrite <- E. destruct (H t0 I0) as [Nb Lt]; rewrite labels_move_other; auto.
  - unfold retarget_fixed; simpl; rewrite map_map.
    apply map_ext_in; intros t0 I0.
    change (labels_of_id (mkLab (move_labels s lid bid) []) (if t0 =? lid then bid else t0) = labels_of_id s t0).
    destruct (Z.eqb_spec t0 lid) as [->|Ne].
    + apply labels_move_bid.
    + destruct (H t0 I0) as [Nb _]; apply labels_move_other; auto.
Qed.
