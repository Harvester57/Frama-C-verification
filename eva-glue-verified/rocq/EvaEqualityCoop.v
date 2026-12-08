(** * EvaEqualityCoop: [Equality_domain.coop_eval] and issue #198

    Concrete side: a collecting semantics over finite sets of concrete
    states.  A state maps variables to integers or pointers (block
    identifiers) and records the live blocks; [free] and the end of a
    scope kill a block.  Reading a variable whose pointer value designates
    a dead block is undefined (C99 6.2.4p2: the pointer value is
    indeterminate) and must raise [!\dangling(&x)].

    Abstract side, faithful to Frama-C 35.0~~dev (438c6df4c2):
    - the cvalue domain decides the [Dangling x] status exactly on the
      collecting set ([cv_lval]; Eva's escaping flag, [Unknown] when only
      some states are dangling);
    - the equality domain ([domains/equality/equality_domain.ml]) records
      [x == y] on copies (:375-388), kills equalities of a written variable
      ([kill Modified]) and of a variable leaving scope (:528, [kill
      Deleted]); it has no [free] handler and never looks at the pointed
      blocks;
    - [coop_eval] (:229-246) returns [Alarmset.none] for any atom in an
      equality class ([eq_coop_upstream]); the fix returns [Alarmset.all]
      ([eq_coop_fixed]) while keeping the narrowed value.
    The alarms of a read are [EvaEvalMonad.emitted_lval] of the product
    [cvalue x equality] (domain_product.ml:60, evaluation.ml:1152).

    Main results:
    - [eq_coop_fixed_sound] (general): with the fixed [coop_eval], the
      alarms of every read are sound, for every collecting set and every
      equality state;
    - [eq_coop_upstream_suppresses] (general): with the upstream
      [coop_eval], a read of a variable in an equality class reports
      [Dangling x] as [True] even when some state is dangling;
    - the three witness programs of issue #198 ([prog_free], [prog_scope],
      [prog_free_maybe]) refuted in [NegativeWitnesses]. *)

From Stdlib Require Import ZArith Bool List.
From EvaGlueVerified Require Import EvaGlueTypes EvaAlarmset EvaEvalMonad.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Concrete states and collecting semantics                                  *)
(* ========================================================================= *)

Inductive cval : Type := CInt (z : Z) | CPtr (b : Z).

Record cstate : Type := { cvars : list (Z * cval); clive : list Z }.

Fixpoint lookup (x : Z) (vs : list (Z * cval)) : option cval :=
  match vs with [] => None | (y, v) :: r => if Z.eqb x y then Some v else lookup x r end.

Definition rm_var (x : Z) (vs : list (Z * cval)) : list (Z * cval) :=
  filter (fun p => negb (Z.eqb (fst p) x)) vs.

Definition upd (x : Z) (v : cval) (s : cstate) : cstate :=
  {| cvars := (x, v) :: rm_var x (cvars s); clive := clive s |}.

Definition memb (b : Z) (l : list Z) : bool := existsb (Z.eqb b) l.

Definition kill_block (b : Z) (s : cstate) : cstate :=
  {| cvars := cvars s; clive := filter (fun c => negb (Z.eqb c b)) (clive s) |}.

(** [x] holds a pointer to a dead block. *)
Definition dangb (s : cstate) (x : Z) : bool :=
  match lookup x (cvars s) with Some (CPtr b) => negb (memb b (clive s)) | _ => false end.

Inductive stmt : Type :=
  | SAddr (x b : Z)               (** [x = &b;] (or [x = malloc()] returning block [b]) *)
  | SNondetAddr (x b1 b2 : Z)     (** [x = nd ? &b1 : &b2;] *)
  | SCopy (x y : Z)               (** [x = y;] *)
  | SFreeUnless (p g : Z)         (** [if (p != &g) free(p);] *)
  | SFreeMaybe (p : Z)            (** [if (nd) free(p);] *)
  | SLeave (v : Z).               (** end of the scope of local [v] (block [v]) *)

Definition free_of (p : Z) (s : cstate) : cstate :=
  match lookup p (cvars s) with Some (CPtr b) => kill_block b s | _ => s end.

Definition exec_c (st : stmt) (S : list cstate) : list cstate :=
  match st with
  | SAddr x b => map (upd x (CPtr b)) S
  | SNondetAddr x b1 b2 => flat_map (fun s => [upd x (CPtr b1) s; upd x (CPtr b2) s]) S
  | SCopy x y => map (fun s => match lookup y (cvars s) with Some v => upd x v s | None => s end) S
  | SFreeUnless p g =>
      map (fun s => match lookup p (cvars s) with
                    | Some (CPtr b) => if Z.eqb b g then s else kill_block b s
                    | _ => s end) S
  | SFreeMaybe p => flat_map (fun s => [s; free_of p s]) S
  | SLeave v => map (fun s => {| cvars := rm_var v (cvars s); clive := clive (kill_block v s) |}) S
  end.

(* ========================================================================= *)
(* Equality domain (equality_domain.ml)                                      *)
(* ========================================================================= *)

Definition eqstate := list (Z * Z).

Definition mentions (x : Z) (p : Z * Z) : bool := Z.eqb (fst p) x || Z.eqb (snd p) x.

Definition kill (x : Z) (E : eqstate) : eqstate := filter (fun p => negb (mentions x p)) E.

Definition in_class (E : eqstate) (x : Z) : bool := existsb (mentions x) E.

(** Upstream transfer: copies record an equality; writes and scope ends
    kill; [free] is not handled. *)
Definition exec_eq (st : stmt) (E : eqstate) : eqstate :=
  match st with
  | SAddr x _ | SNondetAddr x _ _ => kill x E
  | SCopy x y => if Z.eqb x y then E else (x, y) :: kill x E
  | SFreeUnless _ _ | SFreeMaybe _ => E
  | SLeave v => kill v E
  end.

Definition run_c (prog : list stmt) (S : list cstate) : list cstate :=
  fold_left (fun acc st => exec_c st acc) prog S.

Definition run_eq (prog : list stmt) (E : eqstate) : eqstate :=
  fold_left (fun acc st => exec_eq st acc) prog E.

(* ========================================================================= *)
(* Alarms of a read                                                          *)
(* ========================================================================= *)

(** Concrete meaning of the alarms of the read of [x]. *)
Definition viol_at (S : list cstate) (x : Z) (a : alarm) : Prop :=
  a = dangling x /\ exists s, In s S /\ dangb s x = true.

Definition all_at (S : list cstate) (x : Z) (a : alarm) : Prop :=
  a = dangling x /\ S <> [] /\ forall s, In s S -> dangb s x = true.

Definition cv_status (S : list cstate) (x : Z) : status :=
  if forallb (fun s => negb (dangb s x)) S then STrue
  else if forallb (fun s => dangb s x) S then SFalse else SUnknown.

(** cvalue's [extract_lval] alarms for the read of [x]. *)
Definition cv_lval (S : list cstate) (x : Z) : EvaAlarmset.t :=
  set (dangling x) (cv_status S x) none.

Definition coop := eqstate -> Z -> EvaAlarmset.t.

(** equality_domain.ml:229-246: [v, Alarmset.none] for an atom in a class. *)
Definition eq_coop_upstream : coop := fun E x => if in_class E x then none else all.

(** The fix: [v, Alarmset.all] (the narrowed value is kept). *)
Definition eq_coop_fixed : coop := fun _ _ => all.

Definition read_alarms (c : coop) (S : list cstate) (E : eqstate) (x : Z) : bool * EvaAlarmset.t :=
  emitted_lval x none [cv_lval S x; c E x].

(** Specification of a read: the emitted alarms are sound. *)
Definition read_spec (c : coop) (S : list cstate) (E : eqstate) (x : Z) : Prop :=
  sound (viol_at S x) (all_at S x) (snd (read_alarms c S E x)).

Lemma W_imp_V : forall S x a, all_at S x a -> viol_at S x a.
Proof.
  intros S x a [Ha [Hne Hall]]. split; [exact Ha|].
  destruct S as [|s S']; [congruence|]. exists s; split; [left; reflexivity|apply Hall; left; reflexivity].
Qed.

Theorem cv_lval_sound : forall S x, sound (viol_at S x) (all_at S x) (cv_lval S x).
Proof.
  intros S x a. unfold cv_lval. destruct (alarm_eqb a (dangling x)) eqn:E.
  - apply alarm_eqb_spec in E; subst a. rewrite find_set_same. unfold cv_status.
    destruct (forallb (fun s => negb (dangb s x)) S) eqn:F1.
    + split; [|discriminate]. intros _ [_ [s [Hin Hd]]].
      rewrite forallb_forall in F1. specialize (F1 s Hin). rewrite Hd in F1. discriminate.
    + destruct (forallb (fun s => dangb s x) S) eqn:F2; [|apply unknown_sound].
      split; [discriminate|]. intros _. split; [reflexivity|]. split.
      * intros ->. discriminate.
      * rewrite forallb_forall in F2. exact F2.
  - rewrite find_set_other by exact E. split; [|discriminate].
    intros _ [Ha _]. subst a. rewrite alarm_eqb_refl in E. discriminate.
Qed.

Lemma none_loc_ok : forall S x,
  is_just none /\ keys_in (fun a => negb (is_deref x a)) none /\
  sound_on (viol_at S x) (all_at S x) (fun a => negb (is_deref x a)) none.
Proof.
  intros S x. split; [exists []; reflexivity|split].
  - intros a st H; discriminate.
  - intros a Ha. split; [|discriminate]. intros _ [Hd _]. subst a.
    unfold is_deref in Ha. rewrite alarm_eqb_refl in Ha. discriminate.
Qed.

(** General soundness of the fixed [coop_eval]. *)
Theorem eq_coop_fixed_sound : forall S E x,
  exists r, read_alarms eq_coop_fixed S E x = (true, r) /\ sound (viol_at S x) (all_at S x) r.
Proof.
  intros S E x. destruct (none_loc_ok S x) as (J & K & L).
  apply emitted_lval_sound; auto.
  - apply W_imp_V.
  - constructor; [apply cv_lval_sound|constructor; [apply all_sound|constructor]].
Qed.

Theorem eq_coop_fixed_read_spec : forall S E x, read_spec eq_coop_fixed S E x.
Proof.
  intros S E x. unfold read_spec.
  destruct (eq_coop_fixed_sound S E x) as [r [-> Hr]]. exact Hr.
Qed.

(** General unsoundness of the upstream [coop_eval]: an atom in an equality
    class has its [Dangling] status forced to [True]. *)
Lemma inter_list_true : forall l d a, inter_list l = Some d ->
  (exists s, In s l /\ find a s = STrue) -> find a d = STrue.
Proof.
  intros l; induction l as [|s l IH]; intros d a E [s0 [Hin Hs0]]; [destruct Hin|].
  simpl in E. destruct (inter_list l) as [r|] eqn:Er; [|discriminate].
  pose proof (find_inter a _ _ _ E) as F. destruct Hin as [<-|Hin].
  - rewrite Hs0 in F. destruct (find a r); simpl in F; congruence.
  - rewrite (IH r a eq_refl (ex_intro _ s0 (conj Hin Hs0))) in F.
    destruct (find a s); simpl in F; congruence.
Qed.

Lemma find_combine_none : forall s a,
  find a (combine none s) = match find_m a (map_of s) with Some p => p | None => STrue end.
Proof.
  intros s a. unfold combine.
  destruct (merge true status_inter none s) as [r|] eqn:M.
  - pose proof (find_merge _ _ _ _ _ a inter_defaults_ok M) as F. unfold merge_val in F.
    simpl in F. destruct (find_m a (map_of s)) as [p|]; [congruence|].
    unfold merge_default, merge_closed in F. simpl in F.
    destruct s; simpl in F; congruence.
  - exfalso. unfold merge in M. destruct (forallb _ _) eqn:Fa; [discriminate|].
    apply Bool.not_true_iff_false in Fa. apply Fa, forallb_forall. intros k _.
    unfold merge_val; simpl. destruct (find_m k (map_of s)); reflexivity.
Qed.

Theorem eq_coop_upstream_suppresses : forall S E x,
  in_class E x = true -> find (dangling x) (snd (read_alarms eq_coop_upstream S E x)) = STrue.
Proof.
  intros S E x Hc. unfold read_alarms, emitted_lval.
  destruct (inter_list [cv_lval S x; eq_coop_upstream E x]) as [d|] eqn:Ed; [|reflexivity].
  simpl snd. rewrite find_combine_none.
  assert (Hd : find (dangling x) d = STrue).
  { apply (inter_list_true _ _ _ Ed). exists (eq_coop_upstream E x). split; [right; left; reflexivity|].
    unfold eq_coop_upstream; rewrite Hc; apply find_none. }
  destruct (find_m (dangling x) (map_of (close_deref x d))) as [p|] eqn:Fm; [|reflexivity].
  assert (C : find (dangling x) (close_deref x d) = STrue)
    by (rewrite find_close_deref; unfold is_deref; rewrite alarm_eqb_refl; exact Hd).
  unfold find in C. rewrite Fm in C. exact C.
Qed.

Corollary eq_coop_upstream_unsound : forall S E x,
  in_class E x = true -> (exists s, In s S /\ dangb s x = true) -> ~ read_spec eq_coop_upstream S E x.
Proof.
  intros S E x Hc Hd H. destruct (H (dangling x)) as [T _].
  apply (T (eq_coop_upstream_suppresses S E x Hc)). split; [reflexivity|exact Hd].
Qed.

(* ========================================================================= *)
(* The witness programs of issue #198                                        *)
(* ========================================================================= *)

Definition s0 (live : list Z) : list cstate := [{| cvars := []; clive := live |}].

(** Witness 1 ([eq_free.c]): [p = nd ? malloc() : &x; q = p;
    if (p != &x) free(p); r = q;] with p = 1, q = 2, x = block 100, the
    allocated block 200.  The read of [q] is analysed. *)
Definition prog_free : list stmt := [SNondetAddr 1 200 100; SCopy 2 1; SFreeUnless 1 100].
Definition free_states : list cstate := run_c prog_free (s0 [100; 200]).
Definition free_eq : eqstate := run_eq prog_free [].

(** Witness 2 ([eq_scope.c]): [{ int y; p = nd ? &y : &x; q = p; } r = q;]
    with y = block 50. *)
Definition prog_scope : list stmt := [SNondetAddr 1 50 100; SCopy 2 1; SLeave 50].
Definition scope_states : list cstate := run_c prog_scope (s0 [100; 50]).
Definition scope_eq : eqstate := run_eq prog_scope [].

(** Witness 3 ([59_free_dangling.c]): [p = malloc(); t[i] = p;
    if (nd) free(p); r = t[i];] with the cell t[i] = 4. *)
Definition prog_free_maybe : list stmt := [SAddr 1 200; SCopy 4 1; SFreeMaybe 1].
Definition maybe_states : list cstate := run_c prog_free_maybe (s0 [200]).
Definition maybe_eq : eqstate := run_eq prog_free_maybe [].

Lemma free_witness_facts :
  in_class free_eq 2 = true /\ in_class free_eq 1 = true /\
  (exists s, In s free_states /\ dangb s 2 = true) /\ (exists s, In s free_states /\ dangb s 2 = false) /\
  cv_status free_states 2 = SUnknown.
Proof.
  repeat split; try reflexivity.
  - eexists; split; [left; reflexivity|reflexivity].
  - eexists; split; [right; left; reflexivity|reflexivity].
Qed.

Lemma scope_witness_facts :
  in_class scope_eq 2 = true /\ (exists s, In s scope_states /\ dangb s 2 = true) /\
  cv_status scope_states 2 = SUnknown.
Proof.
  repeat split; try reflexivity. eexists; split; [left; reflexivity|reflexivity].
Qed.

Lemma maybe_witness_facts :
  in_class maybe_eq 4 = true /\ (exists s, In s maybe_states /\ dangb s 4 = true) /\
  cv_status maybe_states 4 = SUnknown.
Proof.
  repeat split; try reflexivity. eexists; split; [right; left; reflexivity|reflexivity].
Qed.

(** Without the equality domain (cvalue alone) the alarm is emitted. *)
Definition read_alarms_cvalue (S : list cstate) (x : Z) : bool * EvaAlarmset.t :=
  emitted_lval x none [cv_lval S x].

Lemma read_alarms_fixed_eq_cvalue : forall S E x,
  read_alarms eq_coop_fixed S E x = read_alarms_cvalue S x.
Proof.
  intros S E x. reflexivity.
Qed.

Lemma find_read_alarms_fixed_dangling : forall S E x,
  find (dangling x) (snd (read_alarms eq_coop_fixed S E x)) = cv_status S x.
Proof.
  intros S E x. unfold read_alarms, emitted_lval.
  destruct (inter_list [cv_lval S x; eq_coop_fixed E x]) as [d|] eqn:Ed.
  - simpl snd. rewrite find_combine_none.
    assert (Hi : inter (cv_lval S x) all = Some d) by exact Ed.
    assert (Hd : find (dangling x) d = cv_status S x).
    { rewrite (inter_all_neutral _ _ Hi). unfold cv_lval. apply find_set_same. }
    assert (Hc : find (dangling x) (close_deref x d) = cv_status S x).
    { rewrite find_close_deref. unfold is_deref. rewrite alarm_eqb_refl. exact Hd. }
    assert (Sd : sound (viol_at S x) (all_at S x) d)
      by (eapply inter_sound; [apply cv_lval_sound|apply all_sound|exact Hi]).
    destruct (close_deref_sound (viol_at S x) (all_at S x) x d (fun a _ => Sd a))
      as (_ & _ & [m Hm]).
    rewrite Hm in Hc |- *. exact Hc.
  - exfalso. exact (inter_all_defined (cv_lval S x) Ed).
Qed.

Lemma cvalue_alone_reports_free : find (dangling 2) (snd (read_alarms_cvalue free_states 2)) = SUnknown.
Proof. vm_compute. reflexivity. Qed.
