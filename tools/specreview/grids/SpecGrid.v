(** Grid search for the mutation harness of tools/specreview/mutate.py.

    Nothing here belongs to a verified stage. The file gives three things, and a stage's own file
    next to this one supplies the instances for that stage's types:

    - [SgDec]: propositions decided by a boolean, with the proof that the boolean decides them;
    - [SgCheck]: a search, over grids of values, for an instance that makes a statement false;
    - [SgDiff]: a comparison of two functions of the same type over grids of arguments.

    A search that finds nothing proves nothing: the grids are finite and small. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Local Open Scope Z_scope.

#[export] Set Typeclasses Depth 120.

(** * Decided propositions *)

Class SgDec (P : Prop) : Type := { sg_dec : bool; sg_dec_ok : sg_dec = true <-> P }.
Arguments sg_dec P {_}.
Arguments sg_dec_ok P {_}.

Lemma sg_true_ok : true = true <-> Logic.True.
Proof. split; intro; [exact I | reflexivity]. Qed.
#[export] Instance sg_dec_True : SgDec Logic.True := {| sg_dec := true; sg_dec_ok := sg_true_ok |}.

Lemma sg_false_ok : false = true <-> Logic.False.
Proof. split; intro H; [discriminate H | destruct H]. Qed.
#[export] Instance sg_dec_False : SgDec Logic.False := {| sg_dec := false; sg_dec_ok := sg_false_ok |}.

Lemma sg_and_ok (P Q : Prop) (b c : bool) :
  (b = true <-> P) -> (c = true <-> Q) -> (b && c = true <-> P /\ Q).
Proof. intros H1 H2. rewrite andb_true_iff. tauto. Qed.
#[export] Instance sg_dec_and (P Q : Prop) {HP : SgDec P} {HQ : SgDec Q} : SgDec (P /\ Q) :=
  {| sg_dec := sg_dec P && sg_dec Q; sg_dec_ok := sg_and_ok P Q _ _ (sg_dec_ok P) (sg_dec_ok Q) |}.

Lemma sg_or_ok (P Q : Prop) (b c : bool) :
  (b = true <-> P) -> (c = true <-> Q) -> (b || c = true <-> P \/ Q).
Proof. intros H1 H2. rewrite orb_true_iff. tauto. Qed.
#[export] Instance sg_dec_or (P Q : Prop) {HP : SgDec P} {HQ : SgDec Q} : SgDec (P \/ Q) :=
  {| sg_dec := sg_dec P || sg_dec Q; sg_dec_ok := sg_or_ok P Q _ _ (sg_dec_ok P) (sg_dec_ok Q) |}.

Lemma sg_not_ok (P : Prop) (b : bool) : (b = true <-> P) -> (negb b = true <-> ~ P).
Proof. intros H. destruct b; simpl; intuition congruence. Qed.
#[export] Instance sg_dec_not (P : Prop) {HP : SgDec P} : SgDec (~ P) :=
  {| sg_dec := negb (sg_dec P); sg_dec_ok := sg_not_ok P _ (sg_dec_ok P) |}.

Lemma sg_impl_ok (P Q : Prop) (b c : bool) :
  (b = true <-> P) -> (c = true <-> Q) -> (implb b c = true <-> (P -> Q)).
Proof. intros H1 H2. destruct b, c; simpl; intuition congruence. Qed.
#[export] Instance sg_dec_impl (P Q : Prop) {HP : SgDec P} {HQ : SgDec Q} : SgDec (P -> Q) | 20 :=
  {| sg_dec := implb (sg_dec P) (sg_dec Q); sg_dec_ok := sg_impl_ok P Q _ _ (sg_dec_ok P) (sg_dec_ok Q) |}.

Lemma sg_iff_ok (P Q : Prop) (b c : bool) :
  (b = true <-> P) -> (c = true <-> Q) -> (Bool.eqb b c = true <-> (P <-> Q)).
Proof. intros H1 H2. destruct b, c; simpl; intuition congruence. Qed.
#[export] Instance sg_dec_iff (P Q : Prop) {HP : SgDec P} {HQ : SgDec Q} : SgDec (P <-> Q) :=
  {| sg_dec := Bool.eqb (sg_dec P) (sg_dec Q); sg_dec_ok := sg_iff_ok P Q _ _ (sg_dec_ok P) (sg_dec_ok Q) |}.

#[export] Instance sg_dec_Zle (a b : Z) : SgDec (a <= b) := {| sg_dec := a <=? b; sg_dec_ok := Z.leb_le a b |}.
#[export] Instance sg_dec_Zlt (a b : Z) : SgDec (a < b) := {| sg_dec := a <? b; sg_dec_ok := Z.ltb_lt a b |}.

Lemma sg_Zge_ok (a b : Z) : (b <=? a) = true <-> a >= b.
Proof. rewrite Z.leb_le. lia. Qed.
#[export] Instance sg_dec_Zge (a b : Z) : SgDec (a >= b) := {| sg_dec := b <=? a; sg_dec_ok := sg_Zge_ok a b |}.

Lemma sg_Zgt_ok (a b : Z) : (b <? a) = true <-> a > b.
Proof. rewrite Z.ltb_lt. lia. Qed.
#[export] Instance sg_dec_Zgt (a b : Z) : SgDec (a > b) := {| sg_dec := b <? a; sg_dec_ok := sg_Zgt_ok a b |}.

(** Equality, for the types that have a boolean one. *)

Class SgEq (A : Type) : Type := { sg_eqb : A -> A -> bool; sg_eqb_ok : forall x y : A, sg_eqb x y = true <-> x = y }.

#[export] Instance sg_dec_eq (A : Type) {HA : SgEq A} (x y : A) : SgDec (x = y) :=
  {| sg_dec := sg_eqb x y; sg_dec_ok := sg_eqb_ok x y |}.

#[export] Instance sg_eq_Z : SgEq Z := {| sg_eqb := Z.eqb; sg_eqb_ok := Z.eqb_eq |}.
#[export] Instance sg_eq_bool : SgEq bool := {| sg_eqb := Bool.eqb; sg_eqb_ok := Bool.eqb_true_iff |}.

Definition sg_option_eqb {A : Type} {HA : SgEq A} (x y : option A) : bool :=
  match x, y with
  | Some a, Some b => sg_eqb a b
  | None, None => true
  | _, _ => false
  end.

Lemma sg_option_eqb_ok (A : Type) {HA : SgEq A} (x y : option A) : sg_option_eqb x y = true <-> x = y.
Proof.
  destruct x as [a|], y as [b|]; simpl.
  - rewrite sg_eqb_ok. split; intro K; [f_equal; exact K | inversion K; reflexivity].
  - split; intro K; discriminate K.
  - split; intro K; discriminate K.
  - split; intro; reflexivity.
Qed.
#[export] Instance sg_eq_option (A : Type) {HA : SgEq A} : SgEq (option A) :=
  {| sg_eqb := sg_option_eqb; sg_eqb_ok := sg_option_eqb_ok A |}.

Definition sg_pair_eqb {A B : Type} {HA : SgEq A} {HB : SgEq B} (x y : A * B) : bool :=
  sg_eqb (fst x) (fst y) && sg_eqb (snd x) (snd y).

Lemma sg_pair_eqb_ok (A B : Type) {HA : SgEq A} {HB : SgEq B} (x y : A * B) : sg_pair_eqb x y = true <-> x = y.
Proof.
  destruct x as [a b], y as [c d]; unfold sg_pair_eqb; simpl.
  rewrite andb_true_iff, !sg_eqb_ok.
  split; intro K; [destruct K as [K1 K2]; subst; reflexivity | inversion K; split; reflexivity].
Qed.
#[export] Instance sg_eq_pair (A B : Type) {HA : SgEq A} {HB : SgEq B} : SgEq (A * B) :=
  {| sg_eqb := sg_pair_eqb; sg_eqb_ok := sg_pair_eqb_ok A B |}.

(** A proposition given by cases. *)

Lemma sg_match_option_ok (A : Type) (o : option A) (PS : A -> Prop) (PN : Prop) (d : A -> bool) (b : bool) :
  (forall r, d r = true <-> PS r) -> (b = true <-> PN) ->
  (match o with Some r => d r | None => b end) = true <-> (match o with Some r => PS r | None => PN end).
Proof. intros H1 H2. destruct o; [apply H1 | exact H2]. Qed.
#[export] Instance sg_dec_match_option (A : Type) (o : option A) (PS : A -> Prop) (PN : Prop)
  {HS : forall r, SgDec (PS r)} {HN : SgDec PN} : SgDec (match o with Some r => PS r | None => PN end) :=
  {| sg_dec := match o with Some r => sg_dec (PS r) | None => sg_dec PN end;
     sg_dec_ok := sg_match_option_ok A o PS PN (fun r => sg_dec (PS r)) (sg_dec PN) (fun r => sg_dec_ok (PS r)) (sg_dec_ok PN) |}.

Lemma sg_if_ok (c : bool) (P Q : Prop) (b d : bool) :
  (b = true <-> P) -> (d = true <-> Q) -> (if c then b else d) = true <-> (if c then P else Q).
Proof. intros H1 H2. destruct c; assumption. Qed.
#[export] Instance sg_dec_if (c : bool) (P Q : Prop) {HP : SgDec P} {HQ : SgDec Q} : SgDec (if c then P else Q) :=
  {| sg_dec := if c then sg_dec P else sg_dec Q; sg_dec_ok := sg_if_ok c P Q _ _ (sg_dec_ok P) (sg_dec_ok Q) |}.

(** * Grids and values found *)

Inductive sg_val : Type := sg_v : forall A : Type, A -> sg_val.
Arguments sg_v {A} _.

Class SgGrid (A : Type) : Type := sg_grid : list A.
Arguments sg_grid A {_}.

#[export] Instance sg_grid_bool : SgGrid bool := [true; false].
#[export] Instance sg_grid_Z : SgGrid Z := [-9; -8; -5; -4; -3; -2; -1; 0; 1; 2; 3; 4; 5; 7; 8; 9; 16].
#[export] Instance sg_grid_option (A : Type) {HA : SgGrid A} : SgGrid (option A) := None :: map Some (sg_grid A).
#[export] Instance sg_grid_list_Z : SgGrid (list Z) := [[]; [0]; [-1; 1]; [-8; 8; 100]].

(** * Search for an instance that makes a statement false

    [sg_cex P] is [Some values] when the grid holds values for the quantified variables of [P],
    in the order they are bound, that make [P] false, and [None] when it holds none. A hypothesis
    is evaluated before the variables bound after it are enumerated. *)

Class SgCheck (P : Prop) : Type := sg_cex : option (list sg_val).
Arguments sg_cex P {_}.

Fixpoint sg_first {A : Type} (f : A -> option (list sg_val)) (l : list A) : option (list sg_val) :=
  match l with
  | [] => None
  | a :: rest =>
      match f a with
      | Some found => Some (sg_v a :: found)
      | None => sg_first f rest
      end
  end.

#[export] Instance sg_check_impl (H Q : Prop) {HH : SgDec H} {HQ : SgCheck Q} : SgCheck (H -> Q) | 5 :=
  if sg_dec H then sg_cex Q else None.

#[export] Instance sg_check_swap (A : Type) {HA : SgGrid A} (H : Prop) (Q : A -> Prop)
  {HQ : SgCheck (H -> forall a : A, Q a)} : SgCheck (forall a : A, H -> Q a) | 10 :=
  sg_cex (H -> forall a : A, Q a).

#[export] Instance sg_check_forall (A : Type) {HA : SgGrid A} (P : A -> Prop)
  {HP : forall a : A, SgCheck (P a)} : SgCheck (forall a : A, P a) | 20 :=
  sg_first (fun a => sg_cex (P a)) (sg_grid A).

#[export] Instance sg_check_and (P Q : Prop) {HP : SgCheck P} {HQ : SgCheck Q} : SgCheck (P /\ Q) | 30 :=
  match sg_cex P with
  | Some found => Some found
  | None => sg_cex Q
  end.

#[export] Instance sg_check_dec (P : Prop) {HP : SgDec P} : SgCheck P | 50 :=
  if sg_dec P then None else Some [].

#[export] Instance sg_check_some (A : Type) (o : option A) (P : A -> Prop) {HP : forall r : A, SgCheck (P r)} :
  SgCheck (forall r : A, o = Some r -> P r) | 2 :=
  match o with
  | Some r => option_map (cons (sg_v r)) (sg_cex (P r))
  | None => None
  end.

(** * Comparison of two functions *)

Inductive sg_verdict : Type :=
| Same            (* equal results wherever they were compared *)
| Representation  (* results written differently, with the same members where members were probed *)
| Wider           (* the second result has every probed member of the first, and more *)
| Differs         (* results that are not sets of values, and are not equal *)
| Drops.          (* the second result lacks a member of the first *)

Definition sg_rank (v : sg_verdict) : nat :=
  match v with
  | Same => 0
  | Representation => 1
  | Wider => 2
  | Differs => 3
  | Drops => 4
  end%nat.

Class SgDiff (A : Type) : Type := sg_diff : A -> A -> sg_verdict * list sg_val.

Fixpoint sg_worst {A B : Type} {HB : SgDiff B} (f g : A -> B) (l : list A) (acc : sg_verdict * list sg_val) :
  sg_verdict * list sg_val :=
  match l with
  | [] => acc
  | a :: rest =>
      let found := sg_diff (f a) (g a) in
      if Nat.ltb (sg_rank (fst acc)) (sg_rank (fst found))
      then
        match fst found with
        | Drops => (Drops, sg_v a :: snd found)
        | _ => sg_worst f g rest (fst found, sg_v a :: snd found)
        end
      else sg_worst f g rest acc
  end.

#[export] Instance sg_diff_fun (A B : Type) {HA : SgGrid A} {HB : SgDiff B} : SgDiff (A -> B) | 5 :=
  fun f g => sg_worst f g (sg_grid A) (Same, []).

#[export] Instance sg_diff_eq (A : Type) {HA : SgEq A} : SgDiff A | 50 :=
  fun x y => if sg_eqb x y then (Same, []) else (Differs, [sg_v x; sg_v y]).

(** * What the generated files print

    "unsupported": no instance covers the type or the statement. "timeout": the search was cut. *)

Ltac sg_print_computed c :=
  first
    [ timeout 20 (let r := eval vm_compute in c in idtac r)
    | idtac "timeout" ].

Ltac sg_diff_report orig mut :=
  first
    [ let c := constr:(sg_diff orig mut) in sg_print_computed c
    | idtac "unsupported" ].

Ltac sg_search S :=
  first
    [ let c := constr:(sg_cex S) in sg_print_computed c
    | idtac "unsupported" ].
