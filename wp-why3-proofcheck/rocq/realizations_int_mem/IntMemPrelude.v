(** * IntMemPrelude: Track B Rocq 9.2 prelude for discrete Frama-C WP Why3 realizations.

    Provides constructive, axiom-free models of Why3 standard theories used by
    the 10 discrete [frama_c_wp/*.mlw] files:
    - [int.Int], [int.ComputerDivision], [int.EuclideanDivision]
    - [bool.Bool]
    - [map.Map], [map.Const]
    - [list.List], [list.Length], [list.Append], [list.HdTl], [list.Nth]
    - [set.Set]

    Every definition and lemma in this prelude is strictly constructive and
    [Closed under the global context] (zero [Reals], zero [Classical], zero
    custom axioms). *)

From Stdlib Require Export ZArith Lia Bool List.
Export ListNotations.
Open Scope Z_scope.

(** Split conjunctions and equivalences. *)
Ltac wp_splits :=
  repeat match goal with
  | |- _ /\ _ => split
  | |- _ <-> _ => split
  end.

(* ========================================================================= *)
(* Inhabited types (mirrors Why3's logic convention that all types are       *)
(* non-empty, constructively without Hilbert's epsilon / Classical)          *)
(* ========================================================================= *)

Class Inhabited (A : Type) : Type := {
  default_val : A
}.

#[export] Instance Inhabited_Z : Inhabited Z := { default_val := 0 }.
#[export] Instance Inhabited_bool : Inhabited bool := { default_val := false }.
#[export] Instance Inhabited_nat : Inhabited nat := { default_val := 0%nat }.
#[export] Instance Inhabited_unit : Inhabited unit := { default_val := tt }.
#[export] Instance Inhabited_option (A : Type) : Inhabited (option A) := { default_val := None }.
#[export] Instance Inhabited_list (A : Type) : Inhabited (list A) := { default_val := nil }.
#[export] Instance Inhabited_fun (A B : Type) `{Inhabited B} : Inhabited (A -> B) :=
  { default_val := fun _ => default_val }.
#[export] Instance Inhabited_prod (A B : Type) `{Inhabited A} `{Inhabited B} : Inhabited (A * B) :=
  { default_val := (default_val, default_val) }.

(* ========================================================================= *)
(* Decidable equality (constructive support for total map updates)           *)
(* ========================================================================= *)

Class DecEq (K : Type) : Type := {
  dec_eqb : K -> K -> bool;
  dec_eqb_spec : forall x y : K, dec_eqb x y = true <-> x = y
}.

#[export] Instance DecEq_Z : DecEq Z := {
  dec_eqb := Z.eqb;
  dec_eqb_spec := Z.eqb_eq
}.

#[export] Instance DecEq_bool : DecEq bool := {
  dec_eqb := Bool.eqb;
  dec_eqb_spec := Bool.eqb_true_iff
}.

#[export] Instance DecEq_nat : DecEq nat := {
  dec_eqb := Nat.eqb;
  dec_eqb_spec := Nat.eqb_eq
}.

Lemma dec_eqb_refl : forall {K : Type} `{DecEq K} (x : K), dec_eqb x x = true.
Proof. intros K H x. apply dec_eqb_spec. reflexivity. Qed.

Lemma dec_eqb_neq : forall {K : Type} `{DecEq K} (x y : K), dec_eqb x y = false <-> x <> y.
Proof.
  intros K H x y. split.
  - intros Hf Heq. subst. rewrite dec_eqb_refl in Hf. discriminate.
  - intros Hneq. destruct (dec_eqb x y) eqn:E; [|reflexivity].
    apply (proj1 (dec_eqb_spec x y)) in E. contradiction.
Qed.

(* ========================================================================= *)
(* Why3 int.ComputerDivision (C99 truncated-toward-zero division)            *)
(* ========================================================================= *)

Module ComputerDivision.
  Definition div (x y : Z) : Z := Z.quot x y.
  Definition cmod (x y : Z) : Z := Z.rem x y.

  Lemma div_mod : forall x y : Z, y <> 0 -> x = y * div x y + cmod x y.
  Proof. intros x y Hy. unfold div, cmod. apply Z.quot_rem. exact Hy. Qed.

  Lemma div_nonneg : forall x y : Z, 0 <= x -> 0 < y -> div x y = x / y.
  Proof. intros x y Hx Hy. unfold div. apply Z.quot_div_nonneg; lia. Qed.

  Lemma mod_nonneg : forall x y : Z, 0 <= x -> 0 < y -> cmod x y = x mod y.
  Proof. intros x y Hx Hy. unfold cmod. apply Z.rem_mod_nonneg; lia. Qed.
End ComputerDivision.

(* ========================================================================= *)
(* Why3 int.EuclideanDivision                                                *)
(* ========================================================================= *)

Module EuclideanDivision.
  Definition div (x y : Z) : Z := Z.div x y.
  Definition emod (x y : Z) : Z := Z.modulo x y.

  Lemma div_mod : forall x y : Z, y <> 0 -> x = y * div x y + emod x y.
  Proof. intros x y Hy. unfold div, emod. apply Z.div_mod. exact Hy. Qed.
End EuclideanDivision.

(* ========================================================================= *)
(* Why3 map.Map and map.Const                                                *)
(* ========================================================================= *)

Module Map.
  Definition map (K V : Type) : Type := K -> V.

  Definition get {K V : Type} (m : map K V) (k : K) : V := m k.

  Definition set {K V : Type} `{DecEq K} (m : map K V) (k : K) (v : V) : map K V :=
    fun k' => if dec_eqb k' k then v else m k'.

  Lemma get_set_same : forall {K V : Type} `{DecEq K} (m : map K V) (k : K) (v : V),
    get (set m k v) k = v.
  Proof. intros K V H m k v. unfold get, set. rewrite dec_eqb_refl. reflexivity. Qed.

  Lemma get_set_other : forall {K V : Type} `{DecEq K} (m : map K V) (k k' : K) (v : V),
    k' <> k -> get (set m k v) k' = get m k'.
  Proof.
    intros K V H m k k' v Hneq. unfold get, set.
    destruct (dec_eqb k' k) eqn:E; [|reflexivity].
    apply (proj1 (dec_eqb_spec k' k)) in E. contradiction.
  Qed.
End Map.

Module Const.
  Definition const {A B : Type} (v : B) : A -> B := fun _ => v.
End Const.

(* ========================================================================= *)
(* Why3 list.ListRich helpers (Z-indexed length, nth_opt, hd, tl, mem)       *)
(* ========================================================================= *)

Module WhyList.
  Definition length {A : Type} (l : list A) : Z := Z.of_nat (List.length l).

  Definition hd {A : Type} (l : list A) : option A :=
    match l with
    | nil => None
    | cons x _ => Some x
    end.

  Definition tl {A : Type} (l : list A) : option (list A) :=
    match l with
    | nil => None
    | cons _ r => Some r
    end.

  Definition nth_opt {A : Type} (n : Z) (l : list A) : option A :=
    if n <? 0 then None else List.nth_error l (Z.to_nat n).

  Definition mem {A : Type} (x : A) (l : list A) : Prop := List.In x l.

  Lemma length_nonneg : forall {A : Type} (l : list A), 0 <= length l.
  Proof. intros A l. unfold length. lia. Qed.

  Lemma length_nil : forall {A : Type}, length (@nil A) = 0.
  Proof. reflexivity. Qed.

  Lemma length_cons : forall {A : Type} (x : A) (l : list A),
    length (cons x l) = 1 + length l.
  Proof. intros A x l. unfold length. cbn [List.length]. lia. Qed.

  Lemma length_app : forall {A : Type} (u v : list A),
    length (u ++ v) = length u + length v.
  Proof. intros A u v. unfold length. rewrite List.length_app. lia. Qed.
End WhyList.

(* ========================================================================= *)
(* Why3 set.Set (propositional polymorphic sets, zero Classical axioms)      *)
(* ========================================================================= *)

Module PSet.
  Definition set (A : Type) : Type := A -> Prop.
  Definition mem {A : Type} (x : A) (s : set A) : Prop := s x.
  Definition empty {A : Type} : set A := fun _ => False.
  Definition add {A : Type} (x : A) (s : set A) : set A := fun y => y = x \/ s y.
  Definition union {A : Type} (s1 s2 : set A) : set A := fun y => s1 y \/ s2 y.
  Definition inter {A : Type} (s1 s2 : set A) : set A := fun y => s1 y /\ s2 y.
  Definition subset {A : Type} (s1 s2 : set A) : Prop := forall x, s1 x -> s2 x.
End PSet.
