(** Grids and decision procedures of ival-verified, for tools/specreview/mutate.py.

    Not part of the stage. It is compiled against the stage as committed, never against a mutant,
    so [gamma], [wf] and [eval_rel] below are the stage's own. *)

From Stdlib Require Import ZArith Bool List Lia.
From IvalVerified Require Import IvalSpec IvalExtended.
From SpecGrid Require Import SpecGrid.
Import ListNotations.
Local Open Scope Z_scope.

(** * The stage's predicates, decided *)

Definition ig_mem (t : itv) (x : Z) : bool :=
  (match t.(min) with None => true | Some a => a <=? x end) &&
  (match t.(max) with None => true | Some b => x <=? b end) &&
  (Z.modulo x t.(modu) =? t.(rem)).

Lemma ig_mem_ok (t : itv) (x : Z) : ig_mem t x = true <-> gamma t x.
Proof.
  destruct t as [mn mx r m]. unfold ig_mem, gamma, bound_le, bound_ge. cbn [min max rem modu].
  rewrite !andb_true_iff, Z.eqb_eq.
  destruct mn as [a|], mx as [b|]; rewrite ?Z.leb_le; intuition auto.
Qed.

#[export] Instance ig_dec_gamma (t : itv) (x : Z) : SgDec (gamma t x) :=
  {| sg_dec := ig_mem t x; sg_dec_ok := ig_mem_ok t x |}.

#[export] Instance ig_dec_wf (t : itv) : SgDec (wf t) :=
  {| sg_dec := wf_bool t; sg_dec_ok := wf_bool_iff t |}.

Definition ig_rel (op : relation) (x y : Z) : bool :=
  match op with
  | Lt => x <? y
  | Le => x <=? y
  | Gt => y <? x
  | Ge => y <=? x
  | Eq => x =? y
  | Ne => negb (x =? y)
  end.

Lemma ig_rel_ok (op : relation) (x y : Z) : ig_rel op x y = true <-> eval_rel op x y.
Proof.
  destruct op; simpl; split; intro H.
  - apply Z.ltb_lt. assumption.
  - apply Z.ltb_lt. assumption.
  - apply Z.leb_le. assumption.
  - apply Z.leb_le. assumption.
  - apply Z.ltb_lt in H. lia.
  - apply Z.ltb_lt. lia.
  - apply Z.leb_le in H. lia.
  - apply Z.leb_le. lia.
  - apply Z.eqb_eq. assumption.
  - apply Z.eqb_eq. assumption.
  - apply negb_true_iff in H. apply Z.eqb_neq in H. assumption.
  - apply negb_true_iff. apply Z.eqb_neq. assumption.
Qed.

#[export] Instance ig_dec_rel (op : relation) (x y : Z) : SgDec (eval_rel op x y) :=
  {| sg_dec := ig_rel op x y; sg_dec_ok := ig_rel_ok op x y |}.

(** * Equality on the stage's types *)

Definition ig_itv_eqb (a b : itv) : bool :=
  sg_eqb a.(min) b.(min) && sg_eqb a.(max) b.(max) && (a.(rem) =? b.(rem)) && (a.(modu) =? b.(modu)).

Lemma ig_itv_eqb_ok (a b : itv) : ig_itv_eqb a b = true <-> a = b.
Proof.
  destruct a as [a1 a2 a3 a4], b as [b1 b2 b3 b4]. unfold ig_itv_eqb. cbn [min max rem modu].
  rewrite !andb_true_iff, !Z.eqb_eq, !sg_eqb_ok.
  split; intro K.
  - destruct K as [[[K1 K2] K3] K4]. subst. reflexivity.
  - inversion K; subst. repeat split.
Qed.

#[export] Instance ig_eq_itv : SgEq itv := {| sg_eqb := ig_itv_eqb; sg_eqb_ok := ig_itv_eqb_ok |}.

Definition ig_ob_eqb {A : Type} {HA : SgEq A} (x y : or_bottom A) : bool :=
  match x, y with
  | Bottom, Bottom => true
  | Value a, Value b => sg_eqb a b
  | _, _ => false
  end.

Lemma ig_ob_eqb_ok (A : Type) {HA : SgEq A} (x y : or_bottom A) : ig_ob_eqb x y = true <-> x = y.
Proof.
  destruct x as [|a], y as [|b]; simpl.
  - split; intro; reflexivity.
  - split; intro K; discriminate K.
  - split; intro K; discriminate K.
  - pose proof (sg_eqb_ok a b) as [E1 E2]. split; intro K.
    + f_equal. apply E1. exact K.
    + apply E2. congruence.
Qed.

#[export] Instance ig_eq_ob (A : Type) {HA : SgEq A} : SgEq (or_bottom A) :=
  {| sg_eqb := ig_ob_eqb; sg_eqb_ok := ig_ob_eqb_ok A |}.

Definition ig_truth_eqb (a b : truth) : bool :=
  match a, b with
  | True, True | False, False | Unknown, Unknown => true
  | _, _ => false
  end.

Lemma ig_truth_eqb_ok (a b : truth) : ig_truth_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; split; intro K; try reflexivity; discriminate K. Qed.

#[export] Instance ig_eq_truth : SgEq truth := {| sg_eqb := ig_truth_eqb; sg_eqb_ok := ig_truth_eqb_ok |}.

Definition ig_relation_eqb (a b : relation) : bool :=
  match a, b with
  | Lt, Lt | Le, Le | Gt, Gt | Ge, Ge | Eq, Eq | Ne, Ne => true
  | _, _ => false
  end.

Lemma ig_relation_eqb_ok (a b : relation) : ig_relation_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; split; intro K; try reflexivity; discriminate K. Qed.

#[export] Instance ig_eq_relation : SgEq relation :=
  {| sg_eqb := ig_relation_eqb; sg_eqb_ok := ig_relation_eqb_ok |}.

(** * Statements about a result that may be [Bottom] *)

Lemma ig_ex_value_ok (A : Type) (o : or_bottom A) (P : A -> Prop) (d : A -> bool) :
  (forall r, d r = true <-> P r) ->
  (match o with Bottom => false | Value r => d r end) = true <-> exists r, o = Value r /\ P r.
Proof.
  intro H. destruct o as [|a].
  - split; [intro K; discriminate K | intros [r [K _]]; discriminate K].
  - split.
    + intro K. exists a. split; [reflexivity | apply H; exact K].
    + intros [r [K HP]]. inversion K; subst. apply H. exact HP.
Qed.

#[export] Instance ig_dec_ex_value (A : Type) (o : or_bottom A) (P : A -> Prop) {HP : forall r, SgDec (P r)} :
  SgDec (exists r, o = Value r /\ P r) :=
  {| sg_dec := match o with Bottom => false | Value r => sg_dec (P r) end;
     sg_dec_ok := ig_ex_value_ok A o P (fun r => sg_dec (P r)) (fun r => sg_dec_ok (P r)) |}.

Lemma ig_match_ob_ok (A : Type) (o : or_bottom A) (PB : Prop) (PV : A -> Prop) (b : bool) (d : A -> bool) :
  (b = true <-> PB) -> (forall r, d r = true <-> PV r) ->
  (match o with Bottom => b | Value r => d r end) = true <-> (match o with Bottom => PB | Value r => PV r end).
Proof. intros H1 H2. destruct o; [exact H1 | apply H2]. Qed.

#[export] Instance ig_dec_match_ob (A : Type) (o : or_bottom A) (PB : Prop) (PV : A -> Prop)
  {HB : SgDec PB} {HV : forall r, SgDec (PV r)} : SgDec (match o with Bottom => PB | Value r => PV r end) :=
  {| sg_dec := match o with Bottom => sg_dec PB | Value r => sg_dec (PV r) end;
     sg_dec_ok := ig_match_ob_ok A o PB PV (sg_dec PB) (fun r => sg_dec (PV r)) (sg_dec_ok PB) (fun r => sg_dec_ok (PV r)) |}.

#[export] Instance ig_check_value (A : Type) (o : or_bottom A) (P : A -> Prop) {HP : forall r : A, SgCheck (P r)} :
  SgCheck (forall r : A, o = Value r -> P r) | 2 :=
  match o with
  | Value r => option_map (cons (sg_v r)) (sg_cex (P r))
  | Bottom => None
  end.

#[export] Instance ig_check_value_some (A : Type) (o : or_bottom (option A)) (P : A -> Prop)
  {HP : forall r : A, SgCheck (P r)} : SgCheck (forall r : A, o = Value (Some r) -> P r) | 2 :=
  match o with
  | Value (Some r) => option_map (cons (sg_v r)) (sg_cex (P r))
  | _ => None
  end.

(** * Grids

    Every interval of the grid is well formed: [ig_grid_wf] below is checked by computation. *)

Definition ig_itvs : list itv :=
  [ mk_itv None None 0 1;
    mk_itv (Some 0) (Some 0) 0 1;
    mk_itv (Some 1) (Some 1) 0 1;
    mk_itv (Some (-1)) (Some (-1)) 0 1;
    mk_itv (Some 5) (Some 5) 0 1;
    mk_itv (Some (-8)) (Some (-8)) 0 1;
    mk_itv (Some 0) (Some 1) 0 1;
    mk_itv (Some 0) (Some 3) 0 1;
    mk_itv (Some (-2)) (Some 2) 0 1;
    mk_itv (Some (-5)) (Some (-1)) 0 1;
    mk_itv (Some 1) (Some 9) 0 1;
    mk_itv (Some (-9)) (Some 7) 0 1;
    mk_itv (Some 0) None 0 1;
    mk_itv (Some 3) None 0 1;
    mk_itv (Some (-4)) None 0 1;
    mk_itv None (Some 0) 0 1;
    mk_itv None (Some (-3)) 0 1;
    mk_itv None (Some 6) 0 1;
    mk_itv (Some 0) (Some 8) 0 2;
    mk_itv (Some 1) (Some 9) 1 2;
    mk_itv (Some (-7)) (Some 5) 1 2;
    mk_itv (Some (-6)) (Some 9) 0 3;
    mk_itv (Some 1) (Some 7) 1 3;
    mk_itv (Some (-5)) (Some 7) 3 4;
    mk_itv (Some 2) None 2 4;
    mk_itv None (Some 5) 1 2;
    mk_itv None None 1 3;
    mk_itv None None 0 2;
    mk_itv (Some 16) (Some 64) 0 16;
    mk_itv (Some (-128)) (Some 127) 0 1 ].

Lemma ig_grid_wf : forallb wf_bool ig_itvs = true.
Proof. vm_compute. reflexivity. Qed.

#[export] Instance ig_grid_itv : SgGrid itv := ig_itvs.
#[export] Instance ig_grid_relation : SgGrid relation := [Lt; Le; Gt; Ge; Eq; Ne].
#[export] Instance ig_grid_truth : SgGrid truth := [True; False; Unknown].

(** * Comparison of two results

    Members are probed around zero and around every finite bound of either interval. *)

Definition ig_around (b : Z) : list Z := map (fun k => b + Z.of_nat k - 12) (seq 0 25).

Definition ig_bounds (t : itv) : list Z :=
  (match t.(min) with Some a => [a] | None => [] end) ++ (match t.(max) with Some b => [b] | None => [] end).

Definition ig_probes (a b : itv) : list Z := flat_map ig_around (0 :: ig_bounds a ++ ig_bounds b).

Definition ig_diff_itv (o m : itv) : sg_verdict * list sg_val :=
  if ig_itv_eqb o m then (Same, [])
  else
    match find (fun z => ig_mem o z && negb (ig_mem m z)) (ig_probes o m) with
    | Some z => (Drops, [sg_v o; sg_v m; sg_v z])
    | None =>
        match find (fun z => ig_mem m z && negb (ig_mem o z)) (ig_probes o m) with
        | Some z => (Wider, [sg_v o; sg_v m; sg_v z])
        | None => (Representation, [sg_v o; sg_v m])
        end
    end.

#[export] Instance ig_diff_for_itv : SgDiff itv | 1 := ig_diff_itv.

Definition ig_some_member (t : itv) : option Z := find (ig_mem t) (ig_probes t t).

Definition ig_diff_ob (o m : or_bottom itv) : sg_verdict * list sg_val :=
  match o, m with
  | Bottom, Bottom => (Same, [])
  | Value a, Value b => ig_diff_itv a b
  | Value a, Bottom =>
      match ig_some_member a with
      | Some z => (Drops, [sg_v o; sg_v m; sg_v z])
      | None => (Representation, [sg_v o; sg_v m])
      end
  | Bottom, Value b =>
      match ig_some_member b with
      | Some z => (Wider, [sg_v o; sg_v m; sg_v z])
      | None => (Representation, [sg_v o; sg_v m])
      end
  end.

#[export] Instance ig_diff_for_ob : SgDiff (or_bottom itv) | 1 := ig_diff_ob.

(** In a result of type [or_bottom (option itv)], [Value None] says nothing about the values. *)

Definition ig_no_information (o : or_bottom (option itv)) : or_bottom itv :=
  match o with
  | Bottom => Bottom
  | Value None => Value (mk_itv None None 0 1)
  | Value (Some t) => Value t
  end.

#[export] Instance ig_diff_for_ob_option : SgDiff (or_bottom (option itv)) | 1 :=
  fun o m => ig_diff_ob (ig_no_information o) (ig_no_information m).

(** [Unknown] is the answer that claims nothing. *)

Definition ig_diff_truth (o m : truth) : sg_verdict * list sg_val :=
  match o, m with
  | True, True | False, False | Unknown, Unknown => (Same, [])
  | _, Unknown => (Wider, [sg_v o; sg_v m])
  | _, _ => (Drops, [sg_v o; sg_v m])
  end.

#[export] Instance ig_diff_for_truth : SgDiff truth | 1 := ig_diff_truth.
