(** Positive witnesses for tools/specreview/positive.py (alignment plan, Phase 5, step 3).

    A statement [forall x, H x -> forall y, K x y -> C x y] says nothing if no [x] and [y] make [H]
    and [K] hold together. [sat_of T] is the proposition that the premises of the statement [T] hold
    together for some values of its variables: [exists x, H x /\ exists y, K x y /\ True]. The
    conclusion is replaced by [True]: it is never evaluated.

    The reading is syntactic, on the statement as it is written: each [forall] gives an [exists], each
    premise of an implication a conjunct, and the first term that is neither (a conjunction, an
    equation, a negation, a defined predicate, even one whose definition is a [forall]) is the
    conclusion. A premise written inside the conclusion, as in [wf x -> (A /\ (B -> C))], is not read.

    [sat_solve] proves the proposition by search. Every variable starts as a hole. The premises are
    taken in order: a premise with no hole is closed by computation and a fixed list of decision
    tactics, and a premise on every value of a type ([forall v, cmp v v = Eq]) by a bounded proof
    with the hints a stage's file registers in [specreview_sat]; an equation with holes on one side
    only is solved by computing the other side, when that gives a constructor value within 10 seconds
    ([f a = Value ?r]); a [Type] variable takes each value of [pool] for its sort in turn, when it is
    met; any other premise with a hole gets a value for its first hole whose type is
    known, from [pool] for that type, in order, and a later premise that fails takes the search back to
    the next value. A hole that no premise needed gets the first value of its type. Nothing is computed
    while a hole remains in the goal. The kernel checks the values found: a witness that compiles is a
    proof that the premises hold together. A search that fails proves nothing either way. *)

From Stdlib Require Import ZArith Bool List Lia Lra Reals.
Import ListNotations.

(** A binder that the premises read is kept as [exists x, ...]; one that only the conclusion reads
    (a proof argument passed to the function, for instance) becomes a conjunct if it is a premise and
    [exists _, ...] otherwise: its type must still be inhabited. The binder gets a name that no
    variable in scope has, so that its type cannot be captured. *)
Ltac sat_closed_binder A s :=
  lazymatch type of A with
  | Prop => constr:(A /\ s)
  | _ => constr:(exists _ : A, s)
  end.

Ltac sat_of T :=
  lazymatch T with
  | forall x : ?A, @?B x =>
      lazymatch B with
      | (fun _ => ?C) => let s := sat_of C in sat_closed_binder A s
      | _ =>
          let y := fresh "x" in
          let P := constr:(fun y : A => ltac:(let b := eval cbv beta in (B y) in
                                               let s := sat_of b in exact s)) in
          lazymatch P with
          | (fun _ => ?s) => sat_closed_binder A s
          | _ => let Q := eval cbv beta in (exists y : A, P y) in constr:(Q)
          end
      end
  | _ => constr:(True)
  end.

(** * Values to try, per type

    A stage adds instances for its own types in its file under tools/specreview/sat/, with values
    taken from its differential harness. *)

Class Pool (A : Type) : Type := { pool : list A }.
Arguments pool A {_}.

(** Priority 10: an instance of a stage's file, at the default priority, is tried first. *)
#[export] Instance pool_Z : Pool Z | 10 :=
  {| pool := [0; 1; -1; 2; 3; 4; 5; 7; 8; -8; 16; 255; 256; -128; 127]%Z |}.
#[export] Instance pool_nat : Pool nat | 10 := {| pool := [0; 1; 2; 3; 8]%nat |}.
#[export] Instance pool_positive : Pool positive | 10 := {| pool := [1; 2; 3; 4; 8]%positive |}.
#[export] Instance pool_N : Pool N | 10 := {| pool := [0; 1; 2; 3; 8]%N |}.
#[export] Instance pool_bool : Pool bool | 10 := {| pool := [true; false] |}.
#[export] Instance pool_unit : Pool unit | 10 := {| pool := [tt] |}.
#[export] Instance pool_option (A : Type) {HA : Pool A} : Pool (option A) :=
  {| pool := None :: map Some (pool A) |}.
#[export] Instance pool_prod (A B : Type) {HA : Pool A} {HB : Pool B} : Pool (A * B) :=
  {| pool := flat_map (fun a => map (fun b => (a, b)) (firstn 4 (pool B))) (firstn 4 (pool A)) |}.
#[export] Instance pool_list (A : Type) {HA : Pool A} : Pool (list A) :=
  {| pool := [] :: map (fun a => [a]) (firstn 4 (pool A)) ++
             match pool A with a :: b :: _ => [[a; b]] | _ => [] end |}.

(** * The search *)

(** Lemmas a stage's file registers for premises that computation cannot close, such as a premise on
    every value of a type ([forall v, cmp v v = Eq]) about the operations its file chose. *)
Create HintDb specreview_sat discriminated.

(** A premise on every value of a type, once its functions are chosen: introduced, then closed by a
    decision procedure, by the hints of the stage, or by a case analysis on what it matches. *)
Ltac sat_prove :=
  intros; cbv beta iota zeta in *;
  first
    [ solve [eauto 4 with specreview_sat]
    | (repeat match goal with
              | |- _ /\ _ => split
              | |- _ <-> _ => split
              | |- forall _, _ => intro
              end;
       cbv beta iota zeta in *;
       solve
         [ congruence
         | lia
         | (f_equal; solve [lia | congruence])
         | eauto 4 with specreview_sat
         | (repeat match goal with
                   | |- context [match ?x with _ => _ end] => destruct x
                   end;
            solve [reflexivity | congruence | eauto 4 with specreview_sat]) ]) ].

Ltac sat_close :=
  first
    [ exact I
    | reflexivity
    | discriminate
    | (intro; discriminate)
    | lia
    | lra
    | congruence
    | tauto
    | (left; sat_close)
    | (right; sat_close)
    | (eexists; sat_close)
    | sat_prove ].

(** The first value of [A]: for a variable that no premise reads, any value of its type will do. *)
(** A list of values is taken apart one head at a time ([hnf]): a value stays as its pool writes it, so
    that [lia] or a hint still sees [Z.max] where the pool put [Z.max]. *)
Ltac sat_first A := let l := eval hnf in (pool A) in lazymatch l with ?v :: _ => v end.

(** Whether [vm_compute] may be run on a premise [t]. A stage's file keeps it off premises that it
    cannot normalize in bounded memory (a CompCert memory carries its proofs, and a store that does not
    reduce leaves them in a stuck term) by redefining it, [Ltac sat_computable t ::= ...], to fail on
    such a [t]. *)
Ltac sat_computable t := idtac.

(** A premise with no hole left. *)
Ltac sat_closed :=
  solve
    [ sat_close
    | (lazymatch goal with |- ?G => sat_computable G end; vm_compute; repeat split; sat_close) ].

(** The values of [l], one at a time: each is a success the search can come back to. *)
Ltac sat_values e l :=
  let l := eval hnf in l in
  lazymatch l with
  | ?v :: ?rest => (unify e v) + sat_values e rest
  end.

(** The first hole of [H] whose type has no hole and has values; then each of its values. *)
Ltac sat_pick H :=
  once (match H with
        | context [?e] =>
            is_evar e;
            let A := type of e in
            tryif has_evar A then fail else
              (let l := constr:(pool A) in pose (specreview_pick := (e, l)))
        end);
  lazymatch goal with
  | x := (?e, ?l) |- _ => clear x; sat_values e l
  end.

Ltac sat_no_hole_left :=
  lazymatch goal with
  | |- ?G => tryif has_evar G then fail else sat_closed
  end.

Ltac sat_head t := lazymatch t with ?f _ => sat_head f | _ => t end.

(** [a = ?b] with [a] closed: [?b] is what [a] computes to, if that is a constructor applied to values.
    An [a] whose computation is stuck or runs past 10 seconds fills nothing. *)
Ltac sat_fill a b :=
  sat_computable a;
  let v := eval vm_compute in a in
  let h := sat_head v in
  is_constructor h; unify b v.

Ltac sat_fill_bounded a b := timeout 10 (sat_fill a b).

Ltac sat_premise :=
  lazymatch goal with
  | |- ?H =>
      tryif has_evar H then
        first
          [ (lazymatch H with
             | ?a = ?b =>
                 tryif has_evar a then
                   (tryif has_evar b then fail else sat_fill_bounded b a)
                 else sat_fill_bounded a b
             end; sat_no_hole_left)
          | (sat_pick H; sat_premise) ]
      else sat_closed
  end.

(** A binder whose values are types (a [Type] or [Set] parameter): its value is chosen when it is met,
    from [pool] for its sort, since every later hole has a type that mentions it. *)
Ltac sat_is_sort A := let _ := constr:(fun X : A => X -> X) in idtac.

Ltac sat_search :=
  lazymatch goal with
  | |- True => exact I
  | |- ?H /\ _ => split; [sat_premise | sat_search]
  | |- @ex ?A (fun _ => ?P) =>
      lazymatch type of A with
      | Prop => unshelve eexists; [sat_premise | sat_search]
      | _ => let v := sat_first A in exists v; sat_search
      end
  | |- @ex ?A _ =>
      lazymatch type of A with
      | Prop => unshelve eexists; [sat_premise | sat_search]
      | _ =>
          tryif sat_is_sort A then
            (let l := constr:(pool A) in sat_each_type l)
          else (eexists; sat_search)
      end
  end
with sat_each_type l :=
  let l := eval hnf in l in
  lazymatch l with
  | ?v :: ?rest => (exists v; sat_search) + sat_each_type rest
  end.

(** A hole that no premise filled: the variable appears in the conclusion only, any value of its
    type will do. *)
Ltac sat_default :=
  lazymatch goal with
  | |- ?A => let v := sat_first A in exact v
  end.

Ltac sat_solve := unshelve sat_search; sat_default.

(** The types of the variables of [T] for which no file gives values, each printed between markers:
    what a search that fails lacked. A type that mentions an earlier variable is printed with it. *)
Ltac sat_missing T :=
  lazymatch T with
  | forall x : ?A, @?B x =>
      lazymatch type of A with
      | Prop => idtac
      | _ =>
          tryif (let _ := constr:(pool A) in idtac) then idtac
          else idtac "SPECREVIEW-NOVALUES" A "SPECREVIEW-END"
      end;
      lazymatch B with
      | (fun _ => ?C) => sat_missing C
      | _ =>
          tryif sat_is_sort A then
            (let v := sat_first A in let b := eval cbv beta in (B v) in sat_missing b)
          else
            (let y := fresh "x" in
             let _ := constr:(fun y : A => ltac:(let b := eval cbv beta in (B y) in
                                                  sat_missing b; exact Logic.I)) in
             idtac)
      end
  | _ => idtac
  end.

(** The number of premises [sat_of] reads, as a [nat]: a statement with none has nothing to satisfy. *)
Ltac sat_count T :=
  lazymatch T with
  | forall x : ?A, @?B x =>
      let n :=
        lazymatch B with
        | (fun _ => ?C) => sat_count C
        | _ =>
            let y := fresh "x" in
            let F := constr:(fun y : A => ltac:(let b := eval cbv beta in (B y) in
                                                 let m := sat_count b in exact m)) in
            lazymatch F with
            | (fun _ => ?m) => m
            end
        end in
      lazymatch type of A with
      | Prop => constr:(S n)
      | _ => n
      end
  | _ => constr:(O)
  end.
