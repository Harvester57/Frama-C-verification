(** Values for the positive witnesses of hptmap-verified (tools/specreview/positive.py).

    The statements of this stage are about trees of any value type [V], with the comparisons and the
    combining functions passed as arguments. The instance chosen is the one the stage's differential
    harness runs (hptmap-verified/diff/diff_harness.ml): integer values ([V := Z]); [Int.equal] and
    [Int.compare] for the value equality and order (diff_harness.ml:561, 705); the combining functions
    [max], [+], [-], [Some (min a b)], [if a = b then None else Some (a - b)] and [a <= b]
    (diff_harness.ml:205-211, 559-628, 681). The harness's [fast_eq] is physical equality
    (diff_harness.ml:561), which no Rocq function is: it stands for it by the constant [false], which
    says "not known to be equal" of every pair. The hash-consing [intern] is the identity, as the
    statements ask of it. The trees are the fixed maps of the HPT-02 case (diff_harness.ml:202-212),
    built with the stage's own [pt_add]. The functions a section of the stage takes (a tree filter, a
    shortcut on two trees, the action on an empty side) get the constant that decides nothing. *)

From Stdlib Require Import ZArith List Bool Lia.
From HptmapVerified Require Import HptKeyBits HptTree HptCombine HptPredicates NegativeWitnesses.
From SpecGrid Require Import SpecSat.
Import ListNotations.
Open Scope Z_scope.

#[export] Instance pool_type : Pool Type := {| pool := [(Z : Type)] |}.

Definition maps : list (ptree Z) :=
  [ @Empty Z;
    @Leaf Z 0 2;
    @Leaf Z 0 10;
    pt_add 0 10 (@Leaf Z 2 10);
    pt_add 0 100 (@Leaf Z 2 30);
    pt_add 0 10 (@Leaf Z 2 25) ].

#[export] Instance pool_ptree_Z : Pool (ptree Z) := {| pool := maps |}.
#[export] Instance pool_ptree_unit : Pool (ptree unit) :=
  {| pool := [@Empty unit; @Leaf unit 0 tt; pt_add 0 tt (@Leaf unit 2 tt)] |}.

#[export] Instance pool_intern (A : Type) : Pool (ptree A -> ptree A) := {| pool := [fun t => t] |}.
#[export] Instance pool_fast_eq (A : Type) : Pool (ptree A -> ptree A -> bool) :=
  {| pool := [fun _ _ => false] |}.
#[export] Instance pool_val_eq : Pool (Z -> Z -> bool) :=
  {| pool := [Z.eqb; Z.leb; fun _ _ => false; fun _ _ => true] |}.
#[export] Instance pool_val_cmp : Pool (Z -> Z -> comparison) := {| pool := [Z.compare] |}.
#[export] Instance pool_decide : Pool (Z -> Z -> Z -> Z) :=
  {| pool := [fun _ a b => Z.max a b; fun _ a b => a + b; fun _ a b => a - b] |}.
#[export] Instance pool_decide_both : Pool (Z -> Z -> Z -> option Z) :=
  {| pool := [fun _ a b => Some (Z.min a b); fun _ a b => if Z.eqb a b then None else Some (a - b)] |}.
#[export] Instance pool_decide_opt : Pool (Z -> option Z -> option Z -> option Z) :=
  {| pool := [fun _ o1 o2 => match o1 with Some a => Some a | None => o2 end] |}.
#[export] Instance pool_decide_bool : Pool (Z -> Z -> Z -> bool) := {| pool := [fun _ a b => Z.leb a b] |}.
#[export] Instance pool_map2 : Pool (Z -> Z -> Z) := {| pool := [fun _ v => v; Z.add] |}.
#[export] Instance pool_map2_option : Pool (Z -> Z -> option Z) :=
  {| pool := [fun _ v => Some v; fun _ _ => None] |}.
#[export] Instance pool_map1 : Pool (Z -> Z) := {| pool := [fun v => v; Z.succ] |}.
#[export] Instance pool_option_map : Pool (option Z -> option Z) := {| pool := [fun o => o] |}.
#[export] Instance pool_pred : Pool (Z -> bool) := {| pool := [fun _ => true; Z.even] |}.
#[export] Instance pool_tree_pred : Pool (ptree Z -> bool) := {| pool := [fun _ => true; fun _ => false] |}.
#[export] Instance pool_fast_same : Pool (ptree Z -> ptree Z -> option (ptree Z)) :=
  {| pool := [fun _ _ => None] |}.
#[export] Instance pool_fast_decision : Pool (ptree Z -> ptree Z -> fast_decision) :=
  {| pool := [fun _ _ => FD_Unknown] |}.
#[export] Instance pool_pred_mode : Pool pred_mode := {| pool := [Pred_Universal; Pred_Existential] |}.
#[export] Instance pool_homo_empty_action : Pool (homo_empty_action Z) :=
  {| pool := [HEA_Neutral; HEA_Absorbing; HEA_Traversing (fun _ v => Some v)] |}.
#[export] Instance pool_pt_prefix : Pool pt_prefix :=
  {| pool := [Prefix_Empty; Prefix_Leaf 0; Prefix_Branch 0 1] |}.

(** Well-formedness and subtree relations of a fixed tree, constructor by constructor; the side conditions compute. *)
#[export] Hint Constructors wf_ptree wf_ne pt_subtree pt_proper_subtree : specreview_sat.
(** The laws of the value equalities and orders above. *)
#[export] Hint Resolve Z.compare_refl Z.eqb_eq Z.compare_eq_iff Z.leb_refl : specreview_sat.
#[export] Hint Resolve -> Z.eqb_eq : specreview_sat.
#[export] Hint Resolve Z.compare_antisym : specreview_sat.
#[export] Hint Extern 1 (_ = Lt) => (rewrite Z.compare_lt_iff in *; lia) : specreview_sat.
#[export] Hint Extern 1 (_ < _) => (vm_compute; reflexivity) : specreview_sat.
#[export] Hint Extern 1 (_ <= _) => (vm_compute; discriminate) : specreview_sat.
#[export] Hint Extern 1 (_ = _) => (vm_compute; reflexivity) : specreview_sat.
