(** * WrwApi: the extracted interface of WpRegionWhy3_core

    Total, first-order entry points over the models (association lists
    instead of functions), each verified operation paired with its
    faithful [_upstream] model where a defect was confirmed. The
    differential harness ([../diff]) drives them. *)

From Stdlib Require Import ZArith Lia Bool List.
From WpRegionWhy3Verified Require Import
  WrwWhy3Int WrwWhy3Mem WrwWhy3Coll WrwPointsTo WrwRegion WrwAlias NegativeWitnesses.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* cint / cdiv / cbits                                                       *)
(* ------------------------------------------------------------------------- *)

Definition api_to_uint (w x : Z) : Z := to_uintw w x.
Definition api_to_sint (w x : Z) : Z := to_sintw w x.
Definition api_cdiv (x y : Z) : Z := cdiv x y.
Definition api_cmod (x y : Z) : Z := cmod x y.
Definition api_land (x y : Z) : Z := land x y.
Definition api_lor (x y : Z) : Z := lor x y.
Definition api_lxor (x y : Z) : Z := lxor x y.
Definition api_lnot (x : Z) : Z := lnot x.
Definition api_lsl (x n : Z) : Z := lsl x n.
Definition api_lsr (x n : Z) : Z := lsr x n.
Definition api_bit_test (x k : Z) : bool := Z.testbit x k.

(* ------------------------------------------------------------------------- *)
(* memaddr / membytes                                                        *)
(* ------------------------------------------------------------------------- *)

Definition api_separated (b1 o1 l1 b2 o2 l2 : Z) : bool := separatedb (mkaddr b1 o1) l1 (mkaddr b2 o2) l2.
Definition api_included (b1 o1 l1 b2 o2 l2 : Z) : bool := includedb (mkaddr b1 o1) l1 (mkaddr b2 o2) l2.
Definition api_sep_memval_upstream (b1 o1 l1 b2 o2 l2 : Z) : bool :=
  sep_memval_upstream (mkaddr b1 o1) l1 (mkaddr b2 o2) l2.
Definition api_valid_rw (sizes : list (Z * Z)) (b o n : Z) : bool :=
  valid_rwb (fun k => match find (fun e => Z.eqb (fst e) k) sizes with Some e => snd e | None => 0 end)
            (mkaddr b o) n.

Definition api_decode (l : list Z) : Z := decode_le l.
Definition api_encode (n : nat) (v : Z) : list Z := encode_le n v.
Definition api_decode_be (l : list Z) : Z := decode_le (rev l).

(** Memories as association lists [((base, offset), byte)], default 0. *)
Definition mem_of_list (l : list ((Z * Z) * Z)) : memory :=
  fun b o => match find (fun e => Z.eqb (fst (fst e)) b && Z.eqb (snd (fst e)) o) l with
             | Some e => snd e | None => 0 end.

Definition api_memcpy_read (mt ms : list ((Z * Z) * Z)) (tb to sb so size b o : Z) : Z :=
  memcpy_fixed (mem_of_list mt) (mkaddr tb to) (mem_of_list ms) (mkaddr sb so) size b o.
Definition api_memcpy_read_upstream (mt ms : list ((Z * Z) * Z)) (tb to sb so size b o : Z) : Z :=
  memcpy_upstream (mem_of_list mt) (mkaddr tb to) (mem_of_list ms) (mkaddr sb so) size b o.

Definition api_vrepeat (xs : list Z) (n : Z) : list Z := vrepeat Z xs n.
Definition api_vnth (l : list Z) (n : Z) : Z := vnth Z 0 l n.

(* ------------------------------------------------------------------------- *)
(* Region sub-object graph                                                   *)
(* ------------------------------------------------------------------------- *)

(** A graph as [(node, (parents, depth))]. *)
Definition graph_of_list (l : list (nat * (list nat * nat))) : rgraph :=
  mkrgraph (fun n => match find (fun e => Nat.eqb (fst e) n) l with Some e => fst (snd e) | None => [] end)
           (fun n => match find (fun e => Nat.eqb (fst e) n) l with Some e => snd (snd e) | None => 0%nat end).

Definition api_region_included (g : list (nat * (list nat * nat))) (s t : nat) : bool :=
  included_fixed (graph_of_list g) s t.
Definition api_region_included_upstream (g : list (nat * (list nat * nat))) (s t : nat) : bool :=
  included_upstream (graph_of_list g) s t.
Definition api_region_separated (g : list (nat * (list nat * nat))) (s t : nat) : bool :=
  separated_r included_fixed (graph_of_list g) s t.
Definition api_region_separated_upstream (g : list (nat * (list nat * nat))) (s t : nat) : bool :=
  separated_r included_upstream (graph_of_list g) s t.

(* ------------------------------------------------------------------------- *)
(* Points-to core                                                            *)
(* ------------------------------------------------------------------------- *)

(** Concrete run from the null state; the pointer target of a cell. *)
Definition api_exec_target (p : list stmt) (c : cell) : option cell :=
  match exec st_zero p c with VPtr d => Some d | VInt _ => None end.

(** Verified may-alias query: [Some b] when the solver's solution is
    validated, [None] otherwise (never an unvalidated answer). *)
Definition api_may_alias (ncells : nat) (p : list stmt) (a b : cell) : option bool :=
  match solve ncells p with Some s => Some (may_alias s a b) | None => None end.

(** Upstream-style solving: aggregate copies and round trips dropped. *)
Fixpoint drop_upstream (p : list stmt) : list stmt :=
  match p with
  | [] => []
  | SCopy _ _ :: tl => drop_upstream tl
  | SAssign c (ERoundTrip _) :: tl => drop_upstream tl
  | SStore c (ERoundTrip _) :: tl => drop_upstream tl
  | t :: tl => t :: drop_upstream tl
  end.

Definition api_may_alias_upstream (ncells : nat) (p : list stmt) (a b : cell) : option bool :=
  match solve ncells (drop_upstream p) with Some s => Some (may_alias s a b) | None => None end.

Definition api_check (ncells : nat) (p : list stmt) : bool :=
  match solve ncells p with Some _ => true | None => false end.

(* ------------------------------------------------------------------------- *)
(* Crash models                                                              *)
(* ------------------------------------------------------------------------- *)

Definition api_region_node (i : rinput) : option nat := region_node_fixed i.
Definition api_region_node_upstream (i : rinput) : option nat := region_node_upstream i.
Definition api_obj_path (o : robj) (p : list rstep) : option robj := obj_of_path_fixed o p.
Definition api_obj_path_upstream (o : robj) (p : list rstep) : option robj := obj_of_path_upstream o p.
Definition api_bind_targets (n : nat) (ar : list nat) : option (list nat) := bind_targets_fixed n ar.
Definition api_bind_targets_upstream (n : nat) (ar : list nat) : option (list nat) := bind_targets_upstream n ar.

(* ------------------------------------------------------------------------- *)
(* Specifications of the API                                                 *)
(* ------------------------------------------------------------------------- *)

Theorem api_may_alias_sound : forall ncells p a b x,
  api_may_alias ncells p a b = Some false ->
  ~ (exec st_zero p a = VPtr x /\ exec st_zero p b = VPtr x).
Proof.
  intros ncells p a b x H [Ha Hb]. unfold api_may_alias in H.
  destruct (solve ncells p) as [s|] eqn:E; [|discriminate]. injection H as H.
  pose proof (alias_fixed_sound s p st_zero a b x (solve_sound ncells p s E)
                (fun c d Hc => ltac:(discriminate Hc)) Ha Hb). congruence.
Qed.

Theorem api_region_separated_sound : forall g s t, rg_wf (graph_of_list g) ->
  api_region_separated g s t = true -> ~ reach (graph_of_list g) s t /\ ~ reach (graph_of_list g) t s.
Proof. intros g s t Hw H. apply separated_fixed_sound; assumption. Qed.

Theorem api_memcpy_read_spec : forall mt ms tb to sb so size i, 0 <= size ->
  api_memcpy_read mt ms tb to sb so size tb i =
    if (to <=? i) && (i <? to + size) then mem_of_list ms sb (so + (i - to)) else mem_of_list mt tb i.
Proof.
  intros. unfold api_memcpy_read. apply (memcpy_fixed_spec (mem_of_list mt) (mkaddr tb to)
    (mem_of_list ms) (mkaddr sb so) size i). assumption.
Qed.

Theorem api_codec_spec : forall n v, 0 <= v < 256 ^ Z.of_nat n -> api_decode (api_encode n v) = v.
Proof. intros n v H. apply (membytes_codec_roundtrip n v []), H. Qed.
