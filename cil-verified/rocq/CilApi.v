(** * CilApi: flat OCaml-extractable operations of Cil_core

    Every [api_*] value takes and returns plain [Z], [bool], lists, pairs,
    options or the syntax of [CilConstFold] / [CilInit]; no dependent types,
    no Reals.  Upstream models of the confirmed live defects carry the
    [_upstream] suffix.

    Encodings:
    - machdep: 0 = [x86_64] ([gcc_x86_64]), otherwise [x86_32];
    - integer kinds: index in [all_ikinds] (0 = [_Bool], 1 = [char],
      2 = [signed char], 3 = [unsigned char], 4 = [short], 5 =
      [unsigned short], 6 = [int], 7 = [unsigned int], 8 = [long], 9 =
      [unsigned long], 10 = [long long], 11 = [unsigned long long]);
    - arithmetic types: [(kind, width)] with [width < 0] for a plain
      integer, [kind = 12] for [float] and [13] for [double];
    - operators: index in [all_unops] / [all_binops];
    - field descriptors: [(size, align, bits, alignas)] with [bits < 0] for
      an ordinary member;
    - floats: IEEE-754 bit patterns ([binary32] / [binary64]). *)

From Stdlib Require Import ZArith Bool List.
From compcert.lib Require Import Integers Floats.
From CilVerified Require Import CilTypes CilConstFold CilFloatFold CilLayout CilInit.
Import ListNotations.
Open Scope Z_scope.

Definition md_of (c : Z) : machdep := if c =? 0 then x86_64 else x86_32.

Definition ik_of (c : Z) : ikind := nth (Z.to_nat c) all_ikinds IInt.

Fixpoint index_of (k : ikind) (l : list ikind) (i : Z) : Z :=
  match l with
  | [] => -1
  | x :: r => if ikind_eqb k x then i else index_of k r (i + 1)
  end.

Definition ik_code (k : ikind) : Z := index_of k all_ikinds 0.

Theorem ik_code_of : forall k, ik_of (ik_code k) = k.
Proof. intros []; reflexivity. Qed.

Definition at_of (k w : Z) : atype :=
  if k =? 12 then AFloat FFloat
  else if k =? 13 then AFloat FDouble
  else if w <? 0 then AInt (ik_of k) else ABit (ik_of k) w.

Definition at_code (t : atype) : Z * Z :=
  match t with
  | AInt k => (ik_code k, -1)
  | ABit k w => (ik_code k, w)
  | AFloat FFloat => (12, -1)
  | AFloat FDouble => (13, -1)
  end.

Definition all_unops : list unop := [ONeg; OBNot; OLNot].
Definition all_binops : list binop :=
  [OAdd; OSub; OMul; ODiv; OMod; OShl; OShr; OBAnd; OBOr; OBXor;
   OEq; ONe; OLt; OGt; OLe; OGe; OLAnd; OLOr].
Definition unop_of (c : Z) : unop := nth (Z.to_nat c) all_unops ONeg.
Definition binop_of (c : Z) : binop := nth (Z.to_nat c) all_binops OAdd.

Definition env_of (l : list Z) : env := fun n => nth n l 0.

Definition fd_of (q : Z * Z * Z * Z) : fdesc :=
  let '(s, a, b, al) := q in mk_fdesc s a (if b <? 0 then None else Some b) al.

(** ------------------------------------------------------------------------- *)
(** Types, machdeps, conversions                                              *)
(** ------------------------------------------------------------------------- *)

Definition api_ik_size (md k : Z) : Z := ik_size (md_of md) (ik_of k).
Definition api_ik_align (md k : Z) : Z := ik_align (md_of md) (ik_of k).
Definition api_ik_signed (md k : Z) : bool := ik_signed (md_of md) (ik_of k).
Definition api_ik_min (md k : Z) : Z := ik_min (md_of md) (ik_of k).
Definition api_ik_max (md k : Z) : Z := ik_max (md_of md) (ik_of k).
Definition api_rank (k : Z) : Z := rank (ik_of k).
Definition api_conv_ik (md k v : Z) : Z := conv_ik (md_of md) (ik_of k) v.
Definition api_in_ik (md k v : Z) : bool := in_ik (md_of md) (ik_of k) v.
Definition api_integer_promotion (md k w : Z) : Z * Z :=
  at_code (integer_promotion (md_of md) (at_of k w)).
Definition api_usual_arith_conv (md k1 w1 k2 w2 : Z) : Z * Z :=
  at_code (usual_arith_conv (md_of md) (at_of k1 w1) (at_of k2 w2)).
Definition api_arith_conv_upstream (md k1 k2 : Z) : Z :=
  ik_code (arith_conv_upstream (md_of md) (ik_of k1) (ik_of k2)).
Definition api_literal_type (md v : Z) (decimal u : bool) (nl : Z) : option Z :=
  match literal_type (md_of md) v decimal u nl with Some k => Some (ik_code k) | None => None end.
Definition api_need_cast (md k1 w1 k2 w2 : Z) : bool :=
  need_cast (md_of md) (at_of k1 w1) (at_of k2 w2).
Definition api_need_cast_upstream (k1 w1 k2 w2 : Z) : bool :=
  need_cast_upstream (at_of k1 w1) (at_of k2 w2).
Definition api_conv_at (md k w v : Z) : Z := conv_at (md_of md) (at_of k w) v.
Definition api_ternary_type (md k1 w1 k2 w2 : Z) : Z * Z :=
  at_code (ternary_type (md_of md) (at_of k1 w1) (at_of k2 w2)).

(** ------------------------------------------------------------------------- *)
(** Integer constant folding                                                  *)
(** ------------------------------------------------------------------------- *)

Definition api_eval_unop (md op k v : Z) : option Z := eval_unop (md_of md) (unop_of op) (ik_of k) v.
Definition api_eval_binop (md op ko k a b : Z) : option Z :=
  eval_binop (md_of md) (binop_of op) (ik_of ko) (ik_of k) a b.
Definition api_eval (md : Z) (rho : list Z) (e : expr) : option Z := eval (md_of md) (env_of rho) e.
Definition api_const_fold (md : Z) (e : expr) : expr := const_fold (md_of md) e.
Definition api_const_fold_upstream (md : Z) (e : expr) : expr := const_fold_upstream (md_of md) e.
Definition api_const_value (e : expr) : option Z := match e with EConst v _ => Some v | _ => None end.

(** ------------------------------------------------------------------------- *)
(** Floats                                                                    *)
(** ------------------------------------------------------------------------- *)

Definition api_long_to_single_bits (n : Z) : Z := single_bits (fold_long_to_single n).
Definition api_long_to_single_bits_upstream (n : Z) : Z := single_bits (fold_long_to_single_upstream n).
Definition api_long_to_double_bits (n : Z) : Z := double_bits (fold_long_to_double n).
Definition api_hex_single_bits (m e : Z) : Z := single_bits (parse_hex_single (Z.to_pos m) e).
Definition api_hex_single_bits_upstream (m e : Z) : Z :=
  single_bits (parse_hex_single_upstream (Z.to_pos m) e).
Definition api_hex_double_bits (m e : Z) : Z := double_bits (parse_hex_double (Z.to_pos m) e).
Definition api_bool_of_double_bits (b : Z) : Z := bool_of_double (Float.of_bits (Int64.repr b)).
Definition api_double_to_int (b : Z) : option Z := fold_double_to_int (Float.of_bits (Int64.repr b)).

(** ------------------------------------------------------------------------- *)
(** Layout                                                                    *)
(** ------------------------------------------------------------------------- *)

Definition api_struct_size (packed : bool) (alignas : Z) (fs : list (Z * Z * Z * Z)) : Z :=
  struct_size packed alignas (map fd_of fs).
Definition api_struct_align (packed : bool) (alignas : Z) (fs : list (Z * Z * Z * Z)) : Z :=
  struct_align packed alignas (map fd_of fs).
Definition api_field_offsets (packed : bool) (fs : list (Z * Z * Z * Z)) : list (Z * Z) :=
  field_offsets packed (map fd_of fs).
Definition api_union_size (packed : bool) (alignas : Z) (fs : list (Z * Z * Z * Z)) : Z :=
  union_size packed alignas (map fd_of fs).
Definition api_scalar_fd (md k : Z) : Z * Z * Z * Z :=
  (ik_size (md_of md) (ik_of k), ik_align (md_of md) (ik_of k), -1, 0).

(** ------------------------------------------------------------------------- *)
(** Initializers, [const] substitution, [sizeof]                              *)
(** ------------------------------------------------------------------------- *)

Definition api_initialize (t : otype) (items : list (list nat * init)) : option oval := initialize t items.
Definition api_initialize_upstream (t : otype) (items : list (list nat * init)) : option oval :=
  initialize_upstream t items.
Definition api_get_at (t : otype) (v : oval) (p : list nat) : option oval := get_at t v p.

Definition cg_of (q : bool * bool * list Z) : cglobal := let '(c, v, i) := q in mk_cglobal c v i.

Definition api_eval_r (gs : list (bool * bool * list Z)) (vol rho : list Z) (e : rexp) : option Z :=
  eval_r (map cg_of gs) (fun n => nth n vol 0) (fun n => nth n rho 0) e.
Definition api_subst (gs : list (bool * bool * list Z)) (e : rexp) : rexp := subst (map cg_of gs) e.
Definition api_subst_upstream (gs : list (bool * bool * list Z)) (e : rexp) : rexp :=
  subst_upstream (map cg_of gs) e.

Definition api_sizeof_array (elem : Z) (vla : bool) (n : Z) : option (Z * nat) := sizeof_array elem vla n.
Definition api_sizeof_array_upstream (elem : Z) (vla has_call : bool) (n : Z) : option (Z * nat) :=
  sizeof_array_upstream elem vla has_call n.

(** ------------------------------------------------------------------------- *)
(** Defects found by the seeded campaign                                       *)
(** ------------------------------------------------------------------------- *)

Definition api_cond_const (c : cexp) : option Z := cond_const c.
Definition api_cond_const_upstream (c : cexp) : option Z := cond_const_upstream c.
Definition api_struct_size_upstream (packed : bool) (alignas : Z) (fs : list (Z * Z * Z * Z)) : Z :=
  struct_size_upstream packed alignas (map fd_of fs).
Definition api_field_offsets_upstream (packed : bool) (fs : list (Z * Z * Z * Z)) : list (Z * Z) :=
  field_offsets_upstream packed (map fd_of fs).

(** Sanity of the encodings. *)
Theorem api_const_fold_sound : forall md rho e,
  api_eval md rho (api_const_fold md e) = api_eval md rho e.
Proof.
  intros md rho e. unfold api_eval, api_const_fold. apply const_fold_sound.
  unfold md_of. destruct (md =? 0); [apply x86_64_wf | apply x86_32_wf].
Qed.

Theorem api_subst_sound : forall gs vol rho e,
  api_eval_r gs vol rho (api_subst gs e) = api_eval_r gs vol rho e.
Proof. intros. apply subst_sound. Qed.
