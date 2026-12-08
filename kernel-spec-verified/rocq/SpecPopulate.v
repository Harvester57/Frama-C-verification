(** * SpecPopulate: generated assigns / allocates / asm contracts

    Model of [src/kernel/internals/typing/populate_spec.ml],
    [infer_assigns.ml], [allocates.ml] and [asm_contracts.ml]
    (Frama-C 35.0~~dev, git 438c6df4c2).

    Upstream [Infer_assigns.from_prototype_vi] (ml:3-144), as modelled by
    [infer_up]:
    - formals whose pointee is itself a pointer ([int **]) are dropped
      (ml:25-28);
    - [void *] is treated as [char *] (ml:31-42);
    - a pointer to non-const [char] / [void] gives [*(p + (0 ..))], any
      other pointer to non-const gives [*p] (ml:97-105);
    - variadic arguments, globals and the pointees of pointer fields of
      pointed structures are never assigned.
    The [-generated-spec-mode] table (populate_spec.ml:386-397, 582-591) is
    [populate_assigns_up] / [populate_allocates_up].

    [may_write] is the frame semantics of a function known only by its
    prototype: it may write globals, memory reached through variadic
    arguments, every object of any offset reached through a chain of
    pointers to non-const, and memory reached through pointer fields of
    structures. The frame soundness theorem [inferred_assigns_sound] states
    that the verified generated clause covers every such location;
    [asm_contract_sound] is the analogue for inline asm ([visit_assembly],
    asm_contracts.ml:101-238), where a ["memory"] clobber allows any write.

    Zero axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From KernelSpecVerified Require Import KernelSpecTypes.
Import ListNotations.

(* ========================================================================= *)
(* Frame semantics of a prototype                                            *)
(* ========================================================================= *)

(** [wr t k]: the object reached after [k] dereferences from a value of
    type [t] is writable (the last pointer is to non-const). *)
Inductive wr : cty -> nat -> Prop :=
  | wr_here : forall u, wr (CPtr false u) 1
  | wr_deeper : forall c u k, wr u k -> wr (CPtr c u) (S k).

(** [sp t k]: a structure with a pointer field is reached after [k]
    dereferences. *)
Inductive sp : cty -> nat -> Prop :=
  | sp_here : sp (CStruct true) 0
  | sp_deeper : forall c u k, sp u k -> sp (CPtr c u) (S k).

Inductive may_write (pr : proto) : aloc -> Prop :=
  | mw_globals : may_write pr AGlobals
  | mw_varargs : pr_variadic pr = true -> may_write pr AVarargs
  | mw_deref : forall i t d, nth_error (pr_params pr) i = Some t -> wr t d -> may_write pr (ADeref i d)
  | mw_field : forall i t d, nth_error (pr_params pr) i = Some t -> sp t d -> may_write pr (AField i d).

Definition aloc_eqb (a b : aloc) : bool :=
  match a, b with
  | ADeref i d, ADeref j e => Nat.eqb i j && Nat.eqb d e
  | AElem i, AElem j => Nat.eqb i j
  | ARange i, ARange j => Nat.eqb i j
  | AField i d, AField j e => Nat.eqb i j && Nat.eqb d e
  | AVarargs, AVarargs | AGlobals, AGlobals | AAll, AAll => true
  | _, _ => false
  end.

(** [a] (a clause item) covers the location class [l]. *)
Definition aloc_covers (a l : aloc) : bool :=
  match a, l with
  | AAll, _ => true
  | ARange i, ADeref j 1 => Nat.eqb i j
  | _, _ => aloc_eqb a l
  end.

Definition covers (c : aclause) (l : aloc) : bool :=
  match c with
  | None => true
  | Some ls => existsb (fun a => aloc_covers a l) ls
  end.

(* ========================================================================= *)
(* Generators                                                                *)
(* ========================================================================= *)

Fixpoint mapi_from {A B : Type} (f : nat -> A -> B) (k : nat) (l : list A) : list B :=
  match l with
  | [] => []
  | x :: r => f k x :: mapi_from f (S k) r
  end.

Definition is_ptr_ty (t : cty) : bool := match t with CPtr _ _ => true | _ => false end.

(** Upstream [from_prototype_vi]. *)
Definition up_param (i : nat) (t : cty) : list aloc :=
  match t with
  | CPtr c u =>
    if is_ptr_ty u || c then []
    else match u with CChar | CVoid => [ARange i] | _ => [AElem i] end
  | _ => []
  end.

Definition infer_up (pr : proto) : aclause :=
  Some (concat (mapi_from up_param 0 (pr_params pr))).

(** Verified: every writable depth, structures with pointer fields,
    globals and variadic arguments. *)
Fixpoint vlocs (i d : nat) (t : cty) : list aloc :=
  match t with
  | CPtr c u => (if c then [] else [ADeref i (S d)]) ++ vlocs i (S d) u
  | CStruct true => [AField i d]
  | _ => []
  end.

Definition infer_v (pr : proto) : aclause :=
  Some (AGlobals :: (if pr_variadic pr then [AVarargs] else [])
        ++ concat (mapi_from (fun i t => vlocs i 0 t) 0 (pr_params pr))).

(** [-generated-spec-mode] for the [assigns] clause of a prototype
    (populate_spec.ml:386-397): acsl generates none ([WritesAny]),
    frama-c infers, safe generates none for a prototype and [\nothing] for
    a defined function. *)
Definition populate_assigns (infer : proto -> aclause) (m : gmode) (has_body : bool) (pr : proto) : aclause :=
  match m with
  | GMAcsl => None
  | GMFramac => infer pr
  | GMSafe => if has_body then Some [] else None
  end.

Definition populate_assigns_up := populate_assigns infer_up.
Definition populate_assigns_v := populate_assigns infer_v.

(** [allocates] (populate_spec.ml:582-591): [Some []] is
    [allocates \nothing], [None] no clause. Upstream: [\nothing] in acsl and
    frama-c modes; verified: no clause for a prototype. *)
Definition populate_allocates_up (m : gmode) (has_body : bool) : option (list aloc) :=
  match m with
  | GMAcsl | GMFramac => Some []
  | GMSafe => if has_body then Some [] else None
  end.

Definition populate_allocates_v (m : gmode) (has_body : bool) : option (list aloc) :=
  if has_body then populate_allocates_up m has_body else None.

(* ========================================================================= *)
(* Frame soundness                                                           *)
(* ========================================================================= *)

Lemma vlocs_deref : forall t k, wr t k -> forall i d, In (ADeref i (d + k)) (vlocs i d t).
Proof.
  induction 1 as [u|c u k W IH]; intros i d; simpl.
  - left; f_equal; lia.
  - apply in_or_app; right; replace (d + S k)%nat with (S d + k)%nat by lia; apply IH.
Qed.

Lemma vlocs_field : forall t k, sp t k -> forall i d, In (AField i (d + k)) (vlocs i d t).
Proof.
  induction 1 as [|c u k Hs IH]; intros i d; simpl.
  - left; f_equal; lia.
  - apply in_or_app; right; replace (d + S k)%nat with (S d + k)%nat by lia; apply IH.
Qed.

Lemma mapi_from_nth : forall {A B : Type} (f : nat -> A -> B) l k i x,
  nth_error l i = Some x -> In (f (k + i)%nat x) (mapi_from f k l).
Proof.
  intros A B f l; induction l as [|y l IH]; intros k [|i] x H; simpl in *; try discriminate.
  - inversion H; subst; left; f_equal; lia.
  - right; replace (k + S i)%nat with (S k + i)%nat by lia; apply IH; auto.
Qed.

Lemma aloc_covers_refl : forall l, aloc_covers l l = true.
Proof.
  intros [i d|i|i|i d| | |]; simpl; rewrite ?Nat.eqb_refl; auto.
Qed.

Lemma covers_in : forall ls l, In l ls -> covers (Some ls) l = true.
Proof. intros ls l I; simpl; apply existsb_exists; exists l; split; auto using aloc_covers_refl. Qed.

(** Frame soundness of the verified generated [assigns] clause. *)
Theorem inferred_assigns_sound : forall pr l, may_write pr l -> covers (infer_v pr) l = true.
Proof.
  intros pr l M; unfold infer_v; apply covers_in.
  destruct M as [|V|i t d Hn W|i t d Hn Hs].
  - left; auto.
  - right; rewrite V; left; auto.
  - right; apply in_or_app; right; apply in_concat.
    exists (vlocs i 0 t); split.
    + exact (mapi_from_nth (fun i t => vlocs i 0 t) _ 0 i t Hn).
    + exact (vlocs_deref t d W i 0).
  - right; apply in_or_app; right; apply in_concat.
    exists (vlocs i 0 t); split.
    + exact (mapi_from_nth (fun i t => vlocs i 0 t) _ 0 i t Hn).
    + exact (vlocs_field t d Hs i 0).
Qed.

Theorem populate_assigns_sound : forall m pr l,
  may_write pr l -> covers (populate_assigns_v m false pr) l = true.
Proof.
  intros [] pr l M; simpl; auto; apply inferred_assigns_sound; auto.
Qed.

(** A prototype may allocate or free: no [allocates] clause is generated. *)
Theorem allocates_sound : forall m, populate_allocates_v m false = None.
Proof. reflexivity. Qed.

(* ========================================================================= *)
(* Inline asm                                                                *)
(* ========================================================================= *)

(** [visit_assembly]: outputs are written; a pointer-typed input adds
    [*(p + (..))]; the address of an object as input adds nothing (its
    lvalue is an [int]); a ["memory"] clobber only triggers a warning. *)
Definition asm_assigns_up (a : asm_stmt) : list asmloc :=
  map ALObj (asm_outs a) ++
  concat (map (fun i => match i with AInPtr k => [ALThrough k] | _ => [] end) (asm_ins a)).

Definition asm_assigns_v (a : asm_stmt) : list asmloc :=
  if asm_memory a then [ALAll] else asm_assigns_up a.

(** GCC semantics: outputs are written; memory reached through a pointer
    input may be written; with a ["memory"] clobber any memory may be
    written. *)
Inductive asm_may_write (a : asm_stmt) : asmloc -> Prop :=
  | amw_out : forall x, In x (asm_outs a) -> asm_may_write a (ALObj x)
  | amw_ptr : forall k, In (AInPtr k) (asm_ins a) -> asm_may_write a (ALThrough k)
  | amw_mem : forall l, asm_memory a = true -> asm_may_write a l.

Definition asmloc_eqb (a b : asmloc) : bool :=
  match a, b with
  | ALObj x, ALObj y => Nat.eqb x y
  | ALThrough x, ALThrough y => Nat.eqb x y
  | ALAll, ALAll => true
  | _, _ => false
  end.

Definition asm_covers (ls : list asmloc) (l : asmloc) : bool :=
  existsb (fun a => match a with ALAll => true | _ => asmloc_eqb a l end) ls.

Theorem asm_contract_sound : forall a l, asm_may_write a l -> asm_covers (asm_assigns_v a) l = true.
Proof.
  intros a l M; unfold asm_assigns_v, asm_covers.
  destruct (asm_memory a) eqn:Mem; [reflexivity|].
  apply existsb_exists; destruct M as [x I|k I|l' Mm]; [| |congruence].
  - exists (ALObj x); split; [apply in_or_app; left; apply in_map; auto|simpl; apply Nat.eqb_refl].
  - exists (ALThrough k); split; [|simpl; apply Nat.eqb_refl].
    apply in_or_app; right; apply in_concat; exists [ALThrough k]; split; [|left; auto].
    apply in_map_iff; exists (AInPtr k); auto.
Qed.

(** Without a ["memory"] clobber both generators agree. *)
Theorem asm_no_clobber_agree : forall a, asm_memory a = false -> asm_assigns_v a = asm_assigns_up a.
Proof. intros a H; unfold asm_assigns_v; rewrite H; reflexivity. Qed.
