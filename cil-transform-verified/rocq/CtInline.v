(** * CtInline: [-inline-calls] annotations and storage ([inline.ml])

    Model of [src/kernel/services/ast_transformations/inline.ml]:
    - logic labels: an annotation of the callee (code annotation, or
      callee contract turned into a statement contract) is evaluated in
      a label environment where [Pre] is the state at callee entry.
      Inlined in a caller, the copy is evaluated in the caller's label
      environment, where [Pre] is the caller's entry. Upstream copies
      the annotation with [Pre] unchanged ([inline.ml:56-158], no
      [vlogic_label] override, #247); [inline_fixed] rebinds [Pre] to a
      fresh label placed at the call site ([inline_pre_sound]).
    - preconditions: the callee [requires] become a statement contract
      of the inlined block ([inline.ml:113-116]) that neither Eva nor
      WP checks, so the call-site obligations disappear (#253);
      [inline_req_fixed] keeps them as assertions at the head of the
      block ([inline_requires_sound]).
    - storage: the copy renames the callee's locals and formals with a
      fresh injective renaming and maps globals and statics to
      themselves ([inline.ml:73-76,152]); statics are therefore shared
      between all inlined copies and the original callee
      ([inline_static_shared], [inline_locals_fresh]).

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From CilTransformVerified Require Import CtTypes.
Import ListNotations.
Open Scope Z_scope.

Inductive alabel : Type := APre | AHere | ALab (l : Z).

Inductive aterm : Type :=
  | TConst (z : Z)
  | TAt (x : ident) (l : alabel)
  | TAdd (a b : aterm).

Inductive apred : Type :=
  | ATrue
  | AEq (a b : aterm)
  | ALe (a b : aterm)
  | AAnd (p q : apred)
  | ANot (p : apred).

(** A label environment maps a label to a memory. *)
Definition lenv := alabel -> ident -> Z.

Fixpoint eval_t (E : lenv) (t : aterm) : Z :=
  match t with
  | TConst z => z
  | TAt x l => E l x
  | TAdd a b => eval_t E a + eval_t E b
  end.

Fixpoint eval_p (E : lenv) (p : apred) : bool :=
  match p with
  | ATrue => true
  | AEq a b => Z.eqb (eval_t E a) (eval_t E b)
  | ALe a b => Z.leb (eval_t E a) (eval_t E b)
  | AAnd p q => eval_p E p && eval_p E q
  | ANot p => negb (eval_p E p)
  end.

(** Label environment of the callee: [Pre] is the callee entry. *)
Definition callee_env (entry here : ident -> Z) (others : Z -> ident -> Z) : lenv :=
  fun l => match l with APre => entry | AHere => here | ALab k => others k end.

(** Label environment of the caller after inlining: [Pre] is the
    caller entry, [ALab L] the call site. *)
Definition caller_env (cpre callsite here : ident -> Z) (L : Z) (others : Z -> ident -> Z) : lenv :=
  fun l => match l with
           | APre => cpre
           | AHere => here
           | ALab k => if Z.eqb k L then callsite else others k
           end.

Definition rebind (L : Z) (l : alabel) : alabel := match l with APre => ALab L | l => l end.

Fixpoint rebind_t (L : Z) (t : aterm) : aterm :=
  match t with
  | TConst z => TConst z
  | TAt x l => TAt x (rebind L l)
  | TAdd a b => TAdd (rebind_t L a) (rebind_t L b)
  end.

Fixpoint inline_fixed (L : Z) (p : apred) : apred :=
  match p with
  | ATrue => ATrue
  | AEq a b => AEq (rebind_t L a) (rebind_t L b)
  | ALe a b => ALe (rebind_t L a) (rebind_t L b)
  | AAnd p q => AAnd (inline_fixed L p) (inline_fixed L q)
  | ANot p => ANot (inline_fixed L p)
  end.

Definition inline_upstream (L : Z) (p : apred) : apred := p.

Fixpoint labs_t (t : aterm) : list Z :=
  match t with
  | TConst _ => []
  | TAt _ (ALab k) => [k]
  | TAt _ _ => []
  | TAdd a b => labs_t a ++ labs_t b
  end.

Fixpoint labs_p (p : apred) : list Z :=
  match p with
  | ATrue => []
  | AEq a b | ALe a b => labs_t a ++ labs_t b
  | AAnd p q => labs_p p ++ labs_p q
  | ANot p => labs_p p
  end.

Lemma rebind_t_sound : forall t cpre site here L others,
  ~ In L (labs_t t) ->
  eval_t (caller_env cpre site here L others) (rebind_t L t) = eval_t (callee_env site here others) t.
Proof.
  induction t as [z|x l|a IHa b IHb]; intros cpre site here L others F; simpl in *; auto.
  - destruct l as [| |k]; simpl; [rewrite Z.eqb_refl; reflexivity|reflexivity|].
    destruct (Z.eqb_spec k L); [subst; exfalso; apply F; left; reflexivity|reflexivity].
  - rewrite in_app_iff in F; rewrite IHa, IHb; auto.
Qed.

(** The inlined annotation has the meaning of the callee's annotation
    at the call site, whatever the caller's entry state. *)
Theorem inline_pre_sound : forall p cpre site here L others,
  ~ In L (labs_p p) ->
  eval_p (caller_env cpre site here L others) (inline_fixed L p) = eval_p (callee_env site here others) p.
Proof.
  induction p as [|a b|a b|p IHp q IHq|p IHp]; intros cpre site here L others F; simpl in *; auto;
    try (rewrite in_app_iff in F; rewrite !rebind_t_sound by tauto; reflexivity).
  - rewrite in_app_iff in F; rewrite IHp, IHq by tauto; reflexivity.
  - rewrite IHp by auto; reflexivity.
Qed.

(** ** Preconditions of the inlined call *)

(** Obligations a statement list leaves to the analyzers: the
    assertions it emits, evaluated in the caller's environment. *)
Definition obligations (E : lenv) (asserts : list apred) : bool := forallb (eval_p E) asserts.

Definition inline_req_fixed (L : Z) (reqs : list apred) : list apred := map (inline_fixed L) reqs.
Definition inline_req_upstream (L : Z) (reqs : list apred) : list apred := [].

(** The obligations kept by the inlined block are exactly the callee's
    preconditions at the call site (where [Pre] and [Here] coincide). *)
Theorem inline_requires_sound : forall reqs cpre site L others,
  (forall p, In p reqs -> ~ In L (labs_p p)) ->
  obligations (caller_env cpre site site L others) (inline_req_fixed L reqs) =
  forallb (eval_p (callee_env site site others)) reqs.
Proof.
  intros reqs cpre site L others F; unfold obligations, inline_req_fixed.
  induction reqs as [|p r IH]; simpl; auto.
  rewrite inline_pre_sound by (apply F; left; reflexivity).
  rewrite IH; auto. intros q I; apply F; right; exact I.
Qed.

(** ** Storage of the inlined copy *)

Definition inline_rename (locals : list ident) (fresh : ident -> ident) (x : ident) : ident :=
  if existsb (Z.eqb x) locals then fresh x else x.

Theorem inline_static_shared : forall locals fresh x,
  ~ In x locals -> inline_rename locals fresh x = x.
Proof.
  intros locals fresh x N; unfold inline_rename.
  destruct (existsb (Z.eqb x) locals) eqn:E; auto.
  apply existsb_exists in E; destruct E as (y & I & Ey); apply Z.eqb_eq in Ey; subst; contradiction.
Qed.

Theorem inline_locals_fresh : forall locals fresh caller x y,
  (forall a b, fresh a = fresh b -> a = b) ->
  (forall a, In a locals -> ~ In (fresh a) caller) ->
  In x locals -> (In y locals -> x <> y -> inline_rename locals fresh x <> inline_rename locals fresh y) /\
  ~ In (inline_rename locals fresh x) caller.
Proof.
  intros locals fresh caller x y Inj Fr Ix.
  assert (Rx : inline_rename locals fresh x = fresh x).
  { unfold inline_rename; destruct (existsb (Z.eqb x) locals) eqn:E; auto.
    exfalso; rewrite <- Bool.not_true_iff_false in E; apply E, existsb_exists; exists x; split; auto; apply Z.eqb_refl. }
  split.
  - intros Iy D. rewrite Rx.
    assert (Ry : inline_rename locals fresh y = fresh y).
    { unfold inline_rename; destruct (existsb (Z.eqb y) locals) eqn:E; auto.
      exfalso; rewrite <- Bool.not_true_iff_false in E; apply E, existsb_exists; exists y; split; auto; apply Z.eqb_refl. }
    rewrite Ry; intro Q; apply D, Inj, Q.
  - rewrite Rx; apply Fr; exact Ix.
Qed.
