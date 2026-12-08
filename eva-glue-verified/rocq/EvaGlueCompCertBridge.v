(** * EvaGlueCompCertBridge: issue #198 against upstream CompCert 3.18

    Direct imports of [coq-compcert.3.18] ([Integers], [Values], [Memory],
    [Ctypes], [Cop], [Clight], [ClightBigstep]); no mirror.

    The concrete model of [EvaEqualityCoop] says that after [free(p)] (or
    the end of the lifetime of a pointed local) the pointer values that
    still designate the dead block are indeterminate, so reading or
    comparing them is undefined (C99 6.2.4p2, 7.20.3.2).  CompCert does
    not model indeterminate pointer values: copying a dangling pointer is
    defined there.  It does, however, make every *use* of the dead block
    undefined, which is what this file establishes:
    - Section 1: after [Mem.alloc] + [Mem.free], the block is no longer a
      (weakly) valid pointer and loads fail ([bridge_free_invalidates]);
      before the free it is ([bridge_alloc_valid]).  The model's [dangb]
      (pointer to a block absent from [clive]) is CompCert's
      [Mem.valid_pointer m b 0 = false].
    - Section 2: [Cop.sem_cmp] of the dangling pointer with itself is
      undefined ([None]) after the free and defined ([Some Vtrue]) before
      ([bridge_cmp_dangling_undefined], [bridge_cmp_live_defined]): the
      comparison [r == p] of witness 1 of #198 has no CompCert semantics on
      the dangling path.
    - Section 3: [ClightBigstep.exec_stmt] of [ok = (r == p);] runs before
      the free and has no execution at all after it.
    - Section 4: [Mem.free_list], used by Clight at function exit to
      release locals, invalidates them the same way (witness 2 / the
      callee-local variant [bug_ret_local]). *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Memory Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From EvaGlueVerified Require Import EvaEqualityCoop.

Import ListNotations.
Open Scope Z_scope.

Local Definition tint : type := Tint I32 Signed noattr.
Local Definition tptr : type := Tpointer tint noattr.

(* ========================================================================= *)
(* Section 1: free invalidates the block                                     *)
(* ========================================================================= *)

Lemma alloc_free_exists : forall m0 m1 b, Mem.alloc m0 0 4 = (m1, b) ->
  exists m2, Mem.free m1 b 0 4 = Some m2.
Proof.
  intros m0 m1 b A. destruct (Mem.range_perm_free m1 b 0 4) as [m2 F]; [|exists m2; exact F].
  intros ofs Hofs. eapply Mem.perm_alloc_2; eauto.
Qed.

Theorem bridge_alloc_valid : forall m0 m1 b, Mem.alloc m0 0 4 = (m1, b) ->
  Mem.valid_pointer m1 b 0 = true.
Proof.
  intros m0 m1 b A. apply Mem.valid_pointer_nonempty_perm.
  eapply Mem.perm_implies; [eapply Mem.perm_alloc_2; eauto; lia|constructor].
Qed.

Theorem bridge_free_invalidates : forall m0 m1 b m2, Mem.alloc m0 0 4 = (m1, b) ->
  Mem.free m1 b 0 4 = Some m2 ->
  Mem.valid_pointer m2 b 0 = false /\ Mem.weak_valid_pointer m2 b 0 = false /\
  Mem.load Mint32 m2 b 0 = None.
Proof.
  intros m0 m1 b m2 A F.
  assert (V0 : Mem.valid_pointer m2 b 0 = false).
  { destruct (Mem.valid_pointer m2 b 0) eqn:V; [|reflexivity]. exfalso.
    apply Mem.valid_pointer_nonempty_perm in V.
    eapply Mem.perm_free_2; [exact F| |exact V]. lia. }
  assert (V1 : Mem.valid_pointer m2 b (-1) = false).
  { destruct (Mem.valid_pointer m2 b (-1)) eqn:V; [|reflexivity]. exfalso.
    apply Mem.valid_pointer_nonempty_perm in V.
    eapply Mem.perm_free_3 in V; [|exact F].
    eapply Mem.perm_alloc_3 in V; [|exact A]. lia. }
  split; [exact V0|split].
  - unfold Mem.weak_valid_pointer. rewrite V0. simpl. exact V1.
  - destruct (Mem.load Mint32 m2 b 0) eqn:L; [|reflexivity]. exfalso.
    apply Mem.load_valid_access in L. destruct L as [R _].
    eapply Mem.perm_free_2; [exact F| |apply (R 0); simpl; lia]. lia.
Qed.

(* ========================================================================= *)
(* Section 2: comparing the dangling pointer                                 *)
(* ========================================================================= *)

Definition pnull : val := Vptr xH Ptrofs.zero.

Theorem bridge_cmp_live_defined : forall m0 m1 b, Mem.alloc m0 0 4 = (m1, b) ->
  Cop.sem_cmp Ceq (Vptr b Ptrofs.zero) tptr (Vptr b Ptrofs.zero) tptr m1 = Some Vtrue.
Proof.
  intros m0 m1 b A. pose proof (bridge_alloc_valid m0 m1 b A) as V.
  unfold Cop.sem_cmp, cmp_ptr; simpl. rewrite Ptrofs.unsigned_zero.
  destruct Archi.ptr64; simpl; destruct (eq_block b b) as [_|NE]; try congruence;
    rewrite ?V; simpl; try reflexivity.
Qed.

Theorem bridge_cmp_dangling_undefined : forall m0 m1 b m2, Mem.alloc m0 0 4 = (m1, b) ->
  Mem.free m1 b 0 4 = Some m2 ->
  Cop.sem_cmp Ceq (Vptr b Ptrofs.zero) tptr (Vptr b Ptrofs.zero) tptr m2 = None.
Proof.
  intros m0 m1 b m2 A F. destruct (bridge_free_invalidates m0 m1 b m2 A F) as (V0 & W & _).
  unfold Mem.weak_valid_pointer in W. rewrite V0 in W. simpl in W.
  unfold Cop.sem_cmp, cmp_ptr; simpl. rewrite Ptrofs.unsigned_zero.
  destruct Archi.ptr64; simpl; destruct (eq_block b b) as [_|NE]; try congruence;
    rewrite ?V0, ?W; reflexivity.
Qed.

(* ========================================================================= *)
(* Section 3: ClightBigstep                                                  *)
(* ========================================================================= *)

Definition fentry : Type :=
  genv -> function -> list Values.val -> Mem.mem -> Clight.env -> temp_env -> Mem.mem -> Prop.

(** [ok = (r == p);] with [r], [p] temporaries. *)
Definition s_cmp (ok r p : ident) : statement :=
  Sset ok (Ebinop Oeq (Etempvar r tptr) (Etempvar p tptr) tint).

Theorem bridge_exec_cmp_live : forall (fe : fentry) (ge : genv) e le m0 m1 b ok r p,
  Mem.alloc m0 0 4 = (m1, b) ->
  le ! r = Some (Vptr b Ptrofs.zero) -> le ! p = Some (Vptr b Ptrofs.zero) ->
  exec_stmt fe ge e le m1 (s_cmp ok r p) E0 (PTree.set ok Vtrue le) m1 Out_normal.
Proof.
  intros fe ge e le m0 m1 b ok r p A Hr Hp. unfold s_cmp. constructor.
  eapply eval_Ebinop; [constructor; exact Hr|constructor; exact Hp|].
  simpl. exact (bridge_cmp_live_defined m0 m1 b A).
Qed.

Theorem bridge_exec_cmp_dangling_stuck : forall (fe : fentry) (ge : genv) e le m0 m1 b m2 ok r p,
  Mem.alloc m0 0 4 = (m1, b) -> Mem.free m1 b 0 4 = Some m2 ->
  le ! r = Some (Vptr b Ptrofs.zero) -> le ! p = Some (Vptr b Ptrofs.zero) ->
  ~ exists t le' m' out, exec_stmt fe ge e le m2 (s_cmp ok r p) t le' m' out.
Proof.
  intros fe ge e le m0 m1 b m2 ok r p A F Hr Hp [t [le' [m' [out H]]]]. unfold s_cmp in H.
  inversion H; subst.
  match goal with He : eval_expr _ _ _ _ (Ebinop _ _ _ _) _ |- _ => inversion He; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar r _) _ |- _ => inversion H1; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with H1 : eval_expr _ _ _ _ (Etempvar p _) _ |- _ => inversion H1; subst end.
  2: match goal with Hl : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion Hl end.
  match goal with Hs : sem_binary_operation _ Oeq ?v1 _ ?v2 _ _ = Some _ |- _ =>
    assert (E1 : v1 = Vptr b Ptrofs.zero) by congruence;
    assert (E2 : v2 = Vptr b Ptrofs.zero) by congruence;
    subst v1 v2; cbn [sem_binary_operation typeof] in Hs;
    rewrite (bridge_cmp_dangling_undefined m0 m1 b _ A F) in Hs; discriminate
  end.
Qed.

(* ========================================================================= *)
(* Section 4: function exit (Mem.free_list) and the model                    *)
(* ========================================================================= *)

Theorem bridge_free_list_invalidates : forall m0 m1 b m2, Mem.alloc m0 0 4 = (m1, b) ->
  Mem.free_list m1 [(b, 0, 4)] = Some m2 ->
  Mem.valid_pointer m2 b 0 = false /\
  Cop.sem_cmp Ceq (Vptr b Ptrofs.zero) tptr (Vptr b Ptrofs.zero) tptr m2 = None.
Proof.
  intros m0 m1 b m2 A F. simpl in F. destruct (Mem.free m1 b 0 4) as [m3|] eqn:F3; [|discriminate].
  injection F as <-. split.
  - apply (bridge_free_invalidates m0 m1 b m3 A F3).
  - apply (bridge_cmp_dangling_undefined m0 m1 b m3 A F3).
Qed.

(** The model's verdict on witness 1 of #198 matches CompCert: the state
    in which the allocated block was freed is the dangling one, the state
    in which [p] points to the global is not. *)
Theorem bridge_witness_free_states :
  exists s_freed s_global, In s_freed free_states /\ In s_global free_states /\
    dangb s_freed 2 = true /\ memb 200 (clive s_freed) = false /\
    dangb s_global 2 = false /\ memb 100 (clive s_global) = true.
Proof.
  eexists; eexists; split; [left; reflexivity|split; [right; left; reflexivity|]].
  repeat split; reflexivity.
Qed.
