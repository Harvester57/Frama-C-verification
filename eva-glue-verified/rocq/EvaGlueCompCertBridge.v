(** * EvaGlueCompCertBridge: issue #198 against upstream CompCert 3.18

    Direct imports of [coq-compcert.3.18] ([Integers], [Values], [Memory],
    [Ctypes], [Cop], [Clight], [ClightBigstep]); no mirror.

    The concrete model of [EvaEqualityCoop] says that after [free(p)] (or
    the end of the lifetime of a pointed local) the pointer values that
    still designate the dead block are indeterminate, so reading or
    comparing them is undefined (C99 6.2.4p2, 7.20.3.2).  CompCert does
    not model indeterminate pointer values: copying a dangling pointer is
    defined there.  It does, however, make every *use* of the dead block
    undefined, which this file establishes and connects explicitly to
    [EvaEqualityCoop] and [EvaAlarmset]:
    - Section 1: after [Mem.alloc] + [Mem.free], the block is no longer a
      (weakly) valid pointer and loads fail ([bridge_free_invalidates]);
      before the free it is ([bridge_alloc_valid]).
    - Section 2: [Cop.sem_cmp] of the dangling pointer with itself is
      undefined ([None]) after the free and defined ([Some Vtrue]) before
      ([bridge_cmp_dangling_undefined], [bridge_cmp_live_defined]): the
      comparison [r == p] of witness 1 of #198 has no CompCert semantics on
      the dangling path.
    - Section 3: [ClightBigstep.exec_stmt] of [ok = (r == p);] runs before
      the free and has no execution at all after it.
    - Section 4: [Mem.free_list], used by Clight at function exit to
      release locals, invalidates them the same way (witness 2 / the
      callee-local variant [bug_ret_local]).
    - Section 5: explicit correspondence ([state_matches_mem]) between
      CompCert [(temp_env, Mem.mem)] and [EvaEqualityCoop.cstate], lockstep
      simulation of [Mem.alloc] / [Mem.free] ([bridge_alloc_step_matches],
      [bridge_free_step_matches]), and end-to-end proofs that
      [eq_coop_fixed] preserves dangling-pointer alarms on freed CompCert
      blocks ([bridge_eq_coop_fixed_preserves_freed_alarm],
      [bridge_free_list_preserves_freed_alarm]) while [eq_coop_upstream]
      suppresses them ([bridge_eq_coop_upstream_suppresses_freed_alarm]),
      instantiated on witness 1 ([bridge_witness_free_states]). *)

From Stdlib Require Import ZArith Lia Bool List.
From compcert.lib Require Import Coqlib Integers Maps.
From compcert.common Require Import AST Values Memory Events Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From EvaGlueVerified Require Import EvaGlueTypes EvaAlarmset EvaEvalMonad EvaEqualityCoop.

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
(* Section 4: function exit (Mem.free_list)                                  *)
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

(* ========================================================================= *)
(* Section 5: CompCert <-> EvaEqualityCoop / EvaAlarmset bridge              *)
(* ========================================================================= *)

(** Correspondence between CompCert block validity at offset 0 and the
    live-block list of [EvaEqualityCoop.cstate], using [Z.pos] to embed
    CompCert [block] ([positive]) into [Z]. *)
Definition live_matches_mem (m : Mem.mem) (s : cstate) : Prop :=
  forall b : block, memb (Z.pos b) (clive s) = Mem.valid_pointer m b 0.

(** Correspondence between Clight temporaries holding base pointers
    ([Vptr b Ptrofs.zero]) and [EvaEqualityCoop.cstate] pointer bindings. *)
Definition env_matches_temp (le : temp_env) (s : cstate) : Prop :=
  forall (id : ident) (b : block),
    le ! id = Some (Vptr b Ptrofs.zero) ->
    lookup (Z.pos id) (cvars s) = Some (CPtr (Z.pos b)).

Definition state_matches_mem (le : temp_env) (m : Mem.mem) (s : cstate) : Prop :=
  live_matches_mem m s /\ env_matches_temp le s.

Lemma valid_pointer_alloc_other : forall m0 m1 b b',
  Mem.alloc m0 0 4 = (m1, b) -> b' <> b ->
  Mem.valid_pointer m1 b' 0 = Mem.valid_pointer m0 b' 0.
Proof.
  intros m0 m1 b b' A Hne.
  destruct (Mem.valid_pointer m1 b' 0) eqn:V1, (Mem.valid_pointer m0 b' 0) eqn:V0;
    try reflexivity; exfalso.
  - apply Mem.valid_pointer_nonempty_perm in V1.
    eapply Mem.perm_alloc_4 in V1; [|exact A|exact Hne].
    apply Mem.valid_pointer_nonempty_perm in V1. congruence.
  - apply Mem.valid_pointer_nonempty_perm in V0.
    eapply Mem.perm_alloc_1 in V0; [|exact A].
    apply Mem.valid_pointer_nonempty_perm in V0. congruence.
Qed.

Lemma valid_pointer_free_other : forall m1 b m2 b',
  Mem.free m1 b 0 4 = Some m2 -> b' <> b ->
  Mem.valid_pointer m2 b' 0 = Mem.valid_pointer m1 b' 0.
Proof.
  intros m1 b m2 b' F Hne.
  destruct (Mem.valid_pointer m2 b' 0) eqn:V2, (Mem.valid_pointer m1 b' 0) eqn:V1;
    try reflexivity; exfalso.
  - apply Mem.valid_pointer_nonempty_perm in V2.
    eapply Mem.perm_free_3 in V2; [|exact F].
    apply Mem.valid_pointer_nonempty_perm in V2. congruence.
  - apply Mem.valid_pointer_nonempty_perm in V1.
    eapply Mem.perm_free_1 in V1; [|exact F|left; exact Hne].
    apply Mem.valid_pointer_nonempty_perm in V1. congruence.
Qed.

Lemma memb_filter_neq : forall x y l,
  memb x (filter (fun c => negb (Z.eqb c y)) l) =
  if Z.eqb x y then false else memb x l.
Proof.
  intros x y l. induction l as [|h t IH]; simpl.
  - destruct (Z.eqb x y); reflexivity.
  - destruct (Z.eqb h y) eqn:Ehy; simpl.
    + apply Z.eqb_eq in Ehy; subst h. rewrite IH.
      destruct (Z.eqb x y); reflexivity.
    + rewrite IH. destruct (Z.eqb x h) eqn:Exh.
      * apply Z.eqb_eq in Exh; subst h. rewrite Ehy. reflexivity.
      * destruct (Z.eqb x y); reflexivity.
Qed.

(** [Mem.alloc] corresponds in lockstep to prepending the allocated block to
    [clive]. *)
Theorem bridge_alloc_step_matches : forall m0 m1 b le s,
  Mem.alloc m0 0 4 = (m1, b) ->
  state_matches_mem le m0 s ->
  state_matches_mem le m1 {| cvars := cvars s; clive := Z.pos b :: clive s |}.
Proof.
  intros m0 m1 b le s A [Hl He]. split; [|exact He].
  intros b'. unfold memb; cbn [clive existsb].
  destruct (eq_block b' b) as [->|Hne].
  - rewrite Z.eqb_refl. simpl. symmetry. exact (bridge_alloc_valid m0 m1 b A).
  - assert (Hze : Z.eqb (Z.pos b') (Z.pos b) = false).
    { apply Z.eqb_neq. intros H. apply Hne. congruence. }
    rewrite Hze. simpl. change (existsb (Z.eqb (Z.pos b')) (clive s)) with (memb (Z.pos b') (clive s)).
    rewrite (Hl b').
    symmetry. exact (valid_pointer_alloc_other m0 m1 b b' A Hne).
Qed.

(** [Mem.free] corresponds in lockstep to [EvaEqualityCoop.kill_block]. *)
Theorem bridge_free_step_matches : forall m0 m1 b m2 le s,
  Mem.alloc m0 0 4 = (m1, b) ->
  Mem.free m1 b 0 4 = Some m2 ->
  state_matches_mem le m1 s ->
  state_matches_mem le m2 (kill_block (Z.pos b) s).
Proof.
  intros m0 m1 b m2 le s A F [Hl He]. split; [|exact He].
  intros b'. unfold kill_block; simpl. rewrite memb_filter_neq.
  destruct (eq_block b' b) as [->|Hne].
  - rewrite Z.eqb_refl. symmetry.
    exact (proj1 (bridge_free_invalidates m0 m1 b m2 A F)).
  - assert (Hze : Z.eqb (Z.pos b') (Z.pos b) = false).
    { apply Z.eqb_neq. intros H. apply Hne. congruence. }
    rewrite Hze. rewrite (Hl b').
    symmetry. exact (valid_pointer_free_other m1 b m2 b' F Hne).
Qed.

(** On any CompCert memory state where an allocated block [b] has been freed
    and a temporary [id] points to [b], any matching [EvaEqualityCoop.cstate]
    marks [id] as dangling ([dangb = true]), matching CompCert's undefined
    pointer comparison. *)
Theorem bridge_freed_block_dangling : forall m0 m1 b m2 le s id,
  Mem.alloc m0 0 4 = (m1, b) ->
  Mem.free m1 b 0 4 = Some m2 ->
  state_matches_mem le m2 s ->
  le ! id = Some (Vptr b Ptrofs.zero) ->
  dangb s (Z.pos id) = true /\
  Cop.sem_cmp Ceq (Vptr b Ptrofs.zero) tptr (Vptr b Ptrofs.zero) tptr m2 = None.
Proof.
  intros m0 m1 b m2 le s id A F [Hl He] Hid. split.
  - unfold dangb. rewrite (He id b Hid). rewrite (Hl b).
    rewrite (proj1 (bridge_free_invalidates m0 m1 b m2 A F)). reflexivity.
  - exact (bridge_cmp_dangling_undefined m0 m1 b m2 A F).
Qed.

(** End-to-end soundness bridge: whenever a collecting set [S] contains a
    [cstate] matching a CompCert memory where block [b] was freed while [id]
    still points to [b], [eq_coop_fixed] preserves the dangling-pointer alarm
    (never reports [STrue]) and preserves every alarm status of cvalue alone. *)
Theorem bridge_eq_coop_fixed_preserves_freed_alarm : forall m0 m1 b m2 le s S E id,
  Mem.alloc m0 0 4 = (m1, b) ->
  Mem.free m1 b 0 4 = Some m2 ->
  state_matches_mem le m2 s ->
  le ! id = Some (Vptr b Ptrofs.zero) ->
  In s S ->
  viol_at S (Z.pos id) (dangling (Z.pos id)) /\
  find (dangling (Z.pos id)) (snd (read_alarms eq_coop_fixed S E (Z.pos id))) <> STrue /\
  (forall a, find a (snd (read_alarms eq_coop_fixed S E (Z.pos id))) =
             find a (snd (read_alarms_cvalue S (Z.pos id)))).
Proof.
  intros m0 m1 b m2 le s S E id A F Hm Hid Hin.
  destruct (bridge_freed_block_dangling m0 m1 b m2 le s id A F Hm Hid) as [Hd _].
  assert (Hv : viol_at S (Z.pos id) (dangling (Z.pos id))).
  { split; [reflexivity|exists s; split; assumption]. }
  split; [exact Hv|split].
  - intros Htrue.
    destruct (eq_coop_fixed_read_spec S E (Z.pos id) (dangling (Z.pos id))) as [Ht _].
    exact (Ht Htrue Hv).
  - intros a. rewrite read_alarms_fixed_eq_cvalue. reflexivity.
Qed.

(** Contrast on the same CompCert freed block: when [id] is in an equality
    class, [eq_coop_upstream] suppresses the dangling alarm to [STrue] and
    violates [read_spec], even though CompCert's pointer comparison is
    undefined. *)
Theorem bridge_eq_coop_upstream_suppresses_freed_alarm : forall m0 m1 b m2 le s S E id,
  Mem.alloc m0 0 4 = (m1, b) ->
  Mem.free m1 b 0 4 = Some m2 ->
  state_matches_mem le m2 s ->
  le ! id = Some (Vptr b Ptrofs.zero) ->
  In s S ->
  in_class E (Z.pos id) = true ->
  find (dangling (Z.pos id)) (snd (read_alarms eq_coop_upstream S E (Z.pos id))) = STrue /\
  ~ read_spec eq_coop_upstream S E (Z.pos id).
Proof.
  intros m0 m1 b m2 le s S E id A F Hm Hid Hin Hc.
  destruct (bridge_freed_block_dangling m0 m1 b m2 le s id A F Hm Hid) as [Hd _].
  split.
  - apply eq_coop_upstream_suppresses. exact Hc.
  - apply eq_coop_upstream_unsound; [exact Hc|exists s; split; assumption].
Qed.

(** Same alarm-preservation bridge for function-exit deallocation via
    [Mem.free_list]. *)
Theorem bridge_free_list_preserves_freed_alarm : forall m0 m1 b m2 le s S E id,
  Mem.alloc m0 0 4 = (m1, b) ->
  Mem.free_list m1 [(b, 0, 4)] = Some m2 ->
  state_matches_mem le m2 s ->
  le ! id = Some (Vptr b Ptrofs.zero) ->
  In s S ->
  find (dangling (Z.pos id)) (snd (read_alarms eq_coop_fixed S E (Z.pos id))) <> STrue /\
  Cop.sem_cmp Ceq (Vptr b Ptrofs.zero) tptr (Vptr b Ptrofs.zero) tptr m2 = None.
Proof.
  intros m0 m1 b m2 le s S E id A Fl Hm Hid Hin.
  simpl in Fl. destruct (Mem.free m1 b 0 4) as [m3|] eqn:F3; [|discriminate].
  injection Fl as <-. split.
  - exact (proj1 (proj2 (bridge_eq_coop_fixed_preserves_freed_alarm
                           m0 m1 b m3 le s S E id A F3 Hm Hid Hin))).
  - exact (bridge_cmp_dangling_undefined m0 m1 b m3 A F3).
Qed.

(** Witness 1 of issue #198 backed directly by CompCert [Mem.empty] +
    [Mem.alloc] + [Mem.free]: the two collecting states of the model match
    the two CompCert memories in lockstep; [eq_coop_fixed] preserves the
    [SUnknown] dangling alarm while [eq_coop_upstream] erases it to [STrue]. *)
Theorem bridge_witness_free_states :
  exists bg bh m1 m2 m_freed le_freed le_global s_freed s_global S E,
    Mem.alloc Mem.empty 0 4 = (m1, bg) /\
    Mem.alloc m1 0 4 = (m2, bh) /\
    Mem.free m2 bh 0 4 = Some m_freed /\
    S = [s_freed; s_global] /\
    In s_freed S /\ In s_global S /\
    state_matches_mem le_freed m_freed s_freed /\
    state_matches_mem le_global m2 s_global /\
    dangb s_freed (Z.pos 2%positive) = true /\
    Cop.sem_cmp Ceq (Vptr bh Ptrofs.zero) tptr (Vptr bh Ptrofs.zero) tptr m_freed = None /\
    dangb s_global (Z.pos 2%positive) = false /\
    Cop.sem_cmp Ceq (Vptr bg Ptrofs.zero) tptr (Vptr bg Ptrofs.zero) tptr m2 = Some Vtrue /\
    find (dangling (Z.pos 2%positive)) (snd (read_alarms eq_coop_fixed S E (Z.pos 2%positive))) = SUnknown /\
    find (dangling (Z.pos 2%positive)) (snd (read_alarms eq_coop_upstream S E (Z.pos 2%positive))) = STrue.
Proof.
  destruct (Mem.alloc Mem.empty 0 4) as [m1 bg] eqn:Ag.
  destruct (Mem.alloc m1 0 4) as [m2 bh] eqn:Ah.
  destruct (alloc_free_exists m1 m2 bh Ah) as [m_freed Fh].
  assert (Hne : bh <> bg).
  { pose proof (Mem.alloc_result _ _ _ _ _ Ag) as Rg.
    pose proof (Mem.alloc_result _ _ _ _ _ Ah) as Rh.
    pose proof (Mem.nextblock_alloc _ _ _ _ _ Ag) as Ng.
    subst bg bh. rewrite Ng. apply not_eq_sym, Plt_ne, Plt_succ. }
  set (le_f := PTree.set 2%positive (Vptr bh Ptrofs.zero)
                 (PTree.set 1%positive (Vptr bh Ptrofs.zero) (PTree.empty val))).
  set (le_g := PTree.set 2%positive (Vptr bg Ptrofs.zero)
                 (PTree.set 1%positive (Vptr bg Ptrofs.zero) (PTree.empty val))).
  set (prog := [SNondetAddr (Z.pos 1%positive) (Z.pos bh) (Z.pos bg);
                SCopy (Z.pos 2%positive) (Z.pos 1%positive);
                SFreeUnless (Z.pos 1%positive) (Z.pos bg)]).
  set (s_init := {| cvars := []; clive := [Z.pos bh; Z.pos bg] |}).
  set (S := run_c prog [s_init]).
  set (E := run_eq prog []).
  assert (Hempty : live_matches_mem Mem.empty {| cvars := []; clive := [] |}).
  { intros b. unfold memb; simpl. destruct (Mem.valid_pointer Mem.empty b 0) eqn:V; [|reflexivity].
    exfalso. apply Mem.valid_pointer_nonempty_perm in V.
    exact (Mem.perm_empty b 0 Cur Nonempty V). }
  assert (Henv_empty : forall cl, env_matches_temp (PTree.empty val) {| cvars := []; clive := cl |}).
  { intros cl id b H. rewrite PTree.gempty in H. discriminate. }
  assert (Hl1 : live_matches_mem m1 {| cvars := []; clive := [Z.pos bg] |}).
  { exact (proj1 (bridge_alloc_step_matches Mem.empty m1 bg (PTree.empty val)
                    {| cvars := []; clive := [] |} Ag (conj Hempty (Henv_empty [])))). }
  assert (Hl2 : live_matches_mem m2 s_init).
  { exact (proj1 (bridge_alloc_step_matches m1 m2 bh (PTree.empty val)
                    {| cvars := []; clive := [Z.pos bg] |} Ah (conj Hl1 (Henv_empty [Z.pos bg])))). }
  set (s_f := kill_block (Z.pos bh)
                {| cvars := [(Z.pos 2%positive, CPtr (Z.pos bh)); (Z.pos 1%positive, CPtr (Z.pos bh))];
                   clive := [Z.pos bh; Z.pos bg] |}).
  set (s_g := {| cvars := [(Z.pos 2%positive, CPtr (Z.pos bg)); (Z.pos 1%positive, CPtr (Z.pos bg))];
                 clive := [Z.pos bh; Z.pos bg] |}).
  assert (HS : S = [s_f; s_g]).
  { unfold S, prog, s_init, s_f, s_g, run_c, kill_block; simpl.
    assert (Hpe : Pos.eqb bh bg = false) by (apply Pos.eqb_neq; exact Hne).
    rewrite Hpe, Pos.eqb_refl. reflexivity. }
  assert (Hef : env_matches_temp le_f
                  {| cvars := [(Z.pos 2%positive, CPtr (Z.pos bh)); (Z.pos 1%positive, CPtr (Z.pos bh))];
                     clive := [Z.pos bh; Z.pos bg] |}).
  { intros id b Hid. unfold le_f in Hid.
    destruct (Pos.eq_dec id 2%positive) as [->|H2].
    - rewrite PTree.gss in Hid. injection Hid as ->. reflexivity.
    - rewrite PTree.gso in Hid by exact H2.
      destruct (Pos.eq_dec id 1%positive) as [->|H1].
      + rewrite PTree.gss in Hid. injection Hid as ->. reflexivity.
      + rewrite PTree.gso in Hid by exact H1. rewrite PTree.gempty in Hid. discriminate. }
  assert (Heg : env_matches_temp le_g s_g).
  { intros id b Hid. unfold le_g in Hid.
    destruct (Pos.eq_dec id 2%positive) as [->|H2].
    - rewrite PTree.gss in Hid. injection Hid as ->. reflexivity.
    - rewrite PTree.gso in Hid by exact H2.
      destruct (Pos.eq_dec id 1%positive) as [->|H1].
      + rewrite PTree.gss in Hid. injection Hid as ->. reflexivity.
      + rewrite PTree.gso in Hid by exact H1. rewrite PTree.gempty in Hid. discriminate. }
  assert (Hmf : state_matches_mem le_f m_freed s_f).
  { exact (bridge_free_step_matches m1 m2 bh m_freed le_f
             {| cvars := [(Z.pos 2%positive, CPtr (Z.pos bh)); (Z.pos 1%positive, CPtr (Z.pos bh))];
                clive := [Z.pos bh; Z.pos bg] |}
             Ah Fh (conj (fun b => Hl2 b) Hef)). }
  assert (Hmg : state_matches_mem le_g m2 s_g).
  { split; [exact (fun b => Hl2 b)|exact Heg]. }
  assert (Hdf : dangb s_f (Z.pos 2%positive) = true).
  { exact (proj1 (bridge_freed_block_dangling m1 m2 bh m_freed le_f s_f 2%positive
                    Ah Fh Hmf (PTree.gss _ _ _))). }
  assert (Hdg : dangb s_g (Z.pos 2%positive) = false).
  { unfold dangb, s_g; simpl.
    assert (Hvg : Mem.valid_pointer m2 bg 0 = true).
    { rewrite (valid_pointer_alloc_other m1 m2 bh bg Ah (not_eq_sym Hne)).
      exact (bridge_alloc_valid Mem.empty m1 bg Ag). }
    pose proof (Hl2 bg) as Hbg. unfold s_init in Hbg; simpl in Hbg.
    rewrite Hbg, Hvg. reflexivity. }
  exists bg, bh, m1, m2, m_freed, le_f, le_g, s_f, s_g, S, E.
  split; [reflexivity|].
  split; [exact Ah|].
  split; [exact Fh|].
  split; [exact HS|].
  split; [rewrite HS; left; reflexivity|].
  split; [rewrite HS; right; left; reflexivity|].
  split; [exact Hmf|].
  split; [exact Hmg|].
  split; [exact Hdf|].
  split; [exact (bridge_cmp_dangling_undefined m1 m2 bh m_freed Ah Fh)|].
  split; [exact Hdg|].
  split.
  - pose proof (bridge_alloc_valid Mem.empty m1 bg Ag) as Vg1.
    assert (Vg2 : Mem.valid_pointer m2 bg 0 = true).
    { rewrite (valid_pointer_alloc_other m1 m2 bh bg Ah (not_eq_sym Hne)). exact Vg1. }
    unfold Cop.sem_cmp, cmp_ptr; simpl. rewrite Ptrofs.unsigned_zero.
    destruct Archi.ptr64; simpl; destruct (eq_block bg bg) as [_|NE]; try congruence;
      rewrite ?Vg2; simpl; try reflexivity.
  - split.
    + rewrite find_read_alarms_fixed_dangling, HS.
      unfold cv_status; simpl. rewrite Hdf, Hdg. reflexivity.
    + apply eq_coop_upstream_suppresses. reflexivity.
Qed.
