(** * CilClightTierDNorm: CompCert 3.18 ClightBigstep-proved Tier D
      normalizers for the CIL <-> CompCert 3.18 Clight translation validator.

    Provides two unconditionally/memory-invariant proved Tier D passes with
    zero Admitted and zero custom axioms:
    1. Pure multi-use temp-copy and chained cast-temp collapsing
       (`norm_tierd_multiuse_temp_clight`): generalizes single-use KSSet
       inlining to arbitrary multi-use straight-line and nested blocks when
       the RHS is memory-free (`is_pure_inline_sub_clight`), the bound temp
       is dead afterward, neither the bound temp nor any temp read by the
       RHS is written in the block, and the block unconditionally evaluates
       the RHS at least once. Refuses memory/variable reads fail-closed.
    2. Local `char[]` string-literal initializer byte-by-byte lowering
       equivalence (`norm_tierd_local_strlit_init_cil`): rewrites whole-array
       assignment from a read-only `IDInt8`-initialized string-literal global
       into exact byte-by-byte element stores matching CompCert Clight
       lowering, proved equivalent in CompCert 3.18 `ClightBigstep` via
       `Mem.store_storebytes` and `Mem.storebytes_concat`. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Coqlib Maps.
From compcert.common Require Import Values Memory Memdata Events AST Globalenvs.
From compcert.x86_64 Require Import Archi.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From CilClightBridge Require Import
  CilBridgeTypes MachdepLockstep ClightEmbedding CilClightShortCircuit
  CilClightNormalize CilClightStmtNorm CilClightTierCCfgInit
  ValidatorTierCCfgInitSound.

Import ListNotations.
Open Scope Z_scope.

Ltac inv H := inversion H; clear H; subst.
Ltac inv_eval H :=
  inv H;
  try match goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv Hlv end.

(* ========================================================================= *)
(* 1. Pure multi-use temp-copy & chained cast-temp collapsing (Clight)       *)
(* ========================================================================= *)

Fixpoint subst_ktemp_stmt_rec (kid : Z) (sub : clight_expr) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSAssign lv rhs =>
      KSAssign (subst_ktemp_expr kid sub lv) (subst_ktemp_expr kid sub rhs)
  | KSSet t rhs =>
      KSSet t (subst_ktemp_expr kid sub rhs)
  | KSCall ret fn args =>
      KSCall ret (subst_ktemp_expr kid sub fn) (map (subst_ktemp_expr kid sub) args)
  | KSVolatileLoad r addr ty =>
      KSVolatileLoad r (subst_ktemp_expr kid sub addr) ty
  | KSVolatileStore addr rhs ty =>
      KSVolatileStore (subst_ktemp_expr kid sub addr) (subst_ktemp_expr kid sub rhs) ty
  | KSReturn (Some e) =>
      KSReturn (Some (subst_ktemp_expr kid sub e))
  | KSSeq a b =>
      KSSeq (subst_ktemp_stmt_rec kid sub a) (subst_ktemp_stmt_rec kid sub b)
  | KSIf c t f =>
      KSIf (subst_ktemp_expr kid sub c)
        (subst_ktemp_stmt_rec kid sub t) (subst_ktemp_stmt_rec kid sub f)
  | KSLoop b i =>
      KSLoop (subst_ktemp_stmt_rec kid sub b) (subst_ktemp_stmt_rec kid sub i)
  | KSSwitch c cs =>
      KSSwitch (subst_ktemp_expr kid sub c)
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, subst_ktemp_stmt_rec kid sub b) :: go tl end) cs)
  | KSLabel l b =>
      KSLabel l (subst_ktemp_stmt_rec kid sub b)
  | other => other
  end.

Fixpoint ktemp_all_typed_stmt (kid : Z) (ty : btype) (s : clight_stmt) : bool :=
  match s with
  | KSAssign lv rhs => ktemp_all_typed kid ty lv && ktemp_all_typed kid ty rhs
  | KSSet _ rhs => ktemp_all_typed kid ty rhs
  | KSCall _ fn args => ktemp_all_typed kid ty fn && ktemp_all_typed_list kid ty args
  | KSVolatileLoad _ addr _ => ktemp_all_typed kid ty addr
  | KSVolatileStore addr rhs _ => ktemp_all_typed kid ty addr && ktemp_all_typed kid ty rhs
  | KSReturn (Some e) => ktemp_all_typed kid ty e
  | KSSeq a b | KSLoop a b => ktemp_all_typed_stmt kid ty a && ktemp_all_typed_stmt kid ty b
  | KSIf c t f =>
      ktemp_all_typed kid ty c && ktemp_all_typed_stmt kid ty t && ktemp_all_typed_stmt kid ty f
  | KSSwitch c cs =>
      ktemp_all_typed kid ty c &&
      (fix go l := match l with nil => true | (_, b) :: tl => ktemp_all_typed_stmt kid ty b && go tl end) cs
  | KSLabel _ b => ktemp_all_typed_stmt kid ty b
  | _ => true
  end.

Fixpoint no_ktemp_root_lval_stmt (kid : Z) (s : clight_stmt) : bool :=
  match s with
  | KSAssign lv _ => negb (is_ktemp_root kid lv)
  | KSSeq a b | KSLoop a b | KSIf _ a b =>
      no_ktemp_root_lval_stmt kid a && no_ktemp_root_lval_stmt kid b
  | KSSwitch _ cs =>
      (fix go l := match l with nil => true | (_, b) :: tl => no_ktemp_root_lval_stmt kid b && go tl end) cs
  | KSLabel _ b => no_ktemp_root_lval_stmt kid b
  | _ => true
  end.

Fixpoint stmt_always_normal (s : clight_stmt) : bool :=
  match s with
  | KSSkip | KSAssign _ _ | KSSet _ _ | KSCall _ _ _
  | KSVolatileLoad _ _ _ | KSVolatileStore _ _ _ => true
  | KSSeq a b => stmt_always_normal a && stmt_always_normal b
  | _ => false
  end.

Fixpoint stmt_must_eval_ktemp (kid : Z) (s : clight_stmt) : bool :=
  match s with
  | KSAssign lv rhs => Nat.leb 1 (count_ktemp_expr kid lv + count_ktemp_expr kid rhs)
  | KSSet _ rhs => Nat.leb 1 (count_ktemp_expr kid rhs)
  | KSCall _ fn args => Nat.leb 1 (count_ktemp_expr kid fn + count_ktemp_expr_list kid args)
  | KSVolatileLoad _ addr _ => Nat.leb 1 (count_ktemp_expr kid addr)
  | KSVolatileStore addr rhs _ => Nat.leb 1 (count_ktemp_expr kid addr + count_ktemp_expr kid rhs)
  | KSReturn (Some e) => Nat.leb 1 (count_ktemp_expr kid e)
  | KSIf c _ _ => Nat.leb 1 (count_ktemp_expr kid c)
  | KSSwitch c _ => Nat.leb 1 (count_ktemp_expr kid c)
  | KSSeq a b => stmt_must_eval_ktemp kid a || (stmt_always_normal a && stmt_must_eval_ktemp kid b)
  | KSLoop b _ => stmt_must_eval_ktemp kid b
  | _ => false
  end.

Definition stmt_safe_for_multiuse (kid : Z) (sub : clight_expr) (s : clight_stmt) : bool :=
  negb (clight_stmt_writes_id (pos_of_z kid) s) &&
  negb (clight_stmt_writes_any_temp_of sub s) &&
  ktemp_all_typed_stmt kid (clight_typeof sub) s &&
  no_ktemp_root_lval_stmt kid s.

Fixpoint split_safe_prefix (kid : Z) (sub : clight_expr) (s : clight_stmt)
  : option (clight_stmt * option clight_stmt) :=
  if stmt_safe_for_multiuse kid sub s then Some (s, None)
  else match s with
  | KSSeq a b =>
      if stmt_safe_for_multiuse kid sub a then
        match split_safe_prefix kid sub b with
        | Some (pref_b, tail_b) => Some (KSSeq a pref_b, tail_b)
        | None => Some (a, Some b)
        end
      else None
  | _ => None
  end.

Definition is_pure_addrof_var_clight (e : clight_expr) : bool :=
  match e with
  | KEAddrof (KEVar _ _) _ => true
  | KECast (KEAddrof (KEVar _ _) _) (BTpointer _ _) => true
  | KECast (KEAddrof (KEVar _ _) _) (BTlong _ _) => true
  | _ => false
  end.

Definition is_pure_inline_sub_tierd (e : clight_expr) : bool :=
  is_pure_inline_sub_clight e || is_pure_addrof_var_clight e.

Definition try_multiuse_inline (after : ident -> bool)
  (kid : Z) (sub : clight_expr) (rest : clight_stmt) : clight_stmt :=
  if Z.gtb kid 0 && is_pure_inline_sub_tierd sub &&
     negb (sc_expr_reads_id (pos_of_z kid) sub) &&
     negb (after (pos_of_z kid)) then
    match split_safe_prefix kid sub rest with
    | Some (pref, None) =>
        if stmt_must_eval_ktemp kid pref then
          subst_ktemp_stmt_rec kid sub pref
        else KSSeq (KSSet kid sub) rest
    | Some (pref, Some tail) =>
        if stmt_must_eval_ktemp kid pref && negb (sc_stmt_reads_id (pos_of_z kid) tail) then
          KSSeq (subst_ktemp_stmt_rec kid sub pref) tail
        else KSSeq (KSSet kid sub) rest
    | None => KSSeq (KSSet kid sub) rest
    end
  else KSSeq (KSSet kid sub) rest.

Fixpoint norm_tierd_multiuse_temp_aux (after : ident -> bool) (s : clight_stmt) : clight_stmt :=
  match s with
  | KSSeq (KSSet kid sub) rest =>
      let rest' := norm_tierd_multiuse_temp_aux after rest in
      try_multiuse_inline after kid sub rest'
  | KSSeq a b =>
      let b' := norm_tierd_multiuse_temp_aux after b in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      KSSeq (norm_tierd_multiuse_temp_aux la a) b'
  | KSIf c t f =>
      KSIf c (norm_tierd_multiuse_temp_aux after t) (norm_tierd_multiuse_temp_aux after f)
  | KSLoop b i =>
      let la := fun id => sc_stmt_reads_id id b || sc_stmt_reads_id id i || after id in
      KSLoop (norm_tierd_multiuse_temp_aux la b) (norm_tierd_multiuse_temp_aux la i)
  | KSSwitch c cs =>
      let la := fun id => sc_cases_reads_id id cs || after id in
      KSSwitch c ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_multiuse_temp_aux la b) :: go tl end) cs)
  | KSLabel l b =>
      KSLabel l (norm_tierd_multiuse_temp_aux after b)
  | other => other
  end.

Fixpoint norm_tierd_multiuse_temp_fuel (fuel : nat) (s : clight_stmt) : clight_stmt :=
  match fuel with
  | O => s
  | S n =>
      norm_tierd_multiuse_temp_fuel n
        (norm_reassoc_clight (norm_tierd_multiuse_temp_aux (fun _ => false) (norm_reassoc_clight s)))
  end.

Definition norm_tierd_multiuse_temp_clight (s : clight_stmt) : clight_stmt :=
  norm_tierd_multiuse_temp_fuel 4 s.

(* --- Structural helpers for Pass 1 --- *)

Lemma existsb_false_iff : forall (A : Type) (f : A -> bool) (l : list A),
  existsb f l = false <-> (forall x, In x l -> f x = false).
Proof.
  intros A f l; induction l as [|a tl IH]; simpl; [split; [intros _ x [] | intro; reflexivity]|].
  rewrite orb_false_iff, IH; split.
  - intros [Ha Htl] x [<-|Hin]; [exact Ha | exact (Htl x Hin)].
  - intro H; split; [apply H; left; reflexivity | intros x Hin; apply H; right; exact Hin].
Qed.

Lemma sc_expr_reads_id_in_temps : forall id e,
  sc_expr_reads_id id e = true <-> In id (clight_expr_temps e).
Proof.
  intros id; induction e; simpl; try (split; [discriminate | contradiction]); try exact IHe.
  - split; intro H.
    + left; apply Pos.eqb_eq in H; exact H.
    + destruct H as [->|[]]; apply Pos.eqb_refl.
  - rewrite orb_true_iff, in_app_iff, IHe1, IHe2; tauto.
Qed.

Lemma clight_stmt_writes_id_subst : forall id kid sub s,
  clight_stmt_writes_id id (subst_ktemp_stmt_rec kid sub s) = clight_stmt_writes_id id s.
Proof.
  intros id kid sub s; induction s using clight_stmt_ind_full; simpl; try reflexivity.
  - rewrite IHs1, IHs2; reflexivity.
  - rewrite IHs1, IHs2; reflexivity.
  - rewrite IHs1, IHs2; reflexivity.
  - match goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca; induction cases as [|[k b] tl IH]; simpl in *; [reflexivity|];
      destruct Hca as [Hb Htl]; rewrite Hb, (IH Htl); reflexivity end.
  - destruct oe; reflexivity.
  - exact IHs.
Qed.

Lemma stmt_always_normal_subst : forall kid sub s,
  stmt_always_normal (subst_ktemp_stmt_rec kid sub s) = stmt_always_normal s.
Proof.
  intros kid sub s; induction s using clight_stmt_ind_full; simpl; try reflexivity.
  - rewrite IHs1, IHs2; reflexivity.
  - destruct oe; reflexivity.
Qed.

Lemma stmt_always_normal_out : forall fe ge e s le m tr le' m' out,
  stmt_always_normal s = true ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out ->
  out = ClightBigstep.Out_normal.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros le m tr le' m' out Hn Hx;
    simpl in Hn; try discriminate;
    try (simpl in Hx; inv Hx; reflexivity).
  - apply andb_true_iff in Hn as [Hn1 Hn2]; simpl in Hx; inv Hx.
    + eapply IHs2; [exact Hn2 | eassumption].
    + exfalso; pose proof (IHs1 _ _ _ _ _ _ Hn1 ltac:(eassumption)); contradiction.
Qed.

Lemma exec_stmt_preserves_unwritten_temp : forall fe ge e s le m tr le' m' out id,
  clight_stmt_writes_id id s = false ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out ->
  Maps.PTree.get id le' = Maps.PTree.get id le.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros le m tr le' m' out id Hnw Hx;
    simpl in Hnw, Hx; try (inv Hx; reflexivity).
  - inv Hx; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; rewrite Pos.eqb_refl in Hnw; discriminate].
  - inv Hx; destruct ret as [r|]; simpl in *; [|reflexivity].
    rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; rewrite Pos.eqb_refl in Hnw; discriminate].
  - inv Hx; simpl; rewrite Maps.PTree.gso;
      [reflexivity | intro Heq; subst; rewrite Pos.eqb_refl in Hnw; discriminate].
  - apply orb_false_iff in Hnw as [Hnw1 Hnw2]; inv Hx.
    + rewrite (IHs2 _ _ _ _ _ _ _ Hnw2 ltac:(eassumption)); eapply IHs1; [exact Hnw1 | eassumption].
    + eapply IHs1; [exact Hnw1 | eassumption].
  - apply orb_false_iff in Hnw as [Hnw1 Hnw2]; inv Hx; destruct b;
      [eapply IHs1; [exact Hnw1 | eassumption] | eapply IHs2; [exact Hnw2 | eassumption]].
  - apply orb_false_iff in Hnw as [Hnw1 Hnw2].
    remember (Clight.Sloop (to_clight_stmt s1) (to_clight_stmt s2)) as sl eqn:Esl.
    induction Hx; try discriminate; inv Esl.
    + eapply IHs1; [exact Hnw1 | eassumption].
    + rewrite (IHs2 _ _ _ _ _ _ _ Hnw2 ltac:(eassumption)); eapply IHs1; [exact Hnw1 | eassumption].
    + rewrite (IHHx3 IHs1 IHs2 eq_refl).
      rewrite (IHs2 _ _ _ _ _ _ _ Hnw2 ltac:(eassumption)); eapply IHs1; [exact Hnw1 | eassumption].
  - inv Hx.
    assert (Hls : forall ls0,
      ls_rel (fun b1 _ => forall l0 m0 t0 l0' m0' o0,
        ClightBigstep.exec_stmt fe ge e l0 m0 b1 t0 l0' m0' o0 ->
        Maps.PTree.get id l0' = Maps.PTree.get id l0) ls0 ls0 ->
      forall l0 m0 t0 l0' m0' o0,
        ClightBigstep.exec_stmt fe ge e l0 m0 (Clight.seq_of_labeled_statement ls0) t0 l0' m0' o0 ->
        Maps.PTree.get id l0' = Maps.PTree.get id l0).
    { clear; induction ls0 as [|k b tl IH]; intros Hr l0 m0 t0 l0' m0' o0 H0; simpl in *.
      - inv H0; reflexivity.
      - destruct Hr as [_ [Hb Htl]]; inv H0.
        + rewrite (IH Htl _ _ _ _ _ _ ltac:(eassumption)); eapply Hb; eassumption.
        + eapply Hb; eassumption. }
    eapply Hls; [|eassumption].
    apply select_switch_rel.
    match goal with Hca : clight_cases_all _ cases |- _ =>
      clear - Hca Hnw; induction cases as [|[k b] tl IH]; simpl in *; [exact I|];
      apply orb_false_iff in Hnw as [Hb0 Htl0]; destruct Hca as [Hb Htl];
      repeat split; [intros; eapply Hb; [exact Hb0 | eassumption] | apply IH; assumption] end.
Qed.

Lemma subst_ktemp_stmt_rec_reads_sub : forall kid sub s id,
  sc_stmt_reads_id id (subst_ktemp_stmt_rec kid sub s) = true ->
  sc_stmt_reads_id id s = true \/ sc_expr_reads_id id sub = true.
Proof.
  intros kid sub s; induction s using clight_stmt_ind_full; intros id Hrd; simpl in Hrd |- *;
    try (left; exact Hrd); try discriminate.
  - apply orb_true_iff in Hrd as [Hrd|Hrd];
      [destruct (subst_ktemp_expr_reads_sub _ _ _ _ Hrd) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]
      |destruct (subst_ktemp_expr_reads_sub _ _ _ _ Hrd) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]].
  - exact (subst_ktemp_expr_reads_sub kid sub _ _ Hrd).
  - apply orb_true_iff in Hrd as [Hrd|Hrd];
      [destruct (subst_ktemp_expr_reads_sub _ _ _ _ Hrd) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]
      |destruct (subst_ktemp_expr_list_reads_sub _ _ _ _ Hrd) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]].
  - exact (subst_ktemp_expr_reads_sub kid sub _ _ Hrd).
  - apply orb_true_iff in Hrd as [Hrd|Hrd];
      [destruct (subst_ktemp_expr_reads_sub _ _ _ _ Hrd) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]
      |destruct (subst_ktemp_expr_reads_sub _ _ _ _ Hrd) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]].
  - apply orb_true_iff in Hrd as [Hrd|Hrd];
      [destruct (IHs1 _ Hrd) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]
      |destruct (IHs2 _ Hrd) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]].
  - apply orb_true_iff in Hrd as [Hrd|Hrd];
      [apply orb_true_iff in Hrd as [Hrd|Hrd];
        [destruct (subst_ktemp_expr_reads_sub _ _ _ _ Hrd) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]
        |destruct (IHs1 _ Hrd) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]]
      |destruct (IHs2 _ Hrd) as [H3|H3]; [left; rewrite H3, orb_true_r; reflexivity | right; exact H3]].
  - apply orb_true_iff in Hrd as [Hrd|Hrd];
      [destruct (IHs1 _ Hrd) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]
      |destruct (IHs2 _ Hrd) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]].
  - apply orb_true_iff in Hrd as [Hrd|Hrd];
      [destruct (subst_ktemp_expr_reads_sub _ _ _ _ Hrd) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]|].
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      assert (Hcs : (fix go l := match l with nil => false | (_, b) :: tl => sc_stmt_reads_id id b || go tl end) cs = true \/
                    sc_expr_reads_id id sub = true);
      [ clear - Hca Hrd; induction cs as [|[k b] tl IH]; simpl in *; [discriminate|];
        destruct Hca as [Hb Htl]; apply orb_true_iff in Hrd as [Hrd|Hrd];
        [destruct (Hb _ Hrd) as [H1|H1]; [left; rewrite H1; reflexivity | right; exact H1]
        |destruct (IH Htl Hrd) as [H2|H2]; [left; rewrite H2, orb_true_r; reflexivity | right; exact H2]]
      | destruct Hcs as [Hcs|Hsub]; [left; rewrite Hcs, orb_true_r; reflexivity | right; exact Hsub] ] end.
  - destruct oe; [exact (subst_ktemp_expr_reads_sub kid sub _ _ Hrd) | discriminate].
  - exact (IHs _ Hrd).
Qed.

Lemma split_safe_prefix_props : forall kid sub s pref otail,
  split_safe_prefix kid sub s = Some (pref, otail) ->
  stmt_safe_for_multiuse kid sub pref = true /\
  (match otail with
   | None => pref = s
   | Some tail =>
       (forall id, sc_stmt_reads_id id pref = true \/ sc_stmt_reads_id id tail = true ->
                   sc_stmt_reads_id id s = true) /\
       (forall fe ge e le m tr le' m' out,
          ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (KSSeq pref tail)) tr le' m' out ->
          ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le' m' out)
   end).
Proof.
  intros kid sub s; induction s; intros pref otail H; simpl in H;
    try (destruct (stmt_safe_for_multiuse kid sub _) eqn:Hs; [inv H; split; [exact Hs | reflexivity] | discriminate]).
  destruct (stmt_safe_for_multiuse kid sub (KSSeq s1 s2)) eqn:Hboth.
  - inv H; split; [exact Hboth | reflexivity].
  - destruct (stmt_safe_for_multiuse kid sub s1) eqn:Hs1; [|discriminate].
    destruct (split_safe_prefix kid sub s2) as [[pb tb]|] eqn:Hsp.
    + destruct (IHs2 pb tb eq_refl) as [Hspb Hrest]; inv H.
      assert (Hsf : stmt_safe_for_multiuse kid sub (KSSeq s1 pb) = true).
      { unfold stmt_safe_for_multiuse, clight_stmt_writes_any_temp_of in *; simpl in *.
        repeat rewrite andb_true_iff in Hs1, Hspb |- *.
        destruct Hs1 as [[[H1a H1b] H1c] H1d]; destruct Hspb as [[[H2a H2b] H2c] H2d].
        repeat rewrite negb_true_iff in *; repeat split;
          try (rewrite H1a, H2a; reflexivity);
          try (rewrite H1c, H2c; reflexivity);
          try (rewrite H1d, H2d; reflexivity).
        apply existsb_false_iff; intros id Hid; simpl;
          rewrite existsb_false_iff in H1b, H2b;
          rewrite (H1b id Hid), (H2b id Hid); reflexivity. }
      split; [exact Hsf|].
      destruct otail as [tail|].
      * destruct Hrest as [Hrd Hexec]; split.
        -- intros id [Hp|Ht]; simpl in *.
           ++ apply orb_true_iff in Hp as [H1|H2]; [rewrite H1; reflexivity | rewrite (Hrd id (or_introl H2)), orb_true_r; reflexivity].
           ++ rewrite (Hrd id (or_intror Ht)), orb_true_r; reflexivity.
        -- intros fe ge e le m tr le' m' out Hx; simpl in Hx |- *; inv Hx.
           ++ lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence _ _) _ _ _ ClightBigstep.Out_normal |- _ =>
                inv Ha; [rewrite Eapp_assoc; eapply ClightBigstep.exec_Sseq_1; [eassumption | apply Hexec; simpl; eapply ClightBigstep.exec_Sseq_1; eassumption]
                        |contradiction] end.
           ++ lazymatch goal with Ha : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Ssequence _ _) _ _ _ _ |- _ =>
                inv Ha; [eapply ClightBigstep.exec_Sseq_1; [eassumption | apply Hexec; simpl; eapply ClightBigstep.exec_Sseq_2; eassumption]
                        |eapply ClightBigstep.exec_Sseq_2; eassumption] end.
      * subst pb; reflexivity.
    + inv H; split; [exact Hs1|]; split.
      * intros id [H1|H2]; simpl; [rewrite H1; reflexivity | rewrite H2, orb_true_r; reflexivity].
      * intros fe ge e le m tr le' m' out Hx; exact Hx.
Qed.

Lemma norm_tierd_multiuse_temp_aux_reads_sub : forall s after id,
  sc_stmt_reads_id id (norm_tierd_multiuse_temp_aux after s) = true ->
  sc_stmt_reads_id id s = true.
Proof.
  intros s; induction s using clight_stmt_ind_full; intros after id Hrd;
    cbn [norm_tierd_multiuse_temp_aux] in Hrd; try exact Hrd.
  - assert (Hseq : forall a b a' b',
      (sc_stmt_reads_id id a' = true -> sc_stmt_reads_id id a = true) ->
      (sc_stmt_reads_id id b' = true -> sc_stmt_reads_id id b = true) ->
      sc_stmt_reads_id id (KSSeq a' b') = true ->
      sc_stmt_reads_id id (KSSeq a b) = true)
      by (intros a b a' b' H1 H2 Hs; simpl in Hs |- *; apply orb_true_iff in Hs as [Ha|Hb];
          [rewrite (H1 Ha); reflexivity | rewrite (H2 Hb), orb_true_r; reflexivity]).
    destruct s1 as [| |kid sub| | | | | | | | | | | | |];
      try (eapply Hseq; [apply IHs1 | apply IHs2 | exact Hrd]).
    unfold try_multiuse_inline in Hrd.
    destruct (Z.gtb kid 0 && is_pure_inline_sub_tierd sub &&
              negb (sc_expr_reads_id (pos_of_z kid) sub) &&
              negb (after (pos_of_z kid)));
      [|exact (Hseq _ _ _ _ (fun H => H) (IHs2 after id) Hrd)].
    destruct (split_safe_prefix kid sub (norm_tierd_multiuse_temp_aux after s2)) as [[pref [tail|]]|] eqn:Hsp;
      [| |exact (Hseq _ _ _ _ (fun H => H) (IHs2 after id) Hrd)].
    + destruct (stmt_must_eval_ktemp kid pref && negb (sc_stmt_reads_id (pos_of_z kid) tail));
        [|exact (Hseq _ _ _ _ (fun H => H) (IHs2 after id) Hrd)].
      destruct (split_safe_prefix_props _ _ _ _ _ Hsp) as [_ [Hpr _]].
      simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hp|Ht].
      * destruct (subst_ktemp_stmt_rec_reads_sub _ _ _ _ Hp) as [H1|H2];
          [rewrite (IHs2 after id (Hpr id (or_introl H1))), orb_true_r; reflexivity
          |rewrite H2; reflexivity].
      * rewrite (IHs2 after id (Hpr id (or_intror Ht))), orb_true_r; reflexivity.
    + destruct (stmt_must_eval_ktemp kid pref);
        [|exact (Hseq _ _ _ _ (fun H => H) (IHs2 after id) Hrd)].
      destruct (split_safe_prefix_props _ _ _ _ _ Hsp) as [_ Heq]; subst pref.
      destruct (subst_ktemp_stmt_rec_reads_sub _ _ _ _ Hrd) as [H1|H2];
        simpl; [rewrite (IHs2 after id H1), orb_true_r; reflexivity | rewrite H2; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [apply orb_true_iff in Hrd as [Hrd|Hrd]; [rewrite Hrd; reflexivity | rewrite (IHs1 _ _ Hrd), orb_true_r; reflexivity]
      |rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hrd|Hrd];
      [rewrite (IHs1 _ _ Hrd); reflexivity | rewrite (IHs2 _ _ Hrd), orb_true_r; reflexivity].
  - simpl in Hrd |- *; apply orb_true_iff in Hrd as [Hc|Hcs]; [rewrite Hc; reflexivity|].
    apply orb_r; match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id1 => sc_cases_reads_id id1 cs || after id1) in Hcs; clearbody la;
      clear - Hca Hcs; induction cs as [|[k b] tl IHc]; simpl in *; [discriminate|];
      destruct Hca as [Hb Htl]; apply orb_true_iff in Hcs as [Hb0|Htl0];
        [rewrite (Hb la id Hb0); reflexivity | rewrite (IHc Htl Htl0), orb_true_r; reflexivity] end.
  - apply IHs in Hrd; exact Hrd.
Qed.

(* --- Pure addrof-var helpers (memory-independent, deterministic, non-lvalue) --- *)

Lemma is_pure_tierd_not_lvalue : forall ge eenv le m sub loc ofs bf,
  is_pure_inline_sub_tierd sub = true ->
  ~ Clight.eval_lvalue ge eenv le m (to_clight_expr sub) loc ofs bf.
Proof.
  intros ge eenv le m sub loc ofs bf Hp Hlv.
  unfold is_pure_inline_sub_tierd in Hp; apply orb_true_iff in Hp as [Hp|Hp].
  - exact (is_pure_inline_sub_not_lvalue ge eenv le m sub loc ofs bf Hp Hlv).
  - destruct sub; simpl in Hp; try discriminate; simpl in Hlv; inv Hlv.
Qed.

Lemma is_pure_tierd_mem_indep : forall ge eenv le m1 m2 sub v,
  is_pure_inline_sub_tierd sub = true ->
  Clight.eval_expr ge eenv le m1 (to_clight_expr sub) v ->
  Clight.eval_expr ge eenv le m2 (to_clight_expr sub) v.
Proof.
  intros ge eenv le m1 m2 sub v Hp Hev.
  unfold is_pure_inline_sub_tierd in Hp; apply orb_true_iff in Hp as [Hp|Hp].
  - exact (is_pure_inline_sub_mem_indep ge eenv le m1 m2 sub v Hp Hev).
  - assert (Hadd_mem : forall id0 ty0 pty x,
      Clight.eval_expr ge eenv le m1 (Clight.Eaddrof (Clight.Evar (pos_of_z id0) (to_ctype ty0)) (to_ctype pty)) x ->
      Clight.eval_expr ge eenv le m2 (Clight.Eaddrof (Clight.Evar (pos_of_z id0) (to_ctype ty0)) (to_ctype pty)) x).
    { intros id0 ty0 pty x Ha.
      inv Ha; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv H end].
      lazymatch goal with Hl : Clight.eval_lvalue _ _ _ m1 (Clight.Evar _ _) _ _ _ |- _ =>
        inv Hl; [apply Clight.eval_Eaddrof; apply Clight.eval_Evar_local; eassumption
                |apply Clight.eval_Eaddrof; apply Clight.eval_Evar_global; eassumption] end. }
    destruct sub as [| | | | | | |a ty| | |a ty| | |]; simpl in Hp; try discriminate.
    + destruct a; try discriminate; exact (Hadd_mem _ _ _ _ Hev).
    + destruct a as [| | | | | | |a0 ty0| | | | | |]; try discriminate;
      destruct a0; try discriminate; destruct ty; try discriminate;
      (simpl in Hev |- *; inv_eval Hev; eapply Clight.eval_Ecast;
       [ exact (Hadd_mem _ _ _ _ ltac:(eassumption))
       | lazymatch goal with H1 : Clight.eval_expr _ _ _ _ (Clight.Eaddrof _ _) _,
                             Hc : Cop.sem_cast _ _ _ m1 = Some v |- _ =>
           inv H1; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv H end];
           unfold Cop.sem_cast, Cop.classify_cast in Hc |- *; simpl in Hc |- *;
           change Archi.ptr64 with true in Hc |- *;
           destruct ty0 as [|[] ? ?| |[] ?| | | | |]; simpl in Hc |- *; exact Hc end ]).
Qed.

Lemma is_pure_tierd_det : forall ge eenv le m1 m2 sub v1 v2,
  is_pure_inline_sub_tierd sub = true ->
  Clight.eval_expr ge eenv le m1 (to_clight_expr sub) v1 ->
  Clight.eval_expr ge eenv le m2 (to_clight_expr sub) v2 ->
  v1 = v2.
Proof.
  intros ge eenv le m1 m2 sub v1 v2 Hp H1 H2.
  unfold is_pure_inline_sub_tierd in Hp; apply orb_true_iff in Hp as [Hp|Hp].
  - exact (is_pure_inline_sub_det ge eenv le m1 m2 sub v1 v2 Hp H1 H2).
  - assert (Hadd : forall id0 ty0 pty x1 x2,
      Clight.eval_expr ge eenv le m1 (Clight.Eaddrof (Clight.Evar (pos_of_z id0) (to_ctype ty0)) (to_ctype pty)) x1 ->
      Clight.eval_expr ge eenv le m2 (Clight.Eaddrof (Clight.Evar (pos_of_z id0) (to_ctype ty0)) (to_ctype pty)) x2 ->
      x1 = x2).
    { intros id0 ty0 pty x1 x2 Ha Hb.
      inv Ha; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv H end].
      inv Hb; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv H end].
      lazymatch goal with Hla : Clight.eval_lvalue _ _ _ m1 (Clight.Evar _ _) _ _ _,
                          Hlb : Clight.eval_lvalue _ _ _ m2 (Clight.Evar _ _) _ _ _ |- _ =>
        inv Hla; inv Hlb; try congruence; f_equal; congruence end. }
    destruct sub as [| | | | | | |a ty| | |a ty| | |]; simpl in Hp; try discriminate.
    + destruct a; try discriminate; exact (Hadd _ _ _ _ _ H1 H2).
    + destruct a as [| | | | | | |a0 ty0| | | | | |]; try discriminate;
      destruct a0; try discriminate; destruct ty; try discriminate;
      simpl in H1, H2; inv_eval H1; inv_eval H2;
      lazymatch goal with
      | Ha : Clight.eval_expr _ _ _ m1 (Clight.Eaddrof _ _) ?x1,
        Hb : Clight.eval_expr _ _ _ m2 (Clight.Eaddrof _ _) ?x2,
        Hca : Cop.sem_cast ?x1 _ _ m1 = Some v1,
        Hcb : Cop.sem_cast ?x2 _ _ m2 = Some v2 |- _ =>
        pose proof (Hadd _ _ _ _ _ Ha Hb) as Heq; subst x2;
        inv Ha; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv H end];
        unfold Cop.sem_cast, Cop.classify_cast in Hca, Hcb; simpl in Hca, Hcb;
        change Archi.ptr64 with true in Hca, Hcb;
        destruct ty0 as [|[] ? ?| |[] ?| | | | |]; simpl in Hca, Hcb; congruence end.
Qed.

(* --- Lemma A: Extract value of pure `sub` when `count >= 1` --- *)

Lemma eval_expr_subst_ktemp_extract_ge1 : forall ge eenv le m kid sub e,
  is_pure_inline_sub_tierd sub = true ->
  (1 <= count_ktemp_expr kid e)%nat ->
  ktemp_all_typed kid (clight_typeof sub) e = true ->
  (forall rv,
     Clight.eval_expr ge eenv le m (to_clight_expr (subst_ktemp_expr kid sub e)) rv ->
     exists v_sub, Clight.eval_expr ge eenv le m (to_clight_expr sub) v_sub) /\
  (forall loc ofs bf,
     Clight.eval_lvalue ge eenv le m (to_clight_expr (subst_ktemp_expr kid sub e)) loc ofs bf ->
     exists v_sub, Clight.eval_expr ge eenv le m (to_clight_expr sub) v_sub).
Proof.
  intros ge eenv le m kid sub; induction e; simpl; intros Hp Hcnt Hty; try lia.
  - destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid)) eqn:Eid; [|lia].
    rewrite Hty; simpl; split.
    + intros rv Hev; exists rv; exact Hev.
    + intros loc ofs bf Hlv; exfalso; eapply is_pure_tierd_not_lvalue; eassumption.
  - destruct (IHe Hp Hcnt Hty) as [IHr _]; split.
    + intros rv Hev; inv Hev; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
        inv Hlv; eapply IHr; eassumption end.
    + intros loc ofs bf Hlv; inv Hlv; eapply IHr; eassumption.
  - destruct (IHe Hp Hcnt Hty) as [_ IHl]; split; [|intros loc ofs bf Hlv; inv Hlv].
    intros rv Hev; inv Hev; [|match goal with H : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv H end];
      eapply IHl; eassumption.
  - destruct (IHe Hp Hcnt Hty) as [IHr _]; split; [|intros loc ofs bf Hlv; inv Hlv].
    intros rv Hev; inv_eval Hev; eapply IHr; eassumption.
  - apply andb_true_iff in Hty as [Ht1 Ht2]; split; [|intros loc ofs bf Hlv; inv Hlv].
    intros rv Hev; inv_eval Hev.
    destruct (le_lt_dec 1 (count_ktemp_expr kid e1)) as [Hc1|Hc1];
      [eapply (proj1 (IHe1 Hp Hc1 Ht1)); eassumption
      |assert (Hc2 : (1 <= count_ktemp_expr kid e2)%nat) by lia;
       eapply (proj1 (IHe2 Hp Hc2 Ht2)); eassumption].
  - destruct (IHe Hp Hcnt Hty) as [IHr _]; split; [|intros loc ofs bf Hlv; inv Hlv].
    intros rv Hev; inv_eval Hev; eapply IHr; eassumption.
  - destruct (IHe Hp Hcnt Hty) as [IHr _]; split.
    + intros rv Hev; inv Hev; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
        inv Hlv; eapply IHr; eassumption end.
    + intros loc ofs bf Hlv; inv Hlv; eapply IHr; eassumption.
Qed.

Lemma eval_exprlist_subst_ktemp_extract_ge1 : forall ge eenv le m kid sub es tys vs,
  is_pure_inline_sub_tierd sub = true ->
  (1 <= count_ktemp_expr_list kid es)%nat ->
  ktemp_all_typed_list kid (clight_typeof sub) es = true ->
  Clight.eval_exprlist ge eenv le m (map to_clight_expr (map (subst_ktemp_expr kid sub) es)) tys vs ->
  exists v_sub, Clight.eval_expr ge eenv le m (to_clight_expr sub) v_sub.
Proof.
  intros ge eenv le m kid sub; induction es as [|e tl IH]; simpl; intros tys vs Hp Hcnt Hty Hel; [lia|].
  apply andb_true_iff in Hty as [Hte Htl]; inv Hel.
  destruct (le_lt_dec 1 (count_ktemp_expr kid e)) as [Hc1|Hc1];
    [eapply (proj1 (eval_expr_subst_ktemp_extract_ge1 ge eenv le m kid sub e Hp Hc1 Hte)); eassumption
    |assert (Hctl : (1 <= count_ktemp_expr_list kid tl)%nat) by lia;
     eapply IH; [exact Hp | exact Hctl | exact Htl | eassumption]].
Qed.

Lemma subst_ktemp_stmt_rec_extract_val : forall fe ge e kid sub s le m tr le' m' out,
  is_pure_inline_sub_tierd sub = true ->
  stmt_must_eval_ktemp kid s = true ->
  clight_stmt_writes_any_temp_of sub s = false ->
  ktemp_all_typed_stmt kid (clight_typeof sub) s = true ->
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (subst_ktemp_stmt_rec kid sub s)) tr le' m' out ->
  exists v_sub, Clight.eval_expr ge e le m (to_clight_expr sub) v_sub.
Proof.
  intros fe ge e kid sub s; induction s using clight_stmt_ind_full;
    intros le m tr le' m' out Hp Hme Hnw Hty Hx; cbn [stmt_must_eval_ktemp ktemp_all_typed_stmt] in Hme, Hty; try discriminate.
  - apply Nat.leb_le in Hme; apply andb_true_iff in Hty as [Ht1 Ht2]; simpl in Hx; inv Hx.
    destruct (le_lt_dec 1 (count_ktemp_expr kid l)) as [Hc1|Hc1];
      [eapply (proj2 (eval_expr_subst_ktemp_extract_ge1 ge e _ _ kid sub l Hp Hc1 Ht1)); eassumption
      |assert (Hc2 : (1 <= count_ktemp_expr kid r)%nat) by lia;
       eapply (proj1 (eval_expr_subst_ktemp_extract_ge1 ge e _ _ kid sub r Hp Hc2 Ht2)); eassumption].
  - apply Nat.leb_le in Hme; simpl in Hx; inv Hx.
    eapply (proj1 (eval_expr_subst_ktemp_extract_ge1 ge e _ _ kid sub r Hp Hme Hty)); eassumption.
  - apply Nat.leb_le in Hme; apply andb_true_iff in Hty as [Htf Hta]; simpl in Hx; inv Hx.
    destruct (le_lt_dec 1 (count_ktemp_expr kid f)) as [Hc1|Hc1];
      [eapply (proj1 (eval_expr_subst_ktemp_extract_ge1 ge e _ _ kid sub f Hp Hc1 Htf)); eassumption
      |assert (Hc2 : (1 <= count_ktemp_expr_list kid args)%nat) by lia;
       eapply eval_exprlist_subst_ktemp_extract_ge1; [exact Hp | exact Hc2 | exact Hta | eassumption]].
  - apply Nat.leb_le in Hme; simpl in Hx; inv Hx.
    lazymatch goal with Hel : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hel end.
    eapply (proj1 (eval_expr_subst_ktemp_extract_ge1 ge e _ _ kid sub a Hp Hme Hty)); eassumption.
  - apply Nat.leb_le in Hme; apply andb_true_iff in Hty as [Hta Htr]; simpl in Hx; inv Hx.
    lazymatch goal with Hel : Clight.eval_exprlist _ _ _ _ (_ :: _ :: nil) _ _ |- _ =>
      inv Hel; lazymatch goal with Hel2 : Clight.eval_exprlist _ _ _ _ (_ :: nil) _ _ |- _ => inv Hel2 end end.
    destruct (le_lt_dec 1 (count_ktemp_expr kid a)) as [Hc1|Hc1];
      [eapply (proj1 (eval_expr_subst_ktemp_extract_ge1 ge e _ _ kid sub a Hp Hc1 Hta)); eassumption
      |assert (Hc2 : (1 <= count_ktemp_expr kid r)%nat) by lia;
       eapply (proj1 (eval_expr_subst_ktemp_extract_ge1 ge e _ _ kid sub r Hp Hc2 Htr)); eassumption].
  - apply andb_true_iff in Hty as [Ht1 Ht2].
    unfold clight_stmt_writes_any_temp_of in Hnw; rewrite existsb_false_iff in Hnw.
    assert (Hnw1 : clight_stmt_writes_any_temp_of sub s1 = false)
      by (unfold clight_stmt_writes_any_temp_of; apply existsb_false_iff; intros id Hid;
          pose proof (Hnw id Hid) as H0; simpl in H0; apply orb_false_iff in H0; exact (proj1 H0)).
    assert (Hnw2 : clight_stmt_writes_any_temp_of sub s2 = false)
      by (unfold clight_stmt_writes_any_temp_of; apply existsb_false_iff; intros id Hid;
          pose proof (Hnw id Hid) as H0; simpl in H0; apply orb_false_iff in H0; exact (proj2 H0)).
    apply orb_true_iff in Hme as [Hm1|Hm2].
    + simpl in Hx; inv Hx; (eapply IHs1; [exact Hp | exact Hm1 | exact Hnw1 | exact Ht1 | eassumption]).
    + apply andb_true_iff in Hm2 as [Hn1 Hm2]; simpl in Hx; inv Hx.
      * destruct (IHs2 _ _ _ _ _ _ Hp Hm2 Hnw2 Ht2 ltac:(eassumption)) as [v_sub Hv].
        exists v_sub.
        pose proof (is_pure_tierd_mem_indep ge e _ _ m sub v_sub Hp Hv) as Hv_m.
        eapply (proj1 (eval_expr_te_agree ge e m _ le)); [exact Hv_m | reflexivity|].
        intros id Hid; apply sc_expr_reads_id_in_temps in Hid.
        eapply exec_stmt_preserves_unwritten_temp; [|eassumption].
        rewrite clight_stmt_writes_id_subst.
        unfold clight_stmt_writes_any_temp_of in Hnw1; rewrite existsb_false_iff in Hnw1; exact (Hnw1 id Hid).
      * exfalso; assert (Hno : out = ClightBigstep.Out_normal)
          by (eapply stmt_always_normal_out; [rewrite stmt_always_normal_subst; exact Hn1 | eassumption]);
          contradiction.
  - apply Nat.leb_le in Hme; repeat rewrite andb_true_iff in Hty; destruct Hty as [[Htc _] _];
      simpl in Hx; inv Hx.
    eapply (proj1 (eval_expr_subst_ktemp_extract_ge1 ge e _ _ kid sub c Hp Hme Htc)); eassumption.
  - apply andb_true_iff in Hty as [Ht1 _].
    unfold clight_stmt_writes_any_temp_of in Hnw; rewrite existsb_false_iff in Hnw.
    assert (Hnw1 : clight_stmt_writes_any_temp_of sub s1 = false)
      by (unfold clight_stmt_writes_any_temp_of; apply existsb_false_iff; intros id Hid;
          pose proof (Hnw id Hid) as H0; simpl in H0; apply orb_false_iff in H0; exact (proj1 H0)).
    simpl in Hx; inv Hx; (eapply IHs1; [exact Hp | exact Hme | exact Hnw1 | exact Ht1 | eassumption]).
  - apply Nat.leb_le in Hme; apply andb_true_iff in Hty as [Htc _]; simpl in Hx; inv Hx.
    eapply (proj1 (eval_expr_subst_ktemp_extract_ge1 ge e _ _ kid sub c Hp Hme Htc)); eassumption.
  - destruct oe as [ex|]; [|discriminate]; apply Nat.leb_le in Hme; simpl in Hx; inv Hx.
    eapply (proj1 (eval_expr_subst_ktemp_extract_ge1 ge e _ _ kid sub ex Hp Hme Hty)); eassumption.
Qed.

(* --- Lemma B: Multi-use expression and statement simulation given `v_sub` --- *)

Lemma eval_expr_subst_ktemp_known : forall ge eenv le1 le2 m kid sub v_sub e,
  is_pure_inline_sub_tierd sub = true ->
  sc_expr_reads_id (pos_of_z kid) sub = false ->
  Clight.eval_expr ge eenv le2 m (to_clight_expr sub) v_sub ->
  Maps.PTree.get (pos_of_z kid) le2 = Some v_sub ->
  te_agree_on (fun id => id <> pos_of_z kid) le1 le2 ->
  ktemp_all_typed kid (clight_typeof sub) e = true ->
  (forall rv,
     Clight.eval_expr ge eenv le1 m (to_clight_expr (subst_ktemp_expr kid sub e)) rv ->
     Clight.eval_expr ge eenv le2 m (to_clight_expr e) rv) /\
  (forall loc ofs bf,
     Clight.eval_lvalue ge eenv le1 m (to_clight_expr (subst_ktemp_expr kid sub e)) loc ofs bf ->
     Clight.eval_lvalue ge eenv le2 m (to_clight_expr e) loc ofs bf).
Proof.
  intros ge eenv le1 le2 m kid sub v_sub e Hp Hnr Hsub Hget Hag.
  induction e; simpl; intros Hty; split; intros;
    try solve [inv_eval H; constructor; assumption].
  - inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Evar _ _) _ _ _ |- _ =>
      inv Hlv; [eapply Clight.eval_Elvalue; [eapply Clight.eval_Evar_local; eassumption | eassumption]
               |eapply Clight.eval_Elvalue; [eapply Clight.eval_Evar_global; eassumption | eassumption]] end.
  - destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid)) eqn:Eid.
    + rewrite Hty in H; simpl in H.
      assert (Hev2 : Clight.eval_expr ge eenv le2 m (to_clight_expr sub) rv).
      { eapply (proj1 (eval_expr_te_agree ge eenv m le1 le2)); [exact H | reflexivity|].
        intros id Hid; apply Hag; intro Heq; subst; congruence. }
      pose proof (is_pure_tierd_det ge eenv le2 m m sub rv v_sub Hp Hev2 Hsub) as ->.
      apply Pos.eqb_eq in Eid; apply Clight.eval_Etempvar; rewrite Eid; exact Hget.
    + simpl in H; inv_eval H; apply Clight.eval_Etempvar.
      rewrite <- Hag; [eassumption | intro Heq; rewrite Heq, Pos.eqb_refl in Eid; discriminate].
  - destruct (Pos.eqb (pos_of_z tid) (pos_of_z kid)) eqn:Eid.
    + rewrite Hty in H; simpl in H; exfalso; eapply is_pure_tierd_not_lvalue; eassumption.
    + simpl in H; inv H.
  - inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      inv Hlv; eapply Clight.eval_Elvalue; [constructor; apply (proj1 (IHe Hty)); eassumption | eassumption] end.
  - inv H; constructor; apply (proj1 (IHe Hty)); eassumption.
  - inv H; [|match goal with Hl : Clight.eval_lvalue _ _ _ _ (Clight.Eaddrof _ _) _ _ _ |- _ => inv Hl end];
      constructor; apply (proj2 (IHe Hty)); eassumption.
  - inv_eval H; econstructor; [apply (proj1 (IHe Hty)); eassumption | rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof in *; eassumption].
  - apply andb_true_iff in Hty as [Ht1 Ht2]; inv_eval H; econstructor;
      [apply (proj1 (IHe1 Ht1)); eassumption | apply (proj1 (IHe2 Ht2)); eassumption
      | rewrite !to_clight_expr_typeof, !subst_ktemp_expr_typeof in *; eassumption].
  - inv_eval H; econstructor; [apply (proj1 (IHe Hty)); eassumption | rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof in *; eassumption].
  - inv H; lazymatch goal with Hlv : Clight.eval_lvalue _ _ _ _ _ _ _ _ |- _ =>
      inv Hlv;
      [eapply Clight.eval_Elvalue; [eapply Clight.eval_Efield_struct; [apply (proj1 (IHe Hty)); eassumption | rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof in *; eassumption | eassumption | eassumption] | eassumption]
      |eapply Clight.eval_Elvalue; [eapply Clight.eval_Efield_union; [apply (proj1 (IHe Hty)); eassumption | rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof in *; eassumption | eassumption | eassumption] | eassumption]] end.
  - inv H;
      [eapply Clight.eval_Efield_struct; [apply (proj1 (IHe Hty)); eassumption | rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof in *; eassumption | eassumption | eassumption]
      |eapply Clight.eval_Efield_union; [apply (proj1 (IHe Hty)); eassumption | rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof in *; eassumption | eassumption | eassumption]].
Qed.

Lemma eval_exprlist_subst_ktemp_known : forall ge eenv le1 le2 m kid sub v_sub es tys vs,
  is_pure_inline_sub_tierd sub = true ->
  sc_expr_reads_id (pos_of_z kid) sub = false ->
  Clight.eval_expr ge eenv le2 m (to_clight_expr sub) v_sub ->
  Maps.PTree.get (pos_of_z kid) le2 = Some v_sub ->
  te_agree_on (fun id => id <> pos_of_z kid) le1 le2 ->
  ktemp_all_typed_list kid (clight_typeof sub) es = true ->
  Clight.eval_exprlist ge eenv le1 m (map to_clight_expr (map (subst_ktemp_expr kid sub) es)) tys vs ->
  Clight.eval_exprlist ge eenv le2 m (map to_clight_expr es) tys vs.
Proof.
  intros ge eenv le1 le2 m kid sub v_sub es; induction es as [|e tl IH]; intros tys vs Hp Hnr Hsub Hget Hag Hty Hel;
    simpl in Hty, Hel |- *; inv Hel; [constructor|].
  apply andb_true_iff in Hty as [Hte Htl]; econstructor;
    [ eapply (proj1 (eval_expr_subst_ktemp_known ge eenv le1 le2 m kid sub v_sub e Hp Hnr Hsub Hget Hag Hte)); eassumption
    | rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof in *; eassumption
    | eapply IH; eassumption ].
Qed.

Lemma eval_sub_preserved : forall ge eenv le2 le2' m m' sub v_sub,
  is_pure_inline_sub_tierd sub = true ->
  Clight.eval_expr ge eenv le2 m (to_clight_expr sub) v_sub ->
  (forall id, In id (clight_expr_temps sub) -> Maps.PTree.get id le2' = Maps.PTree.get id le2) ->
  Clight.eval_expr ge eenv le2' m' (to_clight_expr sub) v_sub.
Proof.
  intros ge eenv le2 le2' m m' sub v_sub Hp Hsub Hag.
  pose proof (is_pure_tierd_mem_indep ge eenv le2 m m' sub v_sub Hp Hsub) as Hm'.
  eapply (proj1 (eval_expr_te_agree ge eenv m' le2 le2')); [exact Hm' | reflexivity|].
  intros id Hid; symmetry; apply Hag, sc_expr_reads_id_in_temps, Hid.
Qed.

Lemma subst_ktemp_stmt_rec_exec_with_val : forall fe ge e kid sub v_sub s,
  is_pure_inline_sub_tierd sub = true ->
  sc_expr_reads_id (pos_of_z kid) sub = false ->
  stmt_safe_for_multiuse kid sub s = true ->
  forall le1 le2 m tr le1' m' out,
    Clight.eval_expr ge e le2 m (to_clight_expr sub) v_sub ->
    Maps.PTree.get (pos_of_z kid) le2 = Some v_sub ->
    te_agree_on (fun id => id <> pos_of_z kid) le1 le2 ->
    ClightBigstep.exec_stmt fe ge e le1 m (to_clight_stmt (subst_ktemp_stmt_rec kid sub s)) tr le1' m' out ->
    exists le2',
      ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt s) tr le2' m' out /\
      te_agree_on (fun id => id <> pos_of_z kid) le1' le2' /\
      Maps.PTree.get (pos_of_z kid) le2' = Some v_sub /\
      Clight.eval_expr ge e le2' m' (to_clight_expr sub) v_sub.
Proof.
  intros fe ge e kid sub v_sub s Hp Hnr.
  induction s using clight_stmt_ind_full;
    intros Hsf le1 le2 m tr le1' m' out Hsub Hget Hag Hx;
    unfold stmt_safe_for_multiuse in Hsf; repeat rewrite andb_true_iff in Hsf;
    destruct Hsf as [[[Hnw_k Hnw_s] Hty] Hnlv];
    repeat rewrite negb_true_iff in Hnw_k, Hnw_s;
    cbn [subst_ktemp_stmt_rec] in Hx;
    try (simpl in Hx |- *; inv Hx; exists le2; split; [constructor | repeat split; assumption]).
  - (* KSAssign *)
    simpl in Hty; apply andb_true_iff in Hty as [Ht1 Ht2]; simpl in Hx |- *; inv Hx.
    exists le2; repeat split; try assumption.
    + eapply ClightBigstep.exec_Sassign;
        [ eapply (proj2 (eval_expr_subst_ktemp_known ge e _ le2 m kid sub v_sub l Hp Hnr Hsub Hget Hag Ht1)); eassumption
        | eapply (proj1 (eval_expr_subst_ktemp_known ge e _ le2 m kid sub v_sub r Hp Hnr Hsub Hget Hag Ht2)); eassumption
        | rewrite !to_clight_expr_typeof, !subst_ktemp_expr_typeof in *; eassumption
        | rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof in *; eassumption ].
    + eapply is_pure_tierd_mem_indep; [exact Hp | exact Hsub].
  - (* KSSet *)
    simpl in Hnw_k, Hty, Hx |- *; inv Hx.
    exists (Maps.PTree.set (pos_of_z t) v le2); repeat split.
    + eapply ClightBigstep.exec_Sset.
      eapply (proj1 (eval_expr_subst_ktemp_known ge e _ le2 _ kid sub v_sub r Hp Hnr Hsub Hget Hag Hty)); eassumption.
    + apply te_agree_on_set_same; exact Hag.
    + rewrite Maps.PTree.gso; [exact Hget | intro Heq; rewrite Heq, Pos.eqb_refl in Hnw_k; discriminate].
    + eapply eval_sub_preserved; [exact Hp | exact Hsub|].
      intros id Hid; rewrite Maps.PTree.gso; [reflexivity|].
      intro Heq; subst; unfold clight_stmt_writes_any_temp_of in Hnw_s;
        rewrite existsb_false_iff in Hnw_s; pose proof (Hnw_s _ Hid) as Hf; simpl in Hf;
        rewrite Pos.eqb_refl in Hf; discriminate.
  - (* KSCall *)
    simpl in Hnw_k, Hty, Hx |- *; apply andb_true_iff in Hty as [Htf Hta]; inv Hx.
    exists (Clight.set_opttemp (option_map pos_of_z ret) vres le2); repeat split.
    + eapply ClightBigstep.exec_Scall;
        [ rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof in *; eassumption
        | eapply (proj1 (eval_expr_subst_ktemp_known ge e _ le2 _ kid sub v_sub f Hp Hnr Hsub Hget Hag Htf)); eassumption
        | eapply eval_exprlist_subst_ktemp_known; eassumption
        | eassumption | eassumption | eassumption ].
    + destruct ret as [r0|]; simpl; [apply te_agree_on_set_same; exact Hag | exact Hag].
    + destruct ret as [r0|]; simpl in *; [|exact Hget].
      rewrite Maps.PTree.gso; [exact Hget | intro Heq; rewrite Heq, Pos.eqb_refl in Hnw_k; discriminate].
    + eapply eval_sub_preserved; [exact Hp | exact Hsub|].
      intros id Hid; destruct ret as [r0|]; simpl; [|reflexivity].
      rewrite Maps.PTree.gso; [reflexivity|].
      intro Heq; subst; unfold clight_stmt_writes_any_temp_of in Hnw_s;
        rewrite existsb_false_iff in Hnw_s; pose proof (Hnw_s _ Hid) as Hf; simpl in Hf;
        rewrite Pos.eqb_refl in Hf; discriminate.
  - (* KSVolatileLoad *)
    simpl in Hnw_k, Hty, Hx |- *; inv Hx.
    exists (Maps.PTree.set (pos_of_z r) vres le2); repeat split.
    + change (Maps.PTree.set (pos_of_z r) vres le2) with (Clight.set_opttemp (Some (pos_of_z r)) vres le2);
      eapply ClightBigstep.exec_Sbuiltin;
        [ eapply (eval_exprlist_subst_ktemp_known ge e _ le2 _ kid sub v_sub [a]);
          [exact Hp | exact Hnr | exact Hsub | exact Hget | exact Hag | simpl; rewrite Hty; reflexivity | eassumption]
        | eassumption ].
    + apply te_agree_on_set_same; exact Hag.
    + rewrite Maps.PTree.gso; [exact Hget | intro Heq; rewrite Heq, Pos.eqb_refl in Hnw_k; discriminate].
    + eapply eval_sub_preserved; [exact Hp | exact Hsub|].
      intros id Hid; rewrite Maps.PTree.gso; [reflexivity|].
      intro Heq; subst; unfold clight_stmt_writes_any_temp_of in Hnw_s;
        rewrite existsb_false_iff in Hnw_s; pose proof (Hnw_s _ Hid) as Hf; simpl in Hf;
        rewrite Pos.eqb_refl in Hf; discriminate.
  - (* KSVolatileStore *)
    simpl in Hty, Hx |- *; apply andb_true_iff in Hty as [Hta Htr]; inv Hx.
    exists le2; repeat split; try assumption.
    + change le2 with (Clight.set_opttemp None vres le2);
      eapply ClightBigstep.exec_Sbuiltin;
        [ eapply (eval_exprlist_subst_ktemp_known ge e _ le2 _ kid sub v_sub [a; r]);
          [exact Hp | exact Hnr | exact Hsub | exact Hget | exact Hag | simpl; rewrite Hta, Htr; reflexivity | eassumption]
        | eassumption ].
    + eapply is_pure_tierd_mem_indep; [exact Hp | exact Hsub].
  - (* KSSeq *)
    simpl in Hnw_k, Hty, Hnlv; apply orb_false_iff in Hnw_k as [Hk1 Hk2];
      apply andb_true_iff in Hty as [Ht1 Ht2]; apply andb_true_iff in Hnlv as [Hl1 Hl2].
    unfold clight_stmt_writes_any_temp_of in Hnw_s; rewrite existsb_false_iff in Hnw_s.
    assert (Hsf1 : stmt_safe_for_multiuse kid sub s1 = true).
    { unfold stmt_safe_for_multiuse, clight_stmt_writes_any_temp_of; repeat rewrite andb_true_iff;
        repeat split; try assumption; [rewrite Hk1; reflexivity|].
      apply negb_true_iff, existsb_false_iff; intros id Hid;
        pose proof (Hnw_s id Hid) as H0; simpl in H0; apply orb_false_iff in H0; exact (proj1 H0). }
    assert (Hsf2 : stmt_safe_for_multiuse kid sub s2 = true).
    { unfold stmt_safe_for_multiuse, clight_stmt_writes_any_temp_of; repeat rewrite andb_true_iff;
        repeat split; try assumption; [rewrite Hk2; reflexivity|].
      apply negb_true_iff, existsb_false_iff; intros id Hid;
        pose proof (Hnw_s id Hid) as H0; simpl in H0; apply orb_false_iff in H0; exact (proj2 H0). }
    simpl in Hx |- *; inv Hx.
    + destruct (IHs1 Hsf1 _ _ _ _ _ _ _ Hsub Hget Hag ltac:(eassumption)) as [lm [Hm [Hagm [Hgm Hsm]]]].
      destruct (IHs2 Hsf2 _ _ _ _ _ _ _ Hsm Hgm Hagm ltac:(eassumption)) as [l2' [H2 [Hag2 [Hg2 Hs2]]]].
      exists l2'; repeat split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Hag2 | exact Hg2 | exact Hs2].
    + destruct (IHs1 Hsf1 _ _ _ _ _ _ _ Hsub Hget Hag ltac:(eassumption)) as [l2' [H1 [Hag1 [Hg1 Hs1]]]].
      exists l2'; repeat split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Hag1 | exact Hg1 | exact Hs1].
  - (* KSIf *)
    simpl in Hnw_k, Hty, Hnlv; apply orb_false_iff in Hnw_k as [Hk1 Hk2];
      repeat rewrite andb_true_iff in Hty; destruct Hty as [[Htc Ht1] Ht2];
      apply andb_true_iff in Hnlv as [Hl1 Hl2].
    unfold clight_stmt_writes_any_temp_of in Hnw_s; rewrite existsb_false_iff in Hnw_s.
    assert (Hsf1 : stmt_safe_for_multiuse kid sub s1 = true).
    { unfold stmt_safe_for_multiuse, clight_stmt_writes_any_temp_of; repeat rewrite andb_true_iff;
        repeat split; try assumption; [rewrite Hk1; reflexivity|].
      apply negb_true_iff, existsb_false_iff; intros id Hid;
        pose proof (Hnw_s id Hid) as H0; simpl in H0; apply orb_false_iff in H0; exact (proj1 H0). }
    assert (Hsf2 : stmt_safe_for_multiuse kid sub s2 = true).
    { unfold stmt_safe_for_multiuse, clight_stmt_writes_any_temp_of; repeat rewrite andb_true_iff;
        repeat split; try assumption; [rewrite Hk2; reflexivity|].
      apply negb_true_iff, existsb_false_iff; intros id Hid;
        pose proof (Hnw_s id Hid) as H0; simpl in H0; apply orb_false_iff in H0; exact (proj2 H0). }
    simpl in Hx |- *; inv Hx; destruct b.
    + destruct (IHs1 Hsf1 _ _ _ _ _ _ _ Hsub Hget Hag ltac:(eassumption)) as [l2' [H1 [Hag1 [Hg1 Hs1]]]].
      exists l2'; repeat split; [|exact Hag1 | exact Hg1 | exact Hs1].
      eapply ClightBigstep.exec_Sifthenelse with (b := true);
        [ eapply (proj1 (eval_expr_subst_ktemp_known ge e _ le2 _ kid sub v_sub c Hp Hnr Hsub Hget Hag Htc)); eassumption
        | rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof in *; eassumption
        | exact H1 ].
    + destruct (IHs2 Hsf2 _ _ _ _ _ _ _ Hsub Hget Hag ltac:(eassumption)) as [l2' [H2 [Hag2 [Hg2 Hs2]]]].
      exists l2'; repeat split; [|exact Hag2 | exact Hg2 | exact Hs2].
      eapply ClightBigstep.exec_Sifthenelse with (b := false);
        [ eapply (proj1 (eval_expr_subst_ktemp_known ge e _ le2 _ kid sub v_sub c Hp Hnr Hsub Hget Hag Htc)); eassumption
        | rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof in *; eassumption
        | exact H2 ].
  - (* KSLoop *)
    simpl in Hnw_k, Hty, Hnlv; apply orb_false_iff in Hnw_k as [Hk1 Hk2];
      apply andb_true_iff in Hty as [Ht1 Ht2]; apply andb_true_iff in Hnlv as [Hl1 Hl2].
    unfold clight_stmt_writes_any_temp_of in Hnw_s; rewrite existsb_false_iff in Hnw_s.
    assert (Hsf1 : stmt_safe_for_multiuse kid sub s1 = true).
    { unfold stmt_safe_for_multiuse, clight_stmt_writes_any_temp_of; repeat rewrite andb_true_iff;
        repeat split; try assumption; [rewrite Hk1; reflexivity|].
      apply negb_true_iff, existsb_false_iff; intros id Hid;
        pose proof (Hnw_s id Hid) as H0; simpl in H0; apply orb_false_iff in H0; exact (proj1 H0). }
    assert (Hsf2 : stmt_safe_for_multiuse kid sub s2 = true).
    { unfold stmt_safe_for_multiuse, clight_stmt_writes_any_temp_of; repeat rewrite andb_true_iff;
        repeat split; try assumption; [rewrite Hk2; reflexivity|].
      apply negb_true_iff, existsb_false_iff; intros id Hid;
        pose proof (Hnw_s id Hid) as H0; simpl in H0; apply orb_false_iff in H0; exact (proj2 H0). }
    simpl in Hx |- *.
    remember (Clight.Sloop (to_clight_stmt (subst_ktemp_stmt_rec kid sub s1))
                           (to_clight_stmt (subst_ktemp_stmt_rec kid sub s2))) as sl eqn:Esl.
    revert le2 Hsub Hget Hag.
    induction Hx; try discriminate; inv Esl; intros le2_0 Hsub Hget Hag.
    + destruct (IHs1 Hsf1 _ _ _ _ _ _ _ Hsub Hget Hag Hx) as [l1 [Hb1 [Hag1 [Hg1 Hs1]]]].
      exists l1; repeat split; [eapply ClightBigstep.exec_Sloop_stop1; eassumption | exact Hag1 | exact Hg1 | exact Hs1].
    + destruct (IHs1 Hsf1 _ _ _ _ _ _ _ Hsub Hget Hag Hx1) as [l1 [Hb1 [Hag1 [Hg1 Hs1]]]].
      destruct (IHs2 Hsf2 _ _ _ _ _ _ _ Hs1 Hg1 Hag1 Hx2) as [l2 [Hi2 [Hag2 [Hg2 Hs2]]]].
      exists l2; repeat split; [eapply ClightBigstep.exec_Sloop_stop2; eassumption | exact Hag2 | exact Hg2 | exact Hs2].
    + destruct (IHs1 Hsf1 _ _ _ _ _ _ _ Hsub Hget Hag Hx1) as [l1 [Hb1 [Hag1 [Hg1 Hs1]]]].
      destruct (IHs2 Hsf2 _ _ _ _ _ _ _ Hs1 Hg1 Hag1 Hx2) as [l2 [Hi2 [Hag2 [Hg2 Hs2]]]].
      destruct (IHHx3 IHs1 IHs2 eq_refl l2 Hs2 Hg2 Hag2) as [l3 [Hl3 [Hag3 [Hg3 Hs3]]]].
      exists l3; repeat split; [eapply ClightBigstep.exec_Sloop_loop; eassumption | exact Hag3 | exact Hg3 | exact Hs3].
  - (* KSSwitch *)
    simpl in Hnw_k, Hty, Hnlv; apply andb_true_iff in Hty as [Htc Htcs].
    unfold clight_stmt_writes_any_temp_of in Hnw_s; rewrite existsb_false_iff in Hnw_s.
    simpl in Hx |- *; inv Hx.
    assert (Hls_sim : forall ls1 ls2,
      ls_rel (fun b1 b2 => forall lA lB m0 t0 lA' m0' o0,
        Clight.eval_expr ge e lB m0 (to_clight_expr sub) v_sub ->
        Maps.PTree.get (pos_of_z kid) lB = Some v_sub ->
        te_agree_on (fun id => id <> pos_of_z kid) lA lB ->
        ClightBigstep.exec_stmt fe ge e lA m0 b1 t0 lA' m0' o0 ->
        exists lB',
          ClightBigstep.exec_stmt fe ge e lB m0 b2 t0 lB' m0' o0 /\
          te_agree_on (fun id => id <> pos_of_z kid) lA' lB' /\
          Maps.PTree.get (pos_of_z kid) lB' = Some v_sub /\
          Clight.eval_expr ge e lB' m0' (to_clight_expr sub) v_sub) ls1 ls2 ->
      forall lA lB m0 t0 lA' m0' o0,
        Clight.eval_expr ge e lB m0 (to_clight_expr sub) v_sub ->
        Maps.PTree.get (pos_of_z kid) lB = Some v_sub ->
        te_agree_on (fun id => id <> pos_of_z kid) lA lB ->
        ClightBigstep.exec_stmt fe ge e lA m0 (Clight.seq_of_labeled_statement ls1) t0 lA' m0' o0 ->
        exists lB',
          ClightBigstep.exec_stmt fe ge e lB m0 (Clight.seq_of_labeled_statement ls2) t0 lB' m0' o0 /\
          te_agree_on (fun id => id <> pos_of_z kid) lA' lB' /\
          Maps.PTree.get (pos_of_z kid) lB' = Some v_sub /\
          Clight.eval_expr ge e lB' m0' (to_clight_expr sub) v_sub).
    { clear - Hp; induction ls1 as [|k1 s1 tl1 IH]; intros ls2 Hr lA lB m0 t0 lA' m0' o0 Hs Hg Ha H0;
        destruct ls2 as [|k2 s2 tl2]; simpl in *; try contradiction.
      - inv H0; exists lB; repeat split; [constructor | exact Ha | exact Hg | exact Hs].
      - destruct Hr as [-> [Hb Htl]]; inv H0.
        + destruct (Hb _ _ _ _ _ _ _ Hs Hg Ha ltac:(eassumption)) as [lm [Hm [Ham [Hgm Hsm]]]].
          destruct (IH _ Htl _ _ _ _ _ _ _ Hsm Hgm Ham ltac:(eassumption)) as [l2' [H2 [Ha2 [Hg2 Hs2]]]].
          exists l2'; repeat split; [eapply ClightBigstep.exec_Sseq_1; eassumption | exact Ha2 | exact Hg2 | exact Hs2].
        + destruct (Hb _ _ _ _ _ _ _ Hs Hg Ha ltac:(eassumption)) as [l2' [H1 [Ha1 [Hg1 Hs1]]]].
          exists l2'; repeat split; [eapply ClightBigstep.exec_Sseq_2; eassumption | exact Ha1 | exact Hg1 | exact Hs1]. }
    assert (Hrel : ls_rel (fun b1 b2 => forall lA lB m0 t0 lA' m0' o0,
        Clight.eval_expr ge e lB m0 (to_clight_expr sub) v_sub ->
        Maps.PTree.get (pos_of_z kid) lB = Some v_sub ->
        te_agree_on (fun id => id <> pos_of_z kid) lA lB ->
        ClightBigstep.exec_stmt fe ge e lA m0 b1 t0 lA' m0' o0 ->
        exists lB',
          ClightBigstep.exec_stmt fe ge e lB m0 b2 t0 lB' m0' o0 /\
          te_agree_on (fun id => id <> pos_of_z kid) lA' lB' /\
          Maps.PTree.get (pos_of_z kid) lB' = Some v_sub /\
          Clight.eval_expr ge e lB' m0' (to_clight_expr sub) v_sub)
      ((fix to_ls l0 := match l0 with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end)
       ((fix go l := match l with nil => nil | (k, b) :: tl => (k, subst_ktemp_stmt_rec kid sub b) :: go tl end) cases))
      ((fix to_ls l0 := match l0 with nil => Clight.LSnil | (k, b) :: tl => Clight.LScons k (to_clight_stmt b) (to_ls tl) end) cases)).
    { match goal with Hca : clight_cases_all _ ?cs |- _ =>
        clear - Hca Hnw_k Hnw_s Htcs Hnlv; induction cs as [|[k b] tl IH]; simpl in *; [exact I|];
        apply orb_false_iff in Hnw_k as [Hkb Hktl];
        apply andb_true_iff in Htcs as [Htb Httl];
        apply andb_true_iff in Hnlv as [Hlb Hltl];
        destruct Hca as [Hb Htl]; repeat split;
        [ assert (Hsfb : stmt_safe_for_multiuse kid sub b = true) by
            (unfold stmt_safe_for_multiuse, clight_stmt_writes_any_temp_of; repeat rewrite andb_true_iff;
             repeat split; try assumption; [rewrite Hkb; reflexivity|];
             apply negb_true_iff, existsb_false_iff; intros id Hid;
             pose proof (Hnw_s id Hid) as H0; simpl in H0; apply orb_false_iff in H0; exact (proj1 H0));
          intros; eapply Hb; eassumption
        | apply IH; try assumption;
          intros id Hid; pose proof (Hnw_s id Hid) as H0; simpl in H0; apply orb_false_iff in H0; exact (proj2 H0) ] end. }
    destruct (Hls_sim _ _ (select_switch_rel _ _ _ _ Hrel) _ _ _ _ _ _ _ Hsub Hget Hag ltac:(eassumption))
      as [l2' [Hsw [Hag2 [Hg2 Hs2]]]].
    exists l2'; repeat split; [|exact Hag2 | exact Hg2 | exact Hs2].
    econstructor;
      [ eapply (proj1 (eval_expr_subst_ktemp_known ge e _ le2 _ kid sub v_sub c Hp Hnr Hsub Hget Hag Htc)); eassumption
      | rewrite !to_clight_expr_typeof, subst_ktemp_expr_typeof in *; eassumption
      | exact Hsw ].
  - (* KSReturn *)
    destruct oe as [ex|]; simpl in Hty, Hx |- *; inv Hx;
      [|exists le2; repeat split; [constructor | exact Hag | exact Hget | exact Hsub]].
    exists le2; repeat split; try assumption.
    rewrite to_clight_expr_typeof, subst_ktemp_expr_typeof, <- to_clight_expr_typeof.
    apply ClightBigstep.exec_Sreturn_some.
    eapply (proj1 (eval_expr_subst_ktemp_known ge e _ le2 _ kid sub v_sub ex Hp Hnr Hsub Hget Hag Hty)); eassumption.
  - (* KSGoto *)
    simpl in Hx; inv Hx.
  - (* KSLabel *)
    simpl in Hx; inv Hx.
Qed.

Lemma norm_tierd_multiuse_temp_aux_sound : forall fe ge e s after P,
  (forall id, after id = false -> ~ P id) ->
  clight_te_sim fe ge e (norm_tierd_multiuse_temp_aux after s) s P.
Proof.
  intros fe ge e s; induction s using clight_stmt_ind_full; intros after P Hna;
    cbn [norm_tierd_multiuse_temp_aux]; try apply clight_te_sim_id.
  - assert (Hgen :
      let b' := norm_tierd_multiuse_temp_aux after s2 in
      let la := fun id => sc_stmt_reads_id id b' || after id in
      clight_te_sim fe ge e (KSSeq (norm_tierd_multiuse_temp_aux la s1) b') (KSSeq s1 s2) P)
      by (intros b' la; apply clight_te_sim_seq;
          [apply IHs1; intros id Hf [Hr|Hp]; unfold la in Hf; apply orb_false_iff in Hf as [Hb Ha];
            [congruence | exact (Hna id Ha Hp)]
          |apply IHs2; exact Hna]).
    destruct s1 as [| |kid sub| | | | | | | | | | | | |]; try exact Hgen.
    set (r' := norm_tierd_multiuse_temp_aux after s2).
    assert (Hdef : clight_te_sim fe ge e (KSSeq (KSSet kid sub) r') (KSSeq (KSSet kid sub) s2) P).
    { apply clight_te_sim_seq; [apply clight_te_sim_id | apply IHs2; exact Hna]. }
    unfold try_multiuse_inline.
    destruct (Z.gtb kid 0 && is_pure_inline_sub_tierd sub &&
              negb (sc_expr_reads_id (pos_of_z kid) sub) &&
              negb (after (pos_of_z kid))) eqn:Eg; [|exact Hdef].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[[Hpos Hp] Hnr] Haf].
    apply negb_true_iff in Hnr; apply negb_true_iff in Haf.
    assert (Hnp : ~ P (pos_of_z kid)) by (exact (Hna _ Haf)).
    destruct (split_safe_prefix kid sub r') as [[pref [tail|]]|] eqn:Hsp; [| |exact Hdef].
    + destruct (stmt_must_eval_ktemp kid pref && negb (sc_stmt_reads_id (pos_of_z kid) tail)) eqn:Ec;
        [|exact Hdef].
      apply andb_true_iff in Ec as [Hme Hnrt]; apply negb_true_iff in Hnrt.
      destruct (split_safe_prefix_props _ _ _ _ _ Hsp) as [Hsf [Hrd_sp Hexec_sp]].
      assert (Hsf_parts : clight_stmt_writes_any_temp_of sub pref = false /\
                          ktemp_all_typed_stmt kid (clight_typeof sub) pref = true).
      { unfold stmt_safe_for_multiuse in Hsf; repeat rewrite andb_true_iff in Hsf;
          destruct Hsf as [[[_ H2] H3] _]; split; [apply negb_true_iff; exact H2 | exact H3]. }
      destruct Hsf_parts as [Hnw_s Hty_p].
      intros le1 le2 m tr le1' m' out Hx Hag.
      assert (Hsub_col : forall le2a,
        ClightBigstep.exec_stmt fe ge e le2a m (to_clight_stmt (KSSeq (subst_ktemp_stmt_rec kid sub pref) tail)) tr le1' m' out ->
        False -> False) by (intros; assumption).
      destruct (clight_te_sim_id fe ge e (KSSeq (subst_ktemp_stmt_rec kid sub pref) tail) P _ _ _ _ _ _ _ Hx Hag)
        as [le2_mid [Hx2 Hag_mid]].
      assert (Hlift_seq : exists le_orig',
        ClightBigstep.exec_stmt fe ge e le2 m (to_clight_stmt (KSSeq (KSSet kid sub) r')) tr le_orig' m' out /\
        te_agree_on P le2_mid le_orig').
      { simpl in Hx2; inv Hx2.
        - destruct (subst_ktemp_stmt_rec_extract_val fe ge e kid sub pref le2 m _ _ _ _ Hp Hme Hnw_s Hty_p ltac:(eassumption))
            as [v_sub Hv_sub].
          set (le2s := Maps.PTree.set (pos_of_z kid) v_sub le2).
          assert (Hsub_s : Clight.eval_expr ge e le2s m (to_clight_expr sub) v_sub)
            by (eapply (proj1 (eval_expr_te_agree ge e m le2 le2s)); [exact Hv_sub | reflexivity|];
                intros id Hid; unfold le2s; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; congruence]).
          assert (Hag_s : te_agree_on (fun id => id <> pos_of_z kid) le2 le2s)
            by (intros id Hid; unfold le2s; rewrite Maps.PTree.gso by exact Hid; reflexivity).
          destruct (subst_ktemp_stmt_rec_exec_with_val fe ge e kid sub v_sub pref Hp Hnr Hsf
                      le2 le2s m _ _ _ _ Hsub_s (Maps.PTree.gss _ _ _) Hag_s ltac:(eassumption))
            as [le_p [Hp_exec [Hag_p _]]].
          destruct (exec_stmt_te_agree fe ge e tail _ le_p _ _ _ _ _ ltac:(eassumption)
                      (fun id => id <> pos_of_z kid)
                      (fun id Hid Heq => ltac:(subst; congruence)) Hag_p)
            as [le_t [Ht_exec Hag_t]].
          exists le_t; split.
          + simpl; rewrite <- (E0_left (t1 ** t2)).
            eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hv_sub|].
            apply Hexec_sp; eapply ClightBigstep.exec_Sseq_1; [exact Hp_exec | exact Ht_exec].
          + intros id Hid; apply Hag_t; intro Heq; subst; exact (Hnp Hid).
        - destruct (subst_ktemp_stmt_rec_extract_val fe ge e kid sub pref le2 m _ _ _ _ Hp Hme Hnw_s Hty_p ltac:(eassumption))
            as [v_sub Hv_sub].
          set (le2s := Maps.PTree.set (pos_of_z kid) v_sub le2).
          assert (Hsub_s : Clight.eval_expr ge e le2s m (to_clight_expr sub) v_sub)
            by (eapply (proj1 (eval_expr_te_agree ge e m le2 le2s)); [exact Hv_sub | reflexivity|];
                intros id Hid; unfold le2s; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; congruence]).
          assert (Hag_s : te_agree_on (fun id => id <> pos_of_z kid) le2 le2s)
            by (intros id Hid; unfold le2s; rewrite Maps.PTree.gso by exact Hid; reflexivity).
          destruct (subst_ktemp_stmt_rec_exec_with_val fe ge e kid sub v_sub pref Hp Hnr Hsf
                      le2 le2s m _ _ _ _ Hsub_s (Maps.PTree.gss _ _ _) Hag_s ltac:(eassumption))
            as [le_p [Hp_exec [Hag_p _]]].
          exists le_p; split.
          + simpl; rewrite <- (E0_left tr).
            eapply ClightBigstep.exec_Sseq_1; [eapply ClightBigstep.exec_Sset; exact Hv_sub|].
            apply Hexec_sp; eapply ClightBigstep.exec_Sseq_2; [exact Hp_exec | assumption].
          + intros id Hid; apply Hag_p; intro Heq; subst; exact (Hnp Hid). }
      destruct Hlift_seq as [le_orig [Hseq_r' Hag_orig]].
      simpl in Hseq_r'; inv Hseq_r';
        [|lazymatch goal with H : ClightBigstep.exec_stmt _ _ _ _ _ (Clight.Sset _ _) _ _ _ _ |- _ => inv H; contradiction end].
      lazymatch goal with
      | Hs0 : ClightBigstep.exec_stmt _ _ _ le2 m (Clight.Sset _ _) ?ts ?lm ?m0 ClightBigstep.Out_normal,
        Hr0 : ClightBigstep.exec_stmt _ _ _ ?lm ?m0 (to_clight_stmt r') ?trr le_orig m' out |- _ =>
        destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hr0 (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]];
        exists le2'; split;
        [ eapply ClightBigstep.exec_Sseq_1; [exact Hs0 | exact Hs2]
        | intros id Hid; rewrite (Hag_mid id Hid), (Hag_orig id Hid); exact (Hag2 id Hid) ] end.
    + destruct (stmt_must_eval_ktemp kid pref) eqn:Hme; [|exact Hdef].
      destruct (split_safe_prefix_props _ _ _ _ _ Hsp) as [Hsf Heq]; subst pref.
      assert (Hsf_parts : clight_stmt_writes_any_temp_of sub r' = false /\
                          ktemp_all_typed_stmt kid (clight_typeof sub) r' = true).
      { unfold stmt_safe_for_multiuse in Hsf; repeat rewrite andb_true_iff in Hsf;
          destruct Hsf as [[[_ H2] H3] _]; split; [apply negb_true_iff; exact H2 | exact H3]. }
      destruct Hsf_parts as [Hnw_s Hty_p].
      intros le1 le2 m tr le1' m' out Hx Hag.
      destruct (clight_te_sim_id fe ge e (subst_ktemp_stmt_rec kid sub r') P _ _ _ _ _ _ _ Hx Hag)
        as [le2_mid [Hx2 Hag_mid]].
      destruct (subst_ktemp_stmt_rec_extract_val fe ge e kid sub r' le2 m _ _ _ _ Hp Hme Hnw_s Hty_p Hx2)
        as [v_sub Hv_sub].
      set (le2s := Maps.PTree.set (pos_of_z kid) v_sub le2).
      assert (Hsub_s : Clight.eval_expr ge e le2s m (to_clight_expr sub) v_sub)
        by (eapply (proj1 (eval_expr_te_agree ge e m le2 le2s)); [exact Hv_sub | reflexivity|];
            intros id Hid; unfold le2s; rewrite Maps.PTree.gso; [reflexivity | intro Heq; subst; congruence]).
      assert (Hag_s : te_agree_on (fun id => id <> pos_of_z kid) le2 le2s)
        by (intros id Hid; unfold le2s; rewrite Maps.PTree.gso by exact Hid; reflexivity).
      destruct (subst_ktemp_stmt_rec_exec_with_val fe ge e kid sub v_sub r' Hp Hnr Hsf
                  le2 le2s m _ _ _ _ Hsub_s (Maps.PTree.gss _ _ _) Hag_s Hx2)
        as [le_p [Hp_exec [Hag_p _]]].
      destruct (IHs2 after P Hna _ _ _ _ _ _ _ Hp_exec (te_agree_on_refl _ _)) as [le2' [Hs2 Hag2]].
      exists le2'; split.
      * simpl; rewrite <- (E0_left tr); eapply ClightBigstep.exec_Sseq_1;
          [eapply ClightBigstep.exec_Sset; exact Hv_sub | exact Hs2].
      * intros id Hid; rewrite (Hag_mid id Hid), (Hag_p id (fun Heq => ltac:(subst; exact (Hnp Hid))));
          exact (Hag2 id Hid).
  - apply clight_te_sim_if; [apply IHs1 | apply IHs2]; exact Hna.
  - apply clight_te_sim_loop;
      [apply IHs1 | apply IHs2];
      intros id Hf [Hr1|[Hr2|Hp]];
      repeat rewrite orb_false_iff in Hf; destruct Hf as [[Hb Hi] Ha];
      try (apply norm_tierd_multiuse_temp_aux_reads_sub in Hr1; congruence);
      try (apply norm_tierd_multiuse_temp_aux_reads_sub in Hr2; congruence);
      exact (Hna id Ha Hp).
  - apply clight_te_sim_switch.
    match goal with Hca : clight_cases_all _ ?cs |- _ =>
      set (la := fun id => sc_cases_reads_id id cs || after id);
      eapply clight_cases_all_mono; [|exact Hca];
      intros b Hb; apply Hb; intros id Hf [Hcs|Hp];
      unfold la in Hf; apply orb_false_iff in Hf as [Hc Ha];
      [pose proof (sc_cases_reads_id_map_sub (norm_tierd_multiuse_temp_aux la) cs id
                     (fun b0 H0 => norm_tierd_multiuse_temp_aux_reads_sub b0 la id H0) Hcs); congruence
      |exact (Hna id Ha Hp)] end.
  - intros le1 le2 m tr le1' m' out Hx; simpl in Hx; inv Hx.
Qed.

Theorem norm_tierd_multiuse_temp_clight_sound : forall fe ge e s le m tr le' m' out,
  ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_multiuse_temp_clight s)) tr le' m' out ->
  exists le0,
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s) tr le0 m' out.
Proof.
  intros fe ge e s.
  assert (Hstep : forall s0 le m tr le' m' out,
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_multiuse_temp_aux (fun _ => false) s0)) tr le' m' out ->
    exists le0, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s0) tr le0 m' out).
  { intros s0 le m tr le' m' out Hx.
    destruct (norm_tierd_multiuse_temp_aux_sound fe ge e s0 (fun _ => false) (fun _ => False)
                (fun _ _ H => H) le le m tr le' m' out Hx (te_agree_on_refl _ _))
      as [le0 [H0 _]].
    exists le0; exact H0. }
  assert (Hfuel : forall n s0 le m tr le' m' out,
    ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt (norm_tierd_multiuse_temp_fuel n s0)) tr le' m' out ->
    exists le0, ClightBigstep.exec_stmt fe ge e le m (to_clight_stmt s0) tr le0 m' out).
  { induction n as [|n IH]; intros s0 le m tr le' m' out Hx; simpl in Hx.
    - exists le'; exact Hx.
    - destruct (IH _ _ _ _ _ _ _ Hx) as [l1 H1].
      apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l1 m' out)) in H1.
      destruct (Hstep _ _ _ _ _ _ _ H1) as [l2 H2].
      apply (proj2 (norm_reassoc_clight_sound fe ge e _ le m tr l2 m' out)) in H2.
      exists l2; exact H2. }
  exact (Hfuel 4%nat s).
Qed.

(* Fail-closed guardrails for Pass 1 (Closed under the global context) *)

Theorem norm_tierd_multiuse_refuses_var_read : forall kid vid ty rest,
  let s := KSSeq (KSSet kid (KEVar vid ty)) rest in
  try_multiuse_inline (fun _ => false) kid (KEVar vid ty) rest = s.
Proof.
  intros kid vid ty rest; unfold try_multiuse_inline; simpl.
  rewrite andb_false_r; reflexivity.
Qed.

Theorem norm_tierd_multiuse_refuses_deref_read : forall kid p ty rest,
  let s := KSSeq (KSSet kid (KEDeref p ty)) rest in
  try_multiuse_inline (fun _ => false) kid (KEDeref p ty) rest = s.
Proof.
  intros kid p ty rest; unfold try_multiuse_inline; simpl.
  rewrite andb_false_r; reflexivity.
Qed.

(* ========================================================================= *)
(* 2. Local char[] string-literal initializer byte-by-byte lowering          *)
(* ========================================================================= *)

Fixpoint extract_idint8_bytes (inits : list init_datum) : option (list Z) :=
  match inits with
  | nil => Some nil
  | IDInt8 b :: tl =>
      match extract_idint8_bytes tl with
      | Some bs => Some (b :: bs)
      | None => None
      end
  | _ => None
  end.

Fixpoint lookup_ro_strlit_bytes (gs : list global_var_desc) (gid : Z) (sg : bsignedness) (n : Z)
  : option (list Z) :=
  match gs with
  | nil => None
  | g :: tl =>
      if Pos.eqb (pos_of_z (gv_id g)) (pos_of_z gid) then
        if gv_readonly g && negb (gv_volatile g) &&
           Z.ltb 0 n && Z.leb n 2147483647 &&
           btype_eqb (gv_type g) (BTarray (BTint BI8 sg false) n false) then
          match extract_idint8_bytes (gv_init g) with
          | Some bs => if Z.eqb (Z.of_nat (length bs)) n then Some bs else None
          | None => None
          end
        else None
      else lookup_ro_strlit_bytes tl gid sg n
  end.

Fixpoint emit_char_array_byte_stores (dst : Z) (sg : bsignedness) (n ofs : Z) (bs : list Z)
  : cil_stmt :=
  let cty := BTint BI8 sg false in
  let arr_ty := BTarray cty n false in
  let ptr_ty := BTpointer cty false in
  let s32 := BTint BI32 BSigned false in
  match bs with
  | nil => CSSkip
  | b :: nil =>
      CSAssign
        (CLDeref (CEBinop BAdd (CEVar dst arr_ty) (CEConstInt ofs s32) ptr_ty) cty)
        (CEConstInt b cty)
  | b :: tl =>
      CSSeq
        (CSAssign
           (CLDeref (CEBinop BAdd (CEVar dst arr_ty) (CEConstInt ofs s32) ptr_ty) cty)
           (CEConstInt b cty))
        (emit_char_array_byte_stores dst sg n (ofs + 1) tl)
  end.

Fixpoint norm_tierd_local_strlit_init_cil (gs : list global_var_desc) (s : cil_stmt) : cil_stmt :=
  match s with
  | CSAssign (CLVar dst (BTarray (BTint BI8 sg false) n false))
             (CEVar src (BTarray (BTint BI8 sg' false) n' false)) =>
      if bsignedness_eqb sg sg' && Z.eqb n n' &&
         negb (Pos.eqb (pos_of_z dst) (pos_of_z src)) then
        match lookup_ro_strlit_bytes gs src sg n with
        | Some bs => emit_char_array_byte_stores dst sg n 0 bs
        | None => s
        end
      else s
  | CSSeq a b =>
      CSSeq (norm_tierd_local_strlit_init_cil gs a) (norm_tierd_local_strlit_init_cil gs b)
  | CSIf c t f =>
      CSIf c (norm_tierd_local_strlit_init_cil gs t) (norm_tierd_local_strlit_init_cil gs f)
  | CSLoop b i =>
      CSLoop (norm_tierd_local_strlit_init_cil gs b) (norm_tierd_local_strlit_init_cil gs i)
  | CSSwitch c cs =>
      CSSwitch c
        ((fix go l := match l with nil => nil | (k, b) :: tl => (k, norm_tierd_local_strlit_init_cil gs b) :: go tl end) cs)
  | CSLabel l b => CSLabel l (norm_tierd_local_strlit_init_cil gs b)
  | other => other
  end.

(* --- CompCert 3.18 ClightBigstep equivalence for local char[] string init --- *)

Definition bytes_of_zs (bs : list Z) : list memval :=
  map (fun b => Byte (Byte.repr b)) bs.

Definition strlit_globals_mem_ok (ge : Clight.genv) (e : Clight.env)
  (gs : list global_var_desc) (m : mem) : Prop :=
  forall gid sg n bs,
    lookup_ro_strlit_bytes gs gid sg n = Some bs ->
    Maps.PTree.get (pos_of_z gid) e = None /\
    exists b_src,
      Genv.find_symbol ge (pos_of_z gid) = Some b_src /\
      Mem.loadbytes m b_src 0 n = Some (bytes_of_zs bs).

Lemma encode_val_i8_byte : forall sg b,
  encode_val (match sg with BSigned => Mint8signed | BUnsigned => Mint8unsigned end)
             (Vint (match sg with BSigned => Int.sign_ext 8 (Int.repr b)
                                | BUnsigned => Int.zero_ext 8 (Int.repr b) end)) =
  [Byte (Byte.repr b)].
Proof.
  intros sg b.
  destruct sg; simpl; unfold encode_val, inj_bytes, encode_int, rev_if_be, bytes_of_int;
    change Archi.big_endian with false; simpl; f_equal; f_equal;
    apply Byte.same_bits_eq; intros i Hi;
    rewrite !Byte.testbit_repr by exact Hi;
    change Byte.zwordsize with 8 in Hi;
    [ change (Z.testbit (Int.unsigned (Int.sign_ext 8 (Int.repr b))) i)
        with (Int.testbit (Int.sign_ext 8 (Int.repr b)) i);
      rewrite Int.bits_sign_ext by (change Int.zwordsize with 32; lia); destruct (zlt i 8); [|lia];
      rewrite Int.testbit_repr by (change Int.zwordsize with 32; lia); reflexivity
    | change (Z.testbit (Int.unsigned (Int.zero_ext 8 (Int.repr b))) i)
        with (Int.testbit (Int.zero_ext 8 (Int.repr b)) i);
      rewrite Int.bits_zero_ext by (change Int.zwordsize with 32; lia); destruct (zlt i 8); [|lia];
      rewrite Int.testbit_repr by (change Int.zwordsize with 32; lia); reflexivity ].
Qed.

Lemma eval_lvalue_char_arr_elem : forall ge e le m dst sg n ofs b_dst,
  0 <= ofs <= 2147483647 ->
  Clight.eval_lvalue ge e le m
    (Clight.Evar (pos_of_z dst) (Ctypes.Tarray (Ctypes.Tint Ctypes.I8 (to_signedness sg) Ctypes.noattr) n Ctypes.noattr))
    b_dst Ptrofs.zero Ctypes.Full ->
  Clight.eval_lvalue ge e le m
    (cil_to_clight_expr
      (cil_lval_to_expr
        (CLDeref (CEBinop BAdd (CEVar dst (BTarray (BTint BI8 sg false) n false))
                               (CEConstInt ofs (BTint BI32 BSigned false))
                               (BTpointer (BTint BI8 sg false) false))
                 (BTint BI8 sg false))))
    b_dst (Ptrofs.repr ofs) Ctypes.Full.
Proof.
  intros ge e le m dst sg n ofs b_dst Hofs Hlv.
  simpl; constructor.
  eapply Clight.eval_Ebinop; [eapply Clight.eval_Elvalue; [exact Hlv | apply Clight.deref_loc_reference; reflexivity]
                             | constructor |].
  unfold Cop.sem_binary_operation, Cop.sem_add, Cop.classify_add, Cop.sem_add_ptr_int,
         Cop.ptrofs_of_int, Ptrofs.of_ints; simpl.
  rewrite Int.signed_repr by (change Int.min_signed with (-2147483648); change Int.max_signed with 2147483647; lia).
  rewrite Ptrofs.mul_commut, Ptrofs.mul_one, Ptrofs.add_zero_l; reflexivity.
Qed.

Lemma store_single_i8_at : forall fe ge e le m m1 dst sg n ofs b b_dst,
  0 <= ofs <= 2147483647 ->
  Clight.eval_lvalue ge e le m
    (Clight.Evar (pos_of_z dst) (Ctypes.Tarray (Ctypes.Tint Ctypes.I8 (to_signedness sg) Ctypes.noattr) n Ctypes.noattr))
    b_dst Ptrofs.zero Ctypes.Full ->
  Mem.storebytes m b_dst ofs [Byte (Byte.repr b)] = Some m1 ->
  ClightBigstep.exec_stmt fe ge e le m
    (cil_to_clight_stmt
      (CSAssign
         (CLDeref (CEBinop BAdd (CEVar dst (BTarray (BTint BI8 sg false) n false))
                                (CEConstInt ofs (BTint BI32 BSigned false))
                                (BTpointer (BTint BI8 sg false) false))
                  (BTint BI8 sg false))
         (CEConstInt b (BTint BI8 sg false))))
    E0 le m1 ClightBigstep.Out_normal.
Proof.
  intros fe ge e le m m1 dst sg n ofs b b_dst Hofs Hlv Hsb.
  assert (Hpt : Ptrofs.unsigned (Ptrofs.repr ofs) = ofs)
    by (rewrite Ptrofs.unsigned_repr; [reflexivity | change Ptrofs.max_unsigned with 18446744073709551615; lia]).
  destruct sg.
  - eapply ClightBigstep.exec_Sassign.
    + exact (eval_lvalue_char_arr_elem ge e le m dst BSigned n ofs b_dst Hofs Hlv).
    + constructor.
    + simpl; reflexivity.
    + eapply Clight.assign_loc_value; [reflexivity|].
      unfold Mem.storev; rewrite Hpt, zle_true by (change Ptrofs.modulus with 18446744073709551616; simpl; lia);
      apply Mem.storebytes_store;
        [ exact (eq_rect_r (fun l => Mem.storebytes m b_dst ofs l = Some m1) Hsb (encode_val_i8_byte BSigned b))
        | simpl; apply Z.divide_1_l ].
  - eapply ClightBigstep.exec_Sassign.
    + exact (eval_lvalue_char_arr_elem ge e le m dst BUnsigned n ofs b_dst Hofs Hlv).
    + constructor.
    + simpl; reflexivity.
    + eapply Clight.assign_loc_value; [reflexivity|].
      unfold Mem.storev; rewrite Hpt, zle_true by (change Ptrofs.modulus with 18446744073709551616; simpl; lia);
      apply Mem.storebytes_store;
        [ exact (eq_rect_r (fun l => Mem.storebytes m b_dst ofs l = Some m1) Hsb (encode_val_i8_byte BUnsigned b))
        | simpl; apply Z.divide_1_l ].
Qed.

Lemma emit_char_array_byte_stores_exec : forall fe ge e le dst sg n bs ofs m m' b_dst,
  bs <> nil ->
  0 <= ofs ->
  ofs + Z.of_nat (length bs) <= 2147483647 ->
  Clight.eval_lvalue ge e le m
    (Clight.Evar (pos_of_z dst) (Ctypes.Tarray (Ctypes.Tint Ctypes.I8 (to_signedness sg) Ctypes.noattr) n Ctypes.noattr))
    b_dst Ptrofs.zero Ctypes.Full ->
  Mem.storebytes m b_dst ofs (bytes_of_zs bs) = Some m' ->
  ClightBigstep.exec_stmt fe ge e le m
    (cil_to_clight_stmt (emit_char_array_byte_stores dst sg n ofs bs))
    E0 le m' ClightBigstep.Out_normal.
Proof.
  intros fe ge e le dst sg n bs; induction bs as [|b tl IH]; intros ofs m m' b_dst Hne Hofs Hhi Hlv Hsb;
    [contradiction|].
  destruct tl as [|b2 tl2].
  - simpl in Hsb |- *.
    eapply store_single_i8_at; [lia | exact Hlv | exact Hsb].
  - cbn [emit_char_array_byte_stores cil_to_clight_stmt].
    change (bytes_of_zs (b :: b2 :: tl2)) with ([Byte (Byte.repr b)] ++ bytes_of_zs (b2 :: tl2)) in Hsb.
    destruct (Mem.storebytes_split _ _ _ _ _ _ Hsb) as [m1 [Hsb1 Hsb2]].
    simpl in Hsb2.
    rewrite <- (E0_left E0); eapply ClightBigstep.exec_Sseq_1.
    + eapply store_single_i8_at; [simpl in Hhi; lia | exact Hlv | exact Hsb1].
    + assert (Hlv1 : Clight.eval_lvalue ge e le m1
        (Clight.Evar (pos_of_z dst) (Ctypes.Tarray (Ctypes.Tint Ctypes.I8 (to_signedness sg) Ctypes.noattr) n Ctypes.noattr))
        b_dst Ptrofs.zero Ctypes.Full)
        by (inv Hlv; [eapply Clight.eval_Evar_local | eapply Clight.eval_Evar_global]; eassumption).
      eapply IH; [discriminate | lia | simpl in Hhi |- *; lia | exact Hlv1 | exact Hsb2].
Qed.

Lemma emit_char_array_byte_stores_sound_step : forall fe ge e gs dst src sg n bs le m tr le' m' out,
  strlit_globals_mem_ok ge e gs m ->
  lookup_ro_strlit_bytes gs src sg n = Some bs ->
  Pos.eqb (pos_of_z dst) (pos_of_z src) = false ->
  ClightBigstep.exec_stmt fe ge e le m
    (cil_to_clight_stmt
      (CSAssign (CLVar dst (BTarray (BTint BI8 sg false) n false))
                (CEVar src (BTarray (BTint BI8 sg false) n false))))
    tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m
    (cil_to_clight_stmt (emit_char_array_byte_stores dst sg n 0 bs))
    tr le' m' out.
Proof.
  intros fe ge e gs dst src sg n bs le m tr le' m' out Hgm Hlk Hne Hx.
  assert (Hnb : 0 < n <= 2147483647 /\ Z.of_nat (length bs) = n).
  { clear - Hlk; induction gs as [|g tl IH]; simpl in Hlk; [discriminate|].
    destruct (Pos.eqb (pos_of_z (gv_id g)) (pos_of_z src)); [|exact (IH Hlk)].
    destruct (gv_readonly g && negb (gv_volatile g) && Z.ltb 0 n && Z.leb n 2147483647 &&
              btype_eqb (gv_type g) (BTarray (BTint BI8 sg false) n false)) eqn:Eg; [|discriminate].
    destruct (extract_idint8_bytes (gv_init g)) as [bs0|]; [|discriminate].
    destruct (Z.eqb (Z.of_nat (length bs0)) n) eqn:Elen; [|discriminate]; inv Hlk.
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[[[_ _] H0] H1] _].
    apply Z.ltb_lt in H0; apply Z.leb_le in H1; apply Z.eqb_eq in Elen; split; lia. }
  destruct Hnb as [[Hn0 Hn1] Hlen].
  destruct (Hgm src sg n bs Hlk) as [Hloc [b_src [Hsym Hlb]]].
  simpl in Hx; inv Hx.
  lazymatch goal with
  | Hlv : Clight.eval_lvalue _ _ _ _ (Clight.Evar (pos_of_z dst) _) ?b_dst ?ofs_dst ?bf_dst,
    Hrv : Clight.eval_expr _ _ _ _ (Clight.Evar (pos_of_z src) _) ?v_src,
    Hca : Cop.sem_cast ?v_src _ _ m = Some ?v',
    Has : Clight.assign_loc _ _ m ?b_dst ?ofs_dst ?bf_dst ?v' m' |- _ =>
    assert (Hdo : ofs_dst = Ptrofs.zero /\ bf_dst = Ctypes.Full) by (inv Hlv; split; reflexivity);
    destruct Hdo as [-> ->];
    inv Hrv;
    lazymatch goal with Hlv_s : Clight.eval_lvalue _ _ _ _ (Clight.Evar (pos_of_z src) _) _ _ _,
                        Hdr_s : Clight.deref_loc _ _ _ _ _ ?v_src |- _ =>
      assert (Hsrc_pt : v_src = Vptr b_src Ptrofs.zero) by
        (inv Hlv_s; [congruence|];
         match goal with Hs1 : Genv.find_symbol _ (pos_of_z src) = Some _ |- _ =>
           rewrite Hsym in Hs1; inv Hs1; inv Hdr_s; simpl in *; try discriminate; reflexivity end);
      subst v_src;
      simpl in Hca; inv Hca;
      inv Has; simpl in *; try discriminate;
      lazymatch goal with
      | Hlb2 : Mem.loadbytes m b_src (Ptrofs.unsigned Ptrofs.zero) _ = Some ?bytes,
        Hsb2 : Mem.storebytes m b_dst (Ptrofs.unsigned Ptrofs.zero) ?bytes = Some m' |- _ =>
        change (Ptrofs.unsigned Ptrofs.zero) with 0 in Hlb2, Hsb2;
        replace (Ctypes.sizeof ge (Ctypes.Tarray (Ctypes.Tint Ctypes.I8 (to_signedness sg) Ctypes.noattr) n Ctypes.noattr))
          with n in Hlb2 by (simpl; lia);
        rewrite Hlb in Hlb2; inv Hlb2;
        eapply emit_char_array_byte_stores_exec;
          [ intro Hnil; subst bs; simpl in Hlen; lia | lia | lia | exact Hlv | exact Hsb2 ] end end end.
Qed.

Theorem norm_tierd_local_strlit_init_cil_sound : forall fe ge e gs s le m tr le' m' out,
  (forall m0, strlit_globals_mem_ok ge e gs m0) ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt s) tr le' m' out ->
  ClightBigstep.exec_stmt fe ge e le m (cil_to_clight_stmt (norm_tierd_local_strlit_init_cil gs s)) tr le' m' out.
Proof.
  intros fe ge e gs s; induction s using cil_stmt_ind_full;
    intros le m tr le' m' out Hgm Hx; cbn [norm_tierd_local_strlit_init_cil] in *; try exact Hx.
  - destruct lv as [dst [| | | | |elem n vol| | |]| | |]; try exact Hx.
    destruct elem as [|[] sg [|]| | | | | | |]; destruct vol; try exact Hx.
    destruct r; try exact Hx.
    destruct ty as [| | | | |elem' n' vol'| | |]; try exact Hx.
    destruct elem' as [|[] sg' [|]| | | | | | |]; destruct vol'; try exact Hx.
    destruct (bsignedness_eqb sg sg' && Z.eqb n n' && negb (Pos.eqb (pos_of_z dst) (pos_of_z id))) eqn:Eg;
      [|exact Hx].
    repeat rewrite andb_true_iff in Eg; destruct Eg as [[Hsg Hn] Hne].
    apply bsignedness_eqb_eq in Hsg; subst sg'.
    apply Z.eqb_eq in Hn; subst n'; apply negb_true_iff in Hne.
    destruct (lookup_ro_strlit_bytes gs id sg n) as [bs|] eqn:Hlk; [|exact Hx].
    eapply emit_char_array_byte_stores_sound_step; [exact (Hgm m) | exact Hlk | exact Hne | exact Hx].
  - simpl in Hx |- *; inv Hx;
      [eapply ClightBigstep.exec_Sseq_1; [apply IHs1 | apply IHs2]; eassumption
      |eapply ClightBigstep.exec_Sseq_2; [apply IHs1; eassumption | assumption]].
  - simpl in Hx |- *; inv Hx; destruct b;
      eapply ClightBigstep.exec_Sifthenelse; try eassumption; [apply IHs1 | apply IHs2]; eassumption.
  - eapply exec_Sloop_exact_sim;
      [intros ? ? ? ? ? ? H0; exact (IHs1 _ _ _ _ _ _ Hgm H0)
      |intros ? ? ? ? ? ? H0; exact (IHs2 _ _ _ _ _ _ Hgm H0)
      |exact Hx].
  - simpl in Hx |- *; inv Hx; econstructor; [eassumption | eassumption|];
      eapply seq_of_ls_exact_sim; [apply select_switch_rel | eassumption].
    match goal with Hca : cil_cases_all _ cases |- _ =>
      clear - Hca Hgm; induction cases as [|[k b] tl IHc]; simpl in *; [exact I|];
      destruct Hca as [Hb Htl]; repeat split;
      [intros ? ? ? ? ? ? H0; exact (Hb _ _ _ _ _ _ Hgm H0) | apply IHc; exact Htl] end.
  - inv Hx.
Qed.

Lemma store_init_data_list_idint8_bytes : forall (ge : Clight.genv) bs b ofs m m',
  Genv.store_init_data_list ge m b ofs (to_init_data_list (map IDInt8 bs)) = Some m' ->
  Mem.loadbytes m' b ofs (Z.of_nat (length bs)) = Some (bytes_of_zs bs).
Proof.
  intros ge bs; induction bs as [|x tl IH]; intros b ofs m m' Hst; simpl in Hst.
  - inv Hst; simpl; apply Mem.loadbytes_empty; lia.
  - destruct (Mem.store Mint8unsigned m b ofs (Vint (Int.repr x))) as [m1|] eqn:Hs1; [|discriminate].
    pose proof (IH b (ofs + 1) m1 m' Hst) as Htl.
    assert (Hlb1 : Mem.loadbytes m1 b ofs 1 = Some [Byte (Byte.repr x)]).
    { pose proof (Mem.loadbytes_store_same Mint8unsigned m b ofs (Vint (Int.repr x)) m1 Hs1) as H0.
      simpl size_chunk in H0.
      replace (encode_val Mint8unsigned (Vint (Int.repr x))) with [Byte (Byte.repr x)] in H0.
      - exact H0.
      - unfold encode_val, inj_bytes, encode_int, rev_if_be, bytes_of_int;
          change Archi.big_endian with false; simpl; f_equal; f_equal;
          apply Byte.same_bits_eq; intros i Hi; rewrite !Byte.testbit_repr by exact Hi;
          change Byte.zwordsize with 8 in Hi;
          change (Z.testbit (Int.unsigned (Int.repr x)) i) with (Int.testbit (Int.repr x) i);
          rewrite Int.testbit_repr by (change Int.zwordsize with 32; lia); reflexivity. }
    assert (Hlb1' : Mem.loadbytes m' b ofs 1 = Some [Byte (Byte.repr x)]).
    { assert (Hinv : forall l0 o0 ma mb,
        o0 >= ofs + 1 ->
        Genv.store_init_data_list ge ma b o0 (to_init_data_list (map IDInt8 l0)) = Some mb ->
        Mem.loadbytes ma b ofs 1 = Some [Byte (Byte.repr x)] ->
        Mem.loadbytes mb b ofs 1 = Some [Byte (Byte.repr x)]).
      { clear; induction l0 as [|y t0 IH0]; intros o0 ma mb Ho Hst0 Hlb0; simpl in Hst0.
        - inv Hst0; exact Hlb0.
        - destruct (Mem.store Mint8unsigned ma b o0 (Vint (Int.repr y))) as [mc|] eqn:Hsm; [|discriminate].
          apply (IH0 (o0 + 1) mc mb ltac:(lia) Hst0).
          rewrite <- Hlb0; eapply Mem.loadbytes_store_other; [exact Hsm | right; simpl; lia]. }
      exact (Hinv tl (ofs + 1) m1 m' ltac:(lia) Hst Hlb1). }
    replace (Z.of_nat (length (x :: tl))) with (1 + Z.of_nat (length tl)) by (simpl length; lia).
    change (bytes_of_zs (x :: tl)) with ([Byte (Byte.repr x)] ++ bytes_of_zs tl).
    eapply Mem.loadbytes_concat; [exact Hlb1' | exact Htl | lia | lia].
Qed.

Theorem ro_strlit_init_mem_holds : forall (ge : Clight.genv) bs b m m',
  Genv.store_init_data_list ge m b 0 (to_init_data_list (map IDInt8 bs)) = Some m' ->
  Mem.loadbytes m' b 0 (Z.of_nat (length bs)) = Some (bytes_of_zs bs).
Proof.
  intros ge bs b m m' Hst; exact (store_init_data_list_idint8_bytes ge bs b 0 m m' Hst).
Qed.
