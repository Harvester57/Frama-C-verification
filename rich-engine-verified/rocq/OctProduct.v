(** * OctProduct: the octagon component of the reduced product.

    The relational component of [RichEngine_core] is an
    [OctagonsVerified] octagon over the integer temporaries of the
    current function.  The variable [Z.pos id] denotes the signed reading
    of the [Vint] / [Vlong] held by temporary [id] ([tenv]).  Memory
    writes never change a temporary, so they need no octagon
    invalidation.

    This file provides:
    - the transfer of [Sset] ([op_assign]): constants, copies and
      [y + c] / [y - c] on signed 32-bit integers (wrap-around checked by
      [OctTransfer.oct_assign_int_checked]);
    - the transfer of guards ([op_guard]): comparisons of two signed
      temporaries;
    - the two reductions of the product: [op_push] (interval of the
      value component into the octagon) and [op_pull] (interval inferred
      by the octagon into the value component);
    - the lattice wrappers ([op_join], [op_widen], [op_incl]).

    The discrete theorems of [OctagonsVerified] require integer-only
    octagons; this is checked dynamically ([int_only_b]) with a sound
    fallback, so that the only invariant carried by states is
    [OctTypes.wf_oct]. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Coqlib Maps Integers.
From compcert.common Require Import AST Values Memory Globalenvs.
From compcert.cfrontend Require Import Ctypes Cop Clight.
From IvalVerified Require IvalSpec IvalArith.
From OctagonsVerified Require OctTypes OctDiamond OctLattice OctTransfer.
From ModelVerified Require Import ModelTypes.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice CvalCompCertBridge.
From EngineVerified Require Import EngineTypes.
From EngineVerified Require EvalExprs TransferStmt.
From RichEngineVerified Require Import RichMemTypes.

Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation acv := CvalTypes.cval.
Local Abbreviation wfc := (CvalTypes.wf_cval engine_sc).
Local Abbreviation gcv := CvalTypes.gamma_cval.
Local Abbreviation gcc := (CvalCompCertBridge.gamma_cc_val engine_bm).
Local Abbreviation oct := OctTypes.oct_state.
Local Abbreviation wf_oct := OctTypes.wf_oct.

(** ========================================================================= *)
(** Section 1: Temporaries as octagon variables                               *)
(** ========================================================================= *)

Definition tenv1 (v : val) : Z :=
  match v with
  | Vint i => Int.signed i
  | Vlong l => Int64.signed l
  | _ => 0
  end.

Definition tenv (le : temp_env) (x : Z) : Z :=
  if 0 <? x then
    match le ! (Z.to_pos x) with
    | Some v => tenv1 v
    | None => 0
    end
  else 0.

Lemma tenv_pos : forall le x v, le ! x = Some v -> tenv le (Z.pos x) = tenv1 v.
Proof. intros le x v H. unfold tenv. cbn. rewrite H. reflexivity. Qed.

Lemma tenv_set : forall le x v y,
  tenv (PTree.set x v le) y = OctTransfer.env_update_Z (tenv le) (Z.pos x) (tenv1 v) y.
Proof.
  intros le x v y. unfold OctTransfer.env_update_Z, tenv.
  destruct (Z.eqb_spec y (Z.pos x)) as [E | E].
  - subst y. cbn. rewrite PTree.gss. reflexivity.
  - destruct (0 <? y) eqn:P; [|reflexivity].
    rewrite PTree.gso; [reflexivity|]. intro E'. apply E. rewrite <- E'.
    symmetry. apply Z2Pos.id. apply Z.ltb_lt. exact P.
Qed.

Definition goct (oc : oct) (le : temp_env) : Prop :=
  OctLattice.gamma_oct_int oc (tenv le).

Lemma gamma_oct_int_ext : forall st (e e' : Z -> Z),
  (forall v, e v = e' v) ->
  OctLattice.gamma_oct_int st e -> OctLattice.gamma_oct_int st e'.
Proof.
  intros st e e' H [A B]. split.
  - intros p d Hf. rewrite <- !H. exact (A p d Hf).
  - intros v ov Hf. pose proof (B v ov Hf) as G. destruct ov; [|exact G].
    rewrite <- H. exact G.
Qed.

Lemma goct_set : forall oc le x v,
  OctLattice.gamma_oct_int oc (OctTransfer.env_update_Z (tenv le) (Z.pos x) (tenv1 v)) ->
  goct oc (PTree.set x v le).
Proof.
  intros oc le x v G. unfold goct. eapply gamma_oct_int_ext; [|exact G].
  intros y. symmetry. apply tenv_set.
Qed.

Definition kind_int (k : OctTypes.var_kind) : bool :=
  match k with
  | OctTypes.VKInt => true
  | OctTypes.VKFloat => false
  end.

Definition int_only_b (st : oct) : bool :=
  forallb (fun e => kind_int (OctTypes.diamond_kind (OctTypes.oe_diamond e)))
    (OctTypes.oct_entries st) &&
  forallb (fun e => kind_int (OctTypes.ov_kind (OctTypes.ie_val e)))
    (OctTypes.itv_entries st).

Lemma int_only_b_sound : forall st,
  wf_oct st -> int_only_b st = true -> OctTypes.int_only_oct st.
Proof.
  intros st W H. unfold int_only_b in H. apply andb_prop in H. destruct H as [A B].
  rewrite forallb_forall in A, B. split.
  - intros p d Hf. apply (proj2 (OctTypes.oct_entries_In_iff st p d W)) in Hf.
    specialize (A _ Hf). cbn in A.
    destruct (OctTypes.diamond_kind d); [reflexivity | discriminate A].
  - intros v ov Hf. apply (proj2 (OctTypes.itv_entries_In_iff st v ov W)) in Hf.
    specialize (B _ Hf). cbn in B.
    destruct (OctTypes.ov_kind ov); [reflexivity | discriminate B].
Qed.

(** ========================================================================= *)
(** Section 2: Assignments                                                    *)
(** ========================================================================= *)

Definition op_forget (x : ident) (oc : oct) : oct :=
  OctTransfer.oct_assign_unknown (Z.pos x) oc.

Lemma op_forget_wf : forall x oc, wf_oct oc -> wf_oct (op_forget x oc).
Proof. intros x oc W. apply OctTransfer.oct_assign_unknown_wf. exact W. Qed.

Lemma op_forget_sound : forall x oc le v,
  wf_oct oc -> goct oc le -> goct (op_forget x oc) (PTree.set x v le).
Proof.
  intros x oc le v W G. apply goct_set.
  apply OctTransfer.oct_assign_unknown_sound_discrete; assumption.
Qed.

Definition op_const (x : ident) (z : Z) (oc : oct) : oct :=
  OctTransfer.oct_assign_const (Z.pos x) (OctTypes.OVInt (IvalSpec.inject_singleton z)) oc.

Lemma op_const_wf : forall x z oc, wf_oct oc -> wf_oct (op_const x z oc).
Proof.
  intros x z oc W. apply OctTransfer.oct_assign_const_wf; [exact W|].
  apply IvalSpec.inject_singleton_wf.
Qed.

Lemma op_const_sound : forall x oc le v,
  wf_oct oc -> goct oc le -> goct (op_const x (tenv1 v) oc) (PTree.set x v le).
Proof.
  intros x oc le v W G. apply goct_set.
  apply OctTransfer.oct_assign_const_sound_discrete; [exact W | exact G |].
  apply IvalSpec.inject_singleton_sound. reflexivity.
Qed.

Definition op_copy (x y : ident) (oc : oct) : oct :=
  if int_only_b oc then
    match OctTransfer.oct_assign_copy_offset true (Z.pos x) (Z.pos y) false
            (OctTypes.OVInt (IvalSpec.inject_singleton 0)) oc with
    | OctTypes.OVal st' => st'
    | OctTypes.OBot => op_forget x oc
    end
  else op_forget x oc.

Lemma op_copy_wf : forall x y oc, wf_oct oc -> wf_oct (op_copy x y oc).
Proof.
  intros x y oc W. unfold op_copy.
  destruct (int_only_b oc); [|apply op_forget_wf; exact W].
  destruct (OctTransfer.oct_assign_copy_offset true (Z.pos x) (Z.pos y) false _ oc)
    as [| st'] eqn:E; [apply op_forget_wf; exact W|].
  eapply OctTransfer.oct_assign_copy_offset_wf; [exact W | | exact E].
  apply IvalSpec.inject_singleton_wf.
Qed.

Lemma op_copy_sound : forall x y oc le v,
  wf_oct oc -> goct oc le -> le ! y = Some v ->
  goct (op_copy x y oc) (PTree.set x v le).
Proof.
  intros x y oc le v W G Hy. unfold op_copy.
  destruct (int_only_b oc) eqn:IO; [|apply op_forget_sound; assumption].
  apply (int_only_b_sound _ W) in IO.
  destruct (OctTransfer.oct_assign_copy_offset_sound_discrete true (Z.pos x) (Z.pos y)
              false (IvalSpec.inject_singleton 0) oc (tenv le) 0 W IO
              (IvalSpec.inject_singleton_wf 0) G
              (proj2 (IvalSpec.inject_singleton_sound 0 0) eq_refl)) as (st' & E & G').
  rewrite E. apply goct_set. cbn zeta in G'. cbn [negb] in G'.
  rewrite (tenv_pos _ _ _ Hy), Z.add_0_r in G'. exact G'.
Qed.

Definition op_lin (x y : ident) (c : Z) (oc : oct) : oct :=
  if c =? 0 then
    if Pos.eqb x y then oc else op_copy x y oc
  else if int_only_b oc then
    match OctTransfer.oct_assign_int_checked true 32 true (Z.pos x) (Z.pos y) false c oc with
    | OctTypes.OVal st' => st'
    | OctTypes.OBot => op_forget x oc
    end
  else op_forget x oc.

Lemma op_lin_wf : forall x y c oc, wf_oct oc -> wf_oct (op_lin x y c oc).
Proof.
  intros x y c oc W. unfold op_lin.
  destruct (c =? 0).
  - destruct (Pos.eqb x y); [exact W | apply op_copy_wf; exact W].
  - destruct (int_only_b oc); [|apply op_forget_wf; exact W].
    destruct (OctTransfer.oct_assign_int_checked true 32 true (Z.pos x) (Z.pos y) false c oc)
      as [| st'] eqn:E; [apply op_forget_wf; exact W|].
    eapply OctTransfer.oct_assign_int_checked_wf; [exact W | exact E].
Qed.

Lemma op_lin_sound : forall x y c oc le iy,
  wf_oct oc -> goct oc le -> le ! y = Some (Vint iy) ->
  goct (op_lin x y c oc) (PTree.set x (Vint (Int.repr (Int.signed iy + c))) le).
Proof.
  intros x y c oc le iy W G Hy. unfold op_lin.
  destruct (Z.eqb_spec c 0) as [-> | Hc].
  - rewrite Z.add_0_r, Int.repr_signed.
    destruct (Pos.eqb_spec x y) as [<- | Hxy].
    + unfold goct in *. eapply gamma_oct_int_ext; [|exact G].
      intros z. rewrite tenv_set. unfold OctTransfer.env_update_Z.
      destruct (Z.eqb_spec z (Z.pos x)) as [-> | Hne]; [|reflexivity].
      rewrite (tenv_pos _ _ _ Hy). reflexivity.
    + apply op_copy_sound; assumption.
  - destruct (int_only_b oc) eqn:IO; [|apply op_forget_sound; assumption].
    apply (int_only_b_sound _ W) in IO.
    destruct (OctTransfer.oct_assign_int_checked_sound_discrete true 32 true (Z.pos x)
                (Z.pos y) false c oc (tenv le) ltac:(lia) W IO G) as (st' & E & G').
    rewrite E. apply goct_set. cbn zeta in G'.
    rewrite (tenv_pos _ _ _ Hy) in G'. cbn [tenv1].
    rewrite CvalCompCertBridge.int_signed_repr_z_cast. exact G'.
Qed.

Inductive lin : Type :=
| LNone
| LConst (z : Z)
| LCopy (y : ident)
| LLin (y : ident) (c : Z).

Definition is_si (t : type) : bool :=
  match t with
  | Tint I32 Signed _ => true
  | _ => false
  end.

Definition lin_of (a : expr) : lin :=
  match a with
  | Econst_int i _ => LConst (Int.signed i)
  | Etempvar y _ => LCopy y
  | Ebinop Oadd (Etempvar y t1) (Econst_int c t2) _ =>
      if is_si t1 && is_si t2 then LLin y (Int.signed c) else LNone
  | Ebinop Osub (Etempvar y t1) (Econst_int c t2) _ =>
      if is_si t1 && is_si t2 then LLin y (- Int.signed c) else LNone
  | _ => LNone
  end.

Definition op_assign (x : ident) (a : expr) (oc : oct) : oct :=
  match lin_of a with
  | LNone => op_forget x oc
  | LConst z => op_const x z oc
  | LCopy y => op_copy x y oc
  | LLin y c => op_lin x y c oc
  end.

Theorem op_assign_wf : forall x a oc, wf_oct oc -> wf_oct (op_assign x a oc).
Proof.
  intros x a oc W. unfold op_assign.
  destruct (lin_of a); auto using op_forget_wf, op_const_wf, op_copy_wf, op_lin_wf.
Qed.

Lemma eval_tempvar_inv : forall ge e le m y t v,
  eval_expr ge e le m (Etempvar y t) v -> le ! y = Some v.
Proof.
  intros ge e le m y t v H. inversion H; subst; [assumption|].
  match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion L end.
Qed.

Lemma eval_constint_inv : forall ge e le m i t v,
  eval_expr ge e le m (Econst_int i t) v -> v = Vint i.
Proof.
  intros ge e le m i t v H. inversion H; subst; [reflexivity|].
  match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion L end.
Qed.

Lemma eval_binop_inv : forall ge e le m op a1 a2 t v,
  eval_expr ge e le m (Ebinop op a1 a2 t) v ->
  exists v1 v2, eval_expr ge e le m a1 v1 /\ eval_expr ge e le m a2 v2 /\
    sem_binary_operation (genv_cenv ge) op v1 (typeof a1) v2 (typeof a2) m = Some v.
Proof.
  intros ge e le m op a1 a2 t v H. inversion H; subst; [eauto|].
  match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inversion L end.
Qed.

Lemma is_si_inv : forall t, is_si t = true -> exists a, t = Tint I32 Signed a.
Proof.
  intros t H. destruct t as [| sz sg a | | | | | | |]; try discriminate H.
  destruct sz; try discriminate H. destruct sg; try discriminate H. eauto.
Qed.

Lemma sem_add_si : forall ce v1 t1 v2 t2 m v,
  is_si t1 = true -> is_si t2 = true ->
  sem_binary_operation ce Oadd v1 t1 v2 t2 m = Some v ->
  exists i1 i2, v1 = Vint i1 /\ v2 = Vint i2 /\ v = Vint (Int.add i1 i2).
Proof.
  intros ce v1 t1 v2 t2 m v H1 H2 H.
  destruct (is_si_inv _ H1) as [a1 ->]. destruct (is_si_inv _ H2) as [a2 ->].
  cbn in H. unfold sem_add, sem_binarith in H. cbn in H.
  destruct v1; try discriminate H; destruct v2; try discriminate H.
  cbn in H. injection H as <-. eauto.
Qed.

Lemma sem_sub_si : forall ce v1 t1 v2 t2 m v,
  is_si t1 = true -> is_si t2 = true ->
  sem_binary_operation ce Osub v1 t1 v2 t2 m = Some v ->
  exists i1 i2, v1 = Vint i1 /\ v2 = Vint i2 /\ v = Vint (Int.sub i1 i2).
Proof.
  intros ce v1 t1 v2 t2 m v H1 H2 H.
  destruct (is_si_inv _ H1) as [a1 ->]. destruct (is_si_inv _ H2) as [a2 ->].
  cbn in H. unfold sem_sub, sem_binarith in H. cbn in H.
  destruct v1; try discriminate H; destruct v2; try discriminate H.
  cbn in H. injection H as <-. eauto.
Qed.

Lemma sem_cmp_si : forall c v1 t1 v2 t2 m v,
  is_si t1 = true -> is_si t2 = true ->
  sem_cmp c v1 t1 v2 t2 m = Some v ->
  exists i1 i2, v1 = Vint i1 /\ v2 = Vint i2 /\ v = Val.of_bool (Int.cmp c i1 i2).
Proof.
  intros c v1 t1 v2 t2 m v H1 H2 H.
  destruct (is_si_inv _ H1) as [a1 ->]. destruct (is_si_inv _ H2) as [a2 ->].
  unfold sem_cmp, sem_binarith in H. cbn in H.
  destruct v1; try discriminate H; destruct v2; try discriminate H.
  cbn in H. injection H as <-. eauto.
Qed.

Theorem op_assign_sound : forall ge e le m a v x oc,
  wf_oct oc -> goct oc le -> eval_expr ge e le m a v ->
  goct (op_assign x a oc) (PTree.set x v le).
Proof.
  intros ge e le m a v x oc W G Ev. unfold op_assign.
  destruct (lin_of a) as [| z | y | y c] eqn:L.
  - apply op_forget_sound; assumption.
  - destruct a; try discriminate L.
    + cbn [lin_of] in L. injection L as <-.
      rewrite (eval_constint_inv _ _ _ _ _ _ _ Ev).
      change (Int.signed i) with (tenv1 (Vint i)). apply op_const_sound; assumption.
    + cbn [lin_of] in L. destruct b; try discriminate L;
        destruct a1; try discriminate L; destruct a2; try discriminate L;
        destruct (is_si t0 && is_si t1); discriminate L.
  - destruct a; try discriminate L.
    + cbn [lin_of] in L. injection L as <-.
      apply op_copy_sound; [exact W | exact G | eapply eval_tempvar_inv; eauto].
    + cbn [lin_of] in L. destruct b; try discriminate L;
        destruct a1; try discriminate L; destruct a2; try discriminate L;
        destruct (is_si t0 && is_si t1); discriminate L.
  - destruct a; try discriminate L. cbn [lin_of] in L.
    destruct (eval_binop_inv _ _ _ _ _ _ _ _ _ Ev) as (v1 & v2 & E1 & E2 & Hs).
    destruct b; try discriminate L;
      destruct a1; try discriminate L; destruct a2; try discriminate L;
      destruct (is_si t0 && is_si t1) eqn:S; try discriminate L;
      injection L as <- <-; apply andb_prop in S; destruct S as [S1 S2];
      cbn [typeof] in Hs;
      pose proof (eval_tempvar_inv _ _ _ _ _ _ _ E1) as Hy;
      pose proof (eval_constint_inv _ _ _ _ _ _ _ E2) as ->.
    + destruct (sem_add_si _ _ _ _ _ _ _ S1 S2 Hs) as (i1 & i2 & -> & Ei & ->).
      injection Ei as <-. rewrite Int.add_signed. apply op_lin_sound; assumption.
    + destruct (sem_sub_si _ _ _ _ _ _ _ S1 S2 Hs) as (i1 & i2 & -> & Ei & ->).
      injection Ei as <-. rewrite Int.sub_signed.
      replace (Int.signed i1 - Int.signed i0) with (Int.signed i1 + - Int.signed i0) by lia.
      apply op_lin_sound; assumption.
Qed.

(** ========================================================================= *)
(** Section 3: Guards                                                         *)
(** ========================================================================= *)

Definition rel_of (op : binary_operation) : option (OctTypes.oct_rel_op * comparison) :=
  match op with
  | Olt => Some (OctTypes.RLt, Clt)
  | Ole => Some (OctTypes.RLe, Cle)
  | Ogt => Some (OctTypes.RGt, Cgt)
  | Oge => Some (OctTypes.RGe, Cge)
  | Oeq => Some (OctTypes.REq, Ceq)
  | One => Some (OctTypes.RNe, Cne)
  | _ => None
  end.

Lemma rel_of_sem : forall ce op r c v1 t1 v2 t2 m,
  rel_of op = Some (r, c) ->
  sem_binary_operation ce op v1 t1 v2 t2 m = sem_cmp c v1 t1 v2 t2 m.
Proof.
  intros ce op r c v1 t1 v2 t2 m H. destruct op; try discriminate H;
    injection H as <- <-; reflexivity.
Qed.

Lemma signed_inj : forall i j, Int.signed i = Int.signed j -> i = j.
Proof.
  intros i j H. rewrite <- (Int.repr_signed i), <- (Int.repr_signed j), H. reflexivity.
Qed.

Lemma rel_of_cmp : forall op r c i1 i2,
  rel_of op = Some (r, c) ->
  OctTypes.eval_rel_op_Z
    (if Int.cmp c i1 i2 then r else OctTypes.invert_rel_op r)
    (Int.signed i1) (Int.signed i2).
Proof.
  intros op r c i1 i2 H.
  destruct op; try discriminate H; injection H as <- <-;
    cbn [Int.cmp]; unfold Int.lt.
  - pose proof (Int.eq_spec i1 i2) as S. destruct (Int.eq i1 i2); cbn.
    + congruence.
    + intro E. apply S. apply signed_inj. exact E.
  - pose proof (Int.eq_spec i1 i2) as S. destruct (Int.eq i1 i2); cbn.
    + congruence.
    + intro E. apply S. apply signed_inj. exact E.
  - destruct (zlt (Int.signed i1) (Int.signed i2)); cbn; lia.
  - destruct (zlt (Int.signed i2) (Int.signed i1)); cbn; lia.
  - destruct (zlt (Int.signed i2) (Int.signed i1)); cbn; lia.
  - destruct (zlt (Int.signed i1) (Int.signed i2)); cbn; lia.
Qed.

Lemma bool_val_of_bool : forall bb ty m b,
  bool_val (Val.of_bool bb) ty m = Some b -> b = bb.
Proof.
  intros bb ty m b H. unfold bool_val in H.
  assert (E1 : Int.eq Int.one Int.zero = false) by reflexivity.
  assert (E0 : Int.eq Int.zero Int.zero = true) by reflexivity.
  destruct (classify_bool ty); destruct bb; cbn in H; try discriminate H;
    try (rewrite E1 in H); try (rewrite E0 in H); cbn in H; congruence.
Qed.

Definition op_guard (b : bool) (a : expr) (oc : oct) : option oct :=
  match a with
  | Ebinop op (Etempvar x t1) (Etempvar y t2) _ =>
      match rel_of op with
      | Some (r, _) =>
          if is_si t1 && is_si t2 && int_only_b oc then
            match OctTransfer.oct_assume_cmp true (Z.pos x) (Z.pos y)
                    (if b then r else OctTypes.invert_rel_op r) oc with
            | OctTypes.OVal st' => Some st'
            | OctTypes.OBot => None
            end
          else Some oc
      | None => Some oc
      end
  | _ => Some oc
  end.

Theorem op_guard_sound : forall ge e le m a v b oc,
  wf_oct oc -> goct oc le -> eval_expr ge e le m a v ->
  bool_val v (typeof a) m = Some b ->
  exists oc', op_guard b a oc = Some oc' /\ wf_oct oc' /\ goct oc' le.
Proof.
  intros ge e le m a v b oc W G Ev Hb.
  assert (Id : exists oc', Some oc = Some oc' /\ wf_oct oc' /\ goct oc' le) by eauto.
  destruct a; try exact Id. destruct a1; try exact Id. destruct a2; try exact Id.
  cbn [op_guard]. destruct (rel_of b0) as [[r c]|] eqn:R; [|exact Id].
  destruct (is_si t0 && is_si t1 && int_only_b oc) eqn:S; [|exact Id].
  apply andb_prop in S. destruct S as [S IO]. apply andb_prop in S. destruct S as [S1 S2].
  apply (int_only_b_sound _ W) in IO.
  destruct (eval_binop_inv _ _ _ _ _ _ _ _ _ Ev) as (v1 & v2 & E1 & E2 & Hs).
  cbn [typeof] in Hs. rewrite (rel_of_sem _ _ _ _ _ _ _ _ _ R) in Hs.
  destruct (sem_cmp_si _ _ _ _ _ _ _ S1 S2 Hs) as (i1 & i2 & -> & -> & ->).
  apply bool_val_of_bool in Hb. subst b.
  pose proof (eval_tempvar_inv _ _ _ _ _ _ _ E1) as Hx.
  pose proof (eval_tempvar_inv _ _ _ _ _ _ _ E2) as Hy.
  pose proof (rel_of_cmp _ _ _ i1 i2 R) as Hr.
  destruct (OctTransfer.oct_assume_cmp_sound_discrete true (Z.pos i) (Z.pos i0)
              (if Int.cmp c i1 i2 then r else OctTypes.invert_rel_op r) oc (tenv le)
              W IO G) as (st' & E & G').
  { rewrite (tenv_pos _ _ _ Hx), (tenv_pos _ _ _ Hy). exact Hr. }
  rewrite E. exists st'. split; [reflexivity|]. split; [|exact G'].
  eapply OctTransfer.oct_assume_cmp_wf; [exact W | exact E].
Qed.

(** ========================================================================= *)
(** Section 4: Reductions between the value component and the octagon         *)
(** ========================================================================= *)

(** A value that is an integer set or interval with no pointer part. *)
Definition int1 (c : acv) : bool :=
  match c with
  | CvalTypes.CVMap [(k, CvalTypes.ISet _)] => k =? 0
  | CvalTypes.CVMap [(k, CvalTypes.ITop _)] => k =? 0
  | _ => false
  end.

Definition ord_ok (lo hi : option Z) : bool :=
  match lo, hi with
  | Some a, Some b => a <=? b
  | _, _ => true
  end.

Lemma ord_ok_sound : forall lo hi, ord_ok lo hi = true ->
  match lo, hi with Some a, Some b => a <= b | _, _ => True end.
Proof.
  intros [a|] [b|] H; try exact I. apply Z.leb_le. exact H.
Qed.

Lemma int1_tenv : forall c v,
  int1 c = true -> gcc true c v -> gcv c (CvalTypes.CCInt (tenv1 v)).
Proof.
  intros c v H G. destruct c as [bs o | m]; [discriminate H|].
  destruct m as [| [k iv] [| e r]]; [discriminate H | | destruct iv; discriminate H].
  assert (K : k = 0).
  { destruct iv; try discriminate H; apply Z.eqb_eq; exact H. }
  subst k. unfold CvalCompCertBridge.gamma_cc_val in G.
  destruct v; cbn [tenv1]; try contradiction; try exact G.
  - cbn in G |- *. destruct iv; try discriminate H; cbn in G |- *; tauto.
  - cbn in G |- *. destruct iv; try discriminate H; cbn in G |- *; tauto.
  - cbn [CvalTypes.gamma_cval] in G. destruct G as [_ G]. unfold engine_bm in G. cbn in G. contradiction.
Qed.

Lemma int1_rng : forall c v lo hi,
  int1 c = true -> gcc true c v ->
  IvalSpec.bound_le lo (tenv1 v) -> IvalSpec.bound_ge hi (tenv1 v) ->
  gcc true (EvalExprs.rng_cval lo hi) v.
Proof.
  intros c v lo hi H G A B. destruct c as [bs o | m]; [discriminate H|].
  destruct m as [| [k iv] [| e r]]; [discriminate H | | destruct iv; discriminate H].
  assert (K : k = 0).
  { destruct iv; try discriminate H; apply Z.eqb_eq; exact H. }
  subst k. unfold CvalCompCertBridge.gamma_cc_val in G |- *.
  destruct v; cbn [tenv1] in A, B; try contradiction.
  - apply EvalExprs.rng_cval_g; assumption.
  - apply EvalExprs.rng_cval_g; assumption.
  - change (CvalTypes.gamma_ival iv (CvalTypes.CSFloat64 (Binary.B2BSN 53 1024 f))) in G.
    change (CvalTypes.gamma_ival (CvalTypes.ITop (IvalSpec.inject_range lo hi))
              (CvalTypes.CSFloat64 (Binary.B2BSN 53 1024 f))).
    cbn [CvalTypes.gamma_ival].
    split; [apply IvalSpec.inject_range_sound; split; assumption|].
    destruct iv; try discriminate H; cbn [CvalTypes.gamma_ival] in G; tauto.
  - change (CvalTypes.gamma_ival iv (CvalTypes.CSFloat32 (Binary.B2BSN 24 128 f))) in G.
    change (CvalTypes.gamma_ival (CvalTypes.ITop (IvalSpec.inject_range lo hi))
              (CvalTypes.CSFloat32 (Binary.B2BSN 24 128 f))).
    cbn [CvalTypes.gamma_ival].
    split; [apply IvalSpec.inject_range_sound; split; assumption|].
    destruct iv; try discriminate H; cbn [CvalTypes.gamma_ival] in G; tauto.
  - cbn [CvalTypes.gamma_cval] in G. destruct G as [_ G]. unfold engine_bm in G. cbn in G. contradiction.
Qed.

(** Interval of the value component pushed into the octagon. *)
Definition op_push (x : ident) (tm : temp_map) (oc : oct) : oct :=
  match am_find (Z.pos x) tm with
  | Some tv =>
      if tv_signed tv && int1 (tv_val tv) && int_only_b oc then
        match EvalExprs.cv_bounds (tv_val tv) with
        | Some (lo, hi) =>
            if ord_ok lo hi then
              match OctLattice.oct_narrow_interval (Z.pos x)
                      (OctTypes.OVInt (IvalSpec.inject_range lo hi)) oc with
              | OctTypes.OVal st' => st'
              | OctTypes.OBot => oc
              end
            else oc
        | None => oc
        end
      else oc
  | None => oc
  end.

Theorem op_push_wf : forall x tm oc, wf_oct oc -> wf_oct (op_push x tm oc).
Proof.
  intros x tm oc W. unfold op_push.
  destruct (am_find (Z.pos x) tm) as [tv|]; [|exact W].
  destruct (tv_signed tv && int1 (tv_val tv) && int_only_b oc); [|exact W].
  destruct (EvalExprs.cv_bounds (tv_val tv)) as [[lo hi]|]; [|exact W].
  destruct (ord_ok lo hi) eqn:O; [|exact W].
  destruct (OctLattice.oct_narrow_interval (Z.pos x) _ oc) as [| st'] eqn:E; [exact W|].
  eapply OctLattice.oct_narrow_interval_wf; [exact W | | exact E].
  apply IvalSpec.inject_range_wf. apply ord_ok_sound. exact O.
Qed.

Theorem op_push_sound : forall x tm oc le v,
  wf_oct oc -> gamma_temps tm le -> goct oc le -> le ! x = Some v ->
  goct (op_push x tm oc) le.
Proof.
  intros x tm oc le v W Gt G Hx. unfold op_push.
  destruct (am_find (Z.pos x) tm) as [tv|] eqn:F; [|exact G].
  destruct (tv_signed tv && int1 (tv_val tv) && int_only_b oc) eqn:S; [|exact G].
  apply andb_prop in S. destruct S as [S IO]. apply andb_prop in S. destruct S as [Sg I1].
  apply (int_only_b_sound _ W) in IO.
  destruct (EvalExprs.cv_bounds (tv_val tv)) as [[lo hi]|] eqn:B; [|exact G].
  destruct (ord_ok lo hi) eqn:O; [|exact G].
  pose proof (Gt x tv v F Hx) as Gv. unfold gamma_tval in Gv. rewrite Sg in Gv.
  pose proof (int1_tenv _ _ I1 Gv) as Gz.
  destruct (EvalExprs.cv_bounds_sound _ _ _ _ B Gz) as [A1 A2].
  destruct (OctTransfer.oct_narrow_interval_sound_discrete (Z.pos x)
              (IvalSpec.inject_range lo hi) oc (tenv le) W IO) as (st' & E & G').
  - apply IvalSpec.inject_range_wf. apply ord_ok_sound. exact O.
  - exact G.
  - apply IvalSpec.inject_range_sound. rewrite (tenv_pos _ _ _ Hx). split; assumption.
  - rewrite E. exact G'.
Qed.

(** Interval inferred by the octagon pulled into the value component. *)
Definition op_pull (x : ident) (oc : oct) (tm : temp_map) : temp_map :=
  match am_find (Z.pos x) tm with
  | Some tv =>
      if tv_signed tv && int1 (tv_val tv) && int_only_b oc then
        match OctTransfer.oct_infer_var_interval (Z.pos x) OctTypes.VKInt oc with
        | OctTypes.OVInt t =>
            if ord_ok (IvalSpec.min t) (IvalSpec.max t) then
              TransferStmt.ts_bind_temp true x
                (mk_tval true
                   (CvalLattice.cv_narrow (tv_val tv)
                      (EvalExprs.rng_cval (IvalSpec.min t) (IvalSpec.max t)))) tm
            else tm
        | OctTypes.OVFloat _ => tm
        end
      else tm
  | None => tm
  end.

Theorem op_pull_wf : forall x oc tm, wf_temps tm -> wf_temps (op_pull x oc tm).
Proof.
  intros x oc tm W. unfold op_pull.
  destruct (am_find (Z.pos x) tm) as [tv|] eqn:F; [|exact W].
  destruct (tv_signed tv && int1 (tv_val tv) && int_only_b oc); [|exact W].
  destruct (OctTransfer.oct_infer_var_interval (Z.pos x) OctTypes.VKInt oc) as [t | f];
    [|exact W].
  destruct (ord_ok (IvalSpec.min t) (IvalSpec.max t)) eqn:O; [|exact W].
  apply TransferStmt.ts_bind_temp_wf; [exact W|]. unfold wf_tval. cbn [tv_val].
  apply CvalLattice.cv_narrow_wf.
  - apply EvalExprs.sc_ge0.
  - exact (proj2 (TransferStmt.wf_temps_find _ _ _ W F)).
  - apply EvalExprs.rng_cval_wf. apply ord_ok_sound. exact O.
Qed.

Theorem op_pull_sound : forall x oc tm le,
  wf_oct oc -> wf_temps tm -> gamma_temps tm le -> goct oc le ->
  gamma_temps (op_pull x oc tm) le.
Proof.
  intros x oc tm le W Wt Gt G. unfold op_pull.
  destruct (am_find (Z.pos x) tm) as [tv|] eqn:F; [|exact Gt].
  destruct (tv_signed tv && int1 (tv_val tv) && int_only_b oc) eqn:S; [|exact Gt].
  apply andb_prop in S. destruct S as [S IO]. apply andb_prop in S. destruct S as [Sg I1].
  apply (int_only_b_sound _ W) in IO.
  destruct (OctTransfer.oct_infer_var_interval_sound_discrete (Z.pos x) oc (tenv le)
              W IO G) as (t & E & Gz).
  rewrite E. destruct (ord_ok (IvalSpec.min t) (IvalSpec.max t)) eqn:O; [|exact Gt].
  unfold TransferStmt.ts_bind_temp. intros id tv0 v0 Hf Hl.
  rewrite am_find_add in Hf by exact (proj1 Wt).
  destruct (Z.eqb_spec (Z.pos x) (Z.pos id)) as [Ex | Ex]; [|exact (Gt id tv0 v0 Hf Hl)].
  injection Ex as <-. injection Hf as <-. unfold gamma_tval. cbn [tv_signed tv_val].
  pose proof (Gt x tv v0 F Hl) as Gv. unfold gamma_tval in Gv. rewrite Sg in Gv.
  rewrite (tenv_pos _ _ _ Hl) in Gz. destruct Gz as (A1 & A2 & _).
  apply gcc_narrow.
  - exact (proj2 (TransferStmt.wf_temps_find _ _ _ Wt F)).
  - apply EvalExprs.rng_cval_wf. apply ord_ok_sound. exact O.
  - exact Gv.
  - eapply int1_rng; eauto.
Qed.

(** ========================================================================= *)
(** Section 5: Relational evaluation of [x + y] and [x - y]                   *)
(** ========================================================================= *)

Definition itv_to_si_cval (t : IvalSpec.itv) : option acv :=
  let t' := IvalArith.cast 32 true t in
  if ord_ok (IvalSpec.min t') (IvalSpec.max t') then
    Some (EvalExprs.rng_cval (IvalSpec.min t') (IvalSpec.max t'))
  else None.

Lemma itv_to_si_cval_wf : forall t c, itv_to_si_cval t = Some c -> wfc c.
Proof.
  intros t c H. unfold itv_to_si_cval in H.
  destruct (ord_ok (IvalSpec.min (IvalArith.cast 32 true t))
              (IvalSpec.max (IvalArith.cast 32 true t))) eqn:O; [|discriminate H].
  injection H as <-. apply EvalExprs.rng_cval_wf. apply ord_ok_sound. exact O.
Qed.

Lemma itv_to_si_cval_sound : forall t z c,
  IvalSpec.wf t -> IvalSpec.gamma t z -> itv_to_si_cval t = Some c ->
  gcc true c (Vint (Int.repr z)).
Proof.
  intros t z c Wt G H. unfold itv_to_si_cval in H.
  destruct (ord_ok (IvalSpec.min (IvalArith.cast 32 true t))
              (IvalSpec.max (IvalArith.cast 32 true t))) eqn:O; [|discriminate H].
  injection H as <-.
  pose proof (IvalArith.cast_sound 32 true t ltac:(lia) Wt z G) as (A1 & A2 & _).
  unfold CvalCompCertBridge.gamma_cc_val.
  rewrite CvalCompCertBridge.int_signed_repr_z_cast.
  apply EvalExprs.rng_cval_g; assumption.
Qed.

Definition op_eval_add (x y : ident) (oc : oct) : option acv :=
  if int_only_b oc then
    match OctTransfer.oct_eval_add (Z.pos x) (Z.pos y) OctTypes.VKInt oc with
    | OctTypes.OVInt t => itv_to_si_cval t
    | OctTypes.OVFloat _ => None
    end
  else None.

Definition op_eval_sub (x y : ident) (oc : oct) : option acv :=
  if int_only_b oc then
    match OctTransfer.oct_eval_sub (Z.pos x) (Z.pos y) OctTypes.VKInt oc with
    | OctTypes.OVInt t => itv_to_si_cval t
    | OctTypes.OVFloat _ => None
    end
  else None.

Theorem op_eval_add_wf : forall x y oc c,
  wf_oct oc -> op_eval_add x y oc = Some c -> wfc c.
Proof.
  intros x y oc c W H. unfold op_eval_add in H.
  destruct (int_only_b oc); [|discriminate H].
  destruct (OctTransfer.oct_eval_add (Z.pos x) (Z.pos y) OctTypes.VKInt oc) as [t | f];
    [eapply itv_to_si_cval_wf; exact H | discriminate H].
Qed.

Theorem op_eval_sub_wf : forall x y oc c,
  wf_oct oc -> op_eval_sub x y oc = Some c -> wfc c.
Proof.
  intros x y oc c W H. unfold op_eval_sub in H.
  destruct (int_only_b oc); [|discriminate H].
  destruct (OctTransfer.oct_eval_sub (Z.pos x) (Z.pos y) OctTypes.VKInt oc) as [t | f];
    [eapply itv_to_si_cval_wf; exact H | discriminate H].
Qed.

Theorem op_eval_add_sound : forall x y oc le i1 i2 c,
  wf_oct oc -> goct oc le ->
  le ! x = Some (Vint i1) -> le ! y = Some (Vint i2) ->
  op_eval_add x y oc = Some c ->
  gcc true c (Vint (Int.add i1 i2)).
Proof.
  intros x y oc le i1 i2 c W G Hx Hy H. unfold op_eval_add in H.
  destruct (int_only_b oc) eqn:IO; [|discriminate H].
  apply (int_only_b_sound _ W) in IO.
  destruct (OctTransfer.oct_eval_add_sound_discrete (Z.pos x) (Z.pos y) oc (tenv le) W IO G)
    as (t & E & Gt).
  pose proof (proj1 (OctTransfer.oct_eval_add_wf (Z.pos x) (Z.pos y) OctTypes.VKInt oc W)) as Wt.
  rewrite E in H, Wt. cbn [OctTypes.wf_oct_val] in Wt.
  rewrite (tenv_pos _ _ _ Hx), (tenv_pos _ _ _ Hy) in Gt. cbn [tenv1] in Gt.
  rewrite Int.add_signed. eapply itv_to_si_cval_sound; eassumption.
Qed.

Theorem op_eval_sub_sound : forall x y oc le i1 i2 c,
  wf_oct oc -> goct oc le ->
  le ! x = Some (Vint i1) -> le ! y = Some (Vint i2) ->
  op_eval_sub x y oc = Some c ->
  gcc true c (Vint (Int.sub i1 i2)).
Proof.
  intros x y oc le i1 i2 c W G Hx Hy H. unfold op_eval_sub in H.
  destruct (int_only_b oc) eqn:IO; [|discriminate H].
  apply (int_only_b_sound _ W) in IO.
  destruct (OctTransfer.oct_eval_sub_sound_discrete (Z.pos x) (Z.pos y) oc (tenv le) W IO G)
    as (t & E & Gt).
  pose proof (proj1 (OctTransfer.oct_eval_sub_wf (Z.pos x) (Z.pos y) OctTypes.VKInt oc W)) as Wt.
  rewrite E in H, Wt. cbn [OctTypes.wf_oct_val] in Wt.
  rewrite (tenv_pos _ _ _ Hx), (tenv_pos _ _ _ Hy) in Gt. cbn [tenv1] in Gt.
  rewrite Int.sub_signed. eapply itv_to_si_cval_sound; eassumption.
Qed.

(** ========================================================================= *)
(** Section 6: Lattice                                                        *)
(** ========================================================================= *)

Definition op_join (a b : oct) : oct := OctLattice.oct_join true a b.

(** Widening passes [infer_itvs = false] so that pairs absent from one
    side are dropped rather than re-synthesized from intervals, ensuring
    ascending-chain termination under [op_incl]. *)
Definition op_widen (hints : list Z) (a b : oct) : oct := OctLattice.oct_widen false hints a b.

Definition op_narrow (a b : oct) : option oct :=
  match OctLattice.oct_narrow a b with
  | OctTypes.OVal st' => Some st'
  | OctTypes.OBot => None
  end.

Definition op_incl (a b : oct) : bool := OctLattice.oct_is_included a b.

Lemma op_join_wf : forall a b, wf_oct a -> wf_oct b -> wf_oct (op_join a b).
Proof. intros a b. apply OctLattice.oct_join_wf. Qed.

Lemma op_widen_wf : forall h a b, wf_oct a -> wf_oct b -> wf_oct (op_widen h a b).
Proof. intros h a b. apply OctLattice.oct_widen_wf. Qed.

Theorem op_narrow_wf : forall a b c,
  wf_oct a -> wf_oct b -> op_narrow a b = Some c -> wf_oct c.
Proof.
  intros a b c Wa Wb H. unfold op_narrow in H.
  destruct (OctLattice.oct_narrow a b) as [| st'] eqn:E; [discriminate H|].
  injection H as <-. exact (OctLattice.oct_narrow_wf a b st' Wa Wb E).
Qed.

Theorem op_join_sound : forall a b le,
  wf_oct a -> wf_oct b -> goct a le \/ goct b le -> goct (op_join a b) le.
Proof.
  intros a b le Wa Wb H. unfold goct, op_join. apply OctLattice.gamma_oct_int_iff.
  apply OctLattice.oct_join_sound; [exact Wa | exact Wb |].
  destruct H as [H | H]; [left | right]; apply OctLattice.gamma_oct_int_iff; exact H.
Qed.

Theorem op_widen_sound : forall h a b le,
  wf_oct a -> wf_oct b -> goct a le \/ goct b le -> goct (op_widen h a b) le.
Proof.
  intros h a b le Wa Wb H. unfold goct, op_widen. apply OctLattice.gamma_oct_int_iff.
  apply OctLattice.oct_widen_sound; [exact Wa | exact Wb |].
  destruct H as [H | H]; [left | right]; apply OctLattice.gamma_oct_int_iff; exact H.
Qed.

Theorem op_narrow_sound : forall a b le,
  wf_oct a -> wf_oct b -> goct a le -> goct b le ->
  exists c, op_narrow a b = Some c /\ goct c le.
Proof.
  intros a b le Wa Wb Ga Gb. unfold op_narrow, goct in *.
  destruct (OctLattice.oct_narrow_sound a b Wa Wb (fun v => OctTypes.CVInt (tenv le v)))
    as (st' & E & G').
  - apply OctLattice.gamma_oct_int_iff. exact Ga.
  - apply OctLattice.gamma_oct_int_iff. exact Gb.
  - rewrite E. exists st'. split; [reflexivity|].
    apply OctLattice.gamma_oct_int_iff. exact G'.
Qed.

Theorem op_incl_sound : forall a b le,
  wf_oct a -> wf_oct b -> op_incl a b = true -> goct a le -> goct b le.
Proof.
  intros a b le Wa Wb H G. unfold goct. apply OctLattice.gamma_oct_int_iff.
  eapply OctLattice.oct_is_included_sound; [exact Wa | exact Wb | exact H |].
  apply OctLattice.gamma_oct_int_iff. exact G.
Qed.

Lemma goct_top : forall le, goct OctLattice.oct_top le.
Proof. intros le. apply OctLattice.oct_top_sound_discrete. Qed.
