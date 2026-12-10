(** * SignCexp: verified sign-value dispatch, empty-state shortcuts, valuation
    folding, and call/recursion transfer orchestration for [InoutSign_core].

    Moves the remaining unop/constant dispatch, [bind_loc] / [assume_valuation]
    / [assign] / [start_call] / [finalize_call] (including reverted-direction
    recursion substitution and collision fallback to [sm_top]) out of
    [verified_sign.ml] into machine-checked Rocq (100% closed under the global
    context). *)

From Stdlib Require Import ZArith List Bool Lia.
From HptmapVerified Require Import HptTree HptSet.
From InoutSignVerified Require Import SignValue SimpleMemory.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Value encoding, constant & unary-op dispatch                   *)
(** ========================================================================= *)

(** Canonical 3-bit code [0..7] for [sign] (consistent with [sign_eqb]). *)
Definition sc_sign_code (a : sign) : nat :=
  ((if s_pos a then 4 else 0) +
   (if s_zero a then 2 else 0) +
   (if s_neg a then 1 else 0))%nat.

Definition sc_sign_cmp (a b : sign) : comparison :=
  Nat.compare (sc_sign_code a) (sc_sign_code b).

Theorem sc_sign_code_bound : forall a, (sc_sign_code a < 8)%nat.
Proof. intros [[|] [|] [|]]; unfold sc_sign_code; simpl; lia. Qed.

Theorem sc_sign_code_inj : forall a b, sc_sign_code a = sc_sign_code b -> a = b.
Proof.
  intros [[|] [|] [|]] [[|] [|] [|]] H; unfold sc_sign_code in H; simpl in H; try reflexivity; discriminate.
Qed.

Theorem sc_sign_cmp_refl : forall a, sc_sign_cmp a a = Eq.
Proof. intro a. unfold sc_sign_cmp. apply Nat.compare_refl. Qed.

Theorem sc_sign_cmp_eq : forall a b, sc_sign_cmp a b = Eq <-> a = b.
Proof.
  intros a b. unfold sc_sign_cmp. rewrite Nat.compare_eq_iff.
  split; [apply sc_sign_code_inj | intros ->; reflexivity].
Qed.

(** Constant evaluation: [Some i] yields [inject_int i], [None] yields [s_top]. *)
Definition sc_constant (oi : option Z) : sign :=
  match oi with
  | Some i => inject_int i
  | None => s_top
  end.

Theorem sc_constant_sound : forall oi z,
  (forall i, oi = Some i -> z = i) -> gamma (sc_constant oi) z.
Proof.
  intros [i |] z H; simpl.
  - rewrite (H i eq_refl). apply inject_int_sound.
  - apply gamma_top.
Qed.

(** Total unary-operator dispatch over [SignValue.unop]. *)
Definition sc_forward_unop (ty : option irange) (op : unop) (v : sign) : sign :=
  match op with
  | UNeg => neg_unop v
  | UBNot => bitwise_not ty v
  | ULNot => logical_not v
  end.

Theorem sc_forward_unop_neg_sound : forall ty v z,
  gamma v z -> gamma (sc_forward_unop ty UNeg v) (- z).
Proof. intros ty v z. exact (neg_unop_sound v z). Qed.

Theorem sc_forward_unop_lnot_sound : forall ty v z,
  gamma v z -> gamma (sc_forward_unop ty ULNot v) (if z =? 0 then 1 else 0).
Proof. intros ty v z. exact (logical_not_sound v z). Qed.

Theorem sc_forward_unop_bnot_signed_sound : forall r v z,
  ir_signed r = true -> gamma v z ->
  gamma (sc_forward_unop (Some r) UBNot v) (Z.lnot z).
Proof.
  intros r v z Hs Hg. simpl. unfold bitwise_not. rewrite Hs.
  apply bitwise_not_signed_sound. exact Hg.
Qed.

(** ========================================================================= *)
(** Section 2: Simple_memory transfer orchestration with empty-state fastpath *)
(** ========================================================================= *)

(** One binding entry from an Eva valuation or formal call argument:
    [(env, sloc, typ_id, value_or_bottom)]. *)
Record sc_loc_entry : Type := mk_sc_loc_entry {
  sc_le_env : env;
  sc_le_loc : sloc;
  sc_le_typ : Z;
  sc_le_val : option sign;
}.

Definition sc_is_empty (st : state sign) : bool :=
  match st with
  | Empty => true
  | _ => false
  end.

Definition sc_find_hc (e : env) (l : sloc) (typ : Z) (st : state sign) : sign :=
  match st with
  | Empty => s_top
  | _ => sm_find_loc sign_vops e l typ st
  end.

Theorem sc_find_hc_sound : forall e l typ st cm b0 o0 x,
  gamma_sm gamma st cm ->
  loc_contains l b0 o0 ->
  read_rel e b0 o0 (sl_size l) typ x cm ->
  gamma (sc_find_hc e l typ st) x.
Proof.
  intros e l typ st cm b0 o0 x Hg Hl Hr. unfold sc_find_hc.
  destruct st; [apply gamma_top | ..];
  exact (sm_find_loc_sound sign sign_vops gamma sign_vsound e l typ _ cm b0 o0 x Hg Hl Hr).
Qed.

(** Bind a location to [Some v] (or invalidate on [None] = [`Bottom]),
    preserving the [Empty && s_top] fast path. *)
Definition sc_bind_loc_hc (intern : state sign -> state sign)
    (e : env) (l : sloc) (typ : Z) (ov : option sign) (st : state sign) : state sign :=
  match ov with
  | Some v =>
      match st with
      | Empty =>
          if sign_eqb v s_top then Empty
          else sm_add_hc intern sign_vops e l typ v Empty
      | _ => sm_add_hc intern sign_vops e l typ v st
      end
  | None =>
      match st with
      | Empty => Empty
      | _ => sm_remove_loc_fixed_hc intern l st
      end
  end.

Theorem sc_bind_loc_hc_wf : forall intern e l typ ov st,
  intern_ok intern -> wf_state st ->
  wf_state (sc_bind_loc_hc intern e l typ ov st).
Proof.
  intros intern e l typ [v |] st Hint Hw; simpl.
  - destruct st;
      [destruct (sign_eqb v s_top); [apply sm_top_wf | apply sm_add_hc_wf; assumption]
      | apply sm_add_hc_wf; assumption
      | apply sm_add_hc_wf; assumption].
  - destruct st; [apply sm_top_wf | apply sm_remove_loc_fixed_hc_wf; assumption | apply sm_remove_loc_fixed_hc_wf; assumption].
Qed.

Theorem sc_bind_loc_hc_value_sound : forall intern e l typ v st cm cm' b0 o0 x,
  intern_ok intern -> wf_state st -> gamma_sm gamma st cm ->
  loc_contains l b0 o0 -> gamma v x ->
  write_rel e b0 o0 (sl_size l) typ x cm cm' ->
  gamma_sm gamma (sc_bind_loc_hc intern e l typ (Some v) st) cm'.
Proof.
  intros intern e l typ v st cm cm' b0 o0 x Hint Hw Hg Hl Gv Hwr. simpl.
  destruct st;
    [destruct (sign_eqb v s_top); [apply gamma_sm_top |
       apply (sm_add_hc_sound sign intern sign_vops gamma sign_vsound e l typ v Empty cm cm' b0 o0 x); assumption]
    | apply (sm_add_hc_sound sign intern sign_vops gamma sign_vsound e l typ v _ cm cm' b0 o0 x); assumption
    | apply (sm_add_hc_sound sign intern sign_vops gamma sign_vsound e l typ v _ cm cm' b0 o0 x); assumption].
Qed.

Theorem sc_bind_loc_hc_bottom_sound : forall intern e l typ st cm cm',
  intern_ok intern -> wf_state st -> gamma_sm gamma st cm ->
  (forall b, ~ In b (loc_bases l) -> cm' b = cm b) ->
  gamma_sm gamma (sc_bind_loc_hc intern e l typ None st) cm'.
Proof.
  intros intern e l typ st cm cm' Hint Hw Hg Hfr. simpl.
  destruct st; [apply gamma_sm_top | ..];
  exact (sm_remove_loc_fixed_hc_sound sign intern gamma l _ cm cm' Hint Hw Hg Hfr).
Qed.

(** Fold valuation bindings into the memory state. *)
Fixpoint sc_bind_entries_hc (intern : state sign -> state sign)
    (ents : list sc_loc_entry) (st : state sign) : state sign :=
  match ents with
  | [] => st
  | ent :: rest =>
      sc_bind_entries_hc intern rest
        (sc_bind_loc_hc intern (sc_le_env ent) (sc_le_loc ent) (sc_le_typ ent)
           (sc_le_val ent) st)
  end.

Theorem sc_bind_entries_hc_wf : forall intern ents st,
  intern_ok intern -> wf_state st ->
  wf_state (sc_bind_entries_hc intern ents st).
Proof.
  intros intern ents. induction ents as [| ent rest IH]; intros st Hint Hw; simpl; [exact Hw |].
  apply IH; [exact Hint | apply sc_bind_loc_hc_wf; assumption].
Qed.

(** Complete [D.assign] orchestration: fold valuation entries, then bind the
    assigned left-value. *)
Definition sc_assign_hc (intern : state sign -> state sign)
    (val_ents : list sc_loc_entry) (e : env) (l : sloc) (typ : Z)
    (ov : option sign) (st : state sign) : state sign :=
  let st1 := sc_bind_entries_hc intern val_ents st in
  sc_bind_loc_hc intern e l typ ov st1.

Theorem sc_assign_hc_wf : forall intern ents e l typ ov st,
  intern_ok intern -> wf_state st ->
  wf_state (sc_assign_hc intern ents e l typ ov st).
Proof.
  intros intern ents e l typ ov st Hint Hw. unfold sc_assign_hc.
  apply sc_bind_loc_hc_wf; [exact Hint | apply sc_bind_entries_hc_wf; assumption].
Qed.

(** Complete [D.start_call] orchestration: apply optional recursion withdrawal
    + substitution (falling back to [sm_top] with collision flag [true] on
    collision), then bind all formal arguments. *)
Definition sc_start_call_hc (intern : state sign -> state sign)
    (rec : option (list Z * list (Z * Z)))
    (args : list sc_loc_entry) (st : state sign) : state sign * bool :=
  let '(st1, collided) :=
    match rec, st with
    | None, _ => (st, false)
    | Some _, Empty => (Empty, false)
    | Some (withdrawal, sub), _ =>
        match sm_start_recursive_call_hc intern withdrawal sub st with
        | Some s => (s, false)
        | None => (sm_top, true)
        end
    end
  in
  (sc_bind_entries_hc intern args st1, collided).

Theorem sc_start_call_hc_wf : forall intern rec args st,
  intern_ok intern -> wf_state st ->
  wf_state (fst (sc_start_call_hc intern rec args st)).
Proof.
  intros intern rec args st Hint Hw. unfold sc_start_call_hc.
  destruct rec as [[w sub] |]; [| simpl; apply sc_bind_entries_hc_wf; assumption].
  destruct st; [simpl; apply sc_bind_entries_hc_wf; [exact Hint | apply sm_top_wf] | ..];
  (destruct (sm_start_recursive_call_hc intern w sub _) as [s' |] eqn:Es; simpl;
   [apply sc_bind_entries_hc_wf; [exact Hint | eapply sm_start_recursive_call_hc_wf; eassumption]
   | apply sc_bind_entries_hc_wf; [exact Hint | apply sm_top_wf]]).
Qed.

(** Complete [D.finalize_call] orchestration: reverts Eva's [copy -> original]
    substitution into [original -> copy] inside Rocq, calls
    [sm_finalize_recursive_call_shape_hc], and signals collision via the
    returned boolean flag (falling back to [sm_top]). *)
Definition sc_finalize_call_hc (intern : state sign -> state sign)
    (fast_eq : state sign -> state sign -> bool)
    (rec : option (pset * list (Z * Z)))
    (pre post : state sign) : state sign * bool :=
  match rec with
  | None => (post, false)
  | Some (withdrawal, rev_sub) =>
      let start_sub := map (fun p => (snd p, fst p)) rev_sub in
      match sm_finalize_recursive_call_shape_hc intern fast_eq withdrawal start_sub pre post with
      | Some s => (s, false)
      | None => (sm_top, true)
      end
  end.

Theorem sc_finalize_call_hc_wf : forall intern fast_eq rec pre post,
  intern_ok intern ->
  wf_state post ->
  wf_state (fst (sc_finalize_call_hc intern fast_eq rec pre post)).
Proof.
  intros intern fast_eq [[w sub] |] pre post Hint Hpost; simpl; [| exact Hpost].
  destruct (sm_finalize_recursive_call_shape_hc intern fast_eq w
              (map (fun p => (snd p, fst p)) sub) pre post) as [s |] eqn:Es; simpl.
  - eapply sm_finalize_recursive_call_shape_hc_wf; [exact Hint | exact Es].
  - apply sm_top_wf.
Qed.
