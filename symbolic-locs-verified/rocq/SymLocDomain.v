(** * SymLocDomain: transfer functions and call/scope lifecycle of
    SymbolicLocs_core.

    Verified model of [Symbolic_locs.D] (Frama-C 34.0~beta): [update] from a
    valuation, [assign] ([store_value] / [store_indeterminate] /
    [store_copy]), [assume], [extract_lval] / [extract_expr], [enter_scope],
    [leave_scope], [free], [start_call], [finalize_call] with recursion,
    [logic_assign], [overwrite], and the Mem_exec hooks [filter] / [reuse].

    The [_upstream] definitions transcribe the Frama-C 34.0~beta behaviour
    where it differs from the verified operation; they carry no soundness
    theorem and are refuted in [NegativeWitnesses]. *)

From Stdlib Require Import ZArith List Bool Lia.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice.
From ModelVerified Require Import ModelTypes MemoryZone.
From HptmapVerified Require Import HptTree HptTreeOps HptCombine.
From SymbolicLocsVerified Require Import SymLocTypes SymLocState.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Which expressions are retained ([interesting_exp])             *)
(** ========================================================================= *)

Definition is_comparison (op : binop) : bool :=
  match op with
  | BEq | BNe | BLt | BLe | BGt | BGe => true
  | _ => false
  end.

Fixpoint has_imprecise_lvalue (imprecise_val : sym_expr -> bool) (e : sym_expr) : bool :=
  match e with
  | ELVar vid ty vol => imprecise_val (ELVar vid ty vol)
  | ELMem ptr ty vol => imprecise_val (ELMem ptr ty vol)
  | ECast _ e1 => has_imprecise_lvalue imprecise_val e1
  | EUnOp _ e1 _ => has_imprecise_lvalue imprecise_val e1
  | EBinOp op e1 e2 _ =>
      negb (is_comparison op) &&
      (has_imprecise_lvalue imprecise_val e1 || has_imprecise_lvalue imprecise_val e2)
  | _ => false
  end.

(** An lvalue with a non-singleton location, or a non-comparison binary
    operation whose two operands each contain an lvalue with a
    non-singleton value. *)
Definition interesting_exp (imprecise_loc imprecise_val : sym_expr -> bool)
    (e : sym_expr) : bool :=
  match e with
  | ELVar vid ty vol => imprecise_loc (ELVar vid ty vol)
  | ELMem ptr ty vol => imprecise_loc (ELMem ptr ty vol)
  | EBinOp op e1 e2 _ =>
      negb (is_comparison op) &&
      has_imprecise_lvalue imprecise_val e1 && has_imprecise_lvalue imprecise_val e2
  | _ => false
  end.

Theorem interesting_exp_not_comparison : forall il iv op e1 e2 ty,
  is_comparison op = true -> interesting_exp il iv (EBinOp op e1 e2 ty) = false.
Proof. intros il iv op e1 e2 ty H. simpl. rewrite H. reflexivity. Qed.

Theorem interesting_exp_not_address : forall il iv lv,
  interesting_exp il iv (EAddrOf lv) = false.
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** Section 2: Update from a valuation, assume, queries                       *)
(** ========================================================================= *)

(** One entry of the valuation: a key, its value, and its dependency zone. *)
Record val_entry : Type := mk_val_entry {
  ve_key : sym_expr;
  ve_val : aval;
  ve_zone : zone;
}.

Definition entry_wf (sc : Z) (e : val_entry) : Prop :=
  wf_aval sc (ve_val e) /\ wf_zone (ve_zone e).

Definition entry_sound (st : cmem) (e : val_entry) : Prop :=
  key_valid st (ve_key e) (ve_val e) (ve_zone e).

(** [D.update]: remove the existing binding, then add the new one. *)
Definition sl_update_one (e : val_entry) (s : sl_state) : sl_state :=
  sl_add_key (ve_key e) (ve_val e) (ve_zone e) (sl_remove_key (ve_key e) s).

Fixpoint sl_update (ents : list val_entry) (s : sl_state) : sl_state :=
  match ents with
  | [] => s
  | e :: r => sl_update r (sl_update_one e s)
  end.

Theorem sl_update_wf : forall sc ents s,
  Forall (entry_wf sc) ents -> wf_state sc s -> wf_state sc (sl_update ents s).
Proof.
  intros sc ents. induction ents as [| e r IH]; intros s Hf Hw; simpl.
  - exact Hw.
  - inversion Hf as [| ? ? [Hv Hz] Hr]; subst. apply IH; [exact Hr |].
    unfold sl_update_one. apply sl_add_key_wf; [| exact Hv | exact Hz].
    apply sl_remove_key_wf. exact Hw.
Qed.

Theorem sl_update_sound : forall ents s st,
  sl_sorted s ->
  Forall (entry_sound st) ents -> gamma_state s st -> gamma_state (sl_update ents s) st.
Proof.
  intros ents. induction ents as [| e r IH]; intros s st Hs Hf Hg; simpl.
  - exact Hg.
  - inversion Hf as [| ? ? He Hr]; subst.
    apply IH; [apply sl_add_key_sorted; apply sl_remove_key_sorted; exact Hs | exact Hr |].
    unfold sl_update_one.
    pose proof (sl_remove_key_sorted (ve_key e) s Hs) as [Hkv' Hkz'].
    apply sl_add_key_sound; [exact Hkv' | exact Hkz' | | exact He].
    destruct Hs as [Hkv Hkz]. apply sl_remove_key_sound; assumption.
Qed.

(** [D.assume]: the memory is unchanged; the valuation carries the values
    reduced by the condition. *)
Definition sl_assume (ents : list val_entry) (s : sl_state) : sl_state :=
  sl_update ents s.

Theorem sl_assume_wf : forall sc ents s,
  Forall (entry_wf sc) ents -> wf_state sc s -> wf_state sc (sl_assume ents s).
Proof. exact sl_update_wf. Qed.

Theorem sl_assume_sound : forall ents s st,
  sl_sorted s ->
  Forall (entry_sound st) ents -> gamma_state s st -> gamma_state (sl_assume ents s) st.
Proof. exact sl_update_sound. Qed.

(** [D.extract_lval] / [D.extract_expr]: the value bound to the key, with
    no alarm ([Alarmset.none]); [None] is top with all alarms. *)
Definition sl_extract (k : sym_expr) (s : sl_state) : option aval := sl_find k s.

Theorem sl_extract_sound : forall sc s st k v,
  wf_state sc s -> gamma_state s st ->
  sl_extract k s = Some v ->
  exists c, raw_eval st k = Some c /\ gamma_aval v c /\ nd st c.
Proof.
  intros sc s st k v (_ & _ & _ & _ & W1 & _) Hg Hf. unfold sl_extract, sl_find in Hf.
  destruct (W1 k v Hf) as (_ & _ & _ & [z Hz]).
  exact (proj1 (Hg k v z Hf Hz)).
Qed.

(** ========================================================================= *)
(** Section 3: Assignment                                                     *)
(** ========================================================================= *)

(** [D.store_value]: kill what the write may overwrite; for a weak update
    of an lvalue whose address does not depend on its own location, bind
    the lvalue to the stored value. *)
Definition sl_store_value (lv : sym_expr) (z_lv z_ind : zone) (v : aval)
    (exact : bool) (s : sl_state) : sl_state :=
  let s1 := sl_kill z_lv s in
  if exact then s1
  else if negb (is_lval lv) then s1
  else if z_intersects z_lv z_ind then s1
  else sl_add_key lv v (z_join z_lv z_ind) s1.

(** [D.store_indeterminate]. *)
Definition sl_store_indeterminate (z_lv : zone) (s : sl_state) : sl_state :=
  sl_kill z_lv s.

(** [D.assign]: [ov] is the stored value, or [None] for a copy of
    indeterminate bits; [volatile] and [scalar] describe the lvalue. *)
Definition sl_assign (ents : list val_entry) (lv : sym_expr) (z_lv z_ind : zone)
    (ov : option aval) (exact volatile scalar : bool) (s : sl_state) : sl_state :=
  let s0 := sl_update ents s in
  if volatile || negb scalar then sl_store_indeterminate z_lv s0
  else
    match ov with
    | Some v => sl_store_value lv z_lv z_ind v exact s0
    | None => sl_store_indeterminate z_lv s0
    end.

Theorem sl_store_value_wf : forall sc lv z_lv z_ind v exact s,
  wf_state sc s -> wf_zone z_lv -> wf_zone z_ind -> wf_aval sc v ->
  wf_state sc (sl_store_value lv z_lv z_ind v exact s).
Proof.
  intros sc lv z_lv z_ind v exact s Hw Hz1 Hz2 Hv. unfold sl_store_value.
  pose proof (sl_kill_wf sc z_lv s Hw) as Hk.
  destruct exact; [exact Hk |].
  destruct (negb (is_lval lv)); [exact Hk |].
  destruct (z_intersects z_lv z_ind); [exact Hk |].
  apply sl_add_key_wf; [exact Hk | exact Hv | apply z_join_wf; assumption].
Qed.

Theorem sl_assign_wf : forall sc ents lv z_lv z_ind ov exact volatile scalar s,
  wf_state sc s -> Forall (entry_wf sc) ents ->
  wf_zone z_lv -> wf_zone z_ind ->
  (forall v, ov = Some v -> wf_aval sc v) ->
  wf_state sc (sl_assign ents lv z_lv z_ind ov exact volatile scalar s).
Proof.
  intros sc ents lv z_lv z_ind ov exact volatile scalar s Hw He Hz1 Hz2 Hv.
  unfold sl_assign. pose proof (sl_update_wf sc ents s He Hw) as H0.
  destruct (volatile || negb scalar); [apply sl_kill_wf; exact H0 |].
  destruct ov as [v |]; [| apply sl_kill_wf; exact H0].
  apply sl_store_value_wf; [exact H0 | exact Hz1 | exact Hz2 | exact (Hv v eq_refl)].
Qed.

Lemma cm_write_agree_outside : forall st b p c zw,
  gamma_zone zw b p -> agree_outside zw st (cm_write st b p c).
Proof.
  intros st b p c zw Hz b' p' Hn. unfold cell, cm_write. simpl.
  destruct ((b' =? b) && (p' =? p)) eqn:E; [| reflexivity].
  apply andb_true_iff in E. destruct E as [E1 E2].
  apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst. contradiction.
Qed.

Lemma cm_write_live_same : forall st b p c, live_same st (cm_write st b p c).
Proof. intros st b p c b'. reflexivity. Qed.

Lemma cm_write_cell_same : forall st b p c,
  cm_live st b = true -> cell (cm_write st b p c) b p = Some c.
Proof.
  intros st b p c Hl. unfold cell, cm_write. simpl.
  rewrite Hl, !Z.eqb_refl. reflexivity.
Qed.

(** Soundness of a value assignment [lv = e]: the concrete write stores
    [c] at the address of [lv]. *)
Theorem sl_store_value_sound : forall sc lv z_lv z_ind v exact s st b p c,
  wf_state sc s -> wf_zone z_lv -> wf_zone z_ind ->
  gamma_state s st ->
  eval_addr st lv = Some (b, p) -> cm_live st b = true ->
  gamma_zone z_lv b p ->
  addr_footprint z_ind lv st ->
  gamma_aval v c -> nd st c ->
  gamma_state (sl_store_value lv z_lv z_ind v exact s) (cm_write st b p c).
Proof.
  intros sc lv z_lv z_ind v exact s st b p c Hw Hz1 Hz2 Hg Haddr Hlive Hzb Haf Hgc Hn.
  pose proof (cm_write_agree_outside st b p c z_lv Hzb) as Ho.
  pose proof (cm_write_live_same st b p c) as Hl.
  pose proof (sl_kill_sound sc z_lv s st _ Hw Hz1 Hg Ho Hl) as Hk.
  unfold sl_store_value.
  destruct exact; [exact Hk |].
  destruct (is_lval lv) eqn:El; simpl; [| exact Hk].
  destruct (z_intersects z_lv z_ind) eqn:Ei; [exact Hk |].
  pose proof (sl_kill_wf sc z_lv s Hw) as (Hkvk & Hkzk & _).
  apply sl_add_key_sound; [exact Hkvk | exact Hkzk | exact Hk |].
  assert (Hd : zones_disjoint z_ind z_lv).
  { intros b' p' H1 H2.
    assert (Ht : z_intersects z_lv z_ind = true).
    { apply z_intersects_sound; [exact Hz1 | exact Hz2 |].
      exists b', p'. split; assumption. }
    rewrite Ht in Ei. discriminate. }
  pose proof (disjoint_agree_on z_ind z_lv st _ Hd Ho) as Ha.
  pose proof (Haf _ Ha) as Haddr'. rewrite Haddr in Haddr'.
  split.
  - exists c. split.
    + rewrite (raw_eval_lval _ lv El), Haddr'. apply cm_write_cell_same. exact Hlive.
    + split; [exact Hgc | exact (nd_live_same st _ c Hl Hn)].
  - intros st'' Ha''.
    rewrite (raw_eval_lval st'' lv El), (raw_eval_lval (cm_write st b p c) lv El).
    assert (Hind : agree_on z_ind (cm_write st b p c) st'').
    { exact (agree_on_join_r z_lv z_ind _ st'' Hz1 Hz2 Ha''). }
    rewrite (Haf st'' (agree_on_trans z_ind st _ st'' Ha Hind)), Haddr, Haddr'.
    apply (agree_on_join_l z_lv z_ind _ st'' Hz1 Hz2 Ha''). exact Hzb.
Qed.

(** Soundness of an assignment that only invalidates (volatile lvalue,
    non-scalar lvalue, indeterminate copy): any change confined to the
    written zone. *)
Theorem sl_store_indeterminate_sound : forall sc z_lv s st st',
  wf_state sc s -> wf_zone z_lv ->
  gamma_state s st ->
  agree_outside z_lv st st' -> live_same st st' ->
  gamma_state (sl_store_indeterminate z_lv s) st'.
Proof. intros sc z_lv s st st'. exact (sl_kill_sound sc z_lv s st st'). Qed.

Theorem sl_assign_value_sound : forall sc ents lv z_lv z_ind v exact s st b p c,
  wf_state sc s -> Forall (entry_wf sc) ents ->
  wf_zone z_lv -> wf_zone z_ind ->
  gamma_state s st -> Forall (entry_sound st) ents ->
  eval_addr st lv = Some (b, p) -> cm_live st b = true ->
  gamma_zone z_lv b p ->
  addr_footprint z_ind lv st ->
  gamma_aval v c -> nd st c ->
  gamma_state (sl_assign ents lv z_lv z_ind (Some v) exact false true s)
    (cm_write st b p c).
Proof.
  intros sc ents lv z_lv z_ind v exact s st b p c Hw He Hz1 Hz2 Hg Hes Haddr Hlive Hzb Haf Hgc Hn.
  unfold sl_assign. simpl.
  apply (sl_store_value_sound sc); try assumption.
  - apply sl_update_wf; assumption.
  - apply sl_update_sound; [split; [exact (proj1 Hw) | exact (proj1 (proj2 Hw))] | assumption | assumption].
Qed.

Theorem sl_assign_invalidate_sound :
  forall sc ents lv z_lv z_ind ov exact volatile scalar s st st',
  wf_state sc s -> Forall (entry_wf sc) ents -> wf_zone z_lv ->
  gamma_state s st -> Forall (entry_sound st) ents ->
  volatile || negb scalar = true \/ ov = None ->
  agree_outside z_lv st st' -> live_same st st' ->
  gamma_state (sl_assign ents lv z_lv z_ind ov exact volatile scalar s) st'.
Proof.
  intros sc ents lv z_lv z_ind ov exact volatile scalar s st st' Hw He Hz Hg Hes Hc Ho Hl.
  unfold sl_assign.
  assert (Hk : gamma_state (sl_store_indeterminate z_lv (sl_update ents s)) st').
  { apply (sl_store_indeterminate_sound sc z_lv _ st st'); try assumption.
    - apply sl_update_wf; assumption.
    - apply sl_update_sound; [split; [exact (proj1 Hw) | exact (proj1 (proj2 Hw))] | assumption | assumption]. }
  destruct (volatile || negb scalar); [exact Hk |].
  destruct Hc as [Hc | Hc]; [discriminate |]. subst ov. exact Hk.
Qed.

(** [D.logic_assign]: an [assigns] clause invalidates its location. *)
Definition sl_logic_assign (z : zone) (s : sl_state) : sl_state := sl_kill z s.

Theorem sl_logic_assign_wf : forall sc z s,
  wf_state sc s -> wf_state sc (sl_logic_assign z s).
Proof. intros sc z s. exact (sl_kill_wf sc z s). Qed.

Theorem sl_logic_assign_sound : forall sc z s st st',
  wf_state sc s -> wf_zone z ->
  gamma_state s st ->
  agree_outside z st st' -> live_same st st' ->
  gamma_state (sl_logic_assign z s) st'.
Proof. intros sc z s st st'. exact (sl_kill_sound sc z s st st'). Qed.

(** ========================================================================= *)
(** Section 4: Scopes and free                                                *)
(** ========================================================================= *)

Lemma cm_kill_base_frame : forall D st, base_frame D st (cm_kill D st).
Proof.
  intros D st b Hn. unfold cm_kill. simpl. split; [| reflexivity].
  destruct (existsb (Z.eqb b) D) eqn:E; [| reflexivity].
  exfalso. apply Hn. apply existsb_exists in E. destruct E as [x [Hin He]].
  apply Z.eqb_eq in He. subst. exact Hin.
Qed.

(** Variables entering scope: no retained key may depend on them. *)
Definition sl_enter_scope (vars : list base_id) (s : sl_state) : sl_state :=
  sl_remove_bases vars s.

Theorem sl_enter_scope_wf : forall sc vars s,
  wf_state sc s -> wf_state sc (sl_enter_scope vars s).
Proof. intros sc vars s. exact (sl_remove_bases_wf sc vars s). Qed.

Theorem sl_enter_scope_sound : forall sc vars s st st',
  wf_state sc s -> gamma_state s st -> base_frame vars st st' ->
  gamma_state (sl_enter_scope vars s) st'.
Proof. intros sc vars s st st'. exact (sl_remove_bases_sound sc vars s st st'). Qed.

(** Variables leaving scope: remove every key that depends on them through
    its zone, its syntax, or the bases its value may point to. *)
Definition sl_leave_scope (vars : list base_id) (s : sl_state) : sl_state :=
  sl_remove_bases vars s.

Theorem sl_leave_scope_wf : forall sc vars s,
  wf_state sc s -> wf_state sc (sl_leave_scope vars s).
Proof. intros sc vars s. exact (sl_remove_bases_wf sc vars s). Qed.

Theorem sl_leave_scope_sound : forall sc vars s st,
  wf_state sc s -> gamma_state s st ->
  gamma_state (sl_leave_scope vars s) (cm_kill vars st).
Proof.
  intros sc vars s st Hw Hg.
  exact (sl_remove_bases_sound sc vars s st _ Hw Hg (cm_kill_base_frame vars st)).
Qed.

(** Frama-C [D.leave_scope] ([Memory.remove_variables]): syntactic
    dependencies only. *)
Definition sl_leave_scope_upstream (vars : list base_id) (s : sl_state) : sl_state :=
  sl_remove_by_syn vars s.

(** Deallocation of the bases [bs] ([free], end of a VLA). *)
Definition sl_free (bs : list base_id) (s : sl_state) : sl_state :=
  sl_remove_bases bs s.

Theorem sl_free_wf : forall sc bs s, wf_state sc s -> wf_state sc (sl_free bs s).
Proof. intros sc bs s. exact (sl_remove_bases_wf sc bs s). Qed.

Theorem sl_free_sound : forall sc bs s st,
  wf_state sc s -> gamma_state s st ->
  gamma_state (sl_free bs s) (cm_kill bs st).
Proof.
  intros sc bs s st Hw Hg.
  exact (sl_remove_bases_sound sc bs s st _ Hw Hg (cm_kill_base_frame bs st)).
Qed.

(** Frama-C has no hook for [free] in this domain ("TODO: handle free"):
    the state is unchanged. *)
Definition sl_free_upstream (bs : list base_id) (s : sl_state) : sl_state := s.

(** [D.overwrite]: remove the keys whose zone depends on the bases. *)
Definition sl_overwrite (bs : list base_id) (s : sl_state) : sl_state :=
  sl_remove_by_deps bs s.

Theorem sl_overwrite_wf : forall sc bs s,
  wf_state sc s -> wf_state sc (sl_overwrite bs s).
Proof. intros sc bs s. exact (sl_remove_by_deps_wf sc bs s). Qed.

Theorem sl_overwrite_sound : forall sc bs s st st',
  wf_state sc s -> gamma_state s st ->
  base_frame bs st st' -> live_same st st' ->
  gamma_state (sl_overwrite bs s) st'.
Proof. intros sc bs s st st'. exact (sl_remove_by_deps_sound sc bs s st st'). Qed.

(** ========================================================================= *)
(** Section 5: Recursion: base substitution                                   *)
(** ========================================================================= *)

(** At a recursive call Frama-C substitutes the bases of the locals and
    formals of the caller instance by shadow copies ([recursion.substitution]),
    and reverts the substitution at the return.  Concretely this is a
    renaming of bases by an involution. *)
Definition rename_conc (sg : base_id -> base_id) (c : conc) : conc :=
  match c with
  | CCPtr b o => CCPtr (sg b) o
  | _ => c
  end.

Definition cm_rename (sg : base_id -> base_id) (st : cmem) : cmem :=
  mk_cmem
    (fun b p => option_map (rename_conc sg) (cm_cell st (sg b) p))
    (fun b => cm_live st (sg b)).

Fixpoint rename_expr (sg : base_id -> base_id) (e : sym_expr) : sym_expr :=
  match e with
  | EConstInt v bits s => EConstInt v bits s
  | EConstFloat bits64 d => EConstFloat bits64 d
  | ELVar vid ty vol => ELVar (sg vid) ty vol
  | ELMem ptr ty vol => ELMem (rename_expr sg ptr) ty vol
  | EAddrOf lv => EAddrOf (rename_expr sg lv)
  | EUnOp op e1 ty => EUnOp op (rename_expr sg e1) ty
  | EBinOp op e1 e2 ty => EBinOp op (rename_expr sg e1) (rename_expr sg e2) ty
  | ECast ty e1 => ECast ty (rename_expr sg e1)
  end.

Definition involutive (sg : base_id -> base_id) : Prop := forall b, sg (sg b) = b.

Lemma involutive_eqb : forall sg b1 b2,
  involutive sg -> (sg b1 =? sg b2) = (b1 =? b2).
Proof.
  intros sg b1 b2 Hi. destruct (Z.eqb_spec b1 b2) as [He | Hne].
  - subst. apply Z.eqb_refl.
  - apply Z.eqb_neq. intro H. apply Hne.
    rewrite <- (Hi b1), <- (Hi b2), H. reflexivity.
Qed.

Lemma rename_conc_involutive : forall sg c,
  involutive sg -> rename_conc sg (rename_conc sg c) = c.
Proof. intros sg c Hi. destruct c; simpl; try reflexivity. rewrite Hi. reflexivity. Qed.

Lemma cell_rename : forall sg st b p,
  cell (cm_rename sg st) b p = option_map (rename_conc sg) (cell st (sg b) p).
Proof.
  intros sg st b p. unfold cell, cm_rename. simpl.
  destruct (cm_live st (sg b)); reflexivity.
Qed.

Lemma conc_eq_rename : forall sg v1 v2,
  involutive sg -> conc_eq (rename_conc sg v1) (rename_conc sg v2) = conc_eq v1 v2.
Proof.
  intros sg v1 v2 Hi. destruct v1, v2; simpl; try reflexivity.
  rewrite (involutive_eqb sg _ _ Hi). reflexivity.
Qed.

Lemma eval_unop_rename : forall sg op v ty,
  eval_unop op (rename_conc sg v) ty = option_map (rename_conc sg) (eval_unop op v ty).
Proof. intros sg op v ty. destruct op, v, ty; reflexivity. Qed.

Lemma eval_cast_rename : forall sg ty v,
  eval_cast ty (rename_conc sg v) = option_map (rename_conc sg) (eval_cast ty v).
Proof. intros sg ty v. destruct ty as [bits s | [|] |], v; reflexivity. Qed.

Lemma eval_binop_eq_spec : forall v1 v2 ty,
  eval_binop BEq v1 v2 ty =
  match ty with
  | TyInt _ _ =>
      match conc_eq v1 v2 with
      | Some true => Some (CCInt 1)
      | Some false => Some (CCInt 0)
      | None => None
      end
  | _ => None
  end.
Proof. intros v1 v2 ty. destruct v1, v2, ty; reflexivity. Qed.

Lemma eval_binop_ne_spec : forall v1 v2 ty,
  eval_binop BNe v1 v2 ty =
  match ty with
  | TyInt _ _ =>
      match conc_eq v1 v2 with
      | Some true => Some (CCInt 0)
      | Some false => Some (CCInt 1)
      | None => None
      end
  | _ => None
  end.
Proof. intros v1 v2 ty. destruct v1, v2, ty; reflexivity. Qed.

Lemma eval_binop_rename : forall sg op v1 v2 ty,
  involutive sg ->
  eval_binop op (rename_conc sg v1) (rename_conc sg v2) ty =
  option_map (rename_conc sg) (eval_binop op v1 v2 ty).
Proof.
  intros sg op v1 v2 ty Hi.
  destruct op;
    try (destruct v1, v2, ty; simpl; try reflexivity; destruct (_ =? 0); reflexivity).
  - rewrite !eval_binop_eq_spec. destruct ty; try reflexivity.
    rewrite (conc_eq_rename sg v1 v2 Hi).
    destruct (conc_eq v1 v2) as [[|] |]; reflexivity.
  - rewrite !eval_binop_ne_spec. destruct ty; try reflexivity.
    rewrite (conc_eq_rename sg v1 v2 Hi).
    destruct (conc_eq v1 v2) as [[|] |]; reflexivity.
Qed.

Lemma raw_eval_rename_aux : forall sg st e,
  involutive sg ->
  raw_eval (cm_rename sg st) (rename_expr sg e) =
    option_map (rename_conc sg) (raw_eval st e) /\
  match e with
  | ELMem p _ _ =>
      raw_eval (cm_rename sg st) (rename_expr sg p) =
        option_map (rename_conc sg) (raw_eval st p)
  | _ => True
  end.
Proof.
  intros sg st e Hi. induction e; split; try exact I.
  - reflexivity.
  - simpl. destruct is_double; reflexivity.
  - simpl. rewrite cell_rename, Hi. reflexivity.
  - simpl. rewrite (proj1 IHe).
    destruct (raw_eval st e) as [[z | f | f | b ofs | bs] |]; simpl; try reflexivity.
    rewrite cell_rename, Hi. reflexivity.
  - exact (proj1 IHe).
  - destruct e; try reflexivity. simpl.
    simpl in IHe. rewrite (proj2 IHe).
    destruct (raw_eval st e) as [[z | f | f | b ofs | bs] |]; reflexivity.
  - simpl. rewrite (proj1 IHe).
    destruct (raw_eval st e) as [v |]; simpl; [| reflexivity].
    apply eval_unop_rename.
  - simpl. rewrite (proj1 IHe1), (proj1 IHe2).
    destruct (raw_eval st e1) as [v1 |]; simpl; [| reflexivity].
    destruct (raw_eval st e2) as [v2 |]; simpl; [| reflexivity].
    apply eval_binop_rename. exact Hi.
  - simpl. rewrite (proj1 IHe).
    destruct (raw_eval st e) as [v |]; simpl; [| reflexivity].
    apply eval_cast_rename.
Qed.

(** Evaluation commutes with base renaming. *)
Theorem raw_eval_rename : forall sg st e,
  involutive sg ->
  raw_eval (cm_rename sg st) (rename_expr sg e) =
  option_map (rename_conc sg) (raw_eval st e).
Proof. intros sg st e Hi. exact (proj1 (raw_eval_rename_aux sg st e Hi)). Qed.

Lemma rename_expr_fixed : forall sg e,
  (forall b, In b (key_vars e) -> sg b = b) -> rename_expr sg e = e.
Proof.
  intros sg e. induction e; simpl; intro H; try reflexivity.
  - rewrite (H vid (or_introl eq_refl)). reflexivity.
  - rewrite (IHe H). reflexivity.
  - rewrite (IHe H). reflexivity.
  - rewrite (IHe H). reflexivity.
  - rewrite IHe1, IHe2; [reflexivity | |];
      intros b Hb; apply H; apply in_or_app; [right | left]; exact Hb.
  - rewrite (IHe H). reflexivity.
Qed.

(** A binding that mentions no renamed base stays valid under renaming. *)
Lemma key_valid_rename : forall sg D st k v z,
  involutive sg ->
  (forall b, ~ In b D -> sg b = b) ->
  key_valid st k v z ->
  is_cvmap v = true ->
  (forall b p, In b D -> ~ gamma_zone z b p) ->
  (forall b, In b D -> ~ In b (key_vars k)) ->
  (forall b, In b D -> ~ In b (aval_base_list v)) ->
  key_valid (cm_rename sg st) k v z.
Proof.
  intros sg D st k v z Hi Hfix [[c [He [Hgc Hn]]] Hf] Hc Hzd Hkd Hvd.
  assert (Hfixed : forall b, (In b D -> False) -> sg b = b) by exact Hfix.
  assert (Hk : rename_expr sg k = k).
  { apply rename_expr_fixed. intros b Hb.
    destruct (in_dec Z.eq_dec b D) as [Hin | Hnin]; [| exact (Hfix b Hnin)].
    exfalso. exact (Hkd b Hin Hb). }
  assert (Hc_fix : rename_conc sg c = c).
  { destruct c as [zc | f | f | b ofs | bs]; simpl; try reflexivity.
    destruct (in_dec Z.eq_dec b D) as [Hin | Hnin]; [| rewrite (Hfix b Hnin); reflexivity].
    exfalso. exact (Hvd b Hin (gamma_aval_ptr_base v b ofs Hc Hgc)). }
  assert (Hev : raw_eval (cm_rename sg st) k = Some c).
  { rewrite <- Hk at 1. rewrite (raw_eval_rename sg st k Hi), He. simpl.
    rewrite Hc_fix. reflexivity. }
  split.
  - exists c. split; [exact Hev |]. split; [exact Hgc |].
    destruct c as [zc | f | f | b ofs | bs]; simpl in *; try exact I.
    inversion Hc_fix as [Hb]. rewrite Hb. rewrite Hb. exact Hn.
  - intros st2 Ha. rewrite Hev.
    assert (Ha3 : agree_on z st (cm_rename sg st2)).
    { intros b p Hzb. rewrite cell_rename.
      assert (Hb : sg b = b).
      { destruct (in_dec Z.eq_dec b D) as [Hin | Hnin]; [| exact (Hfix b Hnin)].
        exfalso. exact (Hzd b p Hin Hzb). }
      rewrite Hb. rewrite (Ha b p Hzb). rewrite cell_rename, Hb.
      destruct (cell st b p) as [c0 |]; simpl; [| reflexivity].
      rewrite (rename_conc_involutive sg c0 Hi). reflexivity. }
    pose proof (Hf _ Ha3) as H3. rewrite He in H3.
    rewrite <- Hk in H3 at 1. rewrite (raw_eval_rename sg st2 k Hi) in H3.
    destruct (raw_eval st2 k) as [c2 |]; simpl in H3; [| discriminate].
    inversion H3 as [H4].
    assert (E : c2 = c).
    { rewrite <- (rename_conc_involutive sg c2 Hi). rewrite H4. exact Hc_fix. }
    rewrite E. rewrite ?Hc_fix. reflexivity.
Qed.

(** Base invalidation is sound for a renaming of the bases of [D] followed
    by any change confined to these bases (fresh instance of the locals). *)
Theorem sl_remove_bases_rename_sound : forall sc D sg s st st',
  wf_state sc s ->
  gamma_state s st ->
  involutive sg -> (forall b, ~ In b D -> sg b = b) ->
  base_frame D (cm_rename sg st) st' ->
  gamma_state (sl_remove_bases D s) st'.
Proof.
  intros sc D sg s st st' Hw Hg Hi Hfix Hb k v z Hv Hz.
  destruct (sl_remove_bases_kept sc D s k v z Hw Hv Hz) as (Hv0 & Hz0 & Hzd & Hkd & Hvd).
  destruct Hw as (_ & _ & _ & _ & W1 & _). destruct (W1 k v Hv0) as (_ & Hc & _ & _).
  apply (key_valid_frame_bases (cm_rename sg st) st' k v z D); try assumption.
  exact (key_valid_rename sg D st k v z Hi Hfix (Hg k v z Hv0 Hz0) Hc Hzd Hkd Hvd).
Qed.

(** ========================================================================= *)
(** Section 6: Calls                                                          *)
(** ========================================================================= *)

(** [D.start_call]: update from the valuation of the arguments; at a
    recursive call ([rec_bases = Some D], the substituted and withdrawn
    bases together with their shadow copies), remove every key that
    depends on them. *)
Definition sl_start_call (ents : list val_entry) (rec_bases : option (list base_id))
    (s : sl_state) : sl_state :=
  let s0 := sl_update ents s in
  match rec_bases with
  | None => s0
  | Some D => sl_remove_bases D s0
  end.

Theorem sl_start_call_wf : forall sc ents rec_bases s,
  Forall (entry_wf sc) ents -> wf_state sc s ->
  wf_state sc (sl_start_call ents rec_bases s).
Proof.
  intros sc ents rec_bases s He Hw. unfold sl_start_call.
  pose proof (sl_update_wf sc ents s He Hw) as H0.
  destruct rec_bases as [D |]; [apply sl_remove_bases_wf; exact H0 | exact H0].
Qed.

Theorem sl_start_call_sound : forall sc ents s st,
  Forall (entry_sound st) ents -> gamma_state s st ->
  wf_state sc s ->
  gamma_state (sl_start_call ents None s) st.
Proof.
  intros sc ents s st He Hg Hw.
  exact (sl_update_sound ents s st (conj (proj1 Hw) (proj1 (proj2 Hw))) He Hg).
Qed.

Theorem sl_start_recursive_call_sound : forall sc ents D sg s st st',
  Forall (entry_wf sc) ents -> wf_state sc s ->
  Forall (entry_sound st) ents -> gamma_state s st ->
  involutive sg -> (forall b, ~ In b D -> sg b = b) ->
  base_frame D (cm_rename sg st) st' ->
  gamma_state (sl_start_call ents (Some D) s) st'.
Proof.
  intros sc ents D sg s st st' Hew Hw He Hg Hi Hfix Hb. unfold sl_start_call.
  apply (sl_remove_bases_rename_sound sc D sg _ st st'); try assumption.
  - apply sl_update_wf; assumption.
  - apply sl_update_sound; [split; [exact (proj1 Hw) | exact (proj1 (proj2 Hw))] | assumption | assumption].
Qed.

(** Frama-C [D.start_call] at a recursive call
    ([Memory.remove_variables]): syntactic dependencies only. *)
Definition sl_start_call_upstream (ents : list val_entry)
    (rec_bases : option (list base_id)) (s : sl_state) : sl_state :=
  let s0 := sl_update ents s in
  match rec_bases with
  | None => s0
  | Some D => sl_remove_by_syn D s0
  end.

(** [D.finalize_call]: the callee's final state; when returning from a
    recursive call the substitution is reverted, so every key that depends
    on a substituted base or on its shadow copy is removed. *)
Definition sl_finalize_call (rec_bases : option (list base_id)) (post : sl_state)
    : sl_state :=
  match rec_bases with
  | None => post
  | Some D => sl_remove_bases D post
  end.

Theorem sl_finalize_call_wf : forall sc rec_bases post,
  wf_state sc post -> wf_state sc (sl_finalize_call rec_bases post).
Proof.
  intros sc rec_bases post Hw. destruct rec_bases as [D |]; simpl;
    [apply sl_remove_bases_wf; exact Hw | exact Hw].
Qed.

Theorem sl_finalize_call_sound : forall post st,
  gamma_state post st -> gamma_state (sl_finalize_call None post) st.
Proof. intros post st H. exact H. Qed.

Theorem sl_finalize_recursive_call_sound : forall sc D sg post st st',
  wf_state sc post -> gamma_state post st ->
  involutive sg -> (forall b, ~ In b D -> sg b = b) ->
  base_frame D (cm_rename sg st) st' ->
  gamma_state (sl_finalize_call (Some D) post) st'.
Proof.
  intros sc D sg post st st' Hw Hg Hi Hfix Hb.
  exact (sl_remove_bases_rename_sound sc D sg post st st' Hw Hg Hi Hfix Hb).
Qed.

(** Frama-C [D.finalize_call] returns [post] and ignores [recursion]. *)
Definition sl_finalize_call_upstream (rec_bases : option (list base_id))
    (post : sl_state) : sl_state := post.

(** ========================================================================= *)
(** Section 7: Mem_exec hooks                                                 *)
(** ========================================================================= *)

(** The part of [wf_state] that does not concern the reverse indexes:
    states produced by [filter] have empty indexes. *)
Definition wf_bindings (sc : Z) (s : sl_state) : Prop :=
  wf_kmap (sl_values s) /\
  wf_kmap (sl_zones s) /\
  (forall k v, kfind k (sl_values s) = Some v ->
     wf_aval sc v /\ is_cvmap v = true /\ expr_is_volatile k = false /\
     exists z, kfind k (sl_zones s) = Some z) /\
  (forall k z, kfind k (sl_zones s) = Some z -> wf_zone z /\ is_zmap z = true).

Lemma wf_state_bindings : forall sc s, wf_state sc s -> wf_bindings sc s.
Proof. intros sc s (Hkv & Hkz & _ & _ & W1 & W2 & _). split; [exact Hkv |]; split; [exact Hkz |]; split; [exact W1 | exact W2]. Qed.

(** [D.filter]: project the state onto the keys bound to a base of [B] in
    a reverse index; the indexes of the result are empty. *)
Definition sl_filter_hc (h : sl_hc_hooks) (B : list base_id) (s : sl_state) : sl_state :=
  let keys := sl_gather_keys B s in
  mk_sl_state
    (kfilter_hc (slhc_intern_val h) (fun k => kmem k keys) (sl_values s))
    (kfilter_hc (slhc_intern_zone h) (fun k => kmem k keys) (sl_zones s))
    bempty bempty.

Definition sl_filter (B : list base_id) (s : sl_state) : sl_state :=
  sl_filter_hc sl_hc_default B s.

Lemma sl_filter_hc_values : forall h B s k,
  wf_sl_hc_hooks h -> wf_kmap (sl_values s) ->
  kfind k (sl_values (sl_filter_hc h B s)) =
  if kmem k (sl_gather_keys B s) then kfind k (sl_values s) else None.
Proof.
  intros h B s k (Hiv & _) Hkv.
  exact (kfind_filter_hc _ (slhc_intern_val h) (fun k0 => kmem k0 (sl_gather_keys B s)) (sl_values s) k Hiv Hkv).
Qed.

Lemma sl_filter_hc_zones : forall h B s k,
  wf_sl_hc_hooks h -> wf_kmap (sl_zones s) ->
  kfind k (sl_zones (sl_filter_hc h B s)) =
  if kmem k (sl_gather_keys B s) then kfind k (sl_zones s) else None.
Proof.
  intros h B s k (_ & _ & _ & Hiz & _) Hkz.
  exact (kfind_filter_hc _ (slhc_intern_zone h) (fun k0 => kmem k0 (sl_gather_keys B s)) (sl_zones s) k Hiz Hkz).
Qed.

Theorem sl_filter_hc_bindings : forall h sc B s,
  wf_sl_hc_hooks h -> wf_bindings sc s -> wf_bindings sc (sl_filter_hc h B s).
Proof.
  intros h sc B s Hh (Hkv & Hkz & W1 & W2).
  pose proof Hh as (Hiv & _ & _ & Hiz & _).
  split; [apply kfilter_hc_wf; assumption |].
  split; [apply kfilter_hc_wf; assumption |].
  split.
  - intros k v H. rewrite (sl_filter_hc_values h B s k Hh Hkv) in H.
    destruct (kmem k (sl_gather_keys B s)) eqn:Ek; [| discriminate].
    destruct (W1 k v H) as (Ha & Hb & Hc & [z Hz]).
    split; [exact Ha |]. split; [exact Hb |]. split; [exact Hc |].
    exists z. rewrite (sl_filter_hc_zones h B s k Hh Hkz), Ek. exact Hz.
  - intros k z H. rewrite (sl_filter_hc_zones h B s k Hh Hkz) in H.
    destruct (kmem k (sl_gather_keys B s)); [exact (W2 k z H) | discriminate].
Qed.

Theorem sl_filter_bindings : forall sc B s,
  wf_bindings sc s -> wf_bindings sc (sl_filter B s).
Proof. intros sc B s. exact (sl_filter_hc_bindings sl_hc_default sc B s sl_hc_default_wf). Qed.

Theorem sl_filter_hc_sound : forall h B s st,
  wf_sl_hc_hooks h -> wf_kmap (sl_values s) -> wf_kmap (sl_zones s) ->
  gamma_state s st -> gamma_state (sl_filter_hc h B s) st.
Proof.
  intros h B s st Hh Hkv Hkz Hg k v z Hv Hz.
  rewrite (sl_filter_hc_values h B s k Hh Hkv) in Hv.
  rewrite (sl_filter_hc_zones h B s k Hh Hkz) in Hz.
  destruct (kmem k (sl_gather_keys B s)); [exact (Hg k v z Hv Hz) | discriminate].
Qed.

Theorem sl_filter_sound : forall B s st,
  wf_kmap (sl_values s) -> wf_kmap (sl_zones s) ->
  gamma_state s st -> gamma_state (sl_filter B s) st.
Proof. intros B s st. exact (sl_filter_hc_sound sl_hc_default B s st sl_hc_default_wf). Qed.

(** [Memory.rebuild]: recompute both reverse indexes. *)
Fixpoint sl_rebuild_list_hc (h : sl_hc_hooks) (s : sl_state)
    (l : list (sym_expr * aval)) : sl_state :=
  match l with
  | [] => sl_top
  | e :: r =>
      let acc := sl_rebuild_list_hc h s r in
      match kfind (fst e) (sl_values s), kfind (fst e) (sl_zones s) with
      | Some v, Some z => sl_add_key_hc h (fst e) v z acc
      | _, _ => acc
      end
  end.

Definition sl_rebuild_hc (h : sl_hc_hooks) (s : sl_state) : sl_state :=
  sl_rebuild_list_hc h s (kto_list (sl_values s)).

Definition sl_rebuild (s : sl_state) : sl_state :=
  sl_rebuild_hc sl_hc_default s.

Theorem sl_rebuild_hc_wf : forall h sc s,
  wf_sl_hc_hooks h -> wf_bindings sc s -> wf_state sc (sl_rebuild_hc h s).
Proof.
  intros h sc s Hh (_ & _ & W1 & W2). unfold sl_rebuild_hc.
  generalize (kto_list (sl_values s)). intro l. induction l as [| e r IH]; simpl.
  - apply sl_top_wf.
  - destruct (kfind (fst e) (sl_values s)) as [v |] eqn:E1; [| exact IH].
    destruct (kfind (fst e) (sl_zones s)) as [z |] eqn:E2; [| exact IH].
    apply sl_add_key_hc_wf; [exact Hh | exact IH | exact (proj1 (W1 _ _ E1)) | exact (proj1 (W2 _ _ E2))].
Qed.

Theorem sl_rebuild_wf : forall sc s, wf_bindings sc s -> wf_state sc (sl_rebuild s).
Proof. intros sc s. exact (sl_rebuild_hc_wf sl_hc_default sc s sl_hc_default_wf). Qed.

Lemma sl_rebuild_list_hc_sorted : forall h s l,
  wf_sl_hc_hooks h -> sl_sorted (sl_rebuild_list_hc h s l).
Proof.
  intros h s l (Hiv & _ & _ & Hiz & _). induction l as [| e r IH]; simpl.
  - exact sl_top_sorted.
  - destruct (kfind (fst e) (sl_values s)) as [v |]; [| exact IH].
    destruct (kfind (fst e) (sl_zones s)) as [z |]; [| exact IH].
    destruct IH as [H1 H2]. unfold sl_add_key_hc.
    destruct (expr_is_volatile (fst e)); [split; assumption |].
    destruct v; [split; assumption |]. destruct z; [split; assumption |].
    split; simpl; apply kadd_hc_wf; assumption.
Qed.

Theorem sl_rebuild_hc_sound : forall h s st,
  wf_sl_hc_hooks h -> gamma_state s st -> gamma_state (sl_rebuild_hc h s) st.
Proof.
  intros h s st Hh Hg. unfold sl_rebuild_hc.
  generalize (kto_list (sl_values s)). intro l. induction l as [| e r IH]; simpl.
  - apply sl_top_sound.
  - destruct (kfind (fst e) (sl_values s)) as [v |] eqn:E1; [| exact IH].
    destruct (kfind (fst e) (sl_zones s)) as [z |] eqn:E2; [| exact IH].
    destruct (sl_rebuild_list_hc_sorted h s r Hh) as [Hkv Hkz].
    apply sl_add_key_hc_sound; [exact Hh | exact Hkv | exact Hkz | exact IH | exact (Hg _ _ _ E1 E2)].
Qed.

Theorem sl_rebuild_sound : forall s st, gamma_state s st -> gamma_state (sl_rebuild s) st.
Proof. intros s st. exact (sl_rebuild_hc_sound sl_hc_default s st sl_hc_default_wf). Qed.

Definition base_mem (b : base_id) (B : list base_id) : bool := existsb (Z.eqb b) B.

Lemma base_mem_In : forall b B, base_mem b B = true <-> In b B.
Proof.
  intros b B. unfold base_mem. rewrite existsb_exists. split.
  - intros [x [Hin He]]. apply Z.eqb_eq in He. subst. exact Hin.
  - intro Hin. exists b. split; [exact Hin | apply Z.eqb_refl].
Qed.

(** A binding of the previous output is replayed only when it is fully
    determined by the bases [B] copied from the previous call. *)
Definition zone_within (B : list base_id) (z : zone) : bool :=
  is_zmap z && forallb (fun b => base_mem b B) (zone_base_list z).

Definition aval_within (B : list base_id) (v : aval) : bool :=
  is_cvmap v && forallb (fun b => base_mem b B) (aval_base_list v).

Fixpoint sl_reuse_list_hc (h : sl_hc_hooks) (B : list base_id) (prev : sl_state)
    (l : list (sym_expr * aval)) (acc : sl_state) : sl_state :=
  match l with
  | [] => acc
  | e :: r =>
      let acc' := sl_reuse_list_hc h B prev r acc in
      match kfind (fst e) (sl_values prev), kfind (fst e) (sl_zones prev) with
      | Some v, Some z =>
          if zone_within B z && aval_within B v
          then sl_add_key_hc h (fst e) v z (sl_remove_key_hc h (fst e) acc')
          else acc'
      | _, _ => acc'
      end
  end.

(** [D.reuse]: the result of a call replayed from the Mem_exec cache.  [B]
    is the set of bases copied from the previous call. *)
Definition sl_reuse_hc (h : sl_hc_hooks) (B : list base_id)
    (current_input previous_output : sl_state) : sl_state :=
  sl_reuse_list_hc h B previous_output (kto_list (sl_values previous_output))
    (sl_remove_bases_hc h B current_input).

Definition sl_reuse (B : list base_id) (current_input previous_output : sl_state)
    : sl_state :=
  sl_reuse_hc sl_hc_default B current_input previous_output.

Lemma sl_reuse_list_hc_wf : forall h sc B prev l acc,
  wf_sl_hc_hooks h -> wf_bindings sc prev -> wf_state sc acc ->
  wf_state sc (sl_reuse_list_hc h B prev l acc).
Proof.
  intros h sc B prev l acc Hh (_ & _ & W1 & W2) Hacc.
  induction l as [| e r IH]; simpl; [exact Hacc |].
  destruct (kfind (fst e) (sl_values prev)) as [v |] eqn:E1; [| exact IH].
  destruct (kfind (fst e) (sl_zones prev)) as [z |] eqn:E2; [| exact IH].
  destruct (zone_within B z && aval_within B v); [| exact IH].
  apply sl_add_key_hc_wf;
    [exact Hh | apply sl_remove_key_hc_wf; [exact Hh | exact IH]
    | exact (proj1 (W1 _ _ E1)) | exact (proj1 (W2 _ _ E2))].
Qed.

Theorem sl_reuse_hc_wf : forall h sc B cur prev,
  wf_sl_hc_hooks h -> wf_state sc cur -> wf_bindings sc prev ->
  wf_state sc (sl_reuse_hc h B cur prev).
Proof.
  intros h sc B cur prev Hh Hwc Hwp. unfold sl_reuse_hc.
  apply sl_reuse_list_hc_wf; [exact Hh | exact Hwp | apply sl_remove_bases_hc_wf; assumption].
Qed.

Theorem sl_reuse_wf : forall sc B cur prev,
  wf_state sc cur -> wf_bindings sc prev -> wf_state sc (sl_reuse B cur prev).
Proof. intros sc B cur prev. exact (sl_reuse_hc_wf sl_hc_default sc B cur prev sl_hc_default_wf). Qed.

(** The bases of [B] have the same cells and liveness in both states. *)
Definition bases_agree (B : list base_id) (st1 st2 : cmem) : Prop :=
  forall b, In b B ->
    cm_live st2 b = cm_live st1 b /\ forall p, cm_cell st2 b p = cm_cell st1 b p.

Theorem sl_reuse_hc_sound : forall h sc B cur prev st_in st_out0 st_out,
  wf_sl_hc_hooks h -> wf_state sc cur -> wf_bindings sc prev ->
  gamma_state cur st_in ->
  gamma_state prev st_out0 ->
  base_frame B st_in st_out ->
  bases_agree B st_out0 st_out ->
  gamma_state (sl_reuse_hc h B cur prev) st_out.
Proof.
  intros h sc B cur prev st_in st_out0 st_out Hh Hwc Hwp Hgc Hgp Hbf Hba.
  pose proof Hwp as (_ & _ & W1 & W2).
  unfold sl_reuse_hc.
  assert (Hbase_wf : wf_state sc (sl_remove_bases_hc h B cur))
    by (apply sl_remove_bases_hc_wf; assumption).
  generalize (kto_list (sl_values prev)). intro l. induction l as [| e r IH]; simpl.
  - exact (sl_remove_bases_hc_sound h sc B cur st_in st_out Hh Hwc Hgc Hbf).
  - destruct (kfind (fst e) (sl_values prev)) as [v |] eqn:E1; [| exact IH].
    destruct (kfind (fst e) (sl_zones prev)) as [z |] eqn:E2; [| exact IH].
    destruct (zone_within B z && aval_within B v) eqn:Ew; [| exact IH].
    apply andb_true_iff in Ew. destruct Ew as [Ezw Evw].
    unfold zone_within in Ezw. apply andb_true_iff in Ezw. destruct Ezw as [Ezm Ezb].
    unfold aval_within in Evw. apply andb_true_iff in Evw. destruct Evw as [Evm Evb].
    rewrite forallb_forall in Ezb. rewrite forallb_forall in Evb.
    pose proof (sl_reuse_list_hc_wf h sc B prev r _ Hh Hwp Hbase_wf) as Hacc_wf.
    pose proof (sl_remove_key_hc_wf h sc (fst e) _ Hh Hacc_wf) as (Hkv' & Hkz' & _).
    apply sl_add_key_hc_sound; [exact Hh | exact Hkv' | exact Hkz' | |].
    + destruct Hacc_wf as (Hkv0 & Hkz0 & _).
      apply sl_remove_key_hc_sound; assumption.
    + destruct (Hgp _ _ _ E1 E2) as [[c [He [Hgc' Hn]]] Hf].
      assert (Ha : agree_on z st_out0 st_out).
      { intros b p Hzb. unfold cell.
        pose proof (zone_base_list_sound z b p (proj1 (W2 _ _ E2)) Ezm Hzb) as Hin.
        apply Ezb in Hin. apply base_mem_In in Hin.
        destruct (Hba b Hin) as [Hl Hcell]. rewrite Hl, Hcell. reflexivity. }
      split.
      * exists c. split; [rewrite (Hf st_out Ha); exact He |]. split; [exact Hgc' |].
        destruct c as [zc | f | f | b ofs | bs]; simpl in *; try exact I.
        pose proof (gamma_aval_ptr_base v b ofs Evm Hgc') as Hin.
        apply Evb in Hin. apply base_mem_In in Hin.
        rewrite (proj1 (Hba b Hin)). exact Hn.
      * exact (footprint_transport z (fst e) st_out0 st_out Hf Ha).
Qed.

Theorem sl_reuse_sound : forall sc B cur prev st_in st_out0 st_out,
  wf_state sc cur -> wf_bindings sc prev ->
  gamma_state cur st_in ->
  gamma_state prev st_out0 ->
  base_frame B st_in st_out ->
  bases_agree B st_out0 st_out ->
  gamma_state (sl_reuse B cur prev) st_out.
Proof.
  intros sc B cur prev st_in st_out0 st_out.
  exact (sl_reuse_hc_sound sl_hc_default sc B cur prev st_in st_out0 st_out sl_hc_default_wf).
Qed.

(** Frama-C [Memory.diff]: remove the keys gathered for [B] and the index
    entries of [B]. *)
Definition sl_diff_upstream (B : list base_id) (s : sl_state) : sl_state :=
  let keys := sl_gather_keys B s in
  mk_sl_state
    (kfilter (fun k => negb (kmem k keys)) (sl_values s))
    (kfilter (fun k => negb (kmem k keys)) (sl_zones s))
    (pt_filter (fun b _ => negb (base_mem b B)) (sl_deps s))
    (pt_filter (fun b _ => negb (base_mem b B)) (sl_syn s)).

Definition kmap_merge {A : Type} (into t : kmap A) : kmap A :=
  fold_right (fun e acc => kadd (fst e) (snd e) acc) into (kto_list t).

(** Frama-C [Memory.merge]: [K2V.merge] is [Hptmap.join] with
    [decide _ _ _ = assert false], so a key bound in both maps aborts the
    analysis ([None]). *)
Definition sl_merge_upstream (into t : sl_state) : option sl_state :=
  if existsb (fun e =>
       match kfind (fst e) (sl_values into) with
       | Some _ => true
       | None => false
       end) (kto_list (sl_values t))
  then None
  else Some (mk_sl_state
               (kmap_merge (sl_values into) (sl_values t))
               (kmap_merge (sl_zones into) (sl_zones t))
               (pt_join (fun _ _ => false) (fun _ _ => false) (fun _ => klist_union)
                  (sl_deps into) (sl_deps t))
               (pt_join (fun _ _ => false) (fun _ _ => false) (fun _ => klist_union)
                  (sl_syn into) (sl_syn t))).

(** Frama-C [D.reuse]. *)
Definition sl_reuse_upstream (B : list base_id) (current_input previous_output : sl_state)
    : option sl_state :=
  sl_merge_upstream (sl_diff_upstream B current_input) (sl_rebuild previous_output).

(** Frama-C [Memory.widen]: the values of the common keys are widened, but
    the zones and both indexes are those of the second state. *)
Definition sl_widen_upstream (sc : Z) (hints : list Z) (s1 s2 : sl_state) : sl_state :=
  mk_sl_state
    (fold_right (fun e acc =>
       match kfind (fst e) (sl_values s1), kfind (fst e) (sl_values s2) with
       | Some v1, Some v2 => kadd (fst e) (CvalLattice.cv_widen sc hints v1 v2) acc
       | _, _ => acc
       end) kempty (kto_list (sl_values s1)))
    (sl_zones s2) (sl_deps s2) (sl_syn s2).
