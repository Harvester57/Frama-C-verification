(** * SymLocsCexp: verified CIL lowering, bit-to-byte zone coarsening,
    canonical state comparison/hashing, and hash-consed transfer functions
    for SymbolicLocs_core.

    Moves the expression/lvalue canonicalization rules, bit-to-byte zone
    coarsening, structural state comparison/hashing (distinguishing [-0.0]
    from [+0.0] via [FvalFloat.flt_total_compare]), and hash-consed domain
    dispatch out of [verified_symbolic_locs.ml] into machine-checked Rocq. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec.
From FvalVerified Require FvalFloat FvalSpec.
From OffsetmapVerified Require Import IntIntervals.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice.
From ModelVerified Require Import ModelTypes MemoryZone.
From HptmapVerified Require Import HptTree HptTreeOps.
From SymbolicLocsVerified Require Import SymLocTypes SymLocState SymLocDomain.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Hash-consed domain transfer functions                          *)
(** ========================================================================= *)

Definition sl_update_one_hc (h : sl_hc_hooks) (e : val_entry) (s : sl_state) : sl_state :=
  sl_add_key_hc h (ve_key e) (ve_val e) (ve_zone e) (sl_remove_key_hc h (ve_key e) s).

Fixpoint sl_update_hc (h : sl_hc_hooks) (ents : list val_entry) (s : sl_state) : sl_state :=
  match ents with
  | [] => s
  | e :: r => sl_update_hc h r (sl_update_one_hc h e s)
  end.

Definition sl_assume_hc (h : sl_hc_hooks) (ents : list val_entry) (s : sl_state) : sl_state :=
  sl_update_hc h ents s.

Theorem sl_update_hc_wf : forall h sc ents s,
  wf_sl_hc_hooks h -> Forall (entry_wf sc) ents -> wf_state sc s ->
  wf_state sc (sl_update_hc h ents s).
Proof.
  intros h sc ents. induction ents as [| e r IH]; intros s Hh Hf Hw; simpl; [exact Hw |].
  inversion Hf as [| ? ? [Hv Hz] Hr]; subst.
  apply IH; [exact Hh | exact Hr |].
  unfold sl_update_one_hc.
  apply sl_add_key_hc_wf; [exact Hh | apply sl_remove_key_hc_wf; assumption | exact Hv | exact Hz].
Qed.

Theorem sl_update_hc_sound : forall h sc ents s st,
  wf_sl_hc_hooks h -> wf_state sc s -> Forall (entry_wf sc) ents ->
  Forall (entry_sound st) ents -> gamma_state s st ->
  gamma_state (sl_update_hc h ents s) st.
Proof.
  intros h sc ents. induction ents as [| e r IH]; intros s st Hh Hw Hwf Hf Hg; simpl; [exact Hg |].
  inversion Hwf as [| ? ? [Hv Hz] Hwr]; subst.
  inversion Hf as [| ? ? He Hr]; subst.
  pose proof (sl_remove_key_hc_wf h sc (ve_key e) s Hh Hw) as Hw1.
  pose proof (sl_add_key_hc_wf h sc (ve_key e) (ve_val e) (ve_zone e) _ Hh Hw1 Hv Hz) as Hw2.
  apply (IH _ st Hh Hw2 Hwr Hr).
  unfold sl_update_one_hc.
  apply sl_add_key_hc_sound; [exact Hh | exact (proj1 Hw1) | exact (proj1 (proj2 Hw1)) | | exact He].
  apply sl_remove_key_hc_sound; [exact Hh | exact (proj1 Hw) | exact (proj1 (proj2 Hw)) | exact Hg].
Qed.

Definition sl_store_value_hc (h : sl_hc_hooks) (lv : sym_expr) (z_lv z_ind : zone)
    (v : aval) (exact : bool) (s : sl_state) : sl_state :=
  let s1 := sl_kill_hc h z_lv s in
  if exact then s1
  else if negb (is_lval lv) then s1
  else if z_intersects z_lv z_ind then s1
  else sl_add_key_hc h lv v (z_join z_lv z_ind) s1.

Definition sl_store_indeterminate_hc (h : sl_hc_hooks) (z_lv : zone) (s : sl_state) : sl_state :=
  sl_kill_hc h z_lv s.

Definition sl_assign_hc (h : sl_hc_hooks) (ents : list val_entry) (lv : sym_expr)
    (z_lv z_ind : zone) (ov : option aval) (exact volatile scalar : bool)
    (s : sl_state) : sl_state :=
  let s0 := sl_update_hc h ents s in
  if volatile || negb scalar then sl_store_indeterminate_hc h z_lv s0
  else
    match ov with
    | Some v => sl_store_value_hc h lv z_lv z_ind v exact s0
    | None => sl_store_indeterminate_hc h z_lv s0
    end.

(** Unified assignment dispatch handling both encodable and unencodable lvalues
    (moving the [match enc_lval ... with Some k => ... | None => ...] branch
    out of [verified_symbolic_locs.ml]). *)
Definition sl_assign_lval_hc (h : sl_hc_hooks) (ents : list val_entry)
    (olv : option sym_expr) (z_lv z_ind : zone) (ov : option aval)
    (exact volatile scalar : bool) (s : sl_state) : sl_state :=
  match olv with
  | Some lv => sl_assign_hc h ents lv z_lv z_ind ov exact volatile scalar s
  | None => sl_store_indeterminate_hc h z_lv (sl_update_hc h ents s)
  end.

Theorem sl_store_value_hc_wf : forall h sc lv z_lv z_ind v exact s,
  wf_sl_hc_hooks h -> wf_state sc s -> wf_zone z_lv -> wf_zone z_ind -> wf_aval sc v ->
  wf_state sc (sl_store_value_hc h lv z_lv z_ind v exact s).
Proof.
  intros h sc lv z_lv z_ind v exact s Hh Hw Hz1 Hz2 Hv. unfold sl_store_value_hc.
  pose proof (sl_kill_hc_wf h sc z_lv s Hh Hw) as Hk.
  destruct exact; [exact Hk |].
  destruct (negb (is_lval lv)); [exact Hk |].
  destruct (z_intersects z_lv z_ind); [exact Hk |].
  apply sl_add_key_hc_wf; [exact Hh | exact Hk | exact Hv | apply z_join_wf; assumption].
Qed.

Theorem sl_assign_lval_hc_wf : forall h sc ents olv z_lv z_ind ov exact volatile scalar s,
  wf_sl_hc_hooks h -> wf_state sc s -> Forall (entry_wf sc) ents ->
  wf_zone z_lv -> wf_zone z_ind ->
  (forall v, ov = Some v -> wf_aval sc v) ->
  wf_state sc (sl_assign_lval_hc h ents olv z_lv z_ind ov exact volatile scalar s).
Proof.
  intros h sc ents olv z_lv z_ind ov exact volatile scalar s Hh Hw He Hz1 Hz2 Hv.
  pose proof (sl_update_hc_wf h sc ents s Hh He Hw) as H0.
  destruct olv as [lv |]; simpl.
  - unfold sl_assign_hc. destruct (volatile || negb scalar); [apply sl_kill_hc_wf; assumption |].
    destruct ov as [v |]; [apply sl_store_value_hc_wf; try assumption; exact (Hv v eq_refl)
                         | apply sl_kill_hc_wf; assumption].
  - apply sl_kill_hc_wf; assumption.
Qed.

Theorem sl_store_value_hc_sound : forall h sc lv z_lv z_ind v exact s st b p c,
  wf_sl_hc_hooks h -> wf_state sc s -> wf_zone z_lv -> wf_zone z_ind ->
  gamma_state s st ->
  eval_addr st lv = Some (b, p) -> cm_live st b = true ->
  gamma_zone z_lv b p ->
  addr_footprint z_ind lv st ->
  gamma_aval v c -> nd st c ->
  gamma_state (sl_store_value_hc h lv z_lv z_ind v exact s) (cm_write st b p c).
Proof.
  intros h sc lv z_lv z_ind v exact s st b p c Hh Hw Hz1 Hz2 Hg Haddr Hlive Hzb Haf Hgc Hn.
  pose proof (cm_write_agree_outside st b p c z_lv Hzb) as Ho.
  pose proof (cm_write_live_same st b p c) as Hl.
  pose proof (sl_kill_hc_sound h sc z_lv s st _ Hh Hw Hz1 Hg Ho Hl) as Hk.
  pose proof (sl_kill_hc_wf h sc z_lv s Hh Hw) as Hkwf.
  unfold sl_store_value_hc.
  destruct exact; [exact Hk |].
  destruct (is_lval lv) eqn:El; simpl; [| exact Hk].
  destruct (z_intersects z_lv z_ind) eqn:Ei; [exact Hk |].
  apply sl_add_key_hc_sound; [exact Hh | exact (proj1 Hkwf) | exact (proj1 (proj2 Hkwf)) | exact Hk |].
  assert (Hd : zones_disjoint z_ind z_lv).
  { intros b' p' H1 H2.
    assert (Ht : z_intersects z_lv z_ind = true).
    { apply z_intersects_sound; [exact Hz1 | exact Hz2 | exists b', p'; split; assumption]. }
    rewrite Ht in Ei. discriminate. }
  pose proof (disjoint_agree_on z_ind z_lv st _ Hd Ho) as Ha.
  pose proof (Haf _ Ha) as Haddr'. rewrite Haddr in Haddr'.
  split.
  - exists c. split.
    + rewrite (raw_eval_lval _ lv El), Haddr'. apply cm_write_cell_same. exact Hlive.
    + split; [exact Hgc | exact (nd_live_same st _ c Hl Hn)].
  - intros st'' Ha''.
    rewrite (raw_eval_lval st'' lv El), (raw_eval_lval (cm_write st b p c) lv El).
    assert (Hind : agree_on z_ind (cm_write st b p c) st'')
      by exact (agree_on_join_r z_lv z_ind _ st'' Hz1 Hz2 Ha'').
    rewrite (Haf st'' (agree_on_trans z_ind st _ st'' Ha Hind)), Haddr, Haddr'.
    apply (agree_on_join_l z_lv z_ind _ st'' Hz1 Hz2 Ha''). exact Hzb.
Qed.

Theorem sl_assign_lval_hc_value_sound : forall h sc ents lv z_lv z_ind v exact s st b p c,
  wf_sl_hc_hooks h -> wf_state sc s -> Forall (entry_wf sc) ents ->
  wf_zone z_lv -> wf_zone z_ind ->
  gamma_state s st -> Forall (entry_sound st) ents ->
  eval_addr st lv = Some (b, p) -> cm_live st b = true ->
  gamma_zone z_lv b p ->
  addr_footprint z_ind lv st ->
  gamma_aval v c -> nd st c ->
  gamma_state (sl_assign_lval_hc h ents (Some lv) z_lv z_ind (Some v) exact false true s)
    (cm_write st b p c).
Proof.
  intros h sc ents lv z_lv z_ind v exact s st b p c Hh Hw He Hz1 Hz2 Hg Hes Haddr Hlive Hzb Haf Hgc Hn.
  simpl. unfold sl_assign_hc. simpl.
  apply (sl_store_value_hc_sound h sc); try assumption.
  - apply sl_update_hc_wf; assumption.
  - apply (sl_update_hc_sound h sc); assumption.
Qed.

Theorem sl_assign_lval_hc_invalidate_sound :
  forall h sc ents olv z_lv z_ind ov exact volatile scalar s st st',
  wf_sl_hc_hooks h -> wf_state sc s -> Forall (entry_wf sc) ents -> wf_zone z_lv ->
  gamma_state s st -> Forall (entry_sound st) ents ->
  (olv = None \/ volatile || negb scalar = true \/ ov = None) ->
  agree_outside z_lv st st' -> live_same st st' ->
  gamma_state (sl_assign_lval_hc h ents olv z_lv z_ind ov exact volatile scalar s) st'.
Proof.
  intros h sc ents olv z_lv z_ind ov exact volatile scalar s st st' Hh Hw He Hz Hg Hes Hc Ho Hl.
  assert (Hk : gamma_state (sl_store_indeterminate_hc h z_lv (sl_update_hc h ents s)) st').
  { apply (sl_kill_hc_sound h sc z_lv _ st st'); try assumption.
    - apply sl_update_hc_wf; assumption.
    - apply (sl_update_hc_sound h sc); assumption. }
  destruct olv as [lv |]; simpl; [| exact Hk].
  unfold sl_assign_hc.
  destruct (volatile || negb scalar); [exact Hk |].
  destruct Hc as [Hnone | [Hvs | Hov]]; try discriminate.
  subst ov. exact Hk.
Qed.

Definition sl_logic_assign_hc (h : sl_hc_hooks) (z : zone) (s : sl_state) : sl_state :=
  sl_kill_hc h z s.

Definition sl_enter_scope_hc (h : sl_hc_hooks) (vars : list base_id) (s : sl_state) : sl_state :=
  sl_remove_bases_hc h vars s.

Definition sl_leave_scope_hc (h : sl_hc_hooks) (vars : list base_id) (s : sl_state) : sl_state :=
  sl_remove_bases_hc h vars s.

Definition sl_free_hc (h : sl_hc_hooks) (bs : list base_id) (s : sl_state) : sl_state :=
  sl_remove_bases_hc h bs s.

Definition sl_overwrite_hc (h : sl_hc_hooks) (bs : list base_id) (s : sl_state) : sl_state :=
  sl_remove_by_deps_hc h bs s.

(** Unified [D.logic_assign] dispatch handling [Frees] (top or base list) vs
    ordinary [assigns] zone kill (moving the [#59] dispatch into Rocq). *)
Definition sl_logic_assign_dispatch_hc (h : sl_hc_hooks) (is_free : bool)
    (free_bases : option (list base_id)) (z : zone) (s : sl_state) : sl_state :=
  if is_free then
    match free_bases with
    | None => sl_top
    | Some bs => sl_free_hc h bs s
    end
  else sl_logic_assign_hc h z s.

Theorem sl_logic_assign_dispatch_hc_wf : forall h sc is_free free_bases z s,
  wf_sl_hc_hooks h -> wf_state sc s ->
  wf_state sc (sl_logic_assign_dispatch_hc h is_free free_bases z s).
Proof.
  intros h sc [|] [bs |] z s Hh Hw; simpl.
  - apply sl_remove_bases_hc_wf; assumption.
  - apply sl_top_wf.
  - apply sl_kill_hc_wf; assumption.
  - apply sl_kill_hc_wf; assumption.
Qed.

Theorem sl_logic_assign_dispatch_free_hc_sound : forall h sc free_bases bs z s st,
  wf_sl_hc_hooks h -> wf_state sc s -> gamma_state s st ->
  (forall bs', free_bases = Some bs' -> forall b, In b bs -> In b bs') ->
  gamma_state (sl_logic_assign_dispatch_hc h true free_bases z s) (cm_kill bs st).
Proof.
  intros h sc [bs' |] bs z s st Hh Hw Hg Hsub; simpl; [| apply sl_top_sound].
  apply (sl_remove_bases_hc_sound h sc bs' s st _ Hh Hw Hg).
  intros b Hn. apply cm_kill_base_frame. intro Hin. apply Hn. exact (Hsub bs' eq_refl b Hin).
Qed.

Definition sl_start_call_hc (h : sl_hc_hooks) (ents : list val_entry)
    (rec_bases : option (list base_id)) (s : sl_state) : sl_state :=
  let s0 := sl_update_hc h ents s in
  match rec_bases with
  | None => s0
  | Some D => sl_remove_bases_hc h D s0
  end.

Definition sl_finalize_call_hc (h : sl_hc_hooks) (rec_bases : option (list base_id))
    (post : sl_state) : sl_state :=
  match rec_bases with
  | None => post
  | Some D => sl_remove_bases_hc h D post
  end.

Theorem sl_start_call_hc_wf : forall h sc ents rec_bases s,
  wf_sl_hc_hooks h -> Forall (entry_wf sc) ents -> wf_state sc s ->
  wf_state sc (sl_start_call_hc h ents rec_bases s).
Proof.
  intros h sc ents [D |] s Hh He Hw; simpl.
  - apply sl_remove_bases_hc_wf; [exact Hh | apply sl_update_hc_wf; assumption].
  - apply sl_update_hc_wf; assumption.
Qed.

Theorem sl_start_recursive_call_hc_sound : forall h sc ents D sg s st st',
  wf_sl_hc_hooks h -> Forall (entry_wf sc) ents -> wf_state sc s ->
  Forall (entry_sound st) ents -> gamma_state s st ->
  involutive sg -> (forall b, ~ In b D -> sg b = b) ->
  base_frame D (cm_rename sg st) st' ->
  gamma_state (sl_start_call_hc h ents (Some D) s) st'.
Proof.
  intros h sc ents D sg s st st' Hh Hew Hw He Hg Hi Hfix Hb. unfold sl_start_call_hc.
  pose proof (sl_update_hc_wf h sc ents s Hh Hew Hw) as Hw0.
  pose proof (sl_update_hc_sound h sc ents s st Hh Hw Hew He Hg) as Hg0.
  intros k v z Hv Hz.
  destruct (sl_remove_bases_hc_kept h sc D _ k v z Hh Hw0 Hv Hz) as (Hv0 & Hz0 & Hzd & Hkd & Hvd).
  destruct Hw0 as (_ & _ & _ & _ & W1 & _). destruct (W1 k v Hv0) as (_ & Hc & _ & _).
  apply (key_valid_frame_bases (cm_rename sg st) st' k v z D); try assumption.
  exact (key_valid_rename sg D st k v z Hi Hfix (Hg0 k v z Hv0 Hz0) Hc Hzd Hkd Hvd).
Qed.

Theorem sl_finalize_call_hc_wf : forall h sc rec_bases post,
  wf_sl_hc_hooks h -> wf_state sc post ->
  wf_state sc (sl_finalize_call_hc h rec_bases post).
Proof.
  intros h sc [D |] post Hh Hw; simpl; [apply sl_remove_bases_hc_wf; assumption | exact Hw].
Qed.

Theorem sl_finalize_recursive_call_hc_sound : forall h sc D sg post st st',
  wf_sl_hc_hooks h -> wf_state sc post -> gamma_state post st ->
  involutive sg -> (forall b, ~ In b D -> sg b = b) ->
  base_frame D (cm_rename sg st) st' ->
  gamma_state (sl_finalize_call_hc h (Some D) post) st'.
Proof.
  intros h sc D sg post st st' Hh Hw Hg Hi Hfix Hb k v z Hv Hz.
  destruct (sl_remove_bases_hc_kept h sc D post k v z Hh Hw Hv Hz) as (Hv0 & Hz0 & Hzd & Hkd & Hvd).
  destruct Hw as (_ & _ & _ & _ & W1 & _). destruct (W1 k v Hv0) as (_ & Hc & _ & _).
  apply (key_valid_frame_bases (cm_rename sg st) st' k v z D); try assumption.
  exact (key_valid_rename sg D st k v z Hi Hfix (Hg k v z Hv0 Hz0) Hc Hzd Hkd Hvd).
Qed.

(** ========================================================================= *)
(** Section 2: Raw CIL/Eva expression & lvalue lowering into [sym_expr]       *)
(** ========================================================================= *)

Inductive sl_raw_typ : Type :=
| SRTInt (bits : Z) (signed : bool) (is_bool : bool)
| SRTFloat (is_double : bool)
| SRTPtr (elt_bytes : option Z)
| SRTOther.

Inductive sl_raw_unop : Type :=
| SRUNeg | SRUBNot | SRULNot.

Inductive sl_raw_binop : Type :=
| SRBPlusA | SRBMinusA | SRBMult | SRBDiv | SRBMod
| SRBBAnd | SRBBOr | SRBBXor
| SRBLt | SRBGt | SRBLe | SRBGe | SRBEq | SRBNe
| SRBPlusPI (elt_bytes : option Z)
| SRBMinusPI (elt_bytes : option Z)
| SRBOther.

Inductive sl_cexp : Type :=
| SCEConstInt (v bits : Z) (signed : bool)
| SCEConstFloat (bits : Z) (is_double : bool) (exact : bool)
| SCELval (tag : Z) (lv : sl_clval)
| SCEUnOp (op : sl_raw_unop) (e : sl_cexp) (ty : sl_raw_typ)
| SCEBinOp (op : sl_raw_binop) (e1 e2 : sl_cexp) (ty : sl_raw_typ)
| SCECast (ty : sl_raw_typ) (e : sl_cexp)
| SCEAddrOf (lv : sl_clval)
| SCEOther
with sl_clval : Type :=
| SCLVar (bid : base_id) (ty : sl_raw_typ) (vol : bool) (off : sl_coffset)
| SCLMem (ptr : sl_cexp) (ptr_is_ptr : bool) (ty : sl_raw_typ) (vol : bool) (off : sl_coffset)
with sl_coffset : Type :=
| SCONoOffset
| SCOField (is_bitfield : bool) (bit_offset : option Z) (rest : sl_coffset)
| SCOIndex (idx : sl_cexp) (elt_bytes : option Z) (rest : sl_coffset).

Definition sl_i64 : scalar_ty := TyInt 64 true.

Definition sl_zconst (n : Z) : sym_expr := EConstInt n 64 true.

Definition sl_scale (s : sym_expr) (n : Z) : sym_expr :=
  EBinOp BMul (ECast sl_i64 s) (sl_zconst n) sl_i64.

Definition is_int_scalar_ty (t : scalar_ty) : bool :=
  match t with TyInt _ _ => true | _ => false end.

Definition is_ptr_scalar_ty (t : scalar_ty) : bool :=
  match t with TyPtr => true | _ => false end.

Definition sl_raw_typ_is_bool (t : sl_raw_typ) : bool :=
  match t with SRTInt _ _ true => true | _ => false end.

Definition lower_raw_typ (t : sl_raw_typ) : option scalar_ty :=
  match t with
  | SRTInt bits signed is_bool =>
      Some (if is_bool then TyInt 1 false else TyInt bits signed)
  | SRTFloat d => Some (TyFloat d)
  | SRTPtr _ => Some TyPtr
  | SRTOther => None
  end.

Definition lower_raw_unop (op : sl_raw_unop) : unop :=
  match op with
  | SRUNeg => UNeg
  | SRUBNot => UBitNot
  | SRULNot => ULNot
  end.

Definition lower_arith_binop (op : sl_raw_binop) : option binop :=
  match op with
  | SRBPlusA => Some BAdd
  | SRBMinusA => Some BSub
  | SRBMult => Some BMul
  | SRBDiv => Some BDiv
  | SRBMod => Some BMod
  | SRBBAnd => Some BBitAnd
  | SRBBOr => Some BBitOr
  | SRBBXor => Some BBitXor
  | SRBLt => Some BLt
  | SRBGt => Some BGt
  | SRBLe => Some BLe
  | SRBGe => Some BGe
  | SRBEq => Some BEq
  | SRBNe => Some BNe
  | _ => None
  end.

(** Pure tagged lowering: returns [(sym_expr, recorded_lvals)] where each
    recorded pair [(s, tag)] identifies an lvalue read encountered during
    lowering so the adapter can answer [imprecise_loc]/[imprecise_val]
    without any callbacks or mutable refs. *)
Fixpoint lower_cexp_tagged (e : sl_cexp) : option (sym_expr * list (sym_expr * Z)) :=
  match e with
  | SCEConstInt v bits signed =>
      Some (EConstInt v bits signed, [])
  | SCEConstFloat bits is_double exact =>
      if is_double || exact then Some (EConstFloat bits is_double, [])
      else None
  | SCELval tag lv =>
      match lower_clval_tagged lv with
      | None => None
      | Some (s, recs) => Some (s, (s, tag) :: recs)
      end
  | SCEUnOp op e1 t =>
      match lower_raw_typ t, lower_cexp_tagged e1 with
      | Some ty, Some (s1, r1) =>
          if is_int_scalar_ty ty && is_int_scalar_ty (expr_ty s1) && negb (sl_raw_typ_is_bool t)
          then Some (EUnOp (lower_raw_unop op) s1 ty, r1)
          else None
      | _, _ => None
      end
  | SCEBinOp (SRBPlusPI (Some sz)) e1 e2 _ =>
      match lower_cexp_tagged e1, lower_cexp_tagged e2 with
      | Some (s1, r1), Some (s2, r2) =>
          if is_ptr_scalar_ty (expr_ty s1) && is_int_scalar_ty (expr_ty s2)
          then Some (EBinOp BAdd s1 (sl_scale s2 sz) TyPtr, r1 ++ r2)
          else None
      | _, _ => None
      end
  | SCEBinOp (SRBMinusPI (Some sz)) e1 e2 _ =>
      match lower_cexp_tagged e1, lower_cexp_tagged e2 with
      | Some (s1, r1), Some (s2, r2) =>
          if is_ptr_scalar_ty (expr_ty s1) && is_int_scalar_ty (expr_ty s2)
          then Some (EBinOp BSub s1 (sl_scale s2 sz) TyPtr, r1 ++ r2)
          else None
      | _, _ => None
      end
  | SCEBinOp op e1 e2 t =>
      match lower_arith_binop op, lower_raw_typ t, lower_cexp_tagged e1, lower_cexp_tagged e2 with
      | Some bop, Some ty, Some (s1, r1), Some (s2, r2) =>
          if is_int_scalar_ty ty && negb (sl_raw_typ_is_bool t)
             && is_int_scalar_ty (expr_ty s1) && is_int_scalar_ty (expr_ty s2)
          then Some (EBinOp bop s1 s2 ty, r1 ++ r2)
          else None
      | _, _, _, _ => None
      end
  | SCECast t e1 =>
      match lower_raw_typ t, lower_cexp_tagged e1 with
      | Some ty, Some (s1, r1) =>
          match ty, expr_ty s1 with
          | TyInt _ _, TyInt _ _ =>
              if negb (sl_raw_typ_is_bool t) then Some (ECast ty s1, r1) else None
          | TyFloat d1, TyFloat d2 =>
              if Bool.eqb d1 d2 then Some (ECast ty s1, r1) else None
          | TyPtr, TyPtr => Some (ECast ty s1, r1)
          | _, _ => None
          end
      | _, _ => None
      end
  | SCEAddrOf lv => lower_caddr_tagged lv
  | SCEOther => None
  end
with lower_caddr_tagged (lv : sl_clval) : option (sym_expr * list (sym_expr * Z)) :=
  match lv with
  | SCLVar bid _ _ off =>
      lower_coffset_tagged (EAddrOf (ELVar bid TyPtr false)) [] off
  | SCLMem ptr ptr_is_ptr _ _ off =>
      if ptr_is_ptr then
        match lower_cexp_tagged ptr with
        | Some (sp, rp) =>
            if is_ptr_scalar_ty (expr_ty sp) then lower_coffset_tagged sp rp off else None
        | None => None
        end
      else None
  end
with lower_coffset_tagged (base : sym_expr) (recs : list (sym_expr * Z))
    (off : sl_coffset) : option (sym_expr * list (sym_expr * Z)) :=
  match off with
  | SCONoOffset => Some (base, recs)
  | SCOField is_bf obits rest =>
      if is_bf then None
      else
        match obits with
        | None => None
        | Some bits =>
            if Z.eqb (bits mod 8) 0 then
              lower_coffset_tagged (EBinOp BAdd base (sl_zconst (bits / 8)) TyPtr) recs rest
            else None
        end
  | SCOIndex idx osz rest =>
      match osz, lower_cexp_tagged idx with
      | Some sz, Some (si, ri) =>
          if is_int_scalar_ty (expr_ty si) then
            lower_coffset_tagged (EBinOp BAdd base (sl_scale si sz) TyPtr) (recs ++ ri) rest
          else None
      | _, _ => None
      end
  end
with lower_clval_tagged (lv : sl_clval) : option (sym_expr * list (sym_expr * Z)) :=
  match lv with
  | SCLVar bid t vol SCONoOffset =>
      match lower_raw_typ t with
      | Some ty => Some (ELVar bid ty vol, [])
      | None => None
      end
  | SCLVar bid t vol off =>
      match lower_raw_typ t, lower_coffset_tagged (EAddrOf (ELVar bid TyPtr false)) [] off with
      | Some ty, Some (a, recs) => Some (ELMem a ty vol, recs)
      | _, _ => None
      end
  | SCLMem ptr ptr_ok t vol off =>
      if ptr_ok then
        match lower_raw_typ t, lower_cexp_tagged ptr with
        | Some ty, Some (sp, rp) =>
            if is_ptr_scalar_ty (expr_ty sp) then
              match lower_coffset_tagged sp rp off with
              | Some (a, recs) => Some (ELMem a ty vol, recs)
              | None => None
              end
            else None
        | _, _ => None
        end
      else None
  end.

Definition lower_cexp (e : sl_cexp) : option sym_expr :=
  option_map fst (lower_cexp_tagged e).

Definition lower_clval (lv : sl_clval) : option sym_expr :=
  option_map fst (lower_clval_tagged lv).

Theorem lower_clval_is_lval : forall lv s recs,
  lower_clval_tagged lv = Some (s, recs) -> is_lval s = true.
Proof.
  intros [bid t vol [| bf ob r | idx osz r] | ptr pok t vol off] s recs H;
    cbn [lower_clval_tagged] in H.
  - destruct (lower_raw_typ t); try discriminate. inversion H; subst; reflexivity.
  - destruct (lower_raw_typ t); try discriminate.
    destruct (lower_coffset_tagged _ _ _) as [[a ra] |]; try discriminate.
    inversion H; subst; reflexivity.
  - destruct (lower_raw_typ t); try discriminate.
    destruct (lower_coffset_tagged _ _ _) as [[a ra] |]; try discriminate.
    inversion H; subst; reflexivity.
  - destruct pok; [| discriminate].
    destruct (lower_raw_typ t); [| discriminate].
    destruct (lower_cexp_tagged ptr) as [[sp rp] |]; [| discriminate].
    destruct (is_ptr_scalar_ty (expr_ty sp)); [| discriminate].
    destruct (lower_coffset_tagged sp rp off) as [[a ra] |]; [| discriminate].
    inversion H; subst; reflexivity.
Qed.

Theorem lower_cexp_bool_cast_rejected : forall bits s e,
  lower_cexp_tagged (SCECast (SRTInt bits s true) e) = None.
Proof.
  intros bits s e. simpl.
  destruct (lower_cexp_tagged e) as [[s1 r1] |]; [| reflexivity].
  destruct (expr_ty s1); reflexivity.
Qed.

Theorem lower_cexp_inexact_float32_rejected : forall bits,
  lower_cexp_tagged (SCEConstFloat bits false false) = None.
Proof. intros bits. reflexivity. Qed.

Theorem lower_coffset_bitfield_rejected : forall base recs obits rest,
  lower_coffset_tagged base recs (SCOField true obits rest) = None.
Proof. intros base recs obits rest. reflexivity. Qed.

Theorem lower_coffset_unaligned_rejected : forall base recs bits rest,
  bits mod 8 <> 0 ->
  lower_coffset_tagged base recs (SCOField false (Some bits) rest) = None.
Proof.
  intros base recs bits rest Hne. simpl.
  destruct (Z.eqb_spec (bits mod 8) 0); [contradiction | reflexivity].
Qed.

Theorem lower_coffset_preserves_ptr : forall off base recs s recs',
  expr_ty base = TyPtr ->
  lower_coffset_tagged base recs off = Some (s, recs') ->
  expr_ty s = TyPtr.
Proof.
  induction off as [| is_bf obits rest IH | idx osz rest IH]; intros base recs s recs' Hty H; simpl in H.
  - inversion H; subst. exact Hty.
  - destruct is_bf; [discriminate |].
    destruct obits as [bits |]; [| discriminate].
    destruct (Z.eqb (bits mod 8) 0); [| discriminate].
    eapply IH; [| exact H]; reflexivity.
  - destruct osz as [sz |]; [| discriminate].
    destruct (lower_cexp_tagged idx) as [[si ri] |]; [| discriminate].
    destruct (is_int_scalar_ty (expr_ty si)); [| discriminate].
    eapply IH; [| exact H]; reflexivity.
Qed.

Theorem lower_caddr_is_ptr : forall lv s recs,
  lower_caddr_tagged lv = Some (s, recs) -> expr_ty s = TyPtr.
Proof.
  intros [bid t vol off | ptr pok t vol off] s recs H; simpl in H.
  - eapply lower_coffset_preserves_ptr; [| exact H]; reflexivity.
  - destruct pok; [| discriminate].
    destruct (lower_cexp_tagged ptr) as [[sp rp] |]; [| discriminate].
    destruct (expr_ty sp) eqn:Et; simpl in H; try discriminate.
    exact (lower_coffset_preserves_ptr off sp rp s recs Et H).
Qed.

(** ========================================================================= *)
(** Section 3: Sound bit-to-byte floor coarsening for zones                   *)
(** ========================================================================= *)

(** Sound conversion of Frama-C bit-level [Memory_zone] entries into the
    byte-offset [zone] of [SymbolicLocs_core]: each bit interval [[lo, hi]]
    is coarsened via floor division [[lo / 8, hi / 8]], and a [None] entry
    represents [IItvTop] (entire base). *)
Definition byte_of_bit (b : Z) : Z := Z.div b 8.

Definition zone_of_bit_entry (b : base_id) (oranges : option (list (Z * Z))) : zone :=
  if Z.ltb b 0 then z_bottom
  else
    match oranges with
    | None => z_inject b IItvTop
    | Some rs =>
        fold_left (fun acc p =>
          let lo := byte_of_bit (fst p) in
          let hi := byte_of_bit (snd p) in
          if Z.leb lo hi then z_join acc (z_inject b (IItvList [(lo, hi)])) else acc)
          rs z_bottom
    end.

Definition zone_of_bit_entries (entries : list (base_id * option (list (Z * Z)))) : zone :=
  fold_left (fun acc e => z_join acc (zone_of_bit_entry (fst e) (snd e))) entries z_bottom.

Lemma wf_itvs_single : forall lo hi, lo <= hi -> wf_itvs (IItvList [(lo, hi)]).
Proof.
  intros lo hi Hle. simpl. split; [discriminate | split; [exact Hle | exact I]].
Qed.

Lemma zone_of_bit_entry_wf : forall b oranges,
  wf_zone (zone_of_bit_entry b oranges).
Proof.
  intros b oranges. unfold zone_of_bit_entry.
  destruct (Z.ltb_spec b 0) as [Hneg | Hnn]; [exact z_bottom_wf |].
  destruct oranges as [rs |].
  - assert (Hfold : forall l acc, wf_zone acc ->
              wf_zone (fold_left (fun acc0 p =>
                let lo := byte_of_bit (fst p) in
                let hi := byte_of_bit (snd p) in
                if Z.leb lo hi then z_join acc0 (z_inject b (IItvList [(lo, hi)])) else acc0)
                l acc)).
    { induction l as [| [lo0 hi0] r IH]; intros acc Hacc; simpl; [exact Hacc |].
      apply IH. destruct (Z.leb_spec (byte_of_bit lo0) (byte_of_bit hi0)) as [Hle | Hgt]; [| exact Hacc].
      apply z_join_wf; [exact Hacc | apply z_inject_wf; [exact Hnn | apply wf_itvs_single; exact Hle]]. }
    apply Hfold. exact z_bottom_wf.
  - apply z_inject_wf; [exact Hnn | exact I].
Qed.

Theorem zone_of_bit_entries_wf : forall entries,
  wf_zone (zone_of_bit_entries entries).
Proof.
  intro entries. unfold zone_of_bit_entries.
  assert (Hfold : forall l acc, wf_zone acc ->
            wf_zone (fold_left (fun acc0 e => z_join acc0 (zone_of_bit_entry (fst e) (snd e))) l acc)).
  { induction l as [| [b or] r IH]; intros acc Hacc; simpl; [exact Hacc |].
    apply IH. apply z_join_wf; [exact Hacc | apply zone_of_bit_entry_wf]. }
  apply Hfold. exact z_bottom_wf.
Qed.

Theorem byte_of_bit_mono : forall x y,
  x <= y -> byte_of_bit x <= byte_of_bit y.
Proof.
  intros x y Hxy. unfold byte_of_bit. apply Z.div_le_mono; lia.
Qed.

Theorem zone_of_bit_entry_sound : forall b rs lo hi bit_pos,
  0 <= b -> In (lo, hi) rs -> lo <= bit_pos <= hi ->
  gamma_zone (zone_of_bit_entry b (Some rs)) b (byte_of_bit bit_pos).
Proof.
  intros b rs lo hi bit_pos Hnn Hin Hrange. unfold zone_of_bit_entry.
  destruct (Z.ltb_spec b 0); [lia |].
  assert (Hmono : forall l acc, wf_zone acc ->
            gamma_zone acc b (byte_of_bit bit_pos) ->
            gamma_zone (fold_left (fun acc0 p =>
              let lo0 := byte_of_bit (fst p) in
              let hi0 := byte_of_bit (snd p) in
              if Z.leb lo0 hi0 then z_join acc0 (z_inject b (IItvList [(lo0, hi0)])) else acc0)
              l acc) b (byte_of_bit bit_pos)).
  { induction l as [| [a c] r IH]; intros acc Hacc Hg; simpl; [exact Hg |].
    destruct (Z.leb_spec (byte_of_bit a) (byte_of_bit c)) as [Hle | Hgt].
    - assert (Hz : wf_zone (z_inject b (IItvList [(byte_of_bit a, byte_of_bit c)])))
        by (apply z_inject_wf; [exact Hnn | apply wf_itvs_single; exact Hle]).
      apply IH; [apply z_join_wf; assumption | apply z_join_sound; [exact Hacc | exact Hz | left; exact Hg]].
    - apply IH; assumption. }
  assert (Hfind : forall l acc, wf_zone acc -> In (lo, hi) l ->
            gamma_zone (fold_left (fun acc0 p =>
              let lo0 := byte_of_bit (fst p) in
              let hi0 := byte_of_bit (snd p) in
              if Z.leb lo0 hi0 then z_join acc0 (z_inject b (IItvList [(lo0, hi0)])) else acc0)
              l acc) b (byte_of_bit bit_pos)).
  { induction l as [| [a c] r IH]; intros acc Hacc Hinl; simpl in *; [contradiction |].
    destruct Hinl as [Heq | Hr].
    - inversion Heq; subst a c.
      assert (Hle1 : byte_of_bit lo <= byte_of_bit bit_pos) by (apply byte_of_bit_mono; lia).
      assert (Hle2 : byte_of_bit bit_pos <= byte_of_bit hi) by (apply byte_of_bit_mono; lia).
      assert (Hle : byte_of_bit lo <= byte_of_bit hi) by lia.
      destruct (Z.leb_spec (byte_of_bit lo) (byte_of_bit hi)) as [_ | Hbad]; [| lia].
      assert (Hz : wf_zone (z_inject b (IItvList [(byte_of_bit lo, byte_of_bit hi)])))
        by (apply z_inject_wf; [exact Hnn | apply wf_itvs_single; exact Hle]).
      apply Hmono; [apply z_join_wf; assumption |].
      apply z_join_sound; [exact Hacc | exact Hz | right].
      apply z_inject_iff. split; [reflexivity | simpl; left; lia].
    - destruct (Z.leb_spec (byte_of_bit a) (byte_of_bit c)) as [Hle | Hgt].
      + assert (Hz : wf_zone (z_inject b (IItvList [(byte_of_bit a, byte_of_bit c)])))
          by (apply z_inject_wf; [exact Hnn | apply wf_itvs_single; exact Hle]).
        apply IH; [apply z_join_wf; assumption | exact Hr].
      + apply IH; assumption. }
  apply Hfind; [exact z_bottom_wf | exact Hin].
Qed.

(** ========================================================================= *)
(** Section 4: Canonical state comparison, equality, hashing & sorted views   *)
(** ========================================================================= *)

Fixpoint cmp_list {A : Type} (f : A -> A -> comparison) (l1 l2 : list A) : comparison :=
  match l1, l2 with
  | [], [] => Eq
  | [], _ => Lt
  | _, [] => Gt
  | a :: r1, b :: r2 => lex_cmp (f a b) (cmp_list f r1 r2)
  end.

Definition cmp_opt {A : Type} (f : A -> A -> comparison) (o1 o2 : option A) : comparison :=
  match o1, o2 with
  | None, None => Eq
  | None, Some _ => Lt
  | Some _, None => Gt
  | Some x, Some y => f x y
  end.

Definition cmp_pair {A B : Type} (f : A -> A -> comparison) (g : B -> B -> comparison)
    (p1 p2 : A * B) : comparison :=
  lex_cmp (f (fst p1) (fst p2)) (g (snd p1) (snd p2)).

Definition fval_cmp {prec emax : Z} (f1 f2 : FvalSpec.fval prec emax) : comparison :=
  match f1, f2 with
  | FvalSpec.FNaN, FvalSpec.FNaN => Eq
  | FvalSpec.FNaN, FvalSpec.FItv _ _ _ => Lt
  | FvalSpec.FItv _ _ _, FvalSpec.FNaN => Gt
  | FvalSpec.FItv lo1 hi1 n1, FvalSpec.FItv lo2 hi2 n2 =>
      lex_cmp (FvalFloat.flt_total_compare prec emax lo1 lo2)
        (lex_cmp (FvalFloat.flt_total_compare prec emax hi1 hi2) (bool_cmp n1 n2))
  end.

Definition ival_tag (v : CvalTypes.ival) : Z :=
  match v with
  | CvalTypes.ISet _ => 0
  | CvalTypes.IFloat32 _ => 1
  | CvalTypes.IFloat64 _ => 2
  | CvalTypes.ITop _ => 3
  end.

Definition ival_cmp (v1 v2 : CvalTypes.ival) : comparison :=
  match v1, v2 with
  | CvalTypes.ISet l1, CvalTypes.ISet l2 => cmp_list Z.compare l1 l2
  | CvalTypes.IFloat32 f1, CvalTypes.IFloat32 f2 => fval_cmp f1 f2
  | CvalTypes.IFloat64 f1, CvalTypes.IFloat64 f2 => fval_cmp f1 f2
  | CvalTypes.ITop i1, CvalTypes.ITop i2 =>
      lex_cmp (cmp_opt Z.compare (IvalSpec.min i1) (IvalSpec.min i2))
        (lex_cmp (cmp_opt Z.compare (IvalSpec.max i1) (IvalSpec.max i2))
          (lex_cmp (Z.compare (IvalSpec.rem i1) (IvalSpec.rem i2))
                   (Z.compare (IvalSpec.modu i1) (IvalSpec.modu i2))))
  | _, _ => Z.compare (ival_tag v1) (ival_tag v2)
  end.

Definition base_set_cmp (b1 b2 : CvalTypes.base_set) : comparison :=
  match b1, b2 with
  | CvalTypes.BSTop, CvalTypes.BSTop => Eq
  | CvalTypes.BSTop, CvalTypes.BSFin _ => Lt
  | CvalTypes.BSFin _, CvalTypes.BSTop => Gt
  | CvalTypes.BSFin l1, CvalTypes.BSFin l2 => cmp_list Z.compare l1 l2
  end.

Definition aval_cmp (v1 v2 : aval) : comparison :=
  match v1, v2 with
  | CvalTypes.CVTop s1 o1, CvalTypes.CVTop s2 o2 =>
      lex_cmp (base_set_cmp s1 s2) (Z.compare o1 o2)
  | CvalTypes.CVTop _ _, CvalTypes.CVMap _ => Lt
  | CvalTypes.CVMap _, CvalTypes.CVTop _ _ => Gt
  | CvalTypes.CVMap m1, CvalTypes.CVMap m2 => cmp_list (cmp_pair Z.compare ival_cmp) m1 m2
  end.

Definition itvs_cmp (i1 i2 : int_intervals) : comparison :=
  match i1, i2 with
  | IItvBot, IItvBot => Eq
  | IItvBot, _ => Lt
  | _, IItvBot => Gt
  | IItvTop, IItvTop => Eq
  | IItvTop, _ => Lt
  | _, IItvTop => Gt
  | IItvList l1, IItvList l2 => cmp_list (cmp_pair Z.compare Z.compare) l1 l2
  end.

Definition zone_cmp (z1 z2 : zone) : comparison :=
  match z1, z2 with
  | ZTop s1 o1, ZTop s2 o2 => lex_cmp (base_set_cmp s1 s2) (Z.compare o1 o2)
  | ZTop _ _, ZMap _ => Lt
  | ZMap _, ZTop _ _ => Gt
  | ZMap m1, ZMap m2 => cmp_list (cmp_pair Z.compare itvs_cmp) m1 m2
  end.

(** Canonical state comparison on [(sl_values, sl_zones)] in Patricia hash+key
    order (ignoring derived reverse indexes [sl_deps] and [sl_syn], matching
    native [Symbolic_locs.Memory.compare]). *)
Definition sl_state_cmp (s1 s2 : sl_state) : comparison :=
  lex_cmp
    (cmp_list (cmp_pair Z.compare (cmp_list (cmp_pair sym_expr_cmp aval_cmp)))
       (pt_to_list (sl_values s1)) (pt_to_list (sl_values s2)))
    (cmp_list (cmp_pair Z.compare (cmp_list (cmp_pair sym_expr_cmp zone_cmp)))
       (pt_to_list (sl_zones s1)) (pt_to_list (sl_zones s2))).

Definition sl_state_eqb (s1 s2 : sl_state) : bool :=
  match sl_state_cmp s1 s2 with Eq => true | _ => false end.

(** Pure 30-bit structural hash consistent with [sl_state_cmp]. *)
Definition sl_state_hash (s : sl_state) : Z :=
  pt_fold (fun hk b acc =>
    fold_left (fun h e => hash_mix h (sym_expr_hash (fst e))) b (hash_mix acc hk))
    (sl_values s) 19.

(** Sorted list view of [(sym_expr * aval)] for pretty-printing. *)
Fixpoint insert_sorted_kv {A : Type} (e : sym_expr * A) (l : list (sym_expr * A))
    : list (sym_expr * A) :=
  match l with
  | [] => [e]
  | e' :: r =>
      match sym_expr_cmp (fst e) (fst e') with
      | Gt => e' :: insert_sorted_kv e r
      | _ => e :: e' :: r
      end
  end.

Definition sl_values_sorted (s : sl_state) : list (sym_expr * aval) :=
  fold_left (fun acc e => insert_sorted_kv e acc) (kto_list (sl_values s)) [].

Lemma cmp_list_refl : forall A (f : A -> A -> comparison),
  (forall x, f x x = Eq) -> forall l, cmp_list f l l = Eq.
Proof.
  intros A f Hrefl l. induction l as [| x r IH]; simpl; [reflexivity |].
  rewrite Hrefl, IH. reflexivity.
Qed.

Lemma fval_cmp_refl : forall prec emax (f : FvalSpec.fval prec emax),
  1 < prec -> prec < emax -> fval_cmp f f = Eq.
Proof.
  intros prec emax [| lo hi n] Hp Hm; simpl; [reflexivity |].
  assert (Hlo : FvalFloat.flt_total_compare prec emax lo lo = Eq).
  { pose proof (proj2 (FvalFloat.flt_eqb_eq prec emax lo lo Hp Hm) eq_refl) as H.
    unfold FvalFloat.flt_eqb in H. destruct (FvalFloat.flt_total_compare prec emax lo lo);
      try reflexivity; discriminate. }
  assert (Hhi : FvalFloat.flt_total_compare prec emax hi hi = Eq).
  { pose proof (proj2 (FvalFloat.flt_eqb_eq prec emax hi hi Hp Hm) eq_refl) as H.
    unfold FvalFloat.flt_eqb in H. destruct (FvalFloat.flt_total_compare prec emax hi hi);
      try reflexivity; discriminate. }
  rewrite Hlo, Hhi, bool_cmp_refl. reflexivity.
Qed.

Lemma aval_cmp_refl : forall v, aval_cmp v v = Eq.
Proof.
  intros [bs o | m]; simpl.
  - destruct bs; simpl; [| rewrite (cmp_list_refl Z Z.compare Z.compare_refl)];
      rewrite Z.compare_refl; reflexivity.
  - apply cmp_list_refl. intros [k iv]. unfold cmp_pair; simpl. rewrite Z.compare_refl.
    destruct iv; simpl.
    + apply cmp_list_refl. apply Z.compare_refl.
    + apply fval_cmp_refl; lia.
    + apply fval_cmp_refl; lia.
    + destruct iv as [mn mx r md]; simpl.
      destruct mn; destruct mx; simpl; repeat rewrite Z.compare_refl; reflexivity.
Qed.

Lemma zone_cmp_refl : forall z, zone_cmp z z = Eq.
Proof.
  intros [bs o | m]; simpl.
  - destruct bs; simpl; [| rewrite (cmp_list_refl Z Z.compare Z.compare_refl)];
      rewrite Z.compare_refl; reflexivity.
  - apply cmp_list_refl. intros [k iv]. unfold cmp_pair; simpl. rewrite Z.compare_refl.
    destruct iv; simpl; try reflexivity.
    apply cmp_list_refl. intros [a b]. unfold cmp_pair; simpl. rewrite !Z.compare_refl. reflexivity.
Qed.

Theorem sl_state_cmp_refl : forall s, sl_state_cmp s s = Eq.
Proof.
  intro s. unfold sl_state_cmp.
  rewrite (cmp_list_refl _ _ (fun p =>
    eq_trans (f_equal (fun c => lex_cmp c _) (Z.compare_refl (fst p)))
             (cmp_list_refl _ _ (fun q =>
               eq_trans (f_equal (fun c => lex_cmp c _) (sym_expr_cmp_refl (fst q)))
                        (aval_cmp_refl (snd q))) (snd p)))).
  rewrite (cmp_list_refl _ _ (fun p =>
    eq_trans (f_equal (fun c => lex_cmp c _) (Z.compare_refl (fst p)))
             (cmp_list_refl _ _ (fun q =>
               eq_trans (f_equal (fun c => lex_cmp c _) (sym_expr_cmp_refl (fst q)))
                        (zone_cmp_refl (snd q))) (snd p)))).
  reflexivity.
Qed.

Theorem sl_state_eqb_refl : forall s, sl_state_eqb s s = true.
Proof.
  intro s. unfold sl_state_eqb. rewrite sl_state_cmp_refl. reflexivity.
Qed.
