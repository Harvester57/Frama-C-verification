(** * SymLocApi: the extracted interface of SymbolicLocs_core.

    Every [api_*] definition below is extracted to
    [extracted/symbolic_locs_core_rocq.{ml,mli}].  The theorems restate, on
    the API names, the soundness results proved in [SymLocTypes],
    [SymLocState] and [SymLocDomain]. *)

From Stdlib Require Import ZArith List Bool Lia.
From CvalueVerified Require CvalTypes CvalSpec CvalLattice.
From OffsetmapVerified Require Import IntIntervals.
From ModelVerified Require Import ModelTypes MemoryZone.
From HptmapVerified Require Import HptTree HptTreeOps.
From SymbolicLocsVerified Require Import SymLocTypes SymLocState SymLocDomain SymLocsCexp.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Expressions                                                               *)
(** ========================================================================= *)

Definition api_ty_int (bits : Z) (signed : bool) : scalar_ty := TyInt bits signed.
Definition api_ty_float (is_double : bool) : scalar_ty := TyFloat is_double.
Definition api_ty_ptr : scalar_ty := TyPtr.

Definition api_econst_int (v bits : Z) (signed : bool) : sym_expr :=
  EConstInt v bits signed.
Definition api_econst_float (bits64 : Z) (is_double : bool) : sym_expr :=
  EConstFloat bits64 is_double.
Definition api_elvar (vid : Z) (ty : scalar_ty) (vol : bool) : sym_expr :=
  ELVar vid ty vol.
Definition api_elmem (ptr : sym_expr) (ty : scalar_ty) (vol : bool) : sym_expr :=
  ELMem ptr ty vol.
Definition api_eaddrof (lv : sym_expr) : sym_expr := EAddrOf lv.
Definition api_eunop (op : unop) (e : sym_expr) (ty : scalar_ty) : sym_expr :=
  EUnOp op e ty.
Definition api_ebinop (op : binop) (e1 e2 : sym_expr) (ty : scalar_ty) : sym_expr :=
  EBinOp op e1 e2 ty.
Definition api_ecast (ty : scalar_ty) (e : sym_expr) : sym_expr := ECast ty e.

Definition api_is_lval (e : sym_expr) : bool := is_lval e.
Definition api_expr_ty (e : sym_expr) : scalar_ty := expr_ty e.
Definition api_expr_is_volatile (e : sym_expr) : bool := expr_is_volatile e.
Definition api_sym_expr_cmp (e1 e2 : sym_expr) : comparison := sym_expr_cmp e1 e2.
Definition api_sym_expr_eqb (e1 e2 : sym_expr) : bool := sym_expr_eqb e1 e2.
Definition api_sym_expr_hash (e : sym_expr) : Z := sym_expr_hash e.
Definition api_key_vars (e : sym_expr) : list Z := key_vars e.

(** ========================================================================= *)
(** Concrete values and memories                                              *)
(** ========================================================================= *)

Definition api_conc_int (z : Z) : conc := CCInt z.
Definition api_conc_ptr (b ofs : Z) : conc := CCPtr b ofs.
Definition api_conc_float (bits : Z) (is_double : bool) : conc := float_of_bits bits is_double.

(** Observation of a concrete value: [(tag, a, b)] with tag 0 = integer
    [a], 1 = binary32 with bit pattern [a], 2 = binary64 with bit pattern
    [a], 3 = pointer to base [a] at offset [b], 4 = other. *)
Definition api_conc_view (c : conc) : Z * (Z * Z) :=
  match c with
  | CvalTypes.CCInt z => (0, (z, 0))
  | CvalTypes.CCFloat32 f => (1, (IvalUnified.flt32_to_bits f, 0))
  | CvalTypes.CCFloat64 f => (2, (IvalUnified.flt64_to_bits f, 0))
  | CvalTypes.CCPtr b o => (3, (b, o))
  | CvalTypes.CCGarbled _ => (4, (0, 0))
  end.

Definition api_wrap_int (v bits : Z) (signed : bool) : Z := wrap_int v bits signed.
Definition api_eval_unop (op : unop) (v : conc) (ty : scalar_ty) : option conc :=
  eval_unop op v ty.
Definition api_eval_binop (op : binop) (v1 v2 : conc) (ty : scalar_ty) : option conc :=
  eval_binop op v1 v2 ty.
Definition api_eval_cast (ty : scalar_ty) (v : conc) : option conc := eval_cast ty v.
Definition api_conc_eq (v1 v2 : conc) : option bool := conc_eq v1 v2.

Fixpoint mem_lookup (b p : Z) (l : list ((Z * Z) * conc)) : option conc :=
  match l with
  | [] => None
  | ((b', p'), c) :: r => if (b =? b') && (p =? p') then Some c else mem_lookup b p r
  end.

(** A memory given by its initialized cells and its dead bases. *)
Definition api_mem_make (cells : list ((Z * Z) * conc)) (dead : list Z) : cmem :=
  mk_cmem (fun b p => mem_lookup b p cells)
          (fun b => negb (existsb (Z.eqb b) dead)).

Definition api_mem_write (st : cmem) (b p : Z) (c : conc) : cmem := cm_write st b p c.
Definition api_mem_kill (bs : list Z) (st : cmem) : cmem := cm_kill bs st.
Definition api_mem_cell (st : cmem) (b p : Z) : option conc := cell st b p.
Definition api_raw_eval (st : cmem) (e : sym_expr) : option conc := raw_eval st e.
Definition api_eval_addr (st : cmem) (lv : sym_expr) : option (Z * Z) := eval_addr st lv.

(** ========================================================================= *)
(** Abstract values and zones                                                 *)
(** ========================================================================= *)

Definition api_aval_int (z : Z) : aval := CvalSpec.cv_inject_int z.
Definition api_aval_ints (zs : list Z) : aval := CvalTypes.CVMap [(0, CvalTypes.ISet zs)].
Definition api_aval_ptr (b ofs : Z) : aval := CvalTypes.CVMap [(b, CvalTypes.ISet [ofs])].
Definition api_aval_join (sc : Z) (v1 v2 : aval) : aval := CvalLattice.cv_join sc v1 v2.
Definition api_aval_is_included (v1 v2 : aval) : bool := CvalLattice.cv_is_included v1 v2.
Definition api_aval_bases (v : aval) : list Z := aval_base_list v.

Definition api_zone_bottom : zone := z_bottom.
Definition api_zone_base (b : Z) : zone := z_inject b IItvTop.
Definition api_zone_range (b lo hi : Z) : zone := z_inject b (IItvList [(lo, hi)]).
Definition api_zone_join (z1 z2 : zone) : zone := z_join z1 z2.
Definition api_zone_intersects (z1 z2 : zone) : bool := z_intersects z1 z2.
Definition api_zone_bases (z : zone) : list Z := zone_base_list z.

(** ========================================================================= *)
(** States                                                                    *)
(** ========================================================================= *)

Definition api_top : sl_state := sl_top.
Definition api_empty : sl_state := sl_empty.
Definition api_find (k : sym_expr) (s : sl_state) : option aval := sl_find k s.
Definition api_find_zone (k : sym_expr) (s : sl_state) : option zone := kfind k (sl_zones s).
Definition api_keys (s : sl_state) : list sym_expr := map fst (kto_list (sl_values s)).
Definition api_cardinal (s : sl_state) : Z := Z.of_nat (kcardinal (sl_values s)).
Definition api_deps_of (b : Z) (s : sl_state) : list sym_expr := bfind b (sl_deps s).
Definition api_syn_of (b : Z) (s : sl_state) : list sym_expr := bfind b (sl_syn s).

Definition api_add_key (k : sym_expr) (v : aval) (z : zone) (s : sl_state) : sl_state :=
  sl_add_key k v z s.
Definition api_remove_key (k : sym_expr) (s : sl_state) : sl_state := sl_remove_key k s.
Definition api_kill (z : zone) (s : sl_state) : sl_state := sl_kill z s.
Definition api_remove_bases (bs : list Z) (s : sl_state) : sl_state := sl_remove_bases bs s.
Definition api_prune (keep : sym_expr -> bool) (s : sl_state) : sl_state := sl_prune keep s.

Definition api_join (sc : Z) (s1 s2 : sl_state) : sl_state := sl_join sc s1 s2.
Definition api_widen (sc : Z) (hints : list Z) (s1 s2 : sl_state) : sl_state :=
  sl_widen sc hints s1 s2.
Definition api_narrow (s1 s2 : sl_state) : sl_state := sl_narrow s1 s2.
Definition api_is_included (s1 s2 : sl_state) : bool := sl_is_included s1 s2.

(** ========================================================================= *)
(** Domain                                                                    *)
(** ========================================================================= *)

Definition api_entry (k : sym_expr) (v : aval) (z : zone) : val_entry := mk_val_entry k v z.
Definition api_interesting_exp (imprecise_loc imprecise_val : sym_expr -> bool)
    (e : sym_expr) : bool := interesting_exp imprecise_loc imprecise_val e.

Definition api_update (ents : list val_entry) (s : sl_state) : sl_state := sl_update ents s.
Definition api_assume (ents : list val_entry) (s : sl_state) : sl_state := sl_assume ents s.
Definition api_extract (k : sym_expr) (s : sl_state) : option aval := sl_extract k s.

Definition api_store_value (lv : sym_expr) (z_lv z_ind : zone) (v : aval) (exact : bool)
    (s : sl_state) : sl_state := sl_store_value lv z_lv z_ind v exact s.
Definition api_store_indeterminate (z_lv : zone) (s : sl_state) : sl_state :=
  sl_store_indeterminate z_lv s.
Definition api_assign (ents : list val_entry) (lv : sym_expr) (z_lv z_ind : zone)
    (ov : option aval) (exact volatile scalar : bool) (s : sl_state) : sl_state :=
  sl_assign ents lv z_lv z_ind ov exact volatile scalar s.
Definition api_logic_assign (z : zone) (s : sl_state) : sl_state := sl_logic_assign z s.

Definition api_enter_scope (vars : list Z) (s : sl_state) : sl_state := sl_enter_scope vars s.
Definition api_leave_scope (vars : list Z) (s : sl_state) : sl_state := sl_leave_scope vars s.
Definition api_free (bs : list Z) (s : sl_state) : sl_state := sl_free bs s.
Definition api_overwrite (bs : list Z) (s : sl_state) : sl_state := sl_overwrite bs s.

Definition api_start_call (ents : list val_entry) (rec_bases : option (list Z))
    (s : sl_state) : sl_state := sl_start_call ents rec_bases s.
Definition api_finalize_call (rec_bases : option (list Z)) (post : sl_state) : sl_state :=
  sl_finalize_call rec_bases post.

Definition api_filter (bs : list Z) (s : sl_state) : sl_state := sl_filter bs s.
Definition api_rebuild (s : sl_state) : sl_state := sl_rebuild s.
Definition api_reuse (bs : list Z) (current_input previous_output : sl_state) : sl_state :=
  sl_reuse bs current_input previous_output.

(** Faithful models of the Frama-C 34.0~beta behaviour (no soundness
    theorem; see [NegativeWitnesses]). *)
Definition api_leave_scope_upstream (vars : list Z) (s : sl_state) : sl_state :=
  sl_leave_scope_upstream vars s.
Definition api_free_upstream (bs : list Z) (s : sl_state) : sl_state := sl_free_upstream bs s.
Definition api_start_call_upstream (ents : list val_entry) (rec_bases : option (list Z))
    (s : sl_state) : sl_state := sl_start_call_upstream ents rec_bases s.
Definition api_finalize_call_upstream (rec_bases : option (list Z)) (post : sl_state)
    : sl_state := sl_finalize_call_upstream rec_bases post.
Definition api_reuse_upstream (bs : list Z) (current_input previous_output : sl_state)
    : option sl_state := sl_reuse_upstream bs current_input previous_output.
Definition api_widen_upstream (sc : Z) (hints : list Z) (s1 s2 : sl_state) : sl_state :=
  sl_widen_upstream sc hints s1 s2.

(** ========================================================================= *)
(** Stage D hash-consed Hptmap_core operations and SymLocsCexp lowering       *)
(** ========================================================================= *)

Definition api_hc_default : sl_hc_hooks := sl_hc_default.
Definition api_add_key_hc (h : sl_hc_hooks) (k : sym_expr) (v : aval) (z : zone)
    (s : sl_state) : sl_state := sl_add_key_hc h k v z s.
Definition api_remove_key_hc (h : sl_hc_hooks) (k : sym_expr) (s : sl_state) : sl_state :=
  sl_remove_key_hc h k s.
Definition api_kill_hc (h : sl_hc_hooks) (z : zone) (s : sl_state) : sl_state :=
  sl_kill_hc h z s.
Definition api_remove_bases_hc (h : sl_hc_hooks) (bs : list Z) (s : sl_state) : sl_state :=
  sl_remove_bases_hc h bs s.
Definition api_prune_hc (h : sl_hc_hooks) (keep : sym_expr -> bool) (s : sl_state) : sl_state :=
  sl_prune_hc h keep s.
Definition api_join_hc (h : sl_hc_hooks) (sc : Z) (s1 s2 : sl_state) : sl_state :=
  sl_join_hc h sc s1 s2.
Definition api_widen_hc (h : sl_hc_hooks) (sc : Z) (hints : list Z) (s1 s2 : sl_state)
    : sl_state := sl_widen_hc h sc hints s1 s2.
Definition api_is_included_hc (h : sl_hc_hooks) (s1 s2 : sl_state) : bool :=
  sl_is_included_hc h s1 s2.
Definition api_update_hc (h : sl_hc_hooks) (ents : list val_entry) (s : sl_state) : sl_state :=
  sl_update_hc h ents s.
Definition api_assume_hc (h : sl_hc_hooks) (ents : list val_entry) (s : sl_state) : sl_state :=
  sl_assume_hc h ents s.
Definition api_store_value_hc (h : sl_hc_hooks) (lv : sym_expr) (z_lv z_ind : zone)
    (v : aval) (exact : bool) (s : sl_state) : sl_state :=
  sl_store_value_hc h lv z_lv z_ind v exact s.
Definition api_store_indeterminate_hc (h : sl_hc_hooks) (z_lv : zone) (s : sl_state)
    : sl_state := sl_store_indeterminate_hc h z_lv s.
Definition api_assign_hc (h : sl_hc_hooks) (ents : list val_entry) (lv : sym_expr)
    (z_lv z_ind : zone) (ov : option aval) (exact volatile scalar : bool)
    (s : sl_state) : sl_state :=
  sl_assign_hc h ents lv z_lv z_ind ov exact volatile scalar s.
Definition api_assign_lval_hc (h : sl_hc_hooks) (ents : list val_entry)
    (olv : option sym_expr) (z_lv z_ind : zone) (ov : option aval)
    (exact volatile scalar : bool) (s : sl_state) : sl_state :=
  sl_assign_lval_hc h ents olv z_lv z_ind ov exact volatile scalar s.
Definition api_logic_assign_hc (h : sl_hc_hooks) (z : zone) (s : sl_state) : sl_state :=
  sl_logic_assign_hc h z s.
Definition api_logic_assign_dispatch_hc (h : sl_hc_hooks) (is_free : bool)
    (free_bases : option (list Z)) (z : zone) (s : sl_state) : sl_state :=
  sl_logic_assign_dispatch_hc h is_free free_bases z s.
Definition api_enter_scope_hc (h : sl_hc_hooks) (vars : list Z) (s : sl_state) : sl_state :=
  sl_enter_scope_hc h vars s.
Definition api_leave_scope_hc (h : sl_hc_hooks) (vars : list Z) (s : sl_state) : sl_state :=
  sl_leave_scope_hc h vars s.
Definition api_free_hc (h : sl_hc_hooks) (bs : list Z) (s : sl_state) : sl_state :=
  sl_free_hc h bs s.
Definition api_overwrite_hc (h : sl_hc_hooks) (bs : list Z) (s : sl_state) : sl_state :=
  sl_overwrite_hc h bs s.
Definition api_start_call_hc (h : sl_hc_hooks) (ents : list val_entry)
    (rec_bases : option (list Z)) (s : sl_state) : sl_state :=
  sl_start_call_hc h ents rec_bases s.
Definition api_finalize_call_hc (h : sl_hc_hooks) (rec_bases : option (list Z))
    (post : sl_state) : sl_state :=
  sl_finalize_call_hc h rec_bases post.
Definition api_filter_hc (h : sl_hc_hooks) (bs : list Z) (s : sl_state) : sl_state :=
  sl_filter_hc h bs s.
Definition api_rebuild_hc (h : sl_hc_hooks) (s : sl_state) : sl_state :=
  sl_rebuild_hc h s.
Definition api_reuse_hc (h : sl_hc_hooks) (bs : list Z)
    (current_input previous_output : sl_state) : sl_state :=
  sl_reuse_hc h bs current_input previous_output.

Definition api_lower_cexp_tagged (e : sl_cexp) : option (sym_expr * list (sym_expr * Z)) :=
  lower_cexp_tagged e.
Definition api_lower_cexp (e : sl_cexp) : option sym_expr := lower_cexp e.
Definition api_lower_clval_tagged (lv : sl_clval) : option (sym_expr * list (sym_expr * Z)) :=
  lower_clval_tagged lv.
Definition api_lower_clval (lv : sl_clval) : option sym_expr := lower_clval lv.
Definition api_zone_of_bit_entries (entries : list (Z * option (list (Z * Z)))) : zone :=
  zone_of_bit_entries entries.
Definition api_state_cmp (s1 s2 : sl_state) : comparison := sl_state_cmp s1 s2.
Definition api_state_eqb (s1 s2 : sl_state) : bool := sl_state_eqb s1 s2.
Definition api_state_hash (s : sl_state) : Z := sl_state_hash s.
Definition api_values_sorted (s : sl_state) : list (sym_expr * aval) := sl_values_sorted s.

(** ========================================================================= *)
(** API-level theorems                                                        *)
(** ========================================================================= *)

Theorem api_mem_make_cell : forall cells dead b p,
  api_mem_cell (api_mem_make cells dead) b p =
  if existsb (Z.eqb b) dead then None else mem_lookup b p cells.
Proof.
  intros cells dead b p. unfold api_mem_cell, api_mem_make, cell. simpl.
  destruct (existsb (Z.eqb b) dead); reflexivity.
Qed.

Theorem api_top_wf : forall sc, wf_state sc api_top.
Proof. exact sl_top_wf. Qed.

Theorem api_top_sound : forall st, gamma_state api_top st.
Proof. exact sl_top_sound. Qed.

Theorem api_extract_sound : forall sc s st k v,
  wf_state sc s -> gamma_state s st ->
  api_extract k s = Some v ->
  exists c, api_raw_eval st k = Some c /\ gamma_aval v c /\ nd st c.
Proof. exact sl_extract_sound. Qed.

Theorem api_add_key_sound : forall k v z s st,
  wf_kmap (sl_values s) -> wf_kmap (sl_zones s) ->
  gamma_state s st -> key_valid st k v z -> gamma_state (api_add_key k v z s) st.
Proof. exact sl_add_key_sound. Qed.

Theorem api_kill_sound : forall sc z s st st',
  wf_state sc s -> wf_zone z -> gamma_state s st ->
  agree_outside z st st' -> live_same st st' ->
  gamma_state (api_kill z s) st'.
Proof. exact sl_kill_sound. Qed.

Theorem api_join_sound_l : forall sc s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st -> gamma_state (api_join sc s1 s2) st.
Proof. exact sl_join_sound_l. Qed.

Theorem api_join_sound_r : forall sc s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s2 st -> gamma_state (api_join sc s1 s2) st.
Proof. exact sl_join_sound_r. Qed.

Theorem api_widen_sound_l : forall sc hints s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st -> gamma_state (api_widen sc hints s1 s2) st.
Proof. exact sl_widen_sound_l. Qed.

Theorem api_widen_sound_r : forall sc hints s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s2 st -> gamma_state (api_widen sc hints s1 s2) st.
Proof. exact sl_widen_sound_r. Qed.

Theorem api_is_included_sound : forall sc s1 s2 st,
  wf_state sc s1 -> wf_state sc s2 ->
  api_is_included s1 s2 = true ->
  gamma_state s1 st -> gamma_state s2 st.
Proof. exact sl_is_included_sound. Qed.

Theorem api_update_sound : forall ents s st,
  sl_sorted s ->
  Forall (entry_sound st) ents -> gamma_state s st -> gamma_state (api_update ents s) st.
Proof. exact sl_update_sound. Qed.

Theorem api_assign_value_sound : forall sc ents lv z_lv z_ind v exact s st b p c,
  wf_state sc s -> Forall (entry_wf sc) ents ->
  wf_zone z_lv -> wf_zone z_ind ->
  gamma_state s st -> Forall (entry_sound st) ents ->
  api_eval_addr st lv = Some (b, p) -> cm_live st b = true ->
  gamma_zone z_lv b p ->
  addr_footprint z_ind lv st ->
  gamma_aval v c -> nd st c ->
  gamma_state (api_assign ents lv z_lv z_ind (Some v) exact false true s)
    (api_mem_write st b p c).
Proof. exact sl_assign_value_sound. Qed.

Theorem api_leave_scope_sound : forall sc vars s st,
  wf_state sc s -> gamma_state s st ->
  gamma_state (api_leave_scope vars s) (api_mem_kill vars st).
Proof. exact sl_leave_scope_sound. Qed.

Theorem api_free_sound : forall sc bs s st,
  wf_state sc s -> gamma_state s st ->
  gamma_state (api_free bs s) (api_mem_kill bs st).
Proof. exact sl_free_sound. Qed.

Theorem api_finalize_recursive_call_sound : forall sc D sg post st st',
  wf_state sc post -> gamma_state post st ->
  involutive sg -> (forall b, ~ In b D -> sg b = b) ->
  base_frame D (cm_rename sg st) st' ->
  gamma_state (api_finalize_call (Some D) post) st'.
Proof. exact sl_finalize_recursive_call_sound. Qed.

Theorem api_start_recursive_call_sound : forall sc ents D sg s st st',
  Forall (entry_wf sc) ents -> wf_state sc s ->
  Forall (entry_sound st) ents -> gamma_state s st ->
  involutive sg -> (forall b, ~ In b D -> sg b = b) ->
  base_frame D (cm_rename sg st) st' ->
  gamma_state (api_start_call ents (Some D) s) st'.
Proof. exact sl_start_recursive_call_sound. Qed.

Theorem api_reuse_sound : forall sc B cur prev st_in st_out0 st_out,
  wf_state sc cur -> wf_bindings sc prev ->
  gamma_state cur st_in -> gamma_state prev st_out0 ->
  base_frame B st_in st_out -> bases_agree B st_out0 st_out ->
  gamma_state (api_reuse B cur prev) st_out.
Proof. exact sl_reuse_sound. Qed.

Theorem api_join_hc_sound_l : forall h sc s1 s2 st,
  wf_sl_hc_hooks h -> wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st -> gamma_state (api_join_hc h sc s1 s2) st.
Proof. exact sl_join_hc_sound_l. Qed.

Theorem api_is_included_hc_sound : forall h sc s1 s2 st,
  wf_sl_hc_hooks h -> wf_state sc s1 -> wf_state sc s2 ->
  api_is_included_hc h s1 s2 = true ->
  gamma_state s1 st -> gamma_state s2 st.
Proof. exact sl_is_included_hc_sound. Qed.

Theorem api_assign_lval_hc_value_sound : forall h sc ents lv z_lv z_ind v exact s st b p c,
  wf_sl_hc_hooks h -> wf_state sc s -> Forall (entry_wf sc) ents ->
  wf_zone z_lv -> wf_zone z_ind ->
  gamma_state s st -> Forall (entry_sound st) ents ->
  api_eval_addr st lv = Some (b, p) -> cm_live st b = true ->
  gamma_zone z_lv b p ->
  addr_footprint z_ind lv st ->
  gamma_aval v c -> nd st c ->
  gamma_state (api_assign_lval_hc h ents (Some lv) z_lv z_ind (Some v) exact false true s)
    (api_mem_write st b p c).
Proof. exact sl_assign_lval_hc_value_sound. Qed.

Theorem api_logic_assign_dispatch_free_hc_sound : forall h sc free_bases bs z s st,
  wf_sl_hc_hooks h -> wf_state sc s -> gamma_state s st ->
  (forall bs', free_bases = Some bs' -> forall b, In b bs -> In b bs') ->
  gamma_state (api_logic_assign_dispatch_hc h true free_bases z s) (api_mem_kill bs st).
Proof. exact sl_logic_assign_dispatch_free_hc_sound. Qed.

(** ========================================================================= *)
(** Frama-C-facing compositions of the entry points above                      *)
(** ========================================================================= *)

(** Join and widening that first apply the caller's equality test.  The
    right-hand soundness theorems ask that the test imply equal value and
    zone maps, the two maps [gamma_state] reads. *)
Definition api_join_fast_hc (h : sl_hc_hooks) (eq : sl_state -> sl_state -> bool)
    (sc : Z) (s1 s2 : sl_state) : sl_state :=
  if eq s1 s2 then s1 else sl_join_hc h sc s1 s2.

Definition api_widen_fast_hc (h : sl_hc_hooks) (eq : sl_state -> sl_state -> bool)
    (sc : Z) (hints : list Z) (s1 s2 : sl_state) : sl_state :=
  if eq s1 s2 then s1 else sl_widen_hc h sc hints s1 s2.

(** Floating-point kind of a key's type: [Some is_double] for a float key. *)
Definition api_expr_fkind (e : sym_expr) : option bool :=
  match expr_ty e with
  | TyFloat d => Some d
  | _ => None
  end.

(** [api_extract] for a key that may be missing: [None] when there is none. *)
Definition api_extract_opt (k : option sym_expr) (s : sl_state) : option aval :=
  match k with
  | None => None
  | Some k' => sl_extract k' s
  end.

(** The zone of every base, the representation of a top memory zone. *)
Definition api_zone_top : zone := ZTop CvalTypes.BSTop 0.

Theorem api_join_fast_hc_sound_l : forall h eq sc s1 s2 st,
  wf_sl_hc_hooks h -> wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st -> gamma_state (api_join_fast_hc h eq sc s1 s2) st.
Proof.
  intros h eq sc s1 s2 st Hh H1 H2 Hg. unfold api_join_fast_hc.
  destruct (eq s1 s2); [exact Hg | exact (sl_join_hc_sound_l h sc s1 s2 st Hh H1 H2 Hg)].
Qed.

Theorem api_join_fast_hc_sound_r : forall h eq sc s1 s2 st,
  wf_sl_hc_hooks h ->
  (forall a b, eq a b = true -> sl_values a = sl_values b /\ sl_zones a = sl_zones b) ->
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s2 st -> gamma_state (api_join_fast_hc h eq sc s1 s2) st.
Proof.
  intros h eq sc s1 s2 st Hh Heq H1 H2 Hg. unfold api_join_fast_hc.
  destruct (eq s1 s2) eqn:E.
  - destruct (Heq s1 s2 E) as [Hv Hz]. unfold gamma_state in *. rewrite Hv, Hz. exact Hg.
  - exact (sl_join_hc_sound_r h sc s1 s2 st Hh H1 H2 Hg).
Qed.

Theorem api_widen_fast_hc_sound_l : forall h eq sc hints s1 s2 st,
  wf_sl_hc_hooks h -> wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s1 st -> gamma_state (api_widen_fast_hc h eq sc hints s1 s2) st.
Proof.
  intros h eq sc hints s1 s2 st Hh H1 H2 Hg. unfold api_widen_fast_hc.
  destruct (eq s1 s2); [exact Hg | exact (sl_widen_hc_sound_l h sc hints s1 s2 st Hh H1 H2 Hg)].
Qed.

Theorem api_widen_fast_hc_sound_r : forall h eq sc hints s1 s2 st,
  wf_sl_hc_hooks h ->
  (forall a b, eq a b = true -> sl_values a = sl_values b /\ sl_zones a = sl_zones b) ->
  wf_state sc s1 -> wf_state sc s2 ->
  gamma_state s2 st -> gamma_state (api_widen_fast_hc h eq sc hints s1 s2) st.
Proof.
  intros h eq sc hints s1 s2 st Hh Heq H1 H2 Hg. unfold api_widen_fast_hc.
  destruct (eq s1 s2) eqn:E.
  - destruct (Heq s1 s2 E) as [Hv Hz]. unfold gamma_state in *. rewrite Hv, Hz. exact Hg.
  - exact (sl_widen_hc_sound_r h sc hints s1 s2 st Hh H1 H2 Hg).
Qed.

Theorem api_extract_opt_sound : forall sc s st k v,
  wf_state sc s -> gamma_state s st ->
  api_extract_opt k s = Some v ->
  exists k' c, k = Some k' /\ api_raw_eval st k' = Some c /\ gamma_aval v c /\ nd st c.
Proof.
  intros sc s st [k'|] v Hwf Hg Hv; [| discriminate].
  destruct (api_extract_sound sc s st k' v Hwf Hg Hv) as [c Hc].
  exists k', c. split; [reflexivity | exact Hc].
Qed.
