(** * InoutSignApi: the extracted interface of InoutSign_core.

    Every [api_*] definition below is extracted to
    [extracted/inout_sign_core_rocq.{ml,mli}].  Upstream models carry the
    suffix [_upstream]; the theorems restate, on the API names, the
    soundness results of [SignValue], [SimpleMemory], [InoutDomain] and
    [HcexprsSpec]. *)

From Stdlib Require Import ZArith List Bool Lia.
From HptmapVerified Require Import HptTree HptSet.
From OffsetmapVerified Require Import IntIntervals.
From ModelVerified Require Import ModelTypes MemoryZone.
From InoutSignVerified Require Import SignValue SimpleMemory SignCexp InoutDomain HcexprsSpec.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Sign values ([Sign_val], [Sign_value])                                    *)
(** ========================================================================= *)

Definition api_sign (pos zero neg : bool) : sign := mk_sign pos zero neg.
Definition api_sign_flags (s : sign) : bool * (bool * bool) := (s_pos s, (s_zero s, s_neg s)).
Definition api_sign_top : sign := s_top.
Definition api_sign_join (a b : sign) : sign := s_join a b.
Definition api_sign_narrow (a b : sign) : option sign := s_narrow a b.
Definition api_sign_is_included (a b : sign) : bool := s_is_included a b.
Definition api_sign_eqb (a b : sign) : bool := sign_eqb a b.
Definition api_inject_int (i : Z) : sign := inject_int i.
Definition api_neg_unop (v : sign) : sign := neg_unop v.
Definition api_bitwise_not (signed : bool) (bits : Z) (v : sign) : sign :=
  bitwise_not (Some (mk_irange bits signed)) v.
Definition api_logical_not (v : sign) : sign := logical_not v.
Definition api_plus (a b : sign) : sign := plus a b.
Definition api_mul (a b : sign) : sign := mul a b.
Definition api_cdiv (a b : sign) : sign := cdiv a b.
Definition api_cmod (a b : sign) : sign := cmod a b.
Definition api_bitwise_and (a b : sign) : sign := bitwise_and a b.
Definition api_bitwise_or (a b : sign) : sign := bitwise_or a b.
Definition api_bitwise_xor (a b : sign) : sign := bitwise_xor a b.
Definition api_logical_and (a b : sign) : sign := logical_and a b.
Definition api_logical_or (a b : sign) : sign := logical_or a b.

(** Binary operator codes: 0 +, 1 -, 2 *, 3 /, 4 %, 5 <<, 6 >>, 7 <, 8 >,
    9 <=, 10 >=, 11 ==, 12 !=, 13 &, 14 ^, 15 |, 16 &&, 17 ||. *)
Definition binop_of_code (c : Z) : SignValue.binop :=
  match c with
  | 0 => SignValue.BPlusA | 1 => SignValue.BMinusA | 2 => SignValue.BMult | 3 => SignValue.BDiv
  | 4 => SignValue.BMod | 5 => SignValue.BShiftlt | 6 => SignValue.BShiftrt | 7 => SignValue.BLt
  | 8 => SignValue.BGt | 9 => SignValue.BLe | 10 => SignValue.BGe | 11 => SignValue.BEq
  | 12 => SignValue.BNe | 13 => SignValue.BBAnd | 14 => SignValue.BBXor | 15 => SignValue.BBOr
  | 16 => SignValue.BLAnd | 17 => SignValue.BLOr | _ => SignValue.BOther
  end.

Definition api_forward_binop (code : Z) (a b : sign) : option sign := forward_binop (binop_of_code code) a b.

(** Mathematical result of an operator code ([None]: undefined). *)
Definition api_math_binop (code : Z) (x y : Z) : option Z := math_binop (binop_of_code code) x y.

Definition api_rewrap_integer (bits : Z) (signed : bool) (v : sign) : sign :=
  rewrap_integer (mk_irange bits signed) v.
Definition api_wrap (bits : Z) (signed : bool) (z : Z) : Z := wrap (mk_irange bits signed) z.
Definition api_forward_cast (sbits : Z) (ssigned : bool) (dbits : Z) (dsigned : bool) (v : sign) : sign :=
  forward_cast (TSInt (mk_irange sbits ssigned)) (TSInt (mk_irange dbits dsigned)) v.

(** [assume_non_zero]: [(0, _)] false, [(1, v)] unknown, [(2, _)] true. *)
Definition api_assume_non_zero (v : sign) : Z * sign :=
  match assume_non_zero v with
  | STFalse => (0, v)
  | STUnknown v' => (1, v')
  | STTrue => (2, v)
  end.

Definition rel_of_code (c : Z) : rel :=
  match c with 0 => RLt | 1 => RGt | 2 => RLe | 3 => RGe | 4 => REq | _ => RNe end.

Definition api_backward_comp_right (code : Z) (left right : sign) : option (option sign) :=
  backward_comp_right (rel_of_code code) left right.
Definition api_backward_binop (code : Z) (left right result : sign) : option (option sign * option sign) :=
  backward_binop (binop_of_code code) left right result.
Definition api_cmp_value (code : Z) (x y : Z) : Z := cmp_value (rel_of_code code) x y.

Definition api_sign_of_ints (l : list Z) : sign := set_sign l.
Definition api_reduce_with_ints (l : list Z) (s : sign) : option sign := s_narrow s (set_sign l).

(** Concretization test on one integer. *)
Definition api_sign_mem (s : sign) (z : Z) : bool :=
  if 0 <? z then s_pos s else if z =? 0 then s_zero s else s_neg s.

(** ========================================================================= *)
(** Simple_memory instantiated with signs ([Sign_domain])                     *)
(** ========================================================================= *)

Definition api_var_info (size typ : Z) (tracked volatile : bool) : var_info :=
  mk_var_info size typ tracked volatile.
Definition api_loc_map (m : list (Z * option (list Z))) (size : option Z) : sloc := mk_sloc (AMap m) size.
Definition api_loc_garbled (bs : list Z) (size : option Z) : sloc := mk_sloc (ATopBases bs) size.
Definition api_loc_top (size : option Z) : sloc := mk_sloc ATopAll size.

Definition api_sm_top : state sign := sm_top.
Definition api_ps_empty : pset := ps_empty.
Definition api_ps_add (k : Z) (s : pset) : pset := ps_add k s.
Definition api_sm_add (e : env) (l : sloc) (typ : Z) (v : sign) (st : state sign) : state sign :=
  sm_add sign_vops e l typ v st.
Definition api_sm_add_hc (intern : state sign -> state sign) (e : env) (l : sloc) (typ : Z) (v : sign)
    (st : state sign) : state sign :=
  sm_add_hc intern sign_vops e l typ v st.
Definition api_sm_find (e : env) (l : sloc) (typ : Z) (st : state sign) : sign :=
  sm_find_loc sign_vops e l typ st.
Definition api_sm_binding (b : Z) (st : state sign) : option sign := pt_find b st.
(** The bindings in increasing encoded-key order, and a state from bindings (the
    first binding of a base wins). *)
Definition api_sm_bindings (st : state sign) : list (Z * sign) := sm_bindings st.
Definition api_sm_of_list (l : list (Z * sign)) : state sign := sm_of_list l.
Definition api_sm_of_list_hc (intern : state sign -> state sign) (l : list (Z * sign)) : state sign :=
  sm_of_list_hc intern l.
Definition api_sm_remove_upstream (l : sloc) (st : state sign) : option (state sign) := sm_remove_loc l st.
Definition api_sm_remove (l : sloc) (st : state sign) : state sign := sm_remove_loc_fixed l st.
Definition api_sm_remove_hc (intern : state sign -> state sign) (l : sloc) (st : state sign) : state sign :=
  sm_remove_loc_fixed_hc intern l st.
Definition api_sm_remove_variables (vars : list Z) (st : state sign) : state sign := sm_remove_variables vars st.
Definition api_sm_remove_variables_hc (intern : state sign -> state sign) (vars : list Z)
    (st : state sign) : state sign :=
  sm_remove_variables_hc intern vars st.
Definition api_sm_join (a b : state sign) : state sign := sm_join sign_vops a b.
Definition api_sm_join_hc (intern : state sign -> state sign) (fast_eq : state sign -> state sign -> bool)
    (val_fast_eq : sign -> sign -> bool) (a b : state sign) : state sign :=
  sm_join_hc intern fast_eq val_fast_eq sign_vops a b.
Definition api_sm_widen_hc (intern : state sign -> state sign) (fast_eq : state sign -> state sign -> bool)
    (val_fast_eq : sign -> sign -> bool) (a b : state sign) : state sign :=
  sm_widen_hc intern fast_eq val_fast_eq sign_vops a b.
Definition api_sm_is_included (a b : state sign) : bool := sm_is_included sign_vops a b.
Definition api_sm_is_included_hc (fast_eq : state sign -> state sign -> bool)
    (val_fast_eq : sign -> sign -> bool) (a b : state sign) : bool :=
  sm_is_included_hc fast_eq val_fast_eq sign_vops a b.
Definition api_sm_narrow (a b : state sign) : option (state sign) := sm_narrow sign_vops a b.
Definition api_sm_narrow_hc (intern : state sign -> state sign) (fast_eq : state sign -> state sign -> bool)
    (val_fast_eq : sign -> sign -> bool) (a b : state sign) : option (state sign) :=
  sm_narrow_hc intern fast_eq val_fast_eq sign_vops a b.
Definition api_sm_filter_shape_hc (intern : state sign -> state sign) (shape : pset)
    (st : state sign) : state sign :=
  sm_filter_shape_hc intern shape st.
Definition api_sm_overwrite_shape_hc (intern : state sign -> state sign)
    (fast_eq : state sign -> state sign -> bool) (shape : pset) (on by_ : state sign) : state sign :=
  sm_overwrite_shape_hc intern fast_eq shape on by_.
Definition api_sm_reuse (bases : list Z) (cur prev : state sign) : state sign := sm_reuse bases cur prev.
Definition api_sm_reuse_shape_hc (intern : state sign -> state sign)
    (fast_eq : state sign -> state sign -> bool) (shape : pset) (cur prev : state sign) : state sign :=
  sm_reuse_shape_hc intern fast_eq shape cur prev.
Definition api_sm_start_recursive_call (withdrawal : list Z) (sub : list (Z * Z)) (st : state sign)
  : option (state sign) := sm_start_recursive_call withdrawal sub st.
Definition api_sm_start_recursive_call_hc (intern : state sign -> state sign)
    (withdrawal : list Z) (sub : list (Z * Z)) (st : state sign) : option (state sign) :=
  sm_start_recursive_call_hc intern withdrawal sub st.
Definition api_sm_finalize_recursive_call (withdrawal : list Z) (sub : list (Z * Z)) (pre post : state sign)
  : option (state sign) := sm_finalize_recursive_call withdrawal sub pre post.
Definition api_sm_finalize_recursive_call_shape_hc (intern : state sign -> state sign)
    (fast_eq : state sign -> state sign -> bool) (withdrawal : pset) (sub : list (Z * Z))
    (pre post : state sign) : option (state sign) :=
  sm_finalize_recursive_call_shape_hc intern fast_eq withdrawal sub pre post.

(** ========================================================================= *)
(** Inout_domain                                                              *)
(** ========================================================================= *)

Definition api_zone_bottom : zone := z_bottom.
Definition api_zone_top : zone := z_top.
Definition api_zone_var (b : Z) : zone := z_inject b IItvTop.
Definition api_zone_join (a b : zone) : zone := z_join a b.
Definition api_zone_mem_base (b : Z) (z : zone) : bool := z_mem_base b z.
Definition api_zone_is_included (a b : zone) : bool := z_is_included a b.

Definition api_io (oo oi uo opi : zone) : inout := mk_inout oo oi uo opi.
Definition api_io_view (c : inout) : zone * (zone * (zone * zone)) :=
  (over_outputs c, (over_inputs c, (under_outputs c, operational_inputs c))).
Definition api_io_empty : inout := io_empty.
Definition api_io_top : inout := io_top.
Definition api_io_join (a b : inout) : inout := io_join a b.
Definition api_io_narrow (a b : inout) : inout := io_narrow a b.
Definition api_io_is_included (a b : inout) : bool := io_is_included a b.
Definition api_catenate (a b : inout) : inout := catenate a b.
Definition api_io_assign (inputs outputs : zone) (exact : bool) (st : inout) : inout := io_assign inputs outputs exact st.
Definition api_io_assume (inputs : zone) (st : inout) : inout := io_assume inputs st.
Definition api_io_remove_variables (vars : list Z) (c : inout) : inout := io_remove_variables vars c.
Definition api_io_finalize_call_upstream (pre post : inout) : inout := io_finalize_call_upstream pre post.
Definition api_io_finalize_call (args : zone) (sub : list (Z * Z)) (pre post : inout) : inout :=
  io_finalize_call_fixed args (match sub with [] => None | _ => Some (subst_key sub) end) pre post.
Definition api_io_entry_state_upstream (inits : list inout) : inout := io_entry_state_upstream inits.
Definition api_io_entry_state (inits : list inout) : inout := io_entry_state_fixed inits.

(** ========================================================================= *)
(** Hcexprs                                                                   *)
(** ========================================================================= *)

Definition api_ecint (n ik : Z) : exp := EConst (CInt n ik).
Definition api_ecreal (bits fk : Z) (repr : option Z) : exp := EConst (CReal bits fk repr).
Definition api_evar (v : Z) : exp := ELval (LVar v).
Definition api_emul (a b : exp) : exp := EBinOp BMult a b.
Definition api_eplus (a b : exp) : exp := EBinOp BPlus a b.
Definition api_eaddrof_var (v : Z) : exp := EAddrOf (LVar v).
Definition api_eindex_var (a : Z) (i : exp) : exp := ELval (LIndex (LVar a) i).
Definition api_float_eq_upstream (a b : Z) : bool := float_eq_upstream a b.
Definition api_exp_eqb_upstream (a b : exp) : bool := exp_eqb_upstream a b.
Definition api_exp_eqb (a b : exp) : bool := exp_eqb_fixed a b.
Definition api_hashcons_upstream (tbl : list exp) (e : exp) : list exp * exp := hashcons_upstream tbl e.
Definition api_hashcons (tbl : list exp) (e : exp) : list exp * exp := hashcons_fixed tbl e.
Definition api_replace_upstream (deleted : bool) (late_var : Z) (heir e : exp) : option exp :=
  replace_upstream (if deleted then Deleted else Modified) (LVar late_var) heir e.
Definition api_replace (deleted : bool) (late_var : Z) (heir e : exp) : option exp :=
  replace_fixed (if deleted then Deleted else Modified) (LVar late_var) heir e.
Definition api_syntactic_read_count (e : exp) : nat := length (fst (syntactic_lvalues e)).
Definition api_syntactic_addr_count (e : exp) : nat := length (snd (syntactic_lvalues e)).

(** ========================================================================= *)
(** SignCexp verified value & transfer orchestration                          *)
(** ========================================================================= *)

Definition api_sc_sign_code (a : sign) : nat := sc_sign_code a.
Definition api_sc_sign_cmp (a b : sign) : comparison := sc_sign_cmp a b.
Definition api_sc_constant (oi : option Z) : sign := sc_constant oi.
Definition api_sc_forward_unop (ty : option irange) (op : SignValue.unop) (v : sign) : sign :=
  sc_forward_unop ty op v.
Definition api_sc_find_hc (e : env) (l : sloc) (typ : Z) (st : state sign) : sign :=
  sc_find_hc e l typ st.
Definition api_sc_bind_loc_hc (intern : state sign -> state sign)
    (e : env) (l : sloc) (typ : Z) (ov : option sign) (st : state sign) : state sign :=
  sc_bind_loc_hc intern e l typ ov st.
Definition api_sc_bind_entries_hc (intern : state sign -> state sign)
    (ents : list sc_loc_entry) (st : state sign) : state sign :=
  sc_bind_entries_hc intern ents st.
Definition api_sc_assign_hc (intern : state sign -> state sign)
    (ents : list sc_loc_entry) (e : env) (l : sloc) (typ : Z) (ov : option sign)
    (st : state sign) : state sign :=
  sc_assign_hc intern ents e l typ ov st.
Definition api_sc_start_call_hc (intern : state sign -> state sign)
    (rec : option (list Z * list (Z * Z))) (args : list sc_loc_entry)
    (st : state sign) : state sign * bool :=
  sc_start_call_hc intern rec args st.
Definition api_sc_finalize_call_hc (intern : state sign -> state sign)
    (fast_eq : state sign -> state sign -> bool)
    (rec : option (pset * list (Z * Z))) (pre post : state sign) : state sign * bool :=
  sc_finalize_call_hc intern fast_eq rec pre post.

(** ========================================================================= *)
(** Soundness on the API names                                                *)
(** ========================================================================= *)

Lemma api_sign_mem_iff : forall s z, api_sign_mem s z = true <-> gamma s z.
Proof.
  intros [p zz n] z. unfold api_sign_mem, gamma; simpl.
  destruct (Z.ltb_spec 0 z); [| destruct (Z.eqb_spec z 0)]; destruct p, zz, n; simpl; split; intros; try lia;
    try discriminate; try reflexivity; try tauto.
Qed.

Theorem api_forward_binop_sound : forall code a b x y z,
  api_sign_mem a x = true -> api_sign_mem b y = true -> api_math_binop code x y = Some z ->
  exists r, api_forward_binop code a b = Some r /\ api_sign_mem r z = true.
Proof.
  intros code a b x y z Ha Hb E. apply api_sign_mem_iff in Ha. apply api_sign_mem_iff in Hb.
  destruct (forward_binop_sound _ a b x y z Ha Hb E) as [r [Er Gr]].
  exists r. split; [exact Er | apply api_sign_mem_iff; exact Gr].
Qed.

Theorem api_rewrap_integer_sound : forall bits signed v z, 1 <= bits ->
  api_sign_mem v z = true -> api_sign_mem (api_rewrap_integer bits signed v) (api_wrap bits signed z) = true.
Proof.
  intros bits signed v z Hb H. apply api_sign_mem_iff in H. apply api_sign_mem_iff.
  apply rewrap_integer_sound; [unfold wf_irange; simpl; exact Hb | exact H].
Qed.

Theorem api_hashcons_sound : forall tbl e m, eval m (snd (api_hashcons tbl e)) = eval m e.
Proof. intros. apply hashcons_fixed_satisfies_spec. Qed.

Theorem api_catenate_sound : forall c1 c2 t1 t2, wf_io c1 -> wf_io c2 ->
  gamma_io c1 t1 -> gamma_io c2 t2 -> gamma_io (api_catenate c1 c2) (t1 ++ t2).
Proof. intros. apply catenate_sound; assumption. Qed.

Theorem api_sm_add_sound : forall e l typ v st cm cm' b0 o0 x,
  wf_state st ->
  gamma_sm gamma st cm -> loc_contains l b0 o0 -> gamma v x ->
  write_rel e b0 o0 (sl_size l) typ x cm cm' ->
  gamma_sm gamma (api_sm_add e l typ v st) cm'.
Proof. intros. eapply sign_add_sound; eauto. Qed.

Theorem api_sm_join_hc_sound : forall intern fast_eq val_fast_eq s1 s2 cm,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_state s1 -> wf_state s2 ->
  gamma_sm gamma s1 cm \/ gamma_sm gamma s2 cm ->
  gamma_sm gamma (api_sm_join_hc intern fast_eq val_fast_eq s1 s2) cm.
Proof. intros. apply sign_join_hc_sound; assumption. Qed.

Theorem api_sm_is_included_hc_sound : forall fast_eq val_fast_eq s1 s2 cm,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_state s1 -> wf_state s2 ->
  api_sm_is_included_hc fast_eq val_fast_eq s1 s2 = true ->
  gamma_sm gamma s1 cm -> gamma_sm gamma s2 cm.
Proof. intros fast_eq val_fast_eq s1 s2 cm Hfeq Hvfeq H1 H2 Hinc G.
  exact (sign_is_included_hc_sound fast_eq val_fast_eq s1 s2 cm Hfeq Hvfeq H1 H2 Hinc G). Qed.

Theorem api_sm_narrow_hc_sound : forall intern fast_eq val_fast_eq s1 s2 r cm,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_state s1 -> wf_state s2 ->
  api_sm_narrow_hc intern fast_eq val_fast_eq s1 s2 = Some r ->
  gamma_sm gamma s1 cm -> gamma_sm gamma s2 cm -> gamma_sm gamma r cm.
Proof. intros intern fast_eq val_fast_eq s1 s2 r cm Hi Hfeq Hvfeq H1 H2 En G1 G2.
  exact (sign_narrow_hc_sound intern fast_eq val_fast_eq s1 s2 r cm Hi Hfeq Hvfeq H1 H2 En G1 G2). Qed.
