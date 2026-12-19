(** * WpGapApi: Zarith-friendly executable API for WpGap_core

    Aggregates computable verified checkers and paired [_upstream] defect
    models across all 4 Stage 49 areas for clean OCaml extraction into
    [extracted/wp_gap_core_rocq.ml] / [.mli]:
    - Area 1: [WgWhy3Math] (Reals-free integer/rational guards) &
      [WgWhy3MemBytes] (byte codecs, float guard, #288 / #427 RefUsage).
    - Area 2: [WgCompilerLogic] (#423 subset, #424 pointer_comparable,
      #426 wpRTE special float, Vset) & [WgWhy3Import] (#428 recursive Ddata,
      #429 driver boolean kind).
    - Area 3: [WgTacticalsB] (#425 TacBitrange land_leq, TacBitwised exact vs
      63-bit OCaml mask, TacRange coverage, TacSequence repeat length,
      ProofScript pending count).
    - Area 4: [WgMemFrontier] (#422 Caveat main_separation with nullable args,
      dynamic malloc/free liveness & region checks, Region gcd merge & strict
      sub-range guard) & [WgCfgFrontier] (wpReached Por dead-code, constructor
      global-init retention).

    Every theorem in this module is closed under the global context
    (zero [Reals], zero custom axioms, zero [Admitted]). *)

From Stdlib Require Import ZArith Bool List Lia.
From WpGapVerified Require Import
  WgWhy3Math WgWhy3MemBytes WgSigmaLowering WgCompilerLogic WgWhy3Import
  WgSequent WgTacticalsA WgTacticalsB WgMemFrontier WgCfgFrontier
  WgWpSoundness.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Area 1: cmath guards, membytes codecs, float guard, #288 / #427 RefUsage  *)
(* ========================================================================= *)

Definition api_cabs (x : Z) : Z := wg_cabs x.
Definition api_pow_int_ok (x y : Z) : bool := wg_pow_int_ok x y.
Definition api_pow_int (x y : Z) : option Z := wg_pow_int x y.
Definition api_sqrt_lin1_ok (num den : Z) : bool := wg_sqrt_lin1_ok num den.
Definition api_sqrt_lin0_ok (num den : Z) : bool := wg_sqrt_lin0_ok num den.
Definition api_arctrig_domain_ok (num den : Z) : bool := wg_arctrig_domain_ok num den.

Definition api_encode_uint (nbytes v : Z) : list Z :=
  encode_uint_bytes (Z.to_nat nbytes) v.

Definition api_decode_uint (nbytes : Z) (bs : list Z) : Z :=
  decode_uint_bytes (Z.to_nat nbytes) bs.

Definition api_encode_sint (nbytes v : Z) : list Z :=
  encode_sint_bytes (Z.to_nat nbytes) v.

Definition api_decode_sint (nbytes : Z) (bs : list Z) : Z :=
  decode_sint_bytes (Z.to_nat nbytes) bs.

Definition api_encode_init (nbytes : Z) (v : bool) : list bool :=
  encode_init_bytes (Z.to_nat nbytes) v.

Definition api_float_guard (bits i : Z) : bool :=
  wg_float_encode_decode_guard_fixed bits i.

Definition api_float_guard_upstream (bits i : Z) : bool :=
  wg_float_encode_decode_guard_upstream bits i.

(** #288 [wp_from_nothing_typed]: returns [true] iff var 0 is placed in Heap. *)
Definition api_refusage_288_is_heap : bool :=
  match place_of_access (refusage_fixed prog_288 0%nat 0%nat) with
  | VP_HEAP => true
  | VP_CVAL => false
  end.

Definition api_refusage_288_is_heap_upstream : bool :=
  match place_of_access (refusage_upstream_once prog_288 0%nat 0%nat) with
  | VP_HEAP => true
  | VP_CVAL => false
  end.

(** #427 [refusage_param_byaddr]: returns [true] iff [&x] passed to a [ByAddr]
    formal keeps [RAAddr] (instead of being dropped to [RANone]). *)
Definition api_refusage_param_byaddr_ok (is_byaddr : bool) : bool :=
  let a := if is_byaddr then RAAddr else RAValue in
  match lookup_ra 0%nat (wg_refusage_param_fixed a (AMLocVar 0%nat)) with
  | RAAddr => true
  | _ => false
  end.

Definition api_refusage_param_byaddr_ok_upstream (is_byaddr : bool) : bool :=
  let a := if is_byaddr then RAAddr else RAValue in
  match lookup_ra 0%nat (wg_refusage_param_upstream a (AMLocVar 0%nat)) with
  | RAAddr => true
  | _ => false
  end.

(* ========================================================================= *)
(* Area 2: #423 subset, #424 ptr_comparable, #426 wpRTE, #428/#429 Import    *)
(* ========================================================================= *)

Definition seg_of_triple (t : Z * Z * Z) : ptr_seg :=
  let '(b, lo, hi) := t in mk_ptr_seg b lo hi.

Definition api_ptr_subset (ra rb : list (Z * Z * Z)) : bool :=
  wg_ptr_subset_fixed (map seg_of_triple ra) (map seg_of_triple rb).

Definition api_ptr_subset_upstream (ra rb : list (Z * Z * Z)) : bool :=
  wg_ptr_subset_upstream (map seg_of_triple ra) (map seg_of_triple rb).

Inductive ptr_comp_atom : Type :=
  | PCNullA
  | PCValidA
  | PCNullB
  | PCValidB
  | PCSameBase.

Inductive ptr_comp_form : Type :=
  | PCTrue
  | PCFalse
  | PCAtom (a : ptr_comp_atom)
  | PCNot (f : ptr_comp_form)
  | PCAnd (f1 f2 : ptr_comp_form)
  | PCOr (f1 f2 : ptr_comp_form).

Definition pc_of_opt (a : ptr_comp_atom) (v : option bool) : ptr_comp_form :=
  match v with
  | Some true => PCTrue
  | Some false => PCFalse
  | None => PCAtom a
  end.

Definition pc_and (f1 f2 : ptr_comp_form) : ptr_comp_form :=
  match f1, f2 with
  | PCFalse, _ | _, PCFalse => PCFalse
  | PCTrue, f | f, PCTrue => f
  | _, _ => PCAnd f1 f2
  end.

Definition pc_or (f1 f2 : ptr_comp_form) : ptr_comp_form :=
  match f1, f2 with
  | PCTrue, _ | _, PCTrue => PCTrue
  | PCFalse, f | f, PCFalse => f
  | _, _ => PCOr f1 f2
  end.

(** Symbolic/3-valued C99/ACSL pointer comparability formula constructor
    (#424, [LogicSemantics.Ppointer_comparable]): accepts optional truth
    values for [(null_a, valid_a, null_b, valid_b, same_base)] and returns a
    verified simplified formula AST over those five atoms. *)
Definition api_ptr_comparable
    (null_a valid_a null_b valid_b same_base : option bool) : ptr_comp_form :=
  let na := pc_of_opt PCNullA null_a in
  let va := pc_of_opt PCValidA valid_a in
  let nb := pc_of_opt PCNullB null_b in
  let vb := pc_of_opt PCValidB valid_b in
  let sb := pc_of_opt PCSameBase same_base in
  pc_and (pc_or na va) (pc_and (pc_or nb vb) (pc_or na (pc_or nb sb))).

Definition api_ptr_comparable_upstream (ba oa bb ob : Z) : bool :=
  wg_ptr_comparable_upstream ba oa bb ob.

Definition api_wprte_missing_sf (opt_sf comp_f2i comp_sf : bool) : bool :=
  let opt_on k := match k with RTE_SpecialFloat => opt_sf | _ => false end in
  let comp k := match k with
                | RTE_FloatToInt => comp_f2i
                | RTE_SpecialFloat => comp_sf
                | _ => false
                end in
  wprte_missing_fixed opt_on comp.

Definition api_wprte_missing_sf_upstream (opt_sf comp_f2i comp_sf : bool) : bool :=
  let opt_on k := match k with RTE_SpecialFloat => opt_sf | _ => false end in
  let comp k := match k with
                | RTE_FloatToInt => comp_f2i
                | RTE_SpecialFloat => comp_sf
                | _ => false
                end in
  wprte_missing_upstream opt_on comp.

Definition api_rec_ddata_count (ts : Z) (ctor_args : list Z) : Z :=
  Z.of_nat (count_nat (Z.to_nat ts)
             (rec_ddata_entries_fixed (Z.to_nat ts) (map Z.to_nat ctor_args) [])).

Definition api_rec_ddata_count_upstream (ts : Z) (ctor_args : list Z) : Z :=
  Z.of_nat (count_nat (Z.to_nat ts)
             (rec_ddata_entries_upstream 2%nat (Z.to_nat ts) (map Z.to_nat ctor_args) [])).

Definition api_driver_lookup_bool (is_bool : bool) : bool :=
  let ty := if is_bool then ATBool else ATInt in
  match driver_lookup (driver_register driver_kind_fixed [] 1%nat [ty] 42%nat)
                      1%nat [lkind_of_acsl ty] with
  | Some _ => true
  | None => false
  end.

Definition api_driver_lookup_bool_upstream (is_bool : bool) : bool :=
  let ty := if is_bool then ATBool else ATInt in
  match driver_lookup (driver_register driver_kind_upstream [] 1%nat [ty] 42%nat)
                      1%nat [lkind_of_acsl ty] with
  | Some _ => true
  | None => false
  end.

Definition api_vset_descr_is_empty (entries : list (Z * bool)) : bool :=
  vset_is_empty_fixed (VSDescr entries).

Definition api_vset_descr_is_empty_upstream (entries : list (Z * bool)) : bool :=
  vset_is_empty_upstream (VSDescr entries).

(* ========================================================================= *)
(* Area 3: #425 TacBitrange, TacBitwised, TacRange, TacSequence, ProofScript *)
(* ========================================================================= *)

(** Symbolic sufficient-condition AST returned by [api_bitrange_land_leq_cond]
    for [TacBitrange.land_leq] (#425): accepts [positive], concrete-or-symbolic
    operands [xs : list (option Z)], and bound [n : Z]. *)
Inductive land_leq_cond : Type :=
  | LAndTrue
  | LAndFalse
  | LAndNotFound
  | LAndAllNeg
  | LAndAnyInRange (bound : Z)
  | LAndAnyInRangeOrAllNeg (bound : Z)
  | LAndAllNegAndAnyLeq (bound : Z).

Definition opt_is_some {A : Type} (o : option A) : bool :=
  match o with Some _ => true | None => false end.

Definition opt_in_range (n : Z) (o : option Z) : bool :=
  match o with
  | Some v => Z.leb 0 v && Z.leb v n
  | None => false
  end.

Definition opt_is_neg (o : option Z) : bool :=
  match o with
  | Some v => Z.ltb v 0
  | None => false
  end.

Definition opt_is_nonneg (o : option Z) : bool :=
  match o with
  | Some v => Z.leb 0 v
  | None => false
  end.

Definition opt_is_le (n : Z) (o : option Z) : bool :=
  match o with
  | Some v => Z.leb v n
  | None => false
  end.

Definition api_bitrange_land_leq_cond
    (positive : bool) (xs : list (option Z)) (n : Z) : land_leq_cond :=
  match xs with
  | [] => LAndNotFound
  | _ :: _ =>
      if Z.leb 0 n then
        if existsb (opt_in_range n) xs then LAndTrue
        else if forallb opt_is_some xs then
          if positive then LAndFalse
          else if forallb opt_is_neg xs then LAndTrue
          else LAndFalse
        else if positive then LAndAnyInRange n
        else if existsb opt_is_nonneg xs then LAndAnyInRange n
        else LAndAnyInRangeOrAllNeg n
      else if positive then LAndNotFound
      else if existsb opt_is_nonneg xs then LAndFalse
      else if forallb opt_is_some xs then
        if existsb (opt_is_le n) xs then LAndTrue else LAndFalse
      else if existsb (opt_is_le n) xs then LAndAllNeg
      else LAndAllNegAndAnyLeq n
  end.

(** Faithful upstream [TacBitrange.ml:55,61,65] using [existsb] ([F.p_any])
    instead of [forallb] ([F.p_all]) for negative operands. *)
Definition api_bitrange_land_leq_cond_upstream (positive : bool) (xs : list Z) (n : Z) : bool :=
  if Z.leb 0 n then
    let case1 := existsb (fun v => Z.leb 0 v && Z.leb v n) xs in
    if positive then case1 else case1 || existsb (fun v => Z.ltb v 0) xs
  else if positive then false
  else
    let case1 := existsb (fun v => Z.leb v n) xs in
    if Z.ltb n (-1) then case1 else case1 || existsb (fun v => Z.ltb v 0) xs.

Fixpoint bitwised_check_exact (n : nat) (x y : Z) : bool :=
  match n with
  | O => true
  | S k =>
      let m := Z.shiftl 1 (Z.of_nat k) in
      Z.eqb (Z.land x m) (Z.land y m) && bitwised_check_exact k x y
  end.

Fixpoint bitwised_check_upstream (n : nat) (x y : Z) : bool :=
  match n with
  | O => true
  | S k =>
      let m := ocaml63_lsl1 k in
      Z.eqb (Z.land x m) (Z.land y m) && bitwised_check_upstream k x y
  end.

Definition api_bitwised_mask (k : Z) : Z :=
  Z.shiftl 1 k.

Definition api_bitwised_mask_upstream (k : Z) : Z :=
  ocaml63_lsl1 (Z.to_nat k).

Definition api_bitwised_eq (nbits x y : Z) : bool :=
  let vmax := 2 ^ nbits in
  Z.leb 0 nbits && Z.leb 0 x && Z.ltb x vmax && Z.leb 0 y && Z.ltb y vmax &&
  bitwised_check_exact (Z.to_nat nbits) x y.

Definition api_bitwised_eq_upstream (nbits x y : Z) : bool :=
  let vmax := 2 ^ nbits in
  Z.leb 0 nbits && Z.leb 0 x && Z.ltb x vmax && Z.leb 0 y && Z.ltb y vmax &&
  bitwised_check_upstream (Z.to_nat nbits) x y.

Definition api_tac_range_covers (v a b : Z) : bool :=
  Z.leb a b && (Z.ltb v a || (Z.leb a v && Z.leb v b) || Z.ltb b v).

Definition api_seq_repeat_len (elem_len n : Z) : Z :=
  if Z.leb n 0 then 0 else elem_len * n.

Definition api_proofscript_pending (verdicts : list bool) : Z :=
  let sc := PSTactic 0%nat (map (fun ok : bool => PSProver (if ok then PVValid else PVUnknown)) verdicts) in
  Z.of_nat (ps_pending sc).

(* ========================================================================= *)
(* Area 4: #422 Caveat, dynamic malloc/free, Region gcd, wpReached, ctors    *)
(* ========================================================================= *)

Definition api_caveat_main_sep (core nullables : list (Z * Z * Z)) : bool :=
  caveat_main_sep_fixed core nullables.

Definition api_caveat_main_sep_upstream (core nullables : list (Z * Z * Z)) : bool :=
  caveat_main_sep_upstream core nullables.

Definition api_heap_malloc_free_roundtrip (sz : Z) : bool :=
  let h0 := mkdheap (fun _ => 0) (fun b => if Z.ltb 2 b then b else 0) (fun _ _ => 0) 3 in
  match dh_malloc h0 sz with
  | None => false
  | Some (h1, b) =>
      is_valid_rw_b h1 b 0 sz && is_freeable_b h1 b &&
      match dh_free h1 b with
      | None => false
      | Some h2 =>
          negb (is_valid_rw_b h2 b 0 sz) && negb (is_freeable_b h2 b) &&
          match dh_free h2 b with None => true | Some _ => false end
      end
  end.

Definition api_heap_free_region_allowed (region alloc_sz : Z) : bool :=
  let h := mkdheap (fun b => if Z.eqb b 1 then alloc_sz else 0)
                   (fun _ => region) (fun _ _ => 0) 10 in
  match dh_free h 1 with Some _ => true | None => false end.

Definition api_region_merge_size (s1 s2 : Z) : Z :=
  rlayout_size (rmerge_layout Nat.min (RBlob s1) (RBlob s2)).

Definition api_region_add_field_range_strict (sz off len : Z) : bool :=
  match radd_field_range_fixed sz off len 0%nat with
  | Some (RCompound s [r]) => negb (Z.eqb (r_off r) 0 && Z.eqb (r_len r) s)
  | Some (RBlob _) => true
  | _ => false
  end.

Definition api_region_add_field_range_strict_upstream (sz off len : Z) : bool :=
  match radd_field_range_upstream sz off len 0%nat with
  | Some (RCompound s [r]) => negb (Z.eqb (r_off r) 0 && Z.eqb (r_len r) s)
  | Some (RBlob _) => true
  | _ => false
  end.

Definition api_wpreached_por_false_is_dead (p_is_false q_is_false : bool) : bool :=
  let p := if p_is_false then WgCfgFrontier.RPFalse else WgCfgFrontier.RPTrue in
  let q := if q_is_false then WgCfgFrontier.RPFalse else WgCfgFrontier.RPTrue in
  is_pred_const_fixed false (WgCfgFrontier.RPOr p q).

Definition api_wpreached_por_false_is_dead_upstream (p_is_false q_is_false : bool) : bool :=
  let p := if p_is_false then WgCfgFrontier.RPFalse else WgCfgFrontier.RPTrue in
  let q := if q_is_false then WgCfgFrontier.RPFalse else WgCfgFrontier.RPTrue in
  is_pred_const_upstream false (WgCfgFrontier.RPOr p q).

Definition api_ctor_retained_globs
    (all_globs const_globs written_globs : list Z) (has_indirect : bool) : list Z :=
  let is_const g := existsb (fun c => Z.eqb (Z.of_nat g) c) const_globs in
  let mk_wr (w : Z) := CWriteGlob (Z.to_nat w) (CECst 1) in
  let body := fold_right CSeq (if has_indirect then CWriteIndirect else CSkip) (map mk_wr written_globs) in
  map Z.of_nat (retained_inits_after_ctors (map Z.to_nat all_globs) is_const [(100, body)]).

(* ========================================================================= *)
(* Area 5: WP P0 Soundness APIs (#19, #64, #65, #66, #67, #68, #95)          *)
(* ========================================================================= *)

Definition api_q_to_float32 (num den : Z) : ieee_round_result :=
  round_q_to_f32 num den.

Definition api_q_to_float32_upstream (num den : Z) : ieee_round_result :=
  round_q_to_f32_double_upstream num den.

Definition api_q_to_float64 (num den : Z) : ieee_round_result :=
  round_q_to_f64 num den.

Definition api_f64_bits_is_finite (bits : Z) : bool :=
  f64_bits_is_finite bits.

Definition api_q_is_finite (num den : Z) : bool :=
  q_is_finite num den.

Definition api_probe_vc_vars (probe_vars vc_vars : list Z) : list Z :=
  probe_vc_vars_fixed probe_vars vc_vars.

Definition api_probe_vc_vars_upstream (probe_vars vc_vars : list Z) : list Z :=
  probe_vc_vars_upstream probe_vars vc_vars.

Definition api_void_fun_object_kind (is_void : bool) (sizeof_void sizeof_fun : Z)
  : void_fun_obj :=
  void_fun_object_kind is_void sizeof_void sizeof_fun.

Definition api_allow_var_alloc_sizeof (is_fun : bool) : bool :=
  allow_var_alloc_sizeof is_fun.

Definition api_memvar_fun_uses_mem (is_fun : bool) : bool :=
  memvar_fun_uses_mem is_fun.

Definition api_q_truncate (op : trunc_op) (num den : Z) : option Z :=
  q_truncate_fixed op num den.

Definition api_q_truncate_upstream (op : trunc_op) (num den : Z) : option Z :=
  q_truncate_upstream op num den.

Definition api_range_comb_action (ne1 ne2 : option bool) : range_comb_action :=
  range_comb_action_fixed ne1 ne2.

Definition api_pred_def_polarity (is_def_or_ind_case : bool) : polarity :=
  pred_def_polarity is_def_or_ind_case.

(* ========================================================================= *)
(* API Specification Theorems (all closed under the global context)          *)
(* ========================================================================= *)

Theorem api_encode_decode_uint_spec : forall nbytes v,
  0 <= nbytes -> 0 <= v < 2 ^ (8 * nbytes) ->
  api_decode_uint nbytes (api_encode_uint nbytes v) = v.
Proof.
  intros nbytes v Hn Hv. unfold api_decode_uint, api_encode_uint.
  pose proof (membytes_value_codec_lemmas (Z.to_nat nbytes) v) as Hvc.
  destruct (Z.eq_dec nbytes 0) as [-> | Hpos].
  - unfold decode_uint_bytes, encode_uint_bytes, decode_le_raw. simpl in *. lia.
  - assert (Hge : (1 <= Z.to_nat nbytes)%nat) by lia.
    destruct (Hvc Hge) as (H1 & _ & _ & _).
    apply H1. unfold is_uint. rewrite Z2Nat.id by lia. exact Hv.
Qed.

Definition opt_bool_matches (o : option bool) (b : bool) : Prop :=
  match o with
  | Some v => b = v
  | None => True
  end.

Fixpoint eval_ptr_comp_form (na va nb vb sb : bool) (f : ptr_comp_form) : bool :=
  match f with
  | PCTrue => true
  | PCFalse => false
  | PCAtom PCNullA => na
  | PCAtom PCValidA => va
  | PCAtom PCNullB => nb
  | PCAtom PCValidB => vb
  | PCAtom PCSameBase => sb
  | PCNot g => negb (eval_ptr_comp_form na va nb vb sb g)
  | PCAnd f1 f2 =>
      eval_ptr_comp_form na va nb vb sb f1 && eval_ptr_comp_form na va nb vb sb f2
  | PCOr f1 f2 =>
      eval_ptr_comp_form na va nb vb sb f1 || eval_ptr_comp_form na va nb vb sb f2
  end.

Lemma eval_pc_and : forall na va nb vb sb f1 f2,
  eval_ptr_comp_form na va nb vb sb (pc_and f1 f2) =
  eval_ptr_comp_form na va nb vb sb f1 && eval_ptr_comp_form na va nb vb sb f2.
Proof.
  intros na va nb vb sb f1 f2.
  destruct f1, f2; simpl; rewrite ?andb_true_r, ?andb_false_r; reflexivity.
Qed.

Lemma eval_pc_or : forall na va nb vb sb f1 f2,
  eval_ptr_comp_form na va nb vb sb (pc_or f1 f2) =
  eval_ptr_comp_form na va nb vb sb f1 || eval_ptr_comp_form na va nb vb sb f2.
Proof.
  intros na va nb vb sb f1 f2.
  destruct f1, f2; simpl; rewrite ?orb_true_r, ?orb_false_r; reflexivity.
Qed.

Lemma eval_pc_of_opt : forall na va nb vb sb a o,
  opt_bool_matches o (eval_ptr_comp_form na va nb vb sb (PCAtom a)) ->
  eval_ptr_comp_form na va nb vb sb (pc_of_opt a o) =
  eval_ptr_comp_form na va nb vb sb (PCAtom a).
Proof.
  intros na va nb vb sb a [v|] Hm; [|reflexivity].
  destruct v; simpl in *; congruence.
Qed.

Theorem api_ptr_comparable_sound : forall alloc ba oa bb ob ona ova onb ovb osb,
  let na := Z.eqb ba 0 in
  let va := (0 <=? oa) && (oa <=? alloc ba) && (0 <? alloc ba) in
  let nb := Z.eqb bb 0 in
  let vb := (0 <=? ob) && (ob <=? alloc bb) && (0 <? alloc bb) in
  let sb := Z.eqb ba bb in
  opt_bool_matches ona na ->
  opt_bool_matches ova va ->
  opt_bool_matches onb nb ->
  opt_bool_matches ovb vb ->
  opt_bool_matches osb sb ->
  eval_ptr_comp_form na va nb vb sb (api_ptr_comparable ona ova onb ovb osb) =
  wg_ptr_comparable_fixed alloc ba oa bb ob.
Proof.
  intros alloc ba oa bb ob ona ova onb ovb osb na va nb vb sb Hna Hva Hnb Hvb Hsb.
  unfold api_ptr_comparable, wg_ptr_comparable_fixed, wg_valid_obj_or_null.
  rewrite !eval_pc_and, !eval_pc_or.
  rewrite (eval_pc_of_opt na va nb vb sb PCNullA ona Hna).
  rewrite (eval_pc_of_opt na va nb vb sb PCValidA ova Hva).
  rewrite (eval_pc_of_opt na va nb vb sb PCNullB onb Hnb).
  rewrite (eval_pc_of_opt na va nb vb sb PCValidB ovb Hvb).
  rewrite (eval_pc_of_opt na va nb vb sb PCSameBase osb Hsb).
  simpl. unfold na, va, nb, vb, sb.
  rewrite !andb_assoc, !orb_assoc. reflexivity.
Qed.

Fixpoint z_land_fold (v0 : Z) (vs : list Z) : Z :=
  match vs with
  | [] => v0
  | v1 :: rest => Z.land v0 (z_land_fold v1 rest)
  end.

Definition opt_z_matches (o : option Z) (v : Z) : Prop :=
  match o with
  | Some z => v = z
  | None => True
  end.

Definition eval_land_leq_cond (vs : list Z) (c : land_leq_cond) : Prop :=
  match c with
  | LAndTrue => True
  | LAndFalse => False
  | LAndNotFound => False
  | LAndAllNeg => Forall (fun v => v < 0) vs
  | LAndAnyInRange b => Exists (fun v => 0 <= v <= b) vs
  | LAndAnyInRangeOrAllNeg b =>
      Exists (fun v => 0 <= v <= b) vs \/ Forall (fun v => v < 0) vs
  | LAndAllNegAndAnyLeq b =>
      Forall (fun v => v < 0) vs /\ Exists (fun v => v <= b) vs
  end.

Lemma z_land_fold_any_in_range : forall n v0 vs,
  Exists (fun v => 0 <= v <= n) (v0 :: vs) ->
  0 <= z_land_fold v0 vs <= n.
Proof.
  intros n v0 vs. revert v0. induction vs as [|v1 rest IH]; intros v0 Hex.
  - inversion Hex as [x l Hx | x l Hx]; subst; [exact Hx | inversion Hx].
  - simpl. inversion Hex as [x l Hx | x l Hx]; subst.
    + pose proof (z_land_le_l v0 (z_land_fold v1 rest) (proj1 Hx)). lia.
    + pose proof (IH v1 Hx) as Hr.
      pose proof (z_land_le_r v0 (z_land_fold v1 rest) (proj1 Hr)). lia.
Qed.

Lemma z_land_fold_all_neg : forall v0 vs,
  Forall (fun v => v < 0) (v0 :: vs) ->
  z_land_fold v0 vs < 0 /\
  Forall (fun v => z_land_fold v0 vs <= v) (v0 :: vs).
Proof.
  intros v0 vs. revert v0. induction vs as [|v1 rest IH]; intros v0 Hall.
  - simpl. inversion Hall as [|x l Hx _]; subst.
    split; [exact Hx | constructor; [lia | constructor]].
  - simpl. inversion Hall as [|x l Hv0 Hrest]; subst.
    destruct (IH v1 Hrest) as [Hrn Hrle].
    pose proof (z_land_neg_le v0 (z_land_fold v1 rest) Hv0 Hrn) as (Hn & Hl1 & Hl2).
    split; [exact Hn|]. constructor; [exact Hl1|].
    eapply Forall_impl; [intros v Hv; exact (Z.le_trans _ _ _ Hl2 Hv) | exact Hrle].
Qed.

Lemma forall2_existsb_opt : forall (f : Z -> bool) os vs,
  Forall2 opt_z_matches os vs ->
  existsb (fun o => match o with Some z => f z | None => false end) os = true ->
  Exists (fun v => f v = true) vs.
Proof.
  intros f os vs Hm. induction Hm as [|o v os' vs' Ho Hrest IH]; simpl; intros Hex.
  - discriminate.
  - apply orb_true_iff in Hex. destruct Hex as [Hhd | Htl].
    + destruct o as [z|]; [|discriminate]. simpl in Ho. subst v. left. exact Hhd.
    + right. apply IH. exact Htl.
Qed.

Lemma forall2_forallb_opt : forall (f : Z -> bool) os vs,
  Forall2 opt_z_matches os vs ->
  forallb (fun o => match o with Some z => f z | None => false end) os = true ->
  Forall (fun v => f v = true) vs.
Proof.
  intros f os vs Hm. induction Hm as [|o v os' vs' Ho Hrest IH]; simpl; intros Hall.
  - constructor.
  - apply andb_true_iff in Hall. destruct Hall as [Hhd Htl].
    constructor.
    + destruct o as [z|]; [|discriminate]. simpl in Ho. subst v. exact Hhd.
    + apply IH. exact Htl.
Qed.

Lemma all_some_no_nonneg_implies_all_neg : forall os,
  forallb opt_is_some os = true ->
  existsb opt_is_nonneg os = false ->
  forallb opt_is_neg os = true.
Proof.
  induction os as [|o tl IH]; simpl; intros Hs Hnn; [reflexivity|].
  apply andb_true_iff in Hs. destruct Hs as [Ho Htl].
  apply orb_false_iff in Hnn. destruct Hnn as [Hno Hntl].
  apply andb_true_iff. split; [|apply IH; assumption].
  destruct o as [v|]; [|discriminate].
  unfold opt_is_nonneg in Hno. unfold opt_is_neg.
  apply Z.leb_gt in Hno. apply Z.ltb_lt. lia.
Qed.

Lemma forall_le_exists_le : forall (u n : Z) vs,
  Forall (fun v => u <= v) vs ->
  Exists (fun v => v <= n) vs ->
  u <= n.
Proof.
  intros u n vs Hall Hex. induction Hex as [v l Hv | v l _ IH].
  - inversion Hall; subst; lia.
  - inversion Hall; subst; apply IH; assumption.
Qed.

Theorem api_bitrange_land_leq_cond_sound : forall pos o0 os v0 vs n,
  Forall2 opt_z_matches (o0 :: os) (v0 :: vs) ->
  eval_land_leq_cond (v0 :: vs) (api_bitrange_land_leq_cond pos (o0 :: os) n) ->
  z_land_fold v0 vs <= n.
Proof.
  intros pos o0 os v0 vs n Hm Hev.
  unfold api_bitrange_land_leq_cond in Hev.
  destruct (Z.leb 0 n) eqn:En.
  - apply Z.leb_le in En.
    destruct (existsb (opt_in_range n) (o0 :: os)) eqn:Einr.
    + assert (Hex : Exists (fun v => 0 <= v <= n) (v0 :: vs)).
      { pose proof (forall2_existsb_opt (fun v => Z.leb 0 v && Z.leb v n) _ _ Hm Einr) as Hx.
        eapply Exists_impl; [|exact Hx]. intros v Hv.
        apply andb_true_iff in Hv. destruct Hv as [H1 H2].
        apply Z.leb_le in H1; apply Z.leb_le in H2; lia. }
      exact (proj2 (z_land_fold_any_in_range n v0 vs Hex)).
    + destruct (forallb opt_is_some (o0 :: os)) eqn:Esome.
      * destruct pos; [contradiction|].
        destruct (forallb opt_is_neg (o0 :: os)) eqn:Eneg; [|contradiction].
        assert (Hall : Forall (fun v => v < 0) (v0 :: vs)).
        { pose proof (forall2_forallb_opt (fun v => Z.ltb v 0) _ _ Hm Eneg) as Ha.
          eapply Forall_impl; [|exact Ha]. intros v Hv. apply Z.ltb_lt in Hv; exact Hv. }
        pose proof (proj1 (z_land_fold_all_neg v0 vs Hall)). lia.
      * destruct pos.
        -- exact (proj2 (z_land_fold_any_in_range n v0 vs Hev)).
        -- destruct (existsb opt_is_nonneg (o0 :: os)) eqn:Enn.
           ++ exact (proj2 (z_land_fold_any_in_range n v0 vs Hev)).
           ++ destruct Hev as [Hex | Hall].
              ** exact (proj2 (z_land_fold_any_in_range n v0 vs Hex)).
              ** pose proof (proj1 (z_land_fold_all_neg v0 vs Hall)). lia.
  - destruct pos; [contradiction|].
    destruct (existsb opt_is_nonneg (o0 :: os)) eqn:Enn; [contradiction|].
    destruct (forallb opt_is_some (o0 :: os)) eqn:Esome.
    + destruct (existsb (opt_is_le n) (o0 :: os)) eqn:Ele; [|contradiction].
      pose proof (all_some_no_nonneg_implies_all_neg _ Esome Enn) as Eneg.
      assert (Hall : Forall (fun v => v < 0) (v0 :: vs)).
      { pose proof (forall2_forallb_opt (fun v => Z.ltb v 0) _ _ Hm Eneg) as Ha.
        eapply Forall_impl; [|exact Ha]. intros v Hv. apply Z.ltb_lt in Hv; exact Hv. }
      assert (Hex : Exists (fun v => v <= n) (v0 :: vs)).
      { pose proof (forall2_existsb_opt (fun v => Z.leb v n) _ _ Hm Ele) as Hx.
        eapply Exists_impl; [|exact Hx]. intros v Hv. apply Z.leb_le in Hv; exact Hv. }
      eapply forall_le_exists_le; [exact (proj2 (z_land_fold_all_neg v0 vs Hall)) | exact Hex].
    + destruct (existsb (opt_is_le n) (o0 :: os)) eqn:Ele.
      * assert (Hex : Exists (fun v => v <= n) (v0 :: vs)).
        { pose proof (forall2_existsb_opt (fun v => Z.leb v n) _ _ Hm Ele) as Hx.
          eapply Exists_impl; [|exact Hx]. intros v Hv. apply Z.leb_le in Hv; exact Hv. }
        eapply forall_le_exists_le; [exact (proj2 (z_land_fold_all_neg v0 vs Hev)) | exact Hex].
      * destruct Hev as [Hall Hex].
        eapply forall_le_exists_le; [exact (proj2 (z_land_fold_all_neg v0 vs Hall)) | exact Hex].
Qed.

Theorem api_bitwised_eq_sound : forall nbits x y,
  api_bitwised_eq nbits x y = true -> x = y.
Proof.
  intros nbits x y H. unfold api_bitwised_eq in H.
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt in H.
  destruct H as (((((Hn & Hx0) & Hxm) & Hy0) & Hym) & Hchk).
  apply (proj2 (z_bitwised_eq_iff x y (Z.to_nat nbits)
                  ltac:(rewrite Z2Nat.id by lia; lia)
                  ltac:(rewrite Z2Nat.id by lia; lia))).
  assert (Hwalk : forall m, bitwised_check_exact m x y = true ->
            forall k, (k < m)%nat -> Z.land x (Z.shiftl 1 (Z.of_nat k)) = Z.land y (Z.shiftl 1 (Z.of_nat k))).
  { induction m as [|m IHm]; intros Hb k Hk; [lia|].
    simpl in Hb. apply andb_true_iff in Hb; destruct Hb as [Hm Hr].
    destruct (Nat.eq_dec k m) as [-> | Hne]; [apply Z.eqb_eq; exact Hm | apply IHm; [exact Hr | lia]]. }
  exact (Hwalk (Z.to_nat nbits) Hchk).
Qed.

Theorem api_heap_malloc_free_roundtrip_sound : forall sz,
  0 < sz -> api_heap_malloc_free_roundtrip sz = true.
Proof.
  intros sz Hsz. unfold api_heap_malloc_free_roundtrip, dh_malloc, dh_free, is_valid_rw_b, is_freeable_b.
  rewrite (proj2 (Z.ltb_lt 0 sz) Hsz).
  cbn [dh_alloc dh_region dh_mem dh_next Z.add].
  rewrite !Z.eqb_refl.
  rewrite (proj2 (Z.leb_le 0 sz) ltac:(lia)).
  rewrite (proj2 (Z.leb_le sz sz) (Z.le_refl _)).
  rewrite (proj2 (Z.ltb_lt 0 sz) Hsz).
  change (negb (Z.eqb 3 0)) with true.
  change (Z.leb 0 0) with true.
  change (Z.ltb 0 3) with true.
  change (Z.ltb 2 3) with true.
  cbn [andb dh_alloc dh_region dh_mem dh_next Z.add].
  rewrite !Z.eqb_refl.
  rewrite (proj2 (Z.leb_gt sz 0) ltac:(lia)).
  reflexivity.
Qed.

Theorem api_region_merge_size_divides : forall s1 s2,
  (api_region_merge_size s1 s2 | s1) /\ (api_region_merge_size s1 s2 | s2).
Proof.
  intros s1 s2. unfold api_region_merge_size.
  exact (rmerge_layout_gcd_divides Nat.min (RBlob s1) (RBlob s2)).
Qed.

Theorem api_q_to_float32_spec : ieee_single_round_spec 24 128 api_q_to_float32.
Proof. exact (round_q_to_ieee_exact_spec 24 128 ltac:(lia) ltac:(lia)). Qed.

Theorem api_q_to_float64_spec : ieee_single_round_spec 53 1024 api_q_to_float64.
Proof. exact (round_q_to_ieee_exact_spec 53 1024 ltac:(lia) ltac:(lia)). Qed.

Theorem api_f64_bits_is_finite_spec : forall bits : Z,
  api_f64_bits_is_finite bits = true <-> Z.land (Z.shiftr bits 52) 2047 < 2047.
Proof. exact f64_bits_is_finite_spec. Qed.

Theorem api_q_is_finite_spec : forall num den : Z,
  api_q_is_finite num den = true <-> den <> 0.
Proof. exact q_is_finite_spec. Qed.

Theorem api_probe_vc_vars_spec : probe_vars_spec api_probe_vc_vars.
Proof. exact probe_vc_vars_fixed_spec. Qed.

Theorem api_void_fun_object_kind_spec :
  void_size_spec (fun sv _ => void_obj_size (api_void_fun_object_kind true sv 0)) /\
  (forall sf, 0 < sf -> void_obj_size (api_void_fun_object_kind false 0 sf) = sf) /\
  api_allow_var_alloc_sizeof true = false /\
  api_memvar_fun_uses_mem true = true.
Proof. exact void_fun_object_kind_spec. Qed.

Theorem api_q_truncate_spec : forall op : trunc_op,
  q_truncate_spec op (api_q_truncate op).
Proof. exact q_truncate_fixed_spec. Qed.

Theorem api_range_comb_action_spec : forall r1 r2 x,
  (match api_range_comb_action (range_ne_status r1) (range_ne_status r2) with
   | RC_Empty => false
   | RC_Direct =>
       range_mem (opt_bound_add (fst r1) (fst r2), opt_bound_add (snd r1) (snd r2)) x
   | RC_GuardedDescr =>
       range_non_empty_b r1 && range_non_empty_b r2 &&
       range_mem (opt_bound_add (fst r1) (fst r2), opt_bound_add (snd r1) (snd r2)) x
   end = true) <-> range_add_sem r1 r2 x.
Proof. exact range_comb_add_fixed_iff. Qed.

Theorem api_pred_def_polarity_spec : forall body call_pol b,
  call_pred_in_ctx (pred_protected (api_pred_def_polarity true) body) call_pol = Some b ->
  (call_pol = Pol_Negative -> forall u, lpred_eval u body = true -> b = true) /\
  (call_pol = Pol_Positive -> forall u, b = true -> lpred_eval u body = true).
Proof. exact call_pred_in_ctx_sound. Qed.
