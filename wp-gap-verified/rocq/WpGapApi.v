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
  WgSequent WgTacticalsA WgTacticalsB WgMemFrontier WgCfgFrontier.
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

Fixpoint alloc_of_alist (al : list (Z * Z)) (b : Z) : Z :=
  match al with
  | [] => 0
  | (b0, sz) :: rest => if Z.eqb b b0 then sz else alloc_of_alist rest b
  end.

Definition api_ptr_comparable (alloc_list : list (Z * Z)) (ba oa bb ob : Z) : bool :=
  wg_ptr_comparable_fixed (alloc_of_alist alloc_list) ba oa bb ob.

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

(** Concrete evaluator of the verified [TacBitrange.land_leq] sufficient
    condition on values [xs] and bound [n]. *)
Definition api_bitrange_land_leq_cond (positive : bool) (xs : list Z) (n : Z) : bool :=
  if Z.leb 0 n then
    let case1 := existsb (fun v => Z.leb 0 v && Z.leb v n) xs in
    if positive then case1 else case1 || forallb (fun v => Z.ltb v 0) xs
  else if positive then false
  else forallb (fun v => Z.ltb v 0) xs && existsb (fun v => Z.leb v n) xs.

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

Theorem api_bitrange_land_leq_cond_sound : forall pos x y n,
  api_bitrange_land_leq_cond pos [x; y] n = true ->
  Z.land x y <= n.
Proof.
  intros pos x y n H. unfold api_bitrange_land_leq_cond in H.
  destruct (Z.leb 0 n) eqn:En.
  - apply Z.leb_le in En. destruct pos; simpl in H.
    + rewrite orb_false_r in H. apply orb_true_iff in H. destruct H as [Hx | Hy];
        apply andb_true_iff in Hx || apply andb_true_iff in Hy.
      * destruct Hx as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
        pose proof (z_land_le_l x y H1). lia.
      * destruct Hy as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
        pose proof (z_land_le_r x y H1). lia.
    + rewrite orb_false_r, andb_true_r in H.
      apply orb_true_iff in H. destruct H as [Hc1 | Hc2].
      * apply orb_true_iff in Hc1. destruct Hc1 as [Hx | Hy].
        -- apply andb_true_iff in Hx; destruct Hx as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
           pose proof (z_land_le_l x y H1). lia.
        -- apply andb_true_iff in Hy; destruct Hy as [H1 H2]; apply Z.leb_le in H1; apply Z.leb_le in H2.
           pose proof (z_land_le_r x y H1). lia.
      * apply andb_true_iff in Hc2; destruct Hc2 as [Hx Hy]; apply Z.ltb_lt in Hx; apply Z.ltb_lt in Hy.
        pose proof (z_land_neg_le x y Hx Hy). lia.
  - destruct pos; [discriminate|]. simpl in H.
    rewrite andb_true_r, orb_false_r in H.
    apply andb_true_iff in H; destruct H as [Hneg Hle].
    apply andb_true_iff in Hneg; destruct Hneg as [Hx Hy]; apply Z.ltb_lt in Hx; apply Z.ltb_lt in Hy.
    pose proof (z_land_neg_le x y Hx Hy) as (_ & Hl1 & Hl2).
    apply orb_true_iff in Hle; destruct Hle as [H1 | H2]; apply Z.leb_le in H1 || apply Z.leb_le in H2; lia.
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
