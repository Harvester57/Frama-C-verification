(** * NegativeWitnesses: Refutations of confirmed live and model-only WP/Region defects

    For every live defect confirmed on vanilla Frama-C 35.0~~dev (Bromine,
    commit 438c6df4c2) in [docs/PLAN_WP_GAP_VERIFIED.md] (#422-#429 and #288
    Typed root cause), plus key model-only design findings, this file proves a
    [refute_buggy_<stem>] / [fixed_<stem>_satisfies_spec] theorem pair:
    - [refute_buggy_<stem>]: the faithful upstream rule violates its spec;
    - [fixed_<stem>_satisfies_spec]: the verified rule satisfies it.

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=caveat_nullable_missing_sep class=bug lines=plugins/wp/src/MemoryContext.ml:284-290 diff=bug_caveat_nullable_missing_sep
    WITNESS stem=wp_subset_union class=bug lines=plugins/wp/src/Cvalues.ml:969-982 diff=bug_wp_subset_union
    WITNESS stem=wp_pointer_comparable class=bug lines=plugins/wp/src/LogicSemantics.ml:885-893 diff=bug_wp_pointer_comparable
    WITNESS stem=tac_bitrange_land_any class=bug lines=plugins/wp/src/TacBitrange.ml:55,61,65 diff=bug_tac_bitrange_land_any
    WITNESS stem=wprte_special_float_status class=bug lines=plugins/wp/src/wpRTE.ml:95-97 diff=bug_wprte_special_float_status
    WITNESS stem=refusage_param_byaddr class=bug lines=plugins/wp/src/RefUsage.ml:696 diff=bug_refusage_param_byaddr
    WITNESS stem=why3import_recursive_ddata class=bug lines=plugins/wp/src/Why3Import.ml:155-169 diff=bug_why3import_recursive_ddata
    WITNESS stem=driver_boolean_kind class=bug lines=plugins/wp/src/driver.ml:61 diff=bug_driver_boolean_kind
    WITNESS stem=wp_from_nothing_typed class=bug lines=plugins/wp/src/RefUsage.ml:751-766,plugins/wp/src/Factory.ml:199,plugins/wp/src/MemVar.ml:383 diff=bug_wp_from_nothing_typed
    WITNESS stem=membytes_float_admit class=design lines=plugins/wp/src/MemBytes.ml:458-486 diff=none
    WITNESS stem=membytes_addr_pigeonhole class=design lines=plugins/wp/src/MemBytes.ml:889-897 diff=none
    WITNESS stem=tac_bitwised_63bit_mask class=design lines=plugins/wp/src/TacBitwised.ml:16 diff=none
    WITNESS stem=vset_is_empty_descr class=design lines=plugins/wp/src/Vset.ml:182,plugins/wp/src/Vset.ml:105 diff=none
    WITNESS stem=wpreached_por_const class=cand lines=plugins/wp/src/wpReached.ml:60-63 diff=none
    WITNESS stem=region_add_field_range_strict class=design lines=plugins/region/src/memory.ml:500-516 diff=none
    WITNESS stem=cfloat_double_rounding class=bug lines=plugins/wp/src/Cfloat.ml:131 diff=dropin_wp_67_double_rounding
    WITNESS stem=non_finite_const class=bug lines=plugins/wp/src/Cfloat.ml:127-162 diff=dropin_wp_68_non_finite
    WITNESS stem=probe_drops_frame class=bug lines=plugins/wp/src/cfgWP.ml:291 diff=dropin_wp_19_probe_frame
    WITNESS stem=void_object_size class=bug lines=plugins/wp/src/ctypes.ml:318,plugins/wp/src/MemBytes.ml:638,plugins/wp/src/MemTyped.ml:556,plugins/wp/src/MemVar.ml:484 diff=dropin_wp_64_void_size
    WITNESS stem=floor_ceil_truncate class=bug lines=plugins/wp/src/Cmath.ml:51 diff=dropin_wp_65_floor_ceil_truncate
    WITNESS stem=empty_range_add_sub class=bug lines=plugins/wp/src/Vset.ml:363,377,plugins/wp/src/Cvalues.ml:808 diff=dropin_wp_66_empty_range
    WITNESS stem=dangling_in_predicate class=bug lines=plugins/wp/src/LogicCompiler.ml:660,695,730 diff=dropin_wp_95_dangling_pred

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From WpGapVerified Require Import
  WgWhy3MemBytes WgCompilerLogic WgWhy3Import
  WgSequent WgTacticalsA WgTacticalsB WgMemFrontier WgCfgFrontier
  WgWpSoundness.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* #422: caveat_nullable_missing_sep (MemoryContext.ml:284-290)              *)
(* ========================================================================= *)

Definition caveat_main_sep_spec
    (chk : list (Z * Z * Z) -> list (Z * Z * Z) -> bool) : Prop :=
  forall core nullables a b i j,
    chk core nullables = true ->
    (i < j)%nat ->
    nth_error core i = Some a ->
    nth_error core j = Some b ->
    interval_sep_b a b = true.

Theorem fixed_caveat_nullable_missing_sep_satisfies_spec :
  caveat_main_sep_spec caveat_main_sep_fixed.
Proof.
  intros core nullables a b i j H Hij Hi Hj.
  exact (caveat_main_sep_fixed_sound core nullables a b i j H Hij Hi Hj).
Qed.

(** [f_nullable_bug(NULL, &g)]: [core = [(1,0,4); (1,0,4)]] aliases [q] with
    [&g], while [nullables = [(0,0,4)]] has [p = NULL]. Upstream accepts it! *)
Theorem refute_buggy_caveat_nullable_missing_sep :
  ~ caveat_main_sep_spec caveat_main_sep_upstream.
Proof.
  intro H.
  specialize (H [(1, 0, 4); (1, 0, 4)] [(0, 0, 4)] (1, 0, 4) (1, 0, 4) 0%nat 1%nat
                eq_refl ltac:(lia) eq_refl eq_refl).
  discriminate H.
Qed.

(* ========================================================================= *)
(* #423: wp_subset_union (Cvalues.ml:969-982)                                *)
(* ========================================================================= *)

Definition ptr_subset_spec (chk : list ptr_seg -> list ptr_seg -> bool) : Prop :=
  forall ra rb,
    chk ra rb = true <->
    (forall b o, ptr_set_mem b o ra = true -> ptr_set_mem b o rb = true).

Theorem fixed_wp_subset_union_satisfies_spec :
  ptr_subset_spec wg_ptr_subset_fixed.
Proof. exact wg_ptr_subset_fixed_spec. Qed.

Theorem refute_buggy_wp_subset_union :
  ~ ptr_subset_spec wg_ptr_subset_upstream.
Proof.
  intro H.
  pose proof wp_subset_union_bug_witness as [Hup Hfx].
  pose proof (proj1 (wg_ptr_subset_fixed_spec _ _) Hfx) as Hmem.
  apply (proj2 (H [mk_ptr_seg 1 0 1] [mk_ptr_seg 1 0 0; mk_ptr_seg 1 1 1])) in Hmem.
  congruence.
Qed.

(* ========================================================================= *)
(* #424: wp_pointer_comparable (LogicSemantics.ml:885-893)                   *)
(* ========================================================================= *)

Definition ptr_comparable_spec
    (chk : (Z -> Z) -> Z -> Z -> Z -> Z -> bool) : Prop :=
  forall alloc ba oa bb ob,
    chk alloc ba oa bb ob = true <->
    ((ba = 0 \/ (0 <= oa <= alloc ba /\ 0 < alloc ba)) /\
     (bb = 0 \/ (0 <= ob <= alloc bb /\ 0 < alloc bb)) /\
     (ba = 0 \/ bb = 0 \/ ba = bb)).

Theorem fixed_wp_pointer_comparable_satisfies_spec :
  ptr_comparable_spec wg_ptr_comparable_fixed.
Proof. exact wg_ptr_comparable_fixed_spec. Qed.

Theorem refute_buggy_wp_pointer_comparable :
  ~ ptr_comparable_spec (fun _ => wg_ptr_comparable_upstream).
Proof.
  intro H.
  set (alloc := fun b : Z => if Z.eqb b 1 then 4 else 0).
  pose proof (proj2 (H alloc 1 0 0 0)) as Hnull.
  assert (Hok : (1 = 0 \/ (0 <= 0 <= alloc 1 /\ 0 < alloc 1)) /\
                (0 = 0 \/ (0 <= 0 <= alloc 0 /\ 0 < alloc 0)) /\
                (1 = 0 \/ 0 = 0 \/ 1 = 0)).
  { unfold alloc; simpl. lia. }
  specialize (Hnull Hok). discriminate Hnull.
Qed.

(* ========================================================================= *)
(* #425: tac_bitrange_land_any (TacBitrange.ml:55,61,65)                     *)
(* ========================================================================= *)

Definition bitrange_land_leq_spec
    (tac : bool -> iterm -> list iterm -> Z -> wtactic) : Prop :=
  forall pos e0 es n, wtactical_sound (tac pos e0 es n).

Theorem fixed_tac_bitrange_land_any_satisfies_spec :
  bitrange_land_leq_spec tac_bitrange_land_leq.
Proof. exact tac_bitrange_land_leq_sound. Qed.

(** Witness 1 ([n = 0]): goal [(x land y) <= 0] under [x = -1 /\ y = 1].
    Upstream reduces goal to [(0 <= x <= 0 \/ 0 <= y <= 0) \/ (x < 0 \/ y < 0)],
    which is valid because [x = -1 < 0], yet [Z.land (-1) 1 = 1 > 0]! *)
Theorem refute_buggy_tac_bitrange_land_any :
  ~ bitrange_land_leq_spec tac_bitrange_land_leq_upstream.
Proof.
  intro H.
  set (hs := [SHave (WEq (IVar 0%nat) (ICst (-1))); SHave (WEq (IVar 1%nat) (ICst 1))]).
  set (sq := (hs, WLe (ILand (IVar 0%nat) (IVar 1%nat)) (ICst 0))).
  assert (Ht : tac_bitrange_land_leq_upstream false (IVar 0%nat) [IVar 1%nat] 0 sq =
               Some [(hs, WOr (wdisj (map (fun e => WAnd (is_pos_f e) (WLe e (ICst 0))) [IVar 0%nat; IVar 1%nat]))
                              (wdisj (map is_neg_f [IVar 0%nat; IVar 1%nat])))]).
  { reflexivity. }
  assert (Hv : wall_valid [(hs, WOr (wdisj (map (fun e => WAnd (is_pos_f e) (WLe e (ICst 0))) [IVar 0%nat; IVar 1%nat]))
                                    (wdisj (map is_neg_f [IVar 0%nat; IVar 1%nat])))]).
  { intros s [<- | []] env [Hh Hg].
    apply Hg. right. left. simpl in Hh. destruct Hh as [Hx [Hy _]]. simpl. lia. }
  pose proof (H false (IVar 0%nat) [IVar 1%nat] 0 sq _ Ht Hv) as Hval.
  set (env0 := mkwenv (fun n => if Nat.eqb n 0 then -1 else 1)
                      (fun _ _ => 0) (fun _ _ => 0) (fun _ => [])
                      (fun _ _ => 0) (fun _ _ => True)).
  apply (Hval env0).
  split; [simpl; repeat split; reflexivity|].
  simpl. change (Z.land (-1) 1) with 1. lia.
Qed.

(** Witness 2 ([n = -5]): goal [(x land y) <= -5] under [x = -6 /\ y = 0].
    Upstream reduces goal to [x <= -5 \/ y <= -5] (valid!), yet [Z.land (-6) 0 = 0 > -5]. *)
Theorem refute_buggy_tac_bitrange_land_any_neg :
  ~ bitrange_land_leq_spec tac_bitrange_land_leq_upstream.
Proof.
  intro H.
  set (hs := [SHave (WEq (IVar 0%nat) (ICst (-6))); SHave (WEq (IVar 1%nat) (ICst 0))]).
  set (sq := (hs, WLe (ILand (IVar 0%nat) (IVar 1%nat)) (ICst (-5)))).
  assert (Ht : tac_bitrange_land_leq_upstream false (IVar 0%nat) [IVar 1%nat] (-5) sq =
               Some [(hs, wdisj (map (fun e => WLe e (ICst (-5))) [IVar 0%nat; IVar 1%nat]))]).
  { reflexivity. }
  assert (Hv : wall_valid [(hs, wdisj (map (fun e => WLe e (ICst (-5))) [IVar 0%nat; IVar 1%nat]))]).
  { intros s [<- | []] env [Hh Hg].
    apply Hg. left. simpl in Hh. destruct Hh as [Hx [Hy _]]. simpl. lia. }
  pose proof (H false (IVar 0%nat) [IVar 1%nat] (-5) sq _ Ht Hv) as Hval.
  set (env0 := mkwenv (fun n => if Nat.eqb n 0 then -6 else 0)
                      (fun _ _ => 0) (fun _ _ => 0) (fun _ => [])
                      (fun _ _ => 0) (fun _ _ => True)).
  apply (Hval env0).
  split; [simpl; repeat split; reflexivity|].
  simpl. change (Z.land (-6) 0) with 0. lia.
Qed.

(* ========================================================================= *)
(* #426: wprte_special_float_status (wpRTE.ml:95-97)                         *)
(* ========================================================================= *)

Definition wprte_missing_spec
    (chk : (rte_kind -> bool) -> (rte_kind -> bool) -> bool) : Prop :=
  forall opt_on computed,
    chk opt_on computed = false <->
    (forall k, opt_on k = true -> computed k = true).

Theorem fixed_wprte_special_float_status_satisfies_spec :
  wprte_missing_spec wprte_missing_fixed.
Proof. exact wprte_missing_fixed_spec. Qed.

Theorem refute_buggy_wprte_special_float_status :
  ~ wprte_missing_spec wprte_missing_upstream.
Proof.
  intro H.
  pose proof wprte_special_float_bug_witness as [Hup _].
  specialize (proj1 (H (fun k => rte_eqb k RTE_SpecialFloat)
                       (fun k => rte_eqb k RTE_FloatToInt)) Hup RTE_SpecialFloat eq_refl).
  discriminate.
Qed.

(* ========================================================================= *)
(* #427: refusage_param_byaddr (RefUsage.ml:696)                             *)
(* ========================================================================= *)

Definition refusage_param_spec
    (f : ref_access -> arg_model -> list (nat * ref_access)) : Prop :=
  forall a x,
    a <> RANone ->
    lookup_ra x (f a (AMLocVar x)) <> RANone /\
    (a = RAAddr -> lookup_ra x (f a (AMLocVar x)) = RAAddr).

Theorem fixed_refusage_param_byaddr_satisfies_spec :
  refusage_param_spec wg_refusage_param_fixed.
Proof. exact refusage_param_fixed_preserves_addrof. Qed.

Theorem refute_buggy_refusage_param_byaddr :
  ~ refusage_param_spec wg_refusage_param_upstream.
Proof.
  intro H.
  destruct (H RAAddr 0%nat ltac:(discriminate)) as [Hne _].
  apply Hne. reflexivity.
Qed.

(* ========================================================================= *)
(* #428: why3import_recursive_ddata (Why3Import.ml:155-169)                  *)
(* ========================================================================= *)

Definition rec_ddata_unique_spec
    (f : nat -> list nat -> list nat -> list nat) : Prop :=
  forall ts ctor_arg_ts, count_nat ts (f ts ctor_arg_ts []) = 1%nat.

Theorem fixed_why3import_recursive_ddata_satisfies_spec :
  rec_ddata_unique_spec rec_ddata_entries_fixed.
Proof. exact why3import_rec_ddata_fixed_unique. Qed.

Theorem refute_buggy_why3import_recursive_ddata :
  ~ rec_ddata_unique_spec (rec_ddata_entries_upstream 2%nat).
Proof.
  intro H.
  specialize (H 10%nat [10%nat; 10%nat]).
  pose proof why3import_rec_ddata_bug_witness as [Hup _].
  lia.
Qed.

(* ========================================================================= *)
(* #429: driver_boolean_kind (driver.ml:61)                                  *)
(* ========================================================================= *)

Definition driver_kind_spec (f : acsl_type -> lb_kind) : Prop :=
  forall tbl name args link,
    driver_lookup (driver_register f tbl name args link) name (map lkind_of_acsl args) = Some link.

Theorem fixed_driver_boolean_kind_satisfies_spec :
  driver_kind_spec driver_kind_fixed.
Proof. exact driver_fixed_lookup_sound. Qed.

Theorem refute_buggy_driver_boolean_kind :
  ~ driver_kind_spec driver_kind_upstream.
Proof.
  intro H.
  specialize (H [] 1%nat [ATBool] 42%nat).
  pose proof driver_boolean_mismatch_witness as [Hup _].
  congruence.
Qed.

(* ========================================================================= *)
(* #288: wp_from_nothing_typed (RefUsage.ml:751-766 + Factory/MemVar)        *)
(* ========================================================================= *)

Definition refusage_addrof_heap_spec (an : list fn_usage_info -> usage_map) : Prop :=
  forall prog info f x,
    In info prog ->
    lookup_ra x (fn_code_usage info) = RAAddr ->
    place_of_access (an prog f x) = VP_HEAP.

Theorem fixed_wp_from_nothing_typed_satisfies_spec :
  refusage_addrof_heap_spec refusage_fixed.
Proof. exact refusage_fixed_addrof_heap. Qed.

Theorem refute_buggy_wp_from_nothing_typed :
  ~ refusage_addrof_heap_spec refusage_upstream_once.
Proof.
  intro H.
  assert (Hin : In (mk_fn_usage 1 [(0%nat, RAAddr); (1%nat, RAValue)] [(1%nat, RAValue)] []) prog_288).
  { right; left; reflexivity. }
  specialize (H prog_288 _ 0%nat 0%nat Hin eq_refl).
  pose proof refusage_288_and_chain_divergence as [Hup _].
  congruence.
Qed.

(* ========================================================================= *)
(* Model-only / design witnesses (class=design, class=cand)                  *)
(* ========================================================================= *)

Definition float_guard_spec (g : Z -> Z -> bool) : Prop :=
  forall w i, w > 0 -> g w i = true -> 0 <= i < 2 ^ w.

Theorem fixed_membytes_float_admit_satisfies_spec :
  float_guard_spec wg_float_encode_decode_guard_fixed.
Proof.
  intros w i Hw H. unfold wg_float_encode_decode_guard_fixed, is_uintb in H.
  apply andb_true_iff in H; destruct H as [H1 H2].
  apply Z.leb_le in H1; apply Z.ltb_lt in H2. lia.
Qed.

Theorem refute_buggy_membytes_float_admit :
  ~ float_guard_spec wg_float_encode_decode_guard_upstream.
Proof.
  intro H. specialize (H 32 (-1) ltac:(lia) eq_refl). lia.
Qed.

Theorem refute_buggy_membytes_addr_pigeonhole :
  ~ (exists (addr_of_int : Z -> mb_addr) (int_of_addr : mb_addr -> Z),
       (forall a, addr_of_int (int_of_addr a) = a) /\
       (forall a, 0 <= int_of_addr a < 2 ^ 64)).
Proof.
  intros [addr_of [int_of [Hbij Hrng]]].
  exact (membytes_pointers_int_range_inconsistent 64 int_of addr_of ltac:(lia) (fun o => Hbij _) Hrng).
Qed.

Theorem fixed_membytes_addr_pigeonhole_satisfies_spec :
  exists (int_of : mb_addr -> Z) (addr_of : Z -> mb_addr),
    (forall a, is_uint 64 (int_of a)) /\
    (forall a, is_uint 32 (mb_base a) -> is_uint 32 (mb_off a) ->
       addr_of (int_of a) = a).
Proof. exact (membytes_pointers_bounded_consistent 32 ltac:(lia)). Qed.

Definition bitwised_mask_spec (mask : nat -> Z) : Prop :=
  forall k : nat, mask k = 2 ^ (Z.of_nat k).

Theorem fixed_tac_bitwised_63bit_mask_satisfies_spec :
  bitwised_mask_spec (fun k => Z.shiftl 1 (Z.of_nat k)).
Proof.
  intro k. rewrite Z.shiftl_1_l. reflexivity.
Qed.

(** [TacBitwised.ml:16]: [1 lsl k] in 63-bit OCaml signed [int] overflows at
    [k = 62] ([-2^62]) and [k = 63] ([0]), violating [mask k = 2^k]. *)
Theorem refute_buggy_tac_bitwised_63bit_mask :
  ~ bitwised_mask_spec ocaml63_lsl1.
Proof.
  intro H. specialize (H 63%nat). vm_compute in H. discriminate.
Qed.

Definition vset_is_empty_spec (f : vset_atom -> bool) : Prop :=
  forall s, f s = true <-> (forall x, vset_atom_mem x s = false).

Theorem fixed_vset_is_empty_descr_satisfies_spec :
  vset_is_empty_spec vset_is_empty_fixed.
Proof. exact vset_is_empty_fixed_spec. Qed.

Theorem refute_buggy_vset_is_empty_descr :
  ~ vset_is_empty_spec vset_is_empty_upstream.
Proof.
  intro H.
  specialize (proj1 (H (VSDescr [(0, true)])) eq_refl 0).
  discriminate.
Qed.

Definition wpreached_const_spec (f : bool -> WgCfgFrontier.rpred -> bool) : Prop :=
  forall p cond val, f cond p = true -> WgCfgFrontier.rpred_eval val p = cond.

Theorem fixed_wpreached_por_const_satisfies_spec :
  wpreached_const_spec is_pred_const_fixed.
Proof. exact is_pred_const_fixed_sound. Qed.

Theorem refute_buggy_wpreached_por_const :
  ~ wpreached_const_spec is_pred_const_upstream.
Proof.
  intro H.
  specialize (H (WgCfgFrontier.RPOr WgCfgFrontier.RPFalse WgCfgFrontier.RPTrue)
                false (fun _ => false) eq_refl).
  discriminate H.
Qed.

Definition region_field_range_spec (f : Z -> Z -> Z -> nat -> option rlayout) : Prop :=
  forall sz off len nd l, f sz off len nd = Some l -> rlayout_wf l.

Theorem fixed_region_add_field_range_strict_satisfies_spec :
  region_field_range_spec radd_field_range_fixed.
Proof. exact radd_field_range_fixed_wf. Qed.

Theorem refute_buggy_region_add_field_range_strict :
  ~ region_field_range_spec radd_field_range_upstream.
Proof.
  intro H.
  specialize (H 64 0 64 0%nat (RCompound 64 [mkrrange 0 64 0%nat]) eq_refl).
  destruct H as (_ & _ & Hstrict).
  destruct (Hstrict (mkrrange 0 64 0%nat) (or_introl eq_refl)) as (_ & _ & _ & Hne).
  apply Hne. split; reflexivity.
Qed.

(* ========================================================================= *)
(* #67: cfloat_double_rounding (Cfloat.ml:131)                               *)
(* ========================================================================= *)

Theorem fixed_cfloat_double_rounding_satisfies_spec :
  ieee_single_round_spec 24 128 round_q_to_f32.
Proof.
  apply round_q_to_ieee_exact_spec; lia.
Qed.

(** [x = 1152921573326323713 = 2^60 + 2^36 + 1]: strictly above midpoint
    [2^60 + 2^36], so single-rounding rounds up to [2^60 + 2^37], while
    double-rounding through binary64 drops [+1] and ties down to [2^60]. *)
Theorem refute_buggy_cfloat_double_rounding :
  ~ ieee_single_round_spec 24 128 round_q_to_f32_double_upstream.
Proof.
  intro H.
  destruct (H 1152921573326323713 1 ltac:(lia)) as [_ Hfin].
  destruct (Hfin false 8388608 37 eq_refl) as (_ & Hulp & _).
  vm_compute in Hulp. congruence.
Qed.

(* ========================================================================= *)
(* #68: non_finite_const (Cfloat.ml:127-162)                                 *)
(* ========================================================================= *)

Definition finite_const_guard_spec (g : Z -> Z -> bool) : Prop :=
  forall num den, g num den = true -> den <> 0.

Theorem fixed_non_finite_const_satisfies_spec :
  finite_const_guard_spec q_is_finite.
Proof.
  intros num den H. apply (proj1 (q_is_finite_spec num den) H).
Qed.

Theorem refute_buggy_non_finite_const :
  ~ finite_const_guard_spec (fun _ _ => true).
Proof.
  intro H. exact (H 1 0 eq_refl eq_refl).
Qed.

(* ========================================================================= *)
(* #19: probe_drops_frame (cfgWP.ml:291)                                     *)
(* ========================================================================= *)

Theorem fixed_probe_drops_frame_satisfies_spec :
  probe_vars_spec probe_vc_vars_fixed.
Proof.
  exact probe_vc_vars_fixed_spec.
Qed.

Theorem refute_buggy_probe_drops_frame :
  ~ probe_vars_spec probe_vc_vars_upstream.
Proof.
  intro H.
  pose proof (proj1 (H [1] [2] 2) (or_introl eq_refl)) as Hin.
  simpl in Hin. destruct Hin as [H12 | []]. discriminate H12.
Qed.

(* ========================================================================= *)
(* #64: void_object_size (ctypes.ml:318, MemBytes/MemTyped/MemVar)           *)
(* ========================================================================= *)

Theorem fixed_void_object_size_satisfies_spec :
  void_size_spec (fun sv _ => void_obj_size (void_fun_object_kind true sv 0)).
Proof.
  exact (proj1 void_fun_object_kind_spec).
Qed.

Theorem refute_buggy_void_object_size :
  ~ void_size_spec (fun _ si => void_obj_size_upstream si).
Proof.
  intro H.
  specialize (H 0 4 ltac:(lia)).
  unfold void_obj_size_upstream in H. simpl in H. lia.
Qed.

(* ========================================================================= *)
(* #65: floor_ceil_truncate (Cmath.ml:51)                                    *)
(* ========================================================================= *)

Theorem fixed_floor_ceil_truncate_satisfies_spec :
  q_truncate_spec TR_Floor (q_truncate_fixed TR_Floor).
Proof.
  exact (q_truncate_fixed_spec TR_Floor).
Qed.

(** [\floor(9007199254740993.5)]: binary64 rounds [18014398509481987 / 2] up
    to [9007199254740994], violating [z * 2 <= 18014398509481987]. *)
Theorem refute_buggy_floor_ceil_truncate :
  ~ q_truncate_spec TR_Floor (q_truncate_upstream TR_Floor).
Proof.
  intro H.
  destruct (H 18014398509481987 2 ltac:(lia)) as [z [Hz Hbound]].
  vm_compute in Hz. injection Hz as <-. simpl in Hbound. lia.
Qed.

(* ========================================================================= *)
(* #66: empty_range_add_sub (Vset.ml:363,377, Cvalues.ml:808)                *)
(* ========================================================================= *)

Definition range_add_spec
    (f : (option Z * option Z) -> (option Z * option Z) -> Z -> bool) : Prop :=
  forall r1 r2 x, f r1 r2 x = true <-> range_add_sem r1 r2 x.

Theorem fixed_empty_range_add_sub_satisfies_spec :
  range_add_spec range_comb_add_fixed.
Proof.
  exact range_comb_add_fixed_iff.
Qed.

Theorem refute_buggy_empty_range_add_sub :
  ~ range_add_spec range_comb_add_upstream.
Proof.
  intro H.
  pose proof (proj1 (H (Some 5, Some 3) (Some 0, Some 10) 8) eq_refl)
    as [x1 [x2 [Hx1 _]]].
  unfold range_mem, opt_lo_mem, opt_hi_mem in Hx1. simpl in Hx1.
  rewrite andb_true_iff, !Z.leb_le in Hx1. lia.
Qed.

(* ========================================================================= *)
(* #95: dangling_in_predicate (LogicCompiler.ml:660,695,730)                 *)
(* ========================================================================= *)

Theorem fixed_dangling_in_predicate_satisfies_spec :
  pred_def_sound (pred_protected (pred_def_polarity true)).
Proof.
  exact pred_protected_nopol_exact.
Qed.

Theorem refute_buggy_dangling_in_predicate :
  ~ pred_def_sound (pred_protected Pol_Positive).
Proof.
  intro H.
  specialize (H (LP_Not LP_Unsupported) false eq_refl false).
  discriminate H.
Qed.
