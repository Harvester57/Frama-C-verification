(** * NegativeWitnesses: formal refutations of Frama-C 34.0~beta defects in
    the whole-program memory layer, paired with proofs that the verified
    [Model_core] operations satisfy the very same specifications.

    Each defect [bug_<stem>] is modelled by a small Rocq function [buggy_*]
    that mirrors the Frama-C algorithm on our types (file:line cited), and
    comes with theorems stated against ONE specification predicate:
    - [refute_buggy_<stem>] (or [refute_buggy_<stem>_<variant>]): the buggy
      model violates the specification on a concrete witness input;
    - [fixed_<stem>[_<variant>]_satisfies_spec]: our verified operation
      satisfies it (in general when a general theorem exists, otherwise on
      the witness input).

    The machine-readable list below (one [WITNESS] line per defect, with its
    identifier in model-verified/diff/diff_report.json) is read by verify.sh
    to build the [negative_witnesses] section of rocq_report.json.

    WITNESS bug_memory_zone_of_bases_extra_bit diff=bug_memory_zone_of_bases_extra_bit
    WITNESS bug_lmap_add_binding_exact_multibase diff=bug_lmap_add_binding_exact_multibase
    WITNESS bug_locations_overlaps_partial_prefix diff=bug_locations_overlaps_partial_prefix
    WITNESS bug_lmap_bitwise_bottom_top_zone diff=bug_lmap_bitwise_bottom_top_zone
    WITNESS bug_lmap_paste_all_invalid_unchanged diff=bug_lmap_paste_all_invalid_unchanged
    WITNESS bug_lmap_merge_into_top diff=bug_lmap_merge_into_top
    WITNESS bug_lmap_paste_size0_garbled_dst diff=bug_lmap_paste_size0_garbled_dst
    WITNESS bug_lmap_bitwise_is_included_fast_path diff=bug_lmap_bitwise_is_included_fast_path
    WITNESS bug_lmap_bitwise_add_binding_loc_exact_imprecise diff=bug_lmap_bitwise_add_binding_loc_exact_imprecise
    WITNESS bug_base_offset_for_validity_bitfield_false diff=bug_base_offset_for_validity_bitfield_false
    WITNESS bug_lmap_write_empty_base diff=bug_lmap_write_empty_base
    WITNESS bug_lmap_paste_offsetmap_oob_non_bottom diff=bug_lmap_paste_all_invalid_unchanged

    Defects (all confirmed live against Frama-C 34.0~beta):
      1. [bug_memory_zone_of_bases_extra_bit] (memory_zone.ml:72, precision):
         [of_bases] binds [Int_Intervals.inject_bounds 0 size] (inclusive):
         a 32-bit base gets bits [0..32] instead of [0..31].
      2. [bug_lmap_add_binding_exact_multibase] (lmap.ml:131-166, update at
         lmap.ml:146; contract lmap_sig.ml:107-115; soundness): [~exact:true]
         is passed to every base of a multi-base location, so a write through
         [{b1:{0}; b2:{0}}] strongly updates both bases.
      3. [bug_locations_overlaps_partial_prefix] (locations.ml:275-278 and
         addresses.ml:285-303; locations.mli:77-82 contract; soundness):
         with [size = max n1 n2] and [~partial:true], two accesses at the
         same offset with different sizes are reported as not overlapping.
      4. [bug_lmap_bitwise_bottom_top_zone] (lmap_bitwise.ml:287-290 [find]
         and lmap_bitwise.ml:261-266 [add_binding], precision): on the
         Bottom state with a Top zone, [find] answers [`Value V.top] and
         [add_binding] answers [Top].
      5. [bug_lmap_paste_all_invalid_unchanged] (lmap.ml:468-494 and
         lmap.ml:733-740, precision): [had_non_bottom := true] (lmap.ml:484)
         is set before the result of [paste_slice] is inspected, so a paste
         whose every target offset is invalid returns the state unchanged.
      6. [bug_lmap_merge_into_top] (lmap.ml:703-705, soundness):
         [merge ~into:Top t] returns [t], dropping every state of [Top].
      7. [bug_lmap_paste_size0_garbled_dst] (lmap.ml:496-506, soundness):
         a 0-bit paste through a garbled destination [Top (Set {b1; b2})]
         makes the state Bottom ([find_imprecise] on the 0-size validity).
      8. [bug_lmap_bitwise_is_included_fast_path] (lmap_bitwise.ml:323-331,
         soundness, [default_is_bottom = false]): the fast path "left map
         empty => included" answers [true] for [is_included empty m2] even
         when [m2] binds a base below the (top) default.
      9. [bug_lmap_bitwise_add_binding_loc_exact_imprecise]
         (lmap_bitwise.ml:269-277, soundness): [add_binding_loc ~exact:true]
         passes [exact] unchanged and strongly updates every target of an
         imprecise location.
     10. [bug_base_offset_for_validity_bitfield_false] (base.ml:358 ->
         int_val.ml:77, crash): [offset_for_validity ~bitfield:false] on
         [Known (1, 6)] for a 1-bit read rounds [1..6] to multiples of 8,
         obtaining min 8 > max 0, and [Int_val.make] fails its assertion.
     11. [bug_lmap_write_empty_base] (lmap.ml:131-166 with tr_offset.ml:47,
         precision): an 8-bit write into a base of validity [Empty] trims
         its offsets to [Set []], [Offsetmap.update] returns the offsetmap
         unchanged, [had_non_bottom] is set, and the state stays reachable
         although no concrete write exists. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import
  ModelTypes MemoryZone LocationsSpec LmapBitwise LmapModel LmapParam.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Common witness environment and concrete states                            *)
(** ========================================================================= *)

(** Base 0 is NULL; bases 1 and 2 are 8-bit globals; every other base is
    invalid (no memory, so its concretization is unconstrained). *)
Definition wenv (b : base_id) : base_info :=
  if b =? 0 then mk_base_info BKNull VInvalid false
  else if (b =? 1) || (b =? 2) then mk_base_info BKGlobal (VKnown 0 7) false
  else mk_base_info BKGlobal VInvalid false.

Lemma wenv_wf : wf_env wenv.
Proof.
  intros b Hb. unfold wf_base_info, wenv.
  destruct (Z.eqb_spec b 0) as [E0 | N0].
  - subst b. cbn. split; [exact I |]. split; [split; reflexivity | discriminate].
  - destruct ((b =? 1) || (b =? 2)); cbn.
    + split; [lia |]. split; [| discriminate].
      split; [unfold base_null, CvalTypes.base_null; lia | discriminate].
    + split; [exact I |]. split; [| discriminate].
      split; [unfold base_null, CvalTypes.base_null; lia | discriminate].
Qed.

Lemma wenv_cases : forall b,
  b = 1 \/ b = 2 \/ bi_validity (wenv b) = VInvalid.
Proof.
  intros b. unfold wenv.
  destruct (Z.eqb_spec b 0); [right; right; reflexivity |].
  destruct (Z.eqb_spec b 1); [left; assumption |].
  destruct (Z.eqb_spec b 2); [right; left; assumption |].
  right; right; reflexivity.
Qed.

(** An 8-bit offsetmap holding the initialized singleton [{z}]. *)
Definition om_val (z : Z) : offsetmap := om_create 8 (vou_singleton z) 8.

Definition slice8 (z : Z) : slice :=
  mk_slice 0 7 0 8 (mk_vou (mk_v_flags true false) (VInt (Some z) (Some z) 0 1)).

Lemma om_val_1 : om_val 1 = [slice8 1].
Proof. reflexivity. Qed.

(** The 8-bit word [z] at every base and every offset (little-endian). *)
Definition mem_of (z : Z) : mem := fun p => cword_of_Z true 8 z p.

Lemma gamma_v_singleton8 : forall z,
  gamma_v true 8 (mk_vou (mk_v_flags true false) (VInt (Some z) (Some z) 0 1))
    (cword_of_Z true 8 z).
Proof.
  intros z. unfold gamma_v. cbn [vou_val]. exists z. split.
  - cbn. split; [lia | split; [lia | apply Z.mod_1_r]].
  - intros k _. unfold cword_of_Z. reflexivity.
Qed.

Lemma gamma_slice8 : forall z, gamma_offsetmap true [slice8 z] (mem_of z).
Proof.
  intros z. constructor; [| constructor].
  intros w0 Hm Hhi Hlo. cbv [slice8 sl_lo sl_hi sl_rem sl_modu sl_val abs_rem] in *.
  assert (w0 = 0) by (Z.div_mod_to_equations; lia). subst w0.
  exists (cword_of_Z true 8 z). split; [apply gamma_v_singleton8 |].
  intros p _. unfold mem_of. rewrite Z.sub_0_r. reflexivity.
Qed.

(** Reading back bit 2 of any memory described by [slice8 z]. *)
Lemma slice8_bit2 : forall z M,
  gamma_offsetmap true [slice8 z] M -> M 2 = CB_bit (Z.testbit z 2).
Proof.
  intros z M H. inversion H as [| ? ? Hs _]; subst.
  destruct (Hs 0) as [cw [Hv Hm]]; cbn [slice8 sl_lo sl_hi sl_rem sl_modu abs_rem];
    [reflexivity | lia | lia |].
  cbn [slice8 sl_lo sl_hi sl_modu] in Hm.
  rewrite (Hm 2) by lia. rewrite Z.sub_0_r.
  unfold gamma_v in Hv. cbn [slice8 sl_val sl_modu vou_val vou_flags v_init v_esc] in Hv.
  destruct Hv as [n [Hn Hk]]. cbn in Hn. destruct Hn as (Hn1 & Hn2 & _).
  assert (n = z) by lia. subst n.
  specialize (Hk 2 ltac:(lia)).
  destruct (cw 2) as [bit | |]; [| discriminate | discriminate].
  rewrite Hk. reflexivity.
Qed.

(** ========================================================================= *)
(** Defect 1: [bug_zone_of_bases_extra_bit] (memory_zone.ml:69-75)            *)
(** ========================================================================= *)

(** Frama-C [Memory_zone.of_bases]: [`Value size -> inject_bounds 0 size],
    where [inject_bounds] is inclusive of both bounds. *)
Definition buggy_base_bits (env : model_env) (b : base_id) : option int_intervals :=
  match bi_kind (env b) with
  | BKNull => Some IItvTop
  | _ =>
      match size_from_validity (bi_validity (env b)) with
      | Bottom => Some IItvTop
      | Value sz => Some (IItvList [(0, sz)])
      end
  end.

Fixpoint buggy_zob (env : model_env) (l : list base_id) : list (base_id * int_intervals) :=
  match l with
  | [] => []
  | b :: r =>
      if 0 <=? b then
        match buggy_base_bits env b with
        | Some s => am_add b s (buggy_zob env r)
        | None => buggy_zob env r
        end
      else buggy_zob env r
  end.

Definition buggy_z_of_bases (env : model_env) (l : list base_id) : zone :=
  ZMap (buggy_zob env l).

(** Specification ([z_of_bases_precise]): every bit of the zone of a list of
    bases belongs to one of the bases, i.e. lies in [0 .. size - 1]. *)
Definition zone_of_bases_spec (f : model_env -> list base_id -> zone) : Prop :=
  forall env l b p,
    gamma_zone (f env l) b p ->
    In b l /\ 0 <= b /\
    forall sz, bi_kind (env b) <> BKNull ->
      size_from_validity (bi_validity (env b)) = Value sz -> 0 <= p < sz.

(** A 32-bit global base 1. *)
Definition zenv (b : base_id) : base_info :=
  if b =? 0 then mk_base_info BKNull VInvalid false
  else mk_base_info BKGlobal (VKnown 0 31) false.

Theorem refute_buggy_memory_zone_of_bases_extra_bit :
  ~ zone_of_bases_spec buggy_z_of_bases.
Proof.
  intros H. destruct (H zenv [1] 1 32) as (_ & _ & Hp).
  - exists (IItvList [(0, 32)]). split; [reflexivity |]. cbn. lia.
  - specialize (Hp 32 ltac:(discriminate) eq_refl). lia.
Qed.

Theorem fixed_memory_zone_of_bases_extra_bit_satisfies_spec :
  zone_of_bases_spec z_of_bases.
Proof. intros env l b p H. exact (z_of_bases_precise env l b p H). Qed.

(** On the witness, our zone is exactly bits [0 .. 31] of base 1. *)
Theorem fixed_memory_zone_of_bases_extra_bit_witness :
  z_of_bases zenv [1] = ZMap [(1, IItvList [(0, 31)])].
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** Defect 2: [bug_lmap_add_binding_exact_multibase] (lmap.ml M.add_binding)  *)
(** ========================================================================= *)

(** Frama-C [Lmap.M.add_binding ~exact] (lmap.ml:131-146) folds over the bases
    of the location and calls [Offsetmap.update ~exact] (lmap.ml:146) on each
    of them with the caller's [exact] unchanged (unlike [paste_offsetmap],
    lmap.ml:471); the lmap_sig.ml contract only licenses a strong update
    for a precise location.  Same as [m_add_indeterminate_binding] except
    that [exact] is not conjoined with [single_key keys]. *)
Definition buggy_m_add_indeterminate_binding (env : model_env) (le exact : bool)
  (st : model) (loc : location) (v : v_or_uninit) : model :=
  if vou_is_bottom v then MBottom
  else
    match st with
    | MBottom => MBottom
    | MTop => MTop
    | MMap m =>
        if addr_top_all (loc_addr loc) then MTop
        else
          let keys := loc_keys (loc_addr loc) in
          match loc_size loc with
          | SValue n =>
              if n <=? 0 then st
              else mm_write env m keys (upd_value env le exact v n)
          | STop => mm_write env m keys (upd_imprecise env v)
          end
    end.

Definition buggy_m_add_binding (env : model_env) (le exact : bool) (st : model)
  (loc : location) (v : v_or_uninit) : model :=
  buggy_m_add_indeterminate_binding env le exact st loc (vou_make_initialized v).

(** Specification: the soundness statement of [m_add_binding_sound]. *)
Definition add_binding_sound_spec
  (f : model_env -> bool -> bool -> model -> location -> v_or_uninit -> model) : Prop :=
  forall env le exact st loc v cs b o n cw,
    wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v ->
    gamma_model env le st cs -> gamma_loc loc b o -> 0 <= b -> cs_live cs b = true ->
    loc_size loc = SValue n -> valid_access (env_validity env b) o n ->
    gamma_v le n v cw -> cword_all_bits n cw ->
    gamma_model env le (f env le exact st loc v) (cs_write cs b o n cw).

(** Witness: bases 1 and 2 both hold [{1}]; write [{5}] through
    [{b1:{0}; b2:{0}}] with size 8 and [exact = true]. *)
Definition w_state : model := MMap [(1, om_val 1); (2, om_val 1)].

Definition w_loc : location :=
  mk_loc (ABMap [(1, ival_in_singleton 0); (2, ival_in_singleton 0)]) (SValue 8).

Definition w_cs : cstate := mk_cstate (fun _ => true) (fun _ => mem_of 1).

Lemma w_state_wf : wf_model wenv w_state.
Proof.
  split; [cbn; lia |].
  pose proof (om_create_wf 8 (vou_singleton 1) 8 (vou_singleton_wf 1)) as Hw.
  assert (Hb : forall b, 0 <= b -> b = 1 \/ b = 2 -> wf_binding wenv b (om_val 1)).
  { intros b H0 [-> | ->]; (split; [exact H0 | split; [exact Hw | reflexivity]]). }
  constructor; [cbn [fst snd]; apply Hb; lia |]. constructor; [cbn [fst snd]; apply Hb; lia |]. constructor.
Qed.

Lemma w_loc_wf : wf_loc w_loc.
Proof.
  split; [| cbn; lia]. split; [cbn; lia |].
  repeat constructor; try lia; try discriminate.
Qed.

Lemma w_state_gamma : gamma_model wenv true w_state w_cs.
Proof.
  intros b Hb. destruct (wenv_cases b) as [E | [E | E]].
  - subst b. cbn [gamma_base wenv Z.eqb orb bi_validity bi_kind].
    split; [intros _; reflexivity |]. intros _. exists (om_val 1). split; [reflexivity |].
    rewrite om_val_1. apply gamma_slice8.
  - subst b. cbn [gamma_base wenv Z.eqb orb bi_validity bi_kind].
    split; [intros _; reflexivity |]. intros _. exists (om_val 1). split; [reflexivity |].
    rewrite om_val_1. apply gamma_slice8.
  - unfold gamma_base. rewrite E. exact I.
Qed.

Lemma buggy_add_binding_witness_result :
  buggy_m_add_binding wenv true true w_state w_loc (vou_singleton 5) =
  MMap [(1, [slice8 5]); (2, [slice8 5])].
Proof. vm_compute. reflexivity. Qed.

Theorem refute_buggy_lmap_add_binding_exact_multibase :
  ~ add_binding_sound_spec buggy_m_add_binding.
Proof.
  intros H.
  specialize (H wenv true true w_state w_loc (vou_singleton 5) w_cs 1 0 8
                (cword_of_Z true 8 5) wenv_wf w_state_wf w_loc_wf (vou_singleton_wf 5)
                w_state_gamma).
  assert (Hg : gamma_model wenv true (buggy_m_add_binding wenv true true w_state w_loc (vou_singleton 5))
                 (cs_write w_cs 1 0 8 (cword_of_Z true 8 5))).
  { apply H.
    - exists (ival_in_singleton 0). split; [reflexivity | cbn; split; [lia | split; [lia | reflexivity]]].
    - lia.
    - reflexivity.
    - reflexivity.
    - unfold valid_access, env_validity, wenv. cbn. lia.
    - apply gamma_v_singleton8.
    - intros k _. eexists. reflexivity. }
  rewrite buggy_add_binding_witness_result in Hg.
  specialize (Hg 2 ltac:(lia)).
  cbn [gamma_base wenv Z.eqb orb bi_validity bi_kind] in Hg.
  destruct Hg as [_ Hg]. destruct (Hg eq_refl) as [om [Eom Gom]].
  cbn in Eom. inversion Eom; subst om.
  apply slice8_bit2 in Gom. cbn in Gom. discriminate.
Qed.

Theorem fixed_lmap_add_binding_exact_multibase_satisfies_spec :
  add_binding_sound_spec m_add_binding.
Proof.
  intros env le exact st loc v cs b o n cw. apply m_add_binding_sound.
Qed.

Definition slice8_rng (lo hi : Z) : slice :=
  mk_slice 0 7 0 8 (mk_vou (mk_v_flags true false) (VInt (Some lo) (Some hi) 0 1)).

(** On the witness, our result weakly updates both bases to [[1..5]], which
    keeps the old contents [{1}] of the base that is not written. *)
Theorem fixed_lmap_add_binding_exact_multibase_witness :
  m_add_binding wenv true true w_state w_loc (vou_singleton 5) =
    MMap [(1, [slice8_rng 1 5]); (2, [slice8_rng 1 5])] /\
  gamma_offsetmap true [slice8_rng 1 5] (mem_of 1).
Proof.
  split; [vm_compute; reflexivity |].
  constructor; [| constructor].
  intros w0 Hm Hhi Hlo. cbv [slice8_rng sl_lo sl_hi sl_rem sl_modu sl_val abs_rem] in *.
  assert (w0 = 0) by (Z.div_mod_to_equations; lia). subst w0.
  exists (cword_of_Z true 8 1). split.
  - unfold gamma_v. cbn [vou_val]. exists 1. split.
    + cbn. split; [lia | split; [lia | reflexivity]].
    + intros k _. unfold cword_of_Z. reflexivity.
  - intros p _. unfold mem_of. rewrite Z.sub_0_r. reflexivity.
Qed.

(** ========================================================================= *)
(** Defect 3: [bug_locations_overlaps_partial_prefix]                          *)
(** (locations.ml:275-278, addresses.ml:285-303)                              *)
(** ========================================================================= *)

Definition opt_sub (a b : option Z) : option Z :=
  match a, b with
  | Some x, Some y => Some (x - y)
  | _, _ => None
  end.

(** [Ival.intersects (Ival.abs_int (Ival.sub_int x y)) [min .. size-1]] on the
    bounds of [x] and [y].  Frama-C additionally intersects congruences,
    which can only turn more answers into [false]; on singleton offsets the
    two computations coincide. *)
Definition buggy_abs_diff_meets (iv1 iv2 : ival_in) (mn mx : Z) : bool :=
  match iv1, iv2 with
  | IRange l1 h1 _ _, IRange l2 h2 _ _ =>
      let dlo := opt_sub l1 h2 in
      let dhi := opt_sub h1 l2 in
      let alo :=
        match dlo, dhi with
        | Some a, _ =>
            if 0 <=? a then a
            else match dhi with Some d => if d <=? 0 then - d else 0 | None => 0 end
        | None, Some d => if d <=? 0 then - d else 0
        | None, None => 0
        end in
      let ahi :=
        match dlo, dhi with
        | Some a, Some d => Some (Z.max (- a) d)
        | _, _ => None
        end in
      (mn <=? mx) && (alo <=? mx) &&
      match ahi with Some h => mn <=? h | None => true end
  | _, _ => false
  end.

(** Frama-C [Locations.overlaps ~partial]: [size = max n1 n2] (a [Top] size
    raises [Error_Top], caught as [true]); [Addresses.Bits.overlaps] decides
    [|o1 - o2|] in [[min .. size - 1]] with [min = 1] when [partial]. *)
Definition buggy_loc_overlaps (partial : bool) (l1 l2 : location) : bool :=
  match loc_size l1, loc_size l2 with
  | SValue n1, SValue n2 =>
      let size := Z.max n1 n2 in
      let mn := if partial then 1 else 0 in
      match loc_addr l1, loc_addr l2 with
      | ABMap m1, ABMap m2 =>
          existsb (fun kv => match am_find (fst kv) m2 with
                             | Some iv2 => buggy_abs_diff_meets (snd kv) iv2 mn (size - 1)
                             | None => false
                             end) m1
      | a1, a2 => ab_intersects a1 a2
      end
  | _, _ => true
  end.

(** Specification (locations.mli:77-82, [loc_overlaps_sound]): if two
    concrete accesses share a bit (and, when [partial], are not the same
    access), [overlaps] answers [true]. *)
Definition overlaps_sound_spec (f : bool -> location -> location -> bool) : Prop :=
  forall partial l1 l2 b o1 o2,
    wf_loc l1 -> wf_loc l2 -> gamma_loc l1 b o1 -> gamma_loc l2 b o2 ->
    (forall n1 n2, loc_size l1 = SValue n1 -> loc_size l2 = SValue n2 ->
       (exists k, o1 <= k < o1 + n1 /\ o2 <= k < o2 + n2) /\
       (partial = true -> o1 <> o2 \/ n1 <> n2)) ->
    f partial l1 l2 = true.

Definition ov_l8 : location := mk_loc (ABMap [(1, ival_in_singleton 0)]) (SValue 8).
Definition ov_l16 : location := mk_loc (ABMap [(1, ival_in_singleton 0)]) (SValue 16).

Lemma ov_wf : forall n, 0 <= n -> wf_loc (mk_loc (ABMap [(1, ival_in_singleton 0)]) (SValue n)).
Proof.
  intros n Hn. split; [| exact Hn]. split; [cbn; exact I |].
  repeat constructor; try lia; discriminate.
Qed.

Lemma ov_gamma : forall n, gamma_loc (mk_loc (ABMap [(1, ival_in_singleton 0)]) (SValue n)) 1 0.
Proof.
  intros n. exists (ival_in_singleton 0). split; [reflexivity |].
  cbn. split; [lia | split; [lia | reflexivity]].
Qed.

Theorem refute_buggy_locations_overlaps_partial_prefix :
  ~ overlaps_sound_spec buggy_loc_overlaps.
Proof.
  intros H.
  assert (E : buggy_loc_overlaps true ov_l8 ov_l16 = true).
  { apply (H true ov_l8 ov_l16 1 0 0 (ov_wf 8 ltac:(lia)) (ov_wf 16 ltac:(lia))
             (ov_gamma 8) (ov_gamma 16)).
    intros n1 n2 E1 E2. cbn in E1, E2. inversion E1; inversion E2; subst.
    split; [exists 0; lia | intros _; right; lia]. }
  vm_compute in E. discriminate.
Qed.

Theorem fixed_locations_overlaps_partial_prefix_satisfies_spec :
  overlaps_sound_spec loc_overlaps.
Proof. intros partial l1 l2 b o1 o2. apply loc_overlaps_sound. Qed.

Theorem fixed_locations_overlaps_partial_prefix_witness :
  loc_overlaps true ov_l8 ov_l16 = true.
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** Defect 4: [Lmap_bitwise] on a Bottom state with a Top zone                *)
(** ========================================================================= *)

(** lmap_bitwise.ml:287-290: [| Memory_zone.Top _, _ | _, Top -> `Value V.top]
    is matched before [| _, Bottom -> `Bottom]. *)
Definition buggy_lmb_find {V : Type} (ops : lat_ops V) (env : model_env)
  (m : lmap_bitwise V) (z : zone) : option V :=
  match z, m with
  | ZTop _ _, _ | _, LMBTop => Some (lo_top ops)
  | _, LMBBottom => None
  | ZMap zm, LMBMap mm => lmb_find_zm ops env mm zm
  end.

(** lmap_bitwise.ml:261-266: [| Memory_zone.Top (Base.SetLattice.Top, _), _
    | _, Top -> Top] is matched before [| _, Bottom -> Bottom]. *)
Definition buggy_lmb_add_binding {V : Type} (ops : lat_ops V) (env : model_env)
  (exact : bool) (m : lmap_bitwise V) (z : zone) (v : V) : lmap_bitwise V :=
  match z, m with
  | ZTop CvalTypes.BSTop _, _ | _, LMBTop => LMBTop
  | _, LMBBottom => LMBBottom
  | _, LMBMap mm =>
      match zone_zm z with
      | None => LMBTop
      | Some zm => LMBMap (lmb_add_zm ops env exact zm v mm)
      end
  end.

(** Specification (precision): reading any zone of the unreachable state
    answers bottom ([lmb_find_bottom]). *)
Definition lmb_find_bottom_spec
  (f : forall V : Type, lat_ops V -> model_env -> lmap_bitwise V -> zone -> option V) : Prop :=
  forall V (ops : lat_ops V) env z, f V ops env LMBBottom z = None.

Theorem refute_buggy_lmap_bitwise_bottom_top_zone_find :
  ~ lmb_find_bottom_spec (@buggy_lmb_find).
Proof.
  intros H. specialize (H bool (bool_lat_ops true) wenv (ZTop CvalTypes.BSTop 0)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_lmap_bitwise_bottom_top_zone_find_satisfies_spec :
  lmb_find_bottom_spec (@lmb_find).
Proof. intros V ops env z. apply lmb_find_bottom. Qed.

(** Specification (precision): writing into the unreachable state keeps it
    unreachable. *)
Definition lmb_add_binding_bottom_spec
  (f : forall V : Type, lat_ops V -> model_env -> bool -> lmap_bitwise V -> zone -> V ->
       lmap_bitwise V) : Prop :=
  forall V (ops : lat_ops V) env exact z v, f V ops env exact LMBBottom z v = LMBBottom.

Theorem refute_buggy_lmap_bitwise_bottom_top_zone_add :
  ~ lmb_add_binding_bottom_spec (@buggy_lmb_add_binding).
Proof.
  intros H. specialize (H bool (bool_lat_ops true) wenv true (ZTop CvalTypes.BSTop 0) true).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_lmap_bitwise_bottom_top_zone_add_satisfies_spec :
  lmb_add_binding_bottom_spec (@lmb_add_binding).
Proof. intros V ops env exact z v. reflexivity. Qed.

(** ========================================================================= *)
(** Defect 5: [bug_lmap_paste_offsetmap_invalid_not_bottom]                    *)
(** (lmap.ml:473-495, lmap.ml:733-740)                                        *)
(** ========================================================================= *)

(** Frama-C sets [had_non_bottom := true] as soon as the destination base has
    a (bound or default) offsetmap, before inspecting the result of
    [Offsetmap.paste_slice]; a Bottom paste leaves the base unchanged.
    ([exact] is conjoined with the single-base test, as in our model; Frama-C
    uses [cardinal_zero_or_one], which agrees on singleton offsets.) *)
Definition buggy_paste_nb {A : Type} (env : model_env) (m : list (base_id * offsetmap))
  (keys : list (base_id * A)) : bool :=
  existsb (fun kv => match find_or_default env (fst kv) m with
                     | Value _ => true
                     | Bottom => false
                     end) keys.

Definition buggy_m_paste_offsetmap (env : model_env) (le exact : bool) (st : model)
  (from : offsetmap) (dst : addr_bits) (size : Z) : model :=
  match st with
  | MBottom => MBottom
  | MTop => MTop
  | MMap m =>
      if size <=? 0 then st
      else if addr_top_all dst then MTop
      else if addr_is_map dst then
        let keys := loc_keys dst in
        let upd := upd_paste env (exact && single_key keys) from size in
        if buggy_paste_nb env m keys then MMap (mm_update_keys env m keys upd) else MBottom
      else
        m_add_indeterminate_binding env le false st (mk_loc dst (SValue size))
          (om_find_imprecise_everywhere from)
  end.

(** Specification (precision): when no concrete target of the destination is
    a valid access, no concrete paste exists and the result is unreachable
    (it remains sound: its concretization is empty). *)
Definition paste_no_valid_target_spec
  (f : model_env -> bool -> bool -> model -> offsetmap -> addr_bits -> Z -> model)
  (env : model_env) (le exact : bool) (st : model) (from : offsetmap) (dst : addr_bits)
  (n : Z) : Prop :=
  wf_env env -> wf_model env st -> wf_addr dst -> wf_offsetmap from -> 0 < n ->
  (forall b o, gamma_addr dst b o -> ~ valid_access (env_validity env b) o n) ->
  forall cs, ~ gamma_model env le (f env le exact st from dst n) cs.

(** Witness: paste 8 bits at offset 16 of the 8-bit base 1. *)
Definition p_dst : addr_bits := ABMap [(1, ival_in_singleton 16)].

Definition p_cs : cstate := mk_cstate (fun _ => true) (fun _ _ => CB_uninit).

Lemma p_dst_wf : wf_addr p_dst.
Proof. split; [cbn; exact I |]. repeat constructor; try lia; discriminate. Qed.

Lemma am_find_single_other : forall (A : Type) (k b : Z) (x : A),
  b <> k -> am_find b [(k, x)] = None.
Proof.
  intros A k b x H. cbn. destruct (Z.eqb_spec k b); [congruence |].
  destruct (b <? k); reflexivity.
Qed.

Lemma p_dst_invalid : forall b o,
  gamma_addr p_dst b o -> ~ valid_access (env_validity wenv b) o 8.
Proof.
  intros b o [iv [E G]] Hva.
  destruct (Z.eqb_spec b 1) as [Eb | Nb].
  - subst b. cbn in E. inversion E; subst iv. cbn in G. destruct G as (G1 & G2 & _).
    unfold valid_access in Hva. cbn in Hva. lia.
  - rewrite am_find_single_other in E by exact Nb. discriminate.
Qed.

Lemma p_empty_gamma : gamma_model wenv true (MMap []) p_cs.
Proof.
  intros b Hb. destruct (wenv_cases b) as [E | [E | E]];
    [subst b .. | unfold gamma_base; rewrite E; exact I];
    (cbn [gamma_base wenv Z.eqb orb bi_validity bi_kind];
     split; [intros _; reflexivity |]; intros _;
     eexists; split; [reflexivity |];
     constructor; [| constructor];
     intros w0 Hm Hhi Hlo; exists (fun _ => CB_uninit); split;
     [intros k _; reflexivity | intros p _; reflexivity]).
Qed.

Theorem refute_buggy_lmap_paste_all_invalid_unchanged :
  ~ paste_no_valid_target_spec buggy_m_paste_offsetmap
      wenv true true (MMap []) (om_val 3) p_dst 8.
Proof.
  intros H.
  apply (H wenv_wf (m_empty_wf wenv) p_dst_wf (om_create_wf 8 (vou_singleton 3) 8 (vou_singleton_wf 3))
           ltac:(lia) p_dst_invalid p_cs).
  replace (buggy_m_paste_offsetmap wenv true true (MMap []) (om_val 3) p_dst 8)
    with (MMap (@nil (base_id * offsetmap))) by (vm_compute; reflexivity).
  exact p_empty_gamma.
Qed.

Theorem fixed_lmap_paste_all_invalid_unchanged_satisfies_spec :
  paste_no_valid_target_spec m_paste_offsetmap
    wenv true true (MMap []) (om_val 3) p_dst 8.
Proof.
  intros _ _ _ _ _ _ cs Hg.
  replace (m_paste_offsetmap wenv true true (MMap []) (om_val 3) p_dst 8)
    with MBottom in Hg by (vm_compute; reflexivity).
  exact Hg.
Qed.

(** Our paste agrees with [add_binding] on the same invalid destination. *)
Theorem fixed_lmap_paste_all_invalid_unchanged_agrees_with_add_binding :
  m_paste_offsetmap wenv true true (MMap []) (om_val 3) p_dst 8 = MBottom /\
  m_add_binding wenv true true (MMap []) (mk_loc p_dst (SValue 8)) (vou_singleton 3) = MBottom.
Proof. split; vm_compute; reflexivity. Qed.

(** ========================================================================= *)
(** Shared helpers for the defects below                                      *)
(** ========================================================================= *)

Lemma am_find_single_inv : forall (A : Type) (k b : Z) (x y : A),
  am_find b [(k, x)] = Some y -> b = k /\ y = x.
Proof.
  intros A k b x y H. cbn in H. destruct (Z.eqb_spec k b) as [E | N].
  - inversion H; subst. split; reflexivity.
  - destruct (b <? k); discriminate.
Qed.

Lemma am_find_cons : forall (A : Type) (b k : Z) (x : A) r,
  am_find b ((k, x) :: r) = if k =? b then Some x else if b <? k then None else am_find b r.
Proof. reflexivity. Qed.

Lemma am_find_pair_inv : forall (A : Type) (b : Z) (x1 x2 y : A),
  am_find b [(1, x1); (2, x2)] = Some y -> (b = 1 /\ y = x1) \/ (b = 2 /\ y = x2).
Proof.
  intros A b x1 x2 y H. rewrite am_find_cons in H. revert H.
  destruct (Z.eqb_spec 1 b) as [E | N]; intros H.
  - left. inversion H; subst. split; reflexivity.
  - destruct (b <? 1); [discriminate |].
    apply am_find_single_inv in H. right. exact H.
Qed.

(** [w_cs] (both 8-bit bases hold [1]) is not a state of the empty map,
    whose bases are uninitialized. *)
Lemma w_cs_not_empty : ~ gamma_model wenv true (MMap []) w_cs.
Proof.
  intros H. specialize (H 1 ltac:(lia)).
  cbn [gamma_base wenv Z.eqb orb bi_validity bi_kind] in H.
  destruct H as [_ H]. destruct (H eq_refl) as [om [E G]].
  cbn in E. inversion E; subst om.
  inversion G as [| ? ? Hs _]; subst.
  destruct (Hs 0) as [cw [Hv Hm]];
    cbv [sl_lo sl_hi sl_rem sl_modu sl_val abs_rem]; [reflexivity | lia | lia |].
  cbv [sl_lo sl_hi sl_rem sl_modu sl_val abs_rem] in Hm, Hv.
  pose proof (Hm 0 ltac:(lia)) as H0. cbn in H0.
  specialize (Hv 0 ltac:(lia)). rewrite <- H0 in Hv. cbn in Hv. exact Hv.
Qed.

(** ========================================================================= *)
(** Defect 6: [bug_lmap_merge_into_top] (lmap.ml:703-705)                     *)
(** ========================================================================= *)

(** lmap.ml:703-705: [| Bottom, _ | _, Bottom | Top, _ | _, Top -> t]. *)
Definition buggy_m_merge (into t : model) : model :=
  match into, t with
  | MBottom, _ | _, MBottom | MTop, _ | _, MTop => t
  | MMap _, MMap _ => m_merge into t
  end.

(** Specification ([m_merge_sound_frame], lmap_sig.ml: merge adds the
    bindings of [t] into [into]): a concrete state that agrees with a state
    of [t] on the bases bound in [t] and with a state of [into] elsewhere is
    a state of the merge. *)
Definition merge_frame_spec (f : model -> model -> model) : Prop :=
  forall env le into mt cs1 cs2 cs,
    wf_model env into -> wf_model env (MMap mt) ->
    gamma_model env le into cs1 -> gamma_model env le (MMap mt) cs2 ->
    (forall b, am_find b mt <> None ->
       cs_live cs b = cs_live cs2 b /\ forall p, cs_mem cs b p = cs_mem cs2 b p) ->
    (forall b, am_find b mt = None ->
       cs_live cs b = cs_live cs1 b /\ forall p, cs_mem cs b p = cs_mem cs1 b p) ->
    gamma_model env le (f into (MMap mt)) cs.

Theorem refute_buggy_lmap_merge_into_top : ~ merge_frame_spec buggy_m_merge.
Proof.
  intros H. apply w_cs_not_empty.
  apply (H wenv true MTop [] w_cs p_cs w_cs I (m_empty_wf wenv) I p_empty_gamma).
  - intros b Hn. exfalso. apply Hn. reflexivity.
  - intros b _. split; [reflexivity | intros p; reflexivity].
Qed.

Theorem fixed_lmap_merge_into_top_satisfies_spec : merge_frame_spec m_merge.
Proof.
  intros env le [| | mi] mt cs1 cs2 cs Hw1 Hw2 Hg1 Hg2 Ht Hi.
  - exact (False_ind _ Hg1).
  - exact I.
  - exact (m_merge_sound_frame env le mi mt cs1 cs2 cs Hw1 Hw2 Hg1 Hg2 Ht Hi).
Qed.

Theorem fixed_lmap_merge_into_top_witness : m_merge MTop (MMap []) = MTop.
Proof. reflexivity. Qed.

(** ========================================================================= *)
(** Defect 7: [bug_lmap_paste_size0_garbled_dst] (lmap.ml:496-506)            *)
(** ========================================================================= *)

(** lmap.ml:496-506: a garbled destination [Top (Set s)] reads
    [Offsetmap.find_imprecise ~validity:(Base.validity_from_size size) from];
    a 0-bit paste is not special-cased, the read on the empty validity is
    [`Bottom] and [M.paste_offsetmap] returns [false, m], so
    [Lmap.paste_offsetmap] (lmap.ml:740) answers Bottom.  For positive sizes
    and other destinations the computation is that of our model. *)
Definition buggy_m_paste_garbled (env : model_env) (le exact : bool) (st : model)
  (from : offsetmap) (dst : addr_bits) (size : Z) : model :=
  match st, dst with
  | MMap _, ABTop (CvalTypes.BSFin _) _ =>
      if size <=? 0 then MBottom else m_paste_offsetmap env le exact st from dst size
  | _, _ => m_paste_offsetmap env le exact st from dst size
  end.

(** Specification: a 0-bit paste (memcpy of 0 bytes) is a no-op, so every
    concrete state of the input is a state of the result. *)
Definition paste_noop_spec
  (f : model_env -> bool -> bool -> model -> offsetmap -> addr_bits -> Z -> model) : Prop :=
  forall env le exact st from dst cs,
    wf_env env -> wf_model env st -> wf_addr dst -> wf_offsetmap from -> om_size from = 0 ->
    gamma_model env le st cs -> gamma_model env le (f env le exact st from dst 0) cs.

Definition g_dst : addr_bits := ABTop (CvalTypes.BSFin [1; 2]) 0.

Theorem refute_buggy_lmap_paste_size0_garbled_dst : ~ paste_noop_spec buggy_m_paste_garbled.
Proof.
  intros H.
  assert (Hw : wf_addr g_dst).
  { split; [cbn; lia | repeat constructor; lia]. }
  exact (H wenv true true w_state om_empty g_dst w_cs wenv_wf w_state_wf Hw I eq_refl
           w_state_gamma).
Qed.

Theorem fixed_lmap_paste_size0_garbled_dst_satisfies_spec : paste_noop_spec m_paste_offsetmap.
Proof.
  intros env le exact [| | m] from dst cs _ _ _ _ _ Hg; [exact Hg | exact I | exact Hg].
Qed.

(** ========================================================================= *)
(** Defect 8: [bug_lmap_bitwise_is_included_fast_path]                        *)
(** (lmap_bitwise.ml:323-331)                                                 *)
(** ========================================================================= *)

(** lmap_bitwise.ml:323-331: [is_included_map] passes
    [~decide_fast:LBase.decide_fast_inclusion], which answers [true] as soon
    as the left (sub)map is empty, whatever the default value; bases bound
    only on the right are then never compared with the default.  Modelled
    on the whole map (the empty-left case); otherwise as our model. *)
Definition buggy_lmb_is_included {V : Type} (ops : lat_ops V) (env : model_env)
  (m1 m2 : lmap_bitwise V) : bool :=
  match m1, m2 with
  | _, LMBTop => true
  | LMBTop, _ => false
  | LMBBottom, _ => true
  | _, LMBBottom => false
  | LMBMap mm1, LMBMap mm2 => am_is_nil mm1 || lmb_is_included_map ops env mm1 mm2
  end.

(** Specification: [lmb_is_included_sound]. *)
Definition lmb_is_included_spec
  (f : forall V : Type, lat_ops V -> model_env -> lmap_bitwise V -> lmap_bitwise V -> bool)
  : Prop :=
  forall V (ops : lat_ops V) vle env m1 m2 g,
    lat_laws ops vle -> wf_lmb ops env m1 -> wf_lmb ops env m2 ->
    f V ops env m1 m2 = true -> gamma_lmb ops vle env m1 g -> gamma_lmb ops vle env m2 g.

(** Witness ([default_is_bottom = false], default [true]): the empty map
    (every bit [true]) is reported included in [{1 -> all bits false}]. *)
Theorem refute_buggy_lmap_bitwise_is_included_fast_path :
  ~ lmb_is_included_spec (@buggy_lmb_is_included).
Proof.
  intros H.
  assert (Hg : gamma_lmb (bool_lat_ops false) bool_vle wenv
                 (LMBMap [(1, bo_create 8 false)]) (fun _ _ => true)).
  { apply (H bool (bool_lat_ops false) bool_vle wenv (LMBMap []) (LMBMap [(1, bo_create 8 false)])
             (fun _ _ => true) (bool_lat_laws false)).
    - apply lmb_empty_wf.
    - split; [exact I |]. intros b bo E. apply am_find_single_inv in E.
      destruct E as [-> ->]. exists 8. split; [reflexivity | apply bo_create_wf; lia].
    - reflexivity.
    - apply gamma_lmb_empty. intros b p _ _. reflexivity. }
  destruct (Hg 1 0 ltac:(lia)) as (x & Ex & Hle).
  - exists 8. split; [reflexivity | lia].
  - vm_compute in Ex. inversion Ex; subst x. vm_compute in Hle. discriminate.
Qed.

Theorem fixed_lmap_bitwise_is_included_fast_path_satisfies_spec :
  lmb_is_included_spec (@lmb_is_included).
Proof. intros V ops vle env m1 m2 g. apply lmb_is_included_sound. Qed.

Theorem fixed_lmap_bitwise_is_included_fast_path_witness :
  lmb_is_included (bool_lat_ops false) wenv (LMBMap []) (LMBMap [(1, bo_create 8 false)]) = false.
Proof. vm_compute. reflexivity. Qed.

(** ========================================================================= *)
(** Defect 9: [bug_lmap_bitwise_add_binding_loc_exact_imprecise]              *)
(** (lmap_bitwise.ml:269-277)                                                 *)
(** ========================================================================= *)

(** lmap_bitwise.ml:269-277: [add_binding_loc ~exact] passes [exact]
    unchanged to [LOffset.add_binding_ival] on every base of the location
    (no [cardinal_zero_or_one] test). *)
Definition buggy_lmb_add_binding_loc {V : Type} (ops : lat_ops V) (env : model_env)
  (exact : bool) (m : lmap_bitwise V) (loc : location) (v : V) : lmap_bitwise V :=
  lmb_add_binding ops env exact m (loc_zone loc) v.

(** Specification (concrete semantics of one write through the location):
    the concrete write hits one target [(b0, o0)] of the location; its [n]
    bits receive (an approximation of) [v], every other bit keeps its old
    value.  An [exact] write must remain sound for every such target. *)
Definition loc_target_write_spec
  (f : forall V : Type, lat_ops V -> model_env -> bool -> lmap_bitwise V -> location -> V ->
       lmap_bitwise V) : Prop :=
  forall V (ops : lat_ops V) vle env m loc v g g' b0 o0 n,
    lat_laws ops vle -> wf_lmb ops env m -> wf_loc loc ->
    gamma_lmb ops vle env m g -> gamma_loc loc b0 o0 -> loc_size loc = SValue n ->
    (forall b p, 0 <= b -> in_range env b p ->
       if (b =? b0) && (o0 <=? p) && (p <? o0 + n) then vle (g' b p) v
       else vle (g' b p) (g b p)) ->
    gamma_lmb ops vle env (f V ops env true m loc v) g'.

Lemma exact_loc_unique : forall env loc b o b' o',
  lmb_loc_exact env loc = true -> gamma_loc loc b o -> gamma_loc loc b' o' ->
  b = b' /\ o = o'.
Proof.
  intros env [[bs org | [| [b1 iv] [| x r]]] sz] b o b' o' H G G';
    unfold lmb_loc_exact in H; cbn [loc_addr] in H; try discriminate.
  apply andb_true_iff in H. destruct H as [Hs _].
  unfold loc_is_single in Hs. cbn [loc_addr loc_size] in Hs.
  destruct sz as [n |]; [| discriminate].
  destruct iv as [| [lo |] [hi |] rem modu]; cbn in Hs; try discriminate.
  revert Hs. destruct (Z.eqb_spec lo hi) as [Ehl | Nhl]; intros Hs; [subst hi | discriminate].
  destruct G as [iv1 [E1 G1]]. destruct G' as [iv2 [E2 G2]].
  cbn [loc_addr] in E1, E2.
  apply am_find_single_inv in E1. apply am_find_single_inv in E2.
  destruct E1 as [-> ->]. destruct E2 as [-> ->].
  cbn in G1, G2. split; [reflexivity | lia].
Qed.

Theorem fixed_lmap_bitwise_add_binding_loc_exact_imprecise_satisfies_spec :
  loc_target_write_spec (@lmb_add_binding_loc).
Proof.
  intros V ops vle env m loc v g g' b0 o0 n HL Hwf Hl Hg Hloc Hn Hw.
  destruct (lmb_loc_exact env loc) eqn:Ex.
  - apply (lmb_add_binding_loc_exact_sound V ops vle env m loc v g g' HL Hwf Hl Hg).
    intros b p Hb Hr. specialize (Hw b p Hb Hr).
    replace (loc_memb loc b p) with ((b =? b0) && (o0 <=? p) && (p <? o0 + n)); [exact Hw |].
    apply eq_true_iff_eq. rewrite (loc_memb_spec _ _ _ Hl). unfold loc_covers. rewrite Hn.
    rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt. split.
    + intros [[-> H1] H2]. exists o0. split; [exact Hloc | lia].
    + intros (o & Go & Hp). destruct (exact_loc_unique env loc b o b0 o0 Ex Go Hloc) as [-> ->].
      split; [split; [reflexivity | lia] | lia].
  - rewrite lmb_add_binding_loc_not_exact by exact Ex.
    apply (lmb_add_binding_loc_weak_sound V ops vle env m loc v g g' HL Hwf Hl Hg).
    intros b p Hb Hr. specialize (Hw b p Hb Hr).
    destruct ((b =? b0) && (o0 <=? p) && (p <? o0 + n)) eqn:T; [right | left; exact Hw].
    split; [| exact Hw].
    rewrite !andb_true_iff, Z.eqb_eq, Z.leb_le, Z.ltb_lt in T. destruct T as [[-> H1] H2].
    unfold loc_covers. rewrite Hn. exists o0. split; [exact Hloc | lia].
Qed.

(** Witness: every bit of the 8-bit bases 1 and 2 is [true]; [false] is
    written exactly through [{1:{0}; 2:{0}}] (size 8); the concrete write
    hits base 1, so bit 0 of base 2 is still [true]. *)
Definition lb_state : lmap_bitwise bool := LMBMap [(1, bo_create 8 true); (2, bo_create 8 true)].

Definition lb_after (b : base_id) (p : Z) : bool :=
  negb ((b =? 1) && (0 <=? p) && (p <? 8)).

Lemma lb_state_wf : wf_lmb (bool_lat_ops true) wenv lb_state.
Proof.
  split; [cbn; lia |]. intros b bo E. apply am_find_pair_inv in E.
  destruct E as [[-> ->] | [-> ->]];
    (exists 8; split; [reflexivity | apply bo_create_wf; lia]).
Qed.

Lemma lb_state_gamma : gamma_lmb (bool_lat_ops true) bool_vle wenv lb_state (fun _ _ => true).
Proof.
  intros b p Hb (sz & Hsz & Hp). exists true. split; [| reflexivity].
  destruct (wenv_cases b) as [-> | [-> | E]].
  - cbn in Hsz. inversion Hsz; subst sz.
    transitivity (bo_get p (bo_create 8 true : bit_offsetmap bool)); [reflexivity |].
    rewrite bo_get_create. destruct (Z.leb_spec 0 p); [| lia].
    destruct (Z.ltb_spec p 8); [reflexivity | lia].
  - cbn in Hsz. inversion Hsz; subst sz.
    transitivity (bo_get p (bo_create 8 true : bit_offsetmap bool)); [reflexivity |].
    rewrite bo_get_create. destruct (Z.leb_spec 0 p); [| lia].
    destruct (Z.ltb_spec p 8); [reflexivity | lia].
  - rewrite E in Hsz. discriminate.
Qed.

Theorem refute_buggy_lmap_bitwise_add_binding_loc_exact_imprecise :
  ~ loc_target_write_spec (@buggy_lmb_add_binding_loc).
Proof.
  intros H.
  assert (Hg : gamma_lmb (bool_lat_ops true) bool_vle wenv
                 (buggy_lmb_add_binding_loc (bool_lat_ops true) wenv true lb_state w_loc false)
                 lb_after).
  { apply (H bool (bool_lat_ops true) bool_vle wenv lb_state w_loc false (fun _ _ => true)
             lb_after 1 0 8 (bool_lat_laws true) lb_state_wf w_loc_wf lb_state_gamma).
    - exists (ival_in_singleton 0). split; [reflexivity | cbn; split; [lia | split; [lia | reflexivity]]].
    - reflexivity.
    - intros b p _ _. unfold lb_after. rewrite Z.add_0_l.
      destruct ((b =? 1) && (0 <=? p) && (p <? 8)); reflexivity. }
  destruct (Hg 2 0 ltac:(lia)) as (x & Ex & Hle).
  - exists 8. split; [reflexivity | lia].
  - vm_compute in Ex. inversion Ex; subst x. vm_compute in Hle. discriminate.
Qed.

(** ========================================================================= *)
(** Defect 10: [bug_base_offset_for_validity_bitfield_false]                  *)
(** (base.ml:350-358 -> int_val.ml:77)                                        *)
(** ========================================================================= *)

(** base.ml:350-358: for [Known (min, max)] / [Unknown (min, _, max)] with
    [~bitfield:false], [Ival.inject_interval ~min ~max ~rem:0 ~modu:8]
    rounds [min] up and [max] down to multiples of 8 and [Int_val.make]
    asserts [min <= max] (int_val.ml:77); [None] models that
    [Assert_failure].  Every other case computes our result. *)
Definition buggy_offset_for_validity (bitfield : bool) (ak : access_kind) (n : Z)
  (val : base_validity) : option ival_in :=
  match val with
  | VKnown lo hi | VUnknown lo _ hi =>
      if bitfield then Some (offset_for_validity bitfield ak n val)
      else if round_down_mod (last_valid_offset ak n hi) 0 8 <? round_up_mod lo 0 8 then None
      else Some (offset_for_validity bitfield ak n val)
  | _ => Some (offset_for_validity bitfield ak n val)
  end.

(** Specification: [offset_for_validity] is total on well-formed validities
    and returns a well-formed offset set ([offset_for_validity_wf]). *)
Definition offset_for_validity_total_spec
  (f : bool -> access_kind -> Z -> base_validity -> option ival_in) : Prop :=
  forall bf ak n val, wf_validity val -> exists iv, f bf ak n val = Some iv /\ wf_ival_in iv.

Theorem refute_buggy_base_offset_for_validity_bitfield_false :
  ~ offset_for_validity_total_spec buggy_offset_for_validity.
Proof.
  intros H. destruct (H false AKRead 1 (VKnown 1 6) ltac:(cbn; lia)) as (iv & E & _).
  vm_compute in E. discriminate.
Qed.

Theorem fixed_base_offset_for_validity_bitfield_false_satisfies_spec :
  offset_for_validity_total_spec (fun bf ak n val => Some (offset_for_validity bf ak n val)).
Proof.
  intros bf ak n val _. eexists. split; [reflexivity | apply offset_for_validity_wf].
Qed.

(** On the witness, our byte-aligned offset set is empty. *)
Theorem fixed_base_offset_for_validity_bitfield_false_witness :
  offset_for_validity false AKRead 1 (VKnown 1 6) = IBot.
Proof. vm_compute. reflexivity. Qed.

(** ========================================================================= *)
(** Defect 11: [bug_lmap_write_empty_base] (lmap.ml:131-166)                  *)
(** ========================================================================= *)

(** Base 3 has validity [Empty] (size 0); the others are as in [wenv]. *)
Definition eenv (b : base_id) : base_info :=
  if b =? 3 then mk_base_info BKGlobal VEmpty false else wenv b.

(** tr_offset.ml:47 trims every offset of an [Empty] base to [Set []];
    [Offsetmap.update] (offsetmap.ml:1867-1873) then updates no offset and
    returns the offsetmap unchanged, so [Lmap.add_binding] sets
    [had_non_bottom] (lmap.ml:150) and the state stays reachable. *)
Definition buggy_upd_value (env : model_env) (le exact : bool) (v : v_or_uninit) (n : Z)
  (b : base_id) (iv : ival_in) (om : offsetmap) : or_bottom offsetmap :=
  match env_validity env b with
  | VEmpty => Value om
  | _ => upd_value env le exact v n b iv om
  end.

Definition buggy_m_add_binding_empty (env : model_env) (le exact : bool) (st : model)
  (loc : location) (v0 : v_or_uninit) : model :=
  let v := vou_make_initialized v0 in
  if vou_is_bottom v then MBottom
  else
    match st with
    | MBottom => MBottom
    | MTop => MTop
    | MMap m =>
        if addr_top_all (loc_addr loc) then MTop
        else
          let keys := loc_keys (loc_addr loc) in
          match loc_size loc with
          | SValue n =>
              if n <=? 0 then st
              else mm_write env m keys (buggy_upd_value env le (exact && single_key keys) v n)
          | STop => mm_write env m keys (upd_imprecise env v)
          end
    end.

(** Specification (precision): when no concrete target of the location is a
    valid access, no concrete write exists and the result is unreachable. *)
Definition write_no_valid_target_spec
  (f : model_env -> bool -> bool -> model -> location -> v_or_uninit -> model)
  (env : model_env) (le exact : bool) (st : model) (loc : location) (v : v_or_uninit)
  (n : Z) : Prop :=
  wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v -> loc_size loc = SValue n -> 0 < n ->
  (forall b o, gamma_loc loc b o -> ~ valid_access (env_validity env b) o n) ->
  forall cs, ~ gamma_model env le (f env le exact st loc v) cs.

Definition e_loc : location := mk_loc (ABMap [(3, ival_in_singleton 0)]) (SValue 8).

Lemma eenv_wf : wf_env eenv.
Proof.
  intros b Hb. unfold eenv. destruct (Z.eqb_spec b 3) as [-> | N].
  - cbn. split; [exact I |]. split; [| discriminate].
    split; [unfold base_null, CvalTypes.base_null; lia | discriminate].
  - exact (wenv_wf b Hb).
Qed.

Lemma e_loc_wf : wf_loc e_loc.
Proof.
  split; [| cbn; lia]. split; [cbn; exact I |].
  repeat constructor; try lia; discriminate.
Qed.

Lemma e_loc_invalid : forall b o,
  gamma_loc e_loc b o -> ~ valid_access (env_validity eenv b) o 8.
Proof.
  intros b o [iv [E _]] Hva. apply am_find_single_inv in E. destruct E as [-> _].
  unfold valid_access in Hva. cbn in Hva. destruct Hva as [_ []].
Qed.

Lemma e_state_gamma : gamma_model eenv true (MMap [(3, [])]) p_cs.
Proof.
  intros b Hb. destruct (Z.eqb_spec b 3) as [-> | N3].
  - cbn. split; [intros _; reflexivity |]. intros _. exists []. split; [reflexivity | constructor].
  - assert (Heq : eenv b = wenv b)
      by (unfold eenv; rewrite (proj2 (Z.eqb_neq b 3) N3); reflexivity).
    pose proof (p_empty_gamma b Hb) as G.
    unfold find_or_default. rewrite am_find_single_other by exact N3. rewrite Heq.
    exact G.
Qed.

Theorem refute_buggy_lmap_write_empty_base :
  ~ write_no_valid_target_spec buggy_m_add_binding_empty
      eenv true true (MMap []) e_loc (vou_singleton 3) 8.
Proof.
  intros H.
  apply (H eenv_wf (m_empty_wf eenv) e_loc_wf (vou_singleton_wf 3) eq_refl ltac:(lia)
           e_loc_invalid p_cs).
  replace (buggy_m_add_binding_empty eenv true true (MMap []) e_loc (vou_singleton 3))
    with (MMap [(3, @nil slice)]) by (vm_compute; reflexivity).
  exact e_state_gamma.
Qed.

Theorem fixed_lmap_write_empty_base_satisfies_spec :
  write_no_valid_target_spec m_add_binding eenv true true (MMap []) e_loc (vou_singleton 3) 8.
Proof.
  intros _ _ _ _ _ _ _ cs Hg.
  replace (m_add_binding eenv true true (MMap []) e_loc (vou_singleton 3))
    with MBottom in Hg by (vm_compute; reflexivity).
  exact Hg.
Qed.

(** ========================================================================= *)
(** Defect 12 (Wave 2 parametric Lmap.Make_LOffset):                          *)
(** [bug_lmap_paste_offsetmap_oob_non_bottom] (lmap.ml:471-502, line 491)     *)
(** ========================================================================= *)

(** Direct parametric model of [lmap.ml:481-497] ([M.paste_offsetmap.treat_dst]):
    Frama-C sets [had_non_bottom := true] at [lmap.ml:491] BEFORE matching
    [new_offsetmap] ([| `Bottom -> acc | `Value new_offsetmap -> ...]).
    When every destination offset for a valid base is out-of-bounds,
    [Offsetmap.paste_slice] returns [`Bottom], yet [treat_dst] still returns
    [(true, LMKeep)], causing [Lmap.paste_offsetmap] to return unmodified
    [Map m] instead of [Bottom]. *)
Definition buggy_lm_paste_offsetmap_step {OM : Type}
  (exact : bool) (loc_card01 : bool) (size : Z)
  (om_equal : OM -> OM -> bool)
  (paste_slice : bool -> OM -> or_bottom OM)
  (base_om : or_bottom OM)
  (had_nb : bool) : bool * lm_update_action OM :=
  if size <=? 0 then (true, LMKeep)
  else
    let exact_eff := exact && loc_card01 in
    match base_om with
    | Bottom => (had_nb, LMKeep)
    | Value om_dst =>
        (* BUG (lmap.ml:491): had_non_bottom := true set unconditionally! *)
        match paste_slice exact_eff om_dst with
        | Bottom => (true, LMKeep)
        | Value om_new => (true, if om_equal om_dst om_new then LMKeep else LMSet om_new)
        end
    end.

(** Specification: when [size > 0] and [paste_slice] returns [Bottom] on a valid
    base (all destination offsets out of bounds), starting from [had_nb = false],
    the paste step MUST preserve [had_nb = false] so [lm_finalize_binding] yields
    [LMBottom] (unreachable). *)
Definition lm_paste_oob_bottom_spec
  (step : forall OM : Type, bool -> bool -> Z -> (OM -> OM -> bool) ->
            (bool -> OM -> or_bottom OM) -> or_bottom OM -> bool -> bool * lm_update_action OM)
  : Prop :=
  forall OM exact loc_card01 size om_equal paste_slice (om_dst : OM),
    0 < size ->
    paste_slice (exact && loc_card01) om_dst = Bottom ->
    fst (step OM exact loc_card01 size om_equal paste_slice (Value om_dst) false) = false.

(** Concrete witness matching Frama-C 34.0~beta [lmap.ml:491]:
    8-bit valid global base 1 ([VKnown 0 7]), pasting an 8-bit slice at
    out-of-bounds bit offset [16] ([om_paste_slice] returns [Bottom]). *)
Definition oob_paste_slice (ex : bool) (om_dst : offsetmap) : or_bottom offsetmap :=
  om_paste_slice (env_validity wenv 1) ex (om_val 3) 8 (ival_in_singleton 16) om_dst.

Lemma oob_paste_slice_is_bottom : forall ex,
  oob_paste_slice ex (om_val 1) = Bottom.
Proof. intros [|]; vm_compute; reflexivity. Qed.

Theorem refute_buggy_lmap_paste_offsetmap_oob_non_bottom :
  ~ lm_paste_oob_bottom_spec (@buggy_lm_paste_offsetmap_step).
Proof.
  intros H.
  specialize (H offsetmap true true 8 (fun _ _ => false) oob_paste_slice (om_val 1)
                ltac:(lia) (oob_paste_slice_is_bottom true)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_lmap_paste_offsetmap_oob_non_bottom_satisfies_spec :
  lm_paste_oob_bottom_spec (@lm_paste_offsetmap_step).
Proof.
  intros OM exact loc_card01 size om_equal paste_slice om_dst Hsz Hp.
  rewrite (lm_paste_offsetmap_step_oob_preserves_bottom OM exact loc_card01 size om_equal
             paste_slice om_dst Hsz Hp).
  reflexivity.
Qed.

Theorem fixed_lmap_paste_offsetmap_oob_bottom :
  let '(had_nb, act) :=
    lm_paste_offsetmap_step true true 8 (fun _ _ => false) oob_paste_slice (Value (om_val 1)) false in
  had_nb = false /\ act = LMKeep /\
  lm_finalize_binding had_nb ([(1, om_val 1)] : list (base_id * offsetmap)) = LMBottom.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.
