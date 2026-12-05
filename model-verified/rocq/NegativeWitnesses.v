(** * NegativeWitnesses: formal refutations of Frama-C 34.0~beta defects in
    the whole-program memory layer, paired with proofs that the verified
    [Model_core] operations satisfy the very same specifications.

    Each defect is modelled by a small Rocq function [buggy_*] that mirrors
    the Frama-C algorithm on our types (file:line cited), and comes with two
    theorems stated against ONE specification predicate:
    - [refute_buggy_<id>]: the buggy model violates the specification on a
      concrete witness input;
    - [fixed_<id>_satisfies_spec]: our verified operation satisfies it
      (in general when a general theorem exists, otherwise on the witness).

    Defects (confirmed live by the exploratory probe):
      1. [bug_zone_of_bases_extra_bit] (memory_zone.ml:72, precision):
         [of_bases] binds [Int_Intervals.inject_bounds 0 size] (inclusive):
         a 32-bit base gets bits [0..32] instead of [0..31].
      2. [bug_lmap_add_binding_exact_multibase] (lmap.ml [M.add_binding];
         lmap.ml:131-146, contract of lmap_sig.ml; soundness): [~exact:true] is passed to
         every base of a multi-base location, so a write through
         [{b1:{0}; b2:{0}}] strongly updates both bases.
      3. [bug_locations_overlaps_partial_prefix] (locations.ml:275-278 and
         addresses.ml:285-303; locations.mli:77-82 contract; soundness):
         with [size = max n1 n2] and [~partial:true], two accesses at the
         same offset with different sizes are reported as not overlapping.
      4. [bug_lmap_bitwise_find_bottom_top_zone] (lmap_bitwise.ml:287-290,
         precision): [find Bottom (Top zone)] answers [`Value V.top];
         [bug_lmap_bitwise_add_binding_bottom_top_zone]
         (lmap_bitwise.ml:261-266, precision): [add_binding Bottom (Top)]
         answers [Top].
      5. [bug_lmap_paste_offsetmap_invalid_not_bottom] (lmap.ml:473-495 and
         lmap.ml:733-740, precision): [had_non_bottom := true] is set before
         the result of [paste_slice] is inspected, so a paste whose every
         target offset is invalid returns the state unchanged instead of
         Bottom. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import
  ModelTypes MemoryZone LocationsSpec LmapBitwise LmapModel.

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

Theorem refute_buggy_zone_of_bases_extra_bit :
  ~ zone_of_bases_spec buggy_z_of_bases.
Proof.
  intros H. destruct (H zenv [1] 1 32) as (_ & _ & Hp).
  - exists (IItvList [(0, 32)]). split; [reflexivity |]. cbn. lia.
  - specialize (Hp 32 ltac:(discriminate) eq_refl). lia.
Qed.

Theorem fixed_zone_of_bases_extra_bit_satisfies_spec :
  zone_of_bases_spec z_of_bases.
Proof. intros env l b p H. exact (z_of_bases_precise env l b p H). Qed.

(** On the witness, our zone is exactly bits [0 .. 31] of base 1. *)
Theorem fixed_zone_of_bases_extra_bit_witness :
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

Theorem refute_buggy_lmap_bitwise_find_bottom_top_zone :
  ~ lmb_find_bottom_spec (@buggy_lmb_find).
Proof.
  intros H. specialize (H bool (bool_lat_ops true) wenv (ZTop CvalTypes.BSTop 0)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_lmap_bitwise_find_bottom_top_zone_satisfies_spec :
  lmb_find_bottom_spec (@lmb_find).
Proof. intros V ops env z. apply lmb_find_bottom. Qed.

(** Specification (precision): writing into the unreachable state keeps it
    unreachable. *)
Definition lmb_add_binding_bottom_spec
  (f : forall V : Type, lat_ops V -> model_env -> bool -> lmap_bitwise V -> zone -> V ->
       lmap_bitwise V) : Prop :=
  forall V (ops : lat_ops V) env exact z v, f V ops env exact LMBBottom z v = LMBBottom.

Theorem refute_buggy_lmap_bitwise_add_binding_bottom_top_zone :
  ~ lmb_add_binding_bottom_spec (@buggy_lmb_add_binding).
Proof.
  intros H. specialize (H bool (bool_lat_ops true) wenv true (ZTop CvalTypes.BSTop 0) true).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_lmap_bitwise_add_binding_bottom_top_zone_satisfies_spec :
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

Theorem refute_buggy_lmap_paste_offsetmap_invalid_not_bottom :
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

Theorem fixed_lmap_paste_offsetmap_invalid_not_bottom_satisfies_spec :
  paste_no_valid_target_spec m_paste_offsetmap
    wenv true true (MMap []) (om_val 3) p_dst 8.
Proof.
  intros _ _ _ _ _ _ cs Hg.
  replace (m_paste_offsetmap wenv true true (MMap []) (om_val 3) p_dst 8)
    with MBottom in Hg by (vm_compute; reflexivity).
  exact Hg.
Qed.

(** Our paste agrees with [add_binding] on the same invalid destination. *)
Theorem fixed_lmap_paste_offsetmap_agrees_with_add_binding :
  m_paste_offsetmap wenv true true (MMap []) (om_val 3) p_dst 8 = MBottom /\
  m_add_binding wenv true true (MMap []) (mk_loc p_dst (SValue 8)) (vou_singleton 3) = MBottom.
Proof. split; vm_compute; reflexivity. Qed.
