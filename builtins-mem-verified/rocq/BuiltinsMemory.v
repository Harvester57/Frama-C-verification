(** * BuiltinsMemory: verified memory builtins ([builtins_memory.ml]).

    Implements and proves well-formedness and bit-level soundness for Frama-C
    34.0~beta Eva Cvalue memory builtins:
    - [builtin_memcpy] and [builtin_memmove] (unified [compute_memcpy] reading
      from the pre-state [src_state] so overlapping [memmove] is sound);
    - [builtin_memset] with endian-safe byte truncation [(unsigned char)c],
      reachability guard on the weak imprecise tail (fixing upstream
      [builtins_memory.ml:290-296]), and weak-base guard on [sure_zone]
      (fixing upstream [builtins_memory.ml:305-329]);
    - [builtin_is_base_aligned] (total, guarded against [alignment <= 0],
      fixing upstream [builtins_memory.ml:584-585] [Division_by_zero]),
      [builtin_offset], [builtin_interval_split], and [builtin_ungarble].

    All definitions are strictly non-dependent and extractable without
    [Obj.magic] or [assert false]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require MemoryZone LocationsSpec LmapModel.
From BuiltinsMemVerified Require Import BuiltinsMemTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Location reduction, size bounds, and char-location helpers     *)
(** ========================================================================= *)

Ltac split3 := refine (conj _ (conj _ _)).

Ltac destruct_reach :=
  cbv zeta; match goal with |- context [LmapModel.m_is_reachable ?x] => destruct (LmapModel.m_is_reachable x) end.

Ltac destruct_reach_eqn H :=
  cbv zeta; match goal with |- context [LmapModel.m_is_reachable ?x] => destruct (LmapModel.m_is_reachable x) eqn:H end.

Lemma reach_of_gamma : forall env le st cs,
  gamma_model env le st cs -> LmapModel.m_is_reachable st = true.
Proof. intros env le [| | m] cs H; simpl in *; [contradiction | reflexivity | reflexivity]. Qed.

(** Reduce bit address [dst] to offsets possibly valid for at least the
    minimum non-negative size in [size]. *)
Definition reduce_to_valid_loc (env : model_env) (dst : addr_bits)
  (size : ival_in) (ak : access_kind) : addr_bits :=
  let min_size :=
    match ii_min size with
    | Some m => Z.max 0 m
    | None => 0
    end in
  let dst_loc := LocationsSpec.loc_make dst (SValue min_size) in
  loc_addr (LocationsSpec.loc_valid_part env ak false dst_loc).

Lemma reduce_to_valid_loc_wf : forall env dst size ak,
  wf_addr dst -> wf_addr (reduce_to_valid_loc env dst size ak).
Proof.
  intros env dst size ak Hdst. unfold reduce_to_valid_loc.
  set (min_size := match ii_min size with Some m => Z.max 0 m | None => 0 end).
  assert (Hnn : 0 <= min_size) by (unfold min_size; destruct (ii_min size); lia).
  pose proof (LocationsSpec.loc_valid_part_wf env ak false
                (LocationsSpec.loc_make dst (SValue min_size)) (conj Hdst Hnn)) as [Ha _].
  exact Ha.
Qed.

Lemma reduce_to_valid_loc_reduce : forall env dst size ak b o,
  wf_addr dst ->
  gamma_addr (reduce_to_valid_loc env dst size ak) b o ->
  gamma_addr dst b o.
Proof.
  intros env dst size ak b o Hdst Hg. unfold reduce_to_valid_loc in Hg.
  set (min_size := match ii_min size with Some m => Z.max 0 m | None => 0 end) in *.
  assert (Hnn : 0 <= min_size) by (unfold min_size; destruct (ii_min size); lia).
  exact (LocationsSpec.loc_valid_part_reduce env ak false
           (LocationsSpec.loc_make dst (SValue min_size)) b o (conj Hdst Hnn) Hg).
Qed.

Lemma valid_access_shrink : forall val o n m,
  valid_access val o n -> 0 < m -> m <= n -> valid_access val o m.
Proof.
  intros val o n m [Hn Hbd] Hm Hmn.
  split; [exact Hm |].
  destruct (validity_bounds val) as [[vmin vmax] |]; [| contradiction].
  lia.
Qed.

Lemma valid_access_possibly_valid_le : forall env ak n m b o,
  valid_access (bi_validity (env b)) o n ->
  0 <= m -> m <= n ->
  (ak = AKRead \/ (ak = AKWrite /\ bi_read_only (env b) = false)) ->
  LocationsSpec.possibly_valid env ak m b o.
Proof.
  intros env ak n m b o Hva Hm Hmn Hak.
  destruct (Z.eq_dec m 0) as [-> | Hpos].
  - unfold LocationsSpec.possibly_valid, LocationsSpec.valid_offset.
    assert (E1 : LocationsSpec.is_write ak && bi_read_only (env b) = false)
      by (destruct Hak as [-> | [-> Hr]]; [reflexivity | cbn [LocationsSpec.is_write andb]; exact Hr]).
    assert (E2 : LocationsSpec.is_anyptr ak && bi_is_null (env b) = false)
      by (destruct Hak as [-> | [-> _]]; reflexivity).
    rewrite E1, E2. destruct Hva as [Hn Hbd].
    assert (Hlast : forall mx, LocationsSpec.last_valid_offset ak 0 mx = mx + 1)
      by (intro mx; destruct Hak as [-> | [-> _]]; reflexivity).
    destruct (bi_validity (env b)) as [| | lo hi | lo kh mh | w mn mx];
      cbn [validity_bounds LocationsSpec.offset_for_validity] in *; try contradiction.
    + destruct (lo <=? hi); [| contradiction].
      rewrite LocationsSpec.mk_range_iff by lia. rewrite Hlast.
      cbn [bound_le bound_ge]. rewrite Z.mod_1_r. lia.
    + destruct (lo <=? mh); [| contradiction].
      rewrite LocationsSpec.mk_range_iff by lia. rewrite Hlast.
      cbn [bound_le bound_ge]. rewrite Z.mod_1_r. lia.
    + destruct (0 <=? mx); [| contradiction].
      rewrite LocationsSpec.mk_range_iff by lia. rewrite Hlast.
      cbn [bound_le bound_ge]. rewrite Z.mod_1_r. lia.
  - apply LocationsSpec.valid_access_possibly_valid; [| exact Hak].
    eapply valid_access_shrink; eauto; lia.
Qed.

Lemma reduce_to_valid_loc_sound : forall env dst size ak b o n,
  wf_addr dst ->
  gamma_addr dst b o ->
  gamma_ival_in size n ->
  o mod 8 = 0 ->
  valid_access (bi_validity (env b)) o n ->
  (ak = AKRead \/ (ak = AKWrite /\ bi_read_only (env b) = false)) ->
  gamma_addr (reduce_to_valid_loc env dst size ak) b o.
Proof.
  intros env dst size ak b o n Hdst Hga Hgn H8 Hva Hak.
  unfold reduce_to_valid_loc.
  set (min_size := match ii_min size with Some m => Z.max 0 m | None => 0 end).
  assert (Hnn : 0 <= min_size) by (unfold min_size; destruct (ii_min size); lia).
  assert (Hle : min_size <= n).
  { unfold min_size. destruct (ii_min size) as [m |] eqn:E.
    - pose proof (ii_min_sound size m n E Hgn). destruct Hva as [Hn _]. lia.
    - destruct Hva as [Hn _]. lia. }
  apply (LocationsSpec.loc_valid_part_sound env ak false
           (LocationsSpec.loc_make dst (SValue min_size)) b o
           (conj Hdst Hnn) Hga).
  - cbn [LocationsSpec.proj_size loc_size].
    eapply valid_access_possibly_valid_le; eassumption.
  - intros _. exact H8.
Qed.

Lemma ii_scale8_mod8 : forall iv z, wf_ival_in iv -> gamma_ival_in (ii_scale 8 iv) z -> z mod 8 = 0.
Proof.
  intros [| lo hi r m] z Hw Hz; [contradiction |].
  unfold ii_scale in Hz. change (Z.eqb 8 0) with false in Hz. change (Z.ltb 0 8) with true in Hz.
  cbv iota in Hz. destruct Hz as (_ & _ & Hzm). destruct Hw as (Hm & _).
  pose proof (Z.div_mod z (8 * m) ltac:(lia)) as Hdm. rewrite Hzm in Hdm.
  rewrite Hdm at 1.
  replace (8 * m * (z / (8 * m)) + 8 * r) with ((m * (z / (8 * m)) + r) * 8) by ring.
  apply Z.mod_mul; lia.
Qed.

(** Non-negative minimum and maximum bit sizes from [size]. *)Definition min_max_size (max_bit_size : Z) (size : ival_in) : Z * Z :=
  match size with
  | IBot => (0, 0)
  | IRange lo hi _ _ =>
      let mn := match lo with Some a => Z.max 0 a | None => 0 end in
      let mx :=
        match hi with
        | Some b => Z.max mn b
        | None => Z.max mn max_bit_size
        end in
      (mn, mx)
  end.

Lemma min_max_size_bounds : forall max_bit_size size,
  let (mn, mx) := min_max_size max_bit_size size in
  0 <= mn /\ mn <= mx.
Proof.
  intros max_bit_size [| lo hi r m]; simpl; [lia |].
  destruct lo as [a |], hi as [b |]; lia.
Qed.

Lemma min_max_size_sound : forall max_bit_size size n,
  0 <= n <= max_bit_size ->
  gamma_ival_in size n ->
  let (mn, mx) := min_max_size max_bit_size size in
  mn <= n /\ n <= mx.
Proof.
  intros max_bit_size [| lo hi r m] n Hbd Hg; simpl in *; [contradiction |].
  destruct Hg as (Hlo & Hhi & _).
  destruct lo as [a |], hi as [b |]; simpl in *; lia.
Qed.

Lemma min_max_size_mod8 : forall max_bit_size size,
  wf_ival_in size ->
  max_bit_size mod 8 = 0 ->
  (forall z, gamma_ival_in size z -> z mod 8 = 0) ->
  let (mn, mx) := min_max_size max_bit_size size in
  mn mod 8 = 0 /\ mx mod 8 = 0.
Proof.
  intros max_bit_size [| lo hi r m] Hwf Hmax H8; simpl; [rewrite Z.mod_0_l by lia; auto |].
  destruct Hwf as (Hm & Hr & Hclo & Hchi & Hord).
  assert (Hlo8 : match lo with Some a => (Z.max 0 a) mod 8 = 0 | None => 0 mod 8 = 0 end).
  { destruct lo as [a |]; [| apply Z.mod_0_l; lia].
    destruct (Z.max_spec 0 a) as [[_ ->] | [_ ->]].
    - apply H8. simpl. repeat split; [lia | | exact Hclo].
      destruct hi as [b |]; simpl in *; lia || exact I.
    - apply Z.mod_0_l; lia. }
  assert (Hhi8 : match hi with Some b => b mod 8 = 0 | None => True end).
  { destruct hi as [b |]; [| exact I].
    apply H8. simpl. repeat split; [| lia | exact Hchi].
    destruct lo as [a |]; simpl in *; lia || exact I. }
  destruct lo as [a |], hi as [b |]; simpl in *;
    try (split; [exact Hlo8 | destruct (Z.max_spec (Z.max 0 a) b) as [[_ ->] | [_ ->]]; assumption]);
    try (split; [exact Hlo8 | destruct (Z.max_spec (Z.max 0 a) max_bit_size) as [[_ ->] | [_ ->]]; assumption]);
    try (split; [exact Hlo8 | destruct (Z.max_spec 0 b) as [[_ ->] | [_ ->]]; assumption]);
    try (split; [exact Hlo8 | destruct (Z.max_spec 0 max_bit_size) as [[_ ->] | [_ ->]]; assumption]).
Qed.

(** Location [{loc + [min_size .. max_size - 8] (mod 8)}] of byte size 8 bits. *)
Definition char_location (loc : addr_bits) (min_size max_size : Z) : location :=
  let shift := ii_mk_range (Some min_size) (Some (max_size - 8)) 0 8 in
  LocationsSpec.loc_make (ab_shift shift loc) (SValue 8).

Lemma char_location_wf : forall loc min_size max_size,
  wf_addr loc -> wf_loc (char_location loc min_size max_size).
Proof.
  intros loc min_size max_size Hloc. unfold char_location.
  apply LocationsSpec.loc_make_wf; [| lia].
  apply ab_shift_wf; [apply ii_mk_range_wf | exact Hloc].
Qed.

Lemma char_location_sound : forall loc min_size max_size b o delta,
  wf_addr loc ->
  gamma_addr loc b o ->
  min_size <= delta -> delta + 8 <= max_size -> delta mod 8 = 0 ->
  gamma_loc (char_location loc min_size max_size) b (o + delta).
Proof.
  intros loc min_size max_size b o delta Hloc Hga Hlo Hhi H8.
  unfold char_location, gamma_loc. cbn [loc_addr].
  apply ab_shift_sound; [apply ii_mk_range_wf | exact Hloc | exact Hga |].
  apply ii_mk_range_sound; [lia | simpl; lia | simpl; lia |].
  rewrite H8, Z.mod_0_l by lia. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: Multi-byte weak write soundness for imprecise tails            *)
(** ========================================================================= *)

(** Helper: a single weak slice update covers arbitrary simultaneous aligned
    multi-word writes within [[lo..hi]]. *)
Lemma slice_weak_update_multi_aligned : forall le lo hi modu v s M M',
  wf_slice s -> wf_vou v ->
  0 < modu -> lo <= sl_lo s -> sl_hi s <= hi ->
  (hi + 1 - lo) mod modu = 0 ->
  (forall w0, lo <= w0 -> w0 + modu - 1 <= hi -> w0 mod modu = lo mod modu ->
     (forall p, w0 <= p < w0 + modu -> M' p = M p) \/
     gamma_v le modu v (mem_read_slice M' w0)) ->
  gamma_slice le s M ->
  gamma_slice le (slice_weak_update lo 0 modu v s) M'.
Proof.
  intros le lo hi modu v s M M' Hws Hwv Hmodu Hslo Hshi Hspan Hwin Hg.
  pose proof Hws as Hws'.
  destruct Hws as (Hlh & Hm & Hr & Hwvs & Hisos).
  assert (Hhi_mod : (hi + 1) mod modu = lo mod modu).
  { pose proof (Z.div_mod (hi + 1 - lo) modu ltac:(lia)) as Hdm.
    rewrite Hspan, Z.add_0_r in Hdm.
    replace (hi + 1) with (lo + ((hi + 1 - lo) / modu) * modu) by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  assert (Hbit_in : forall p, lo <= p <= hi ->
    M' p = M p \/ exists w0, lo <= w0 /\ w0 + modu - 1 <= hi /\
      w0 <= p < w0 + modu /\ gamma_v le modu v (mem_read_slice M' w0)).
  { intros p Hp.
    set (w0 := round_down_mod p (lo mod modu) modu).
    assert (Hrm : 0 <= lo mod modu < modu) by (apply Z.mod_pos_bound; lia).
    assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hmodu).
    assert (Hw0_gt : p - modu < w0) by (apply round_down_mod_gt; exact Hmodu).
    assert (Hw0_mod : w0 mod modu = lo mod modu) by (apply round_down_mod_mod; assumption).
    assert (Hw0_lo : lo <= w0).
    { pose proof (round_down_mod_greatest p (lo mod modu) modu lo Hmodu Hrm (proj1 Hp) eq_refl).
      unfold w0. lia. }
    assert (Hw0_hi : w0 + modu - 1 <= hi).
    { destruct (Z_le_gt_dec (w0 + modu) (hi + 1)) as [Hle | Hgt]; [lia |].
      assert (Hdif : (hi + 1 - w0) mod modu = 0).
      { rewrite Zminus_mod, Hhi_mod, Hw0_mod, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
      pose proof (Z.div_mod (hi + 1 - w0) modu ltac:(lia)) as Hdm.
      rewrite Hdif, Z.add_0_r in Hdm.
      assert (Hq : 1 <= (hi + 1 - w0) / modu) by nia. nia. }
    destruct (Hwin w0 Hw0_lo Hw0_hi Hw0_mod) as [Hsame | Hnew].
    - left. apply Hsame. lia.
    - right. exists w0. repeat split; lia || exact Hnew. }
  unfold slice_weak_update.
  destruct (vou_is_isotropic (sl_val s) && vou_is_isotropic v) eqn:Eii.
  - apply andb_true_iff in Eii. destruct Eii as [Hi1 Hi2].
    apply gamma_slice_isotropic_iff.
    + unfold wf_slice; simpl.
      split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; assumption | intros _; split; reflexivity]]]].
    + simpl. apply vou_join_isotropic; assumption.
    + simpl. intros p Hp.
      destruct (Hbit_in p ltac:(lia)) as [Hsame | (w0 & _ & _ & Hpw & Hnew)].
      * rewrite Hsame.
        apply vou_is_included_sound_bit with (sl_val s);
          [exact Hwvs | apply vou_join_wf; assumption | exact Hi1 | apply vou_join_incl_l; assumption |].
        eapply gamma_slice_implies_bit; [exact Hws' | exact Hg | exact Hp].
      * apply vou_is_included_sound_bit with v;
          [exact Hwv | apply vou_join_wf; assumption | exact Hi2 | apply vou_join_incl_r; assumption |].
        pose proof (gamma_v_implies_bits le modu v (mem_read_slice M' w0) (p - w0) Hnew ltac:(lia)) as Hb.
        unfold mem_read_slice in Hb. replace (w0 + (p - w0)) with p in Hb by lia. exact Hb.
  - destruct ((0 <? modu) && (sl_modu s =? modu) && (abs_rem s =? (lo + 0) mod modu)) eqn:Eal.
    + rewrite !andb_true_iff, !Z.eqb_eq in Eal. destruct Eal as [[_ Hmeq] Hareq].
      rewrite Z.add_0_r in Hareq.
      assert (Hwin_s : forall w0, w0 mod sl_modu s = abs_rem s -> w0 <= sl_hi s -> sl_lo s < w0 + sl_modu s ->
        exists cw', gamma_v le (sl_modu s) (vou_join (sl_val s) v) cw' /\
          forall p, Z.max (sl_lo s) w0 <= p <= Z.min (sl_hi s) (w0 + sl_modu s - 1) ->
            M' p = cw' (p - w0)).
      { intros w0 Hwmod Hwle Hwlt.
        assert (Hwmod' : w0 mod modu = lo mod modu) by (rewrite <- Hmeq at 1; rewrite Hwmod; exact Hareq).
        assert (Hw0_lo : lo <= w0).
        { destruct (Z_le_gt_dec lo w0) as [Hle | Hgt]; [exact Hle |].
          assert (Hdif : (lo - w0) mod modu = 0).
          { rewrite Zminus_mod, Hwmod', Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
          pose proof (Z.div_mod (lo - w0) modu ltac:(lia)) as Hdm.
          rewrite Hdif, Z.add_0_r in Hdm.
          assert (Hq : 1 <= (lo - w0) / modu) by nia. nia. }
        assert (Hw0_hi : w0 + modu - 1 <= hi).
        { destruct (Z_le_gt_dec (w0 + modu) (hi + 1)) as [Hle | Hgt]; [lia |].
          assert (Hdif : (hi + 1 - w0) mod modu = 0).
          { rewrite Zminus_mod, Hhi_mod, Hwmod', Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
          pose proof (Z.div_mod (hi + 1 - w0) modu ltac:(lia)) as Hdm.
          rewrite Hdif, Z.add_0_r in Hdm.
          assert (Hq : 1 <= (hi + 1 - w0) / modu) by nia. nia. }
        destruct (Hwin w0 Hw0_lo Hw0_hi Hwmod') as [Hsame | Hnew].
        - destruct (Hg w0 Hwmod Hwle Hwlt) as [cw_old [Hcw_old Hp]].
          exists cw_old. split; [apply vou_join_sound_l; assumption |].
          intros p Hpr. rewrite Hsame by lia. apply Hp; exact Hpr.
        - exists (mem_read_slice M' w0). split.
          + rewrite Hmeq. apply vou_join_sound_r; assumption.
          + intros p Hpr. unfold mem_read_slice. f_equal. lia. }
      unfold mk_norm_slice.
      destruct (vou_is_isotropic (vou_join (sl_val s) v)) eqn:Ej.
      * apply gamma_slice_isotropic_iff.
        -- unfold wf_slice; simpl.
           split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; assumption | intros _; split; reflexivity]]]].
        -- exact Ej.
        -- simpl. intros p Hp.
           set (w0 := round_down_mod p (abs_rem s) (sl_modu s)).
           assert (Har : 0 <= abs_rem s < sl_modu s) by (apply abs_rem_bounds; exact Hm).
           assert (Hw0_le : w0 <= p) by (apply round_down_mod_le; exact Hm).
           assert (Hw0_gt : p - sl_modu s < w0) by (apply round_down_mod_gt; exact Hm).
           assert (Hw0_mod : w0 mod sl_modu s = abs_rem s) by (apply round_down_mod_mod; assumption).
           destruct (Hwin_s w0 Hw0_mod ltac:(lia) ltac:(lia)) as [cw' [Hcw' Hpeq]].
           rewrite Hpeq by lia. eapply gamma_v_implies_bits; [exact Hcw' | lia].
      * replace (sl_modu s <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm).
        rewrite Z.mod_small by exact Hr.
        intros w0 Hwmod Hwle Hwlt. unfold abs_rem in Hwmod; simpl in *.
        apply Hwin_s; assumption.
    + apply gamma_slice_isotropic_iff.
      * unfold wf_slice; simpl.
        split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; apply vou_topify_wf; assumption | intros _; split; reflexivity]]]].
      * simpl. apply vou_join_isotropic; apply vou_topify_isotropic.
      * simpl. intros p Hp.
        destruct (Hbit_in p ltac:(lia)) as [Hsame | (w0 & _ & _ & Hpw & Hnew)].
        -- rewrite Hsame.
           apply vou_is_included_sound_bit with (vou_topify (sl_val s));
             [apply vou_topify_wf; exact Hwvs | apply vou_join_wf; apply vou_topify_wf; assumption
             | apply vou_topify_isotropic | apply vou_join_incl_l; apply vou_topify_wf; assumption |].
           pose proof (gamma_slice_implies_bit le s M p Hws' Hg Hp) as Hb.
           destruct (sl_val s) as [? [| | ? ? ? ? |]]; simpl in *; exact Hb.
        -- apply vou_is_included_sound_bit with (vou_topify v);
             [apply vou_topify_wf; exact Hwv | apply vou_join_wf; apply vou_topify_wf; assumption
             | apply vou_topify_isotropic | apply vou_join_incl_r; apply vou_topify_wf; assumption |].
           pose proof (gamma_v_implies_bits le modu v (mem_read_slice M' w0) (p - w0) Hnew ltac:(lia)) as Hb.
           unfold mem_read_slice in Hb. replace (w0 + (p - w0)) with p in Hb by lia.
           destruct v as [? [| | ? ? ? ? |]]; simpl in *; exact Hb.
Qed.

Lemma slice_weak_update_multi_isotropic : forall le lo hi v s M M',
  wf_slice s -> wf_vou v -> vou_is_isotropic v = true ->
  lo <= sl_lo s -> sl_hi s <= hi ->
  (forall p, lo <= p <= hi -> M' p = M p \/ gamma_bit v (M' p)) ->
  gamma_slice le s M ->
  gamma_slice le (slice_weak_update lo 0 1 v s) M'.
Proof.
  intros le lo hi v s M M' Hws Hwv Hisov Hslo Hshi Hbits Hg.
  pose proof Hws as Hws'.
  destruct Hws as (Hlh & Hm & Hr & Hwvs & Hisos).
  unfold slice_weak_update. rewrite Hisov, andb_true_r.
  destruct (vou_is_isotropic (sl_val s)) eqn:Eis.
  - apply gamma_slice_isotropic_iff.
    + unfold wf_slice; simpl.
      split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; assumption | intros _; split; reflexivity]]]].
    + simpl. apply vou_join_isotropic; assumption.
    + simpl. intros p Hp.
      destruct (Hbits p ltac:(lia)) as [Hsame | Hnew].
      * rewrite Hsame.
        apply vou_is_included_sound_bit with (sl_val s);
          [exact Hwvs | apply vou_join_wf; assumption | exact Eis | apply vou_join_incl_l; assumption |].
        eapply gamma_slice_implies_bit; [exact Hws' | exact Hg | exact Hp].
      * apply vou_is_included_sound_bit with v;
          [exact Hwv | apply vou_join_wf; assumption | exact Hisov | apply vou_join_incl_r; assumption | exact Hnew].
  - destruct ((0 <? 1) && (sl_modu s =? 1) && (abs_rem s =? (lo + 0) mod 1)) eqn:Em1.
    + rewrite !andb_true_iff, !Z.eqb_eq in Em1. destruct Em1 as [[_ Hm1] _].
      assert (Hwin1 : forall w0, w0 mod sl_modu s = abs_rem s -> w0 <= sl_hi s -> sl_lo s < w0 + sl_modu s ->
        exists cw', gamma_v le (sl_modu s) (vou_join (sl_val s) v) cw' /\
          forall p, Z.max (sl_lo s) w0 <= p <= Z.min (sl_hi s) (w0 + sl_modu s - 1) ->
            M' p = cw' (p - w0)).
      { intros w0 Hwmod Hwle Hwlt.
        assert (Hpt : sl_lo s <= w0 <= sl_hi s) by lia.
        destruct (Hbits w0 ltac:(lia)) as [Hsame | Hnew].
        - destruct (Hg w0 Hwmod Hwle Hwlt) as [cw_old [Hcw_old Hp]].
          exists cw_old. split; [apply vou_join_sound_l; assumption |].
          intros p Hpr. assert (p = w0) by lia; subst p. rewrite Hsame. apply Hp; lia.
        - exists (fun _ => M' w0). split.
          + apply vou_join_sound_r; try assumption.
            rewrite gamma_v_isotropic_iff by exact Hisov. intros k _. exact Hnew.
          + intros p Hpr. assert (p = w0) by lia; subst p. reflexivity. }
      unfold mk_norm_slice.
      destruct (vou_is_isotropic (vou_join (sl_val s) v)) eqn:Ej.
      * apply gamma_slice_isotropic_iff.
        -- unfold wf_slice; simpl.
           split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; assumption | intros _; split; reflexivity]]]].
        -- exact Ej.
        -- simpl. intros p Hp.
           assert (Hpmod : p mod sl_modu s = abs_rem s)
             by (unfold abs_rem; rewrite Hm1, !Z.mod_1_r; reflexivity).
           destruct (Hwin1 p Hpmod ltac:(lia) ltac:(lia)) as [cw' [Hcw' Hpeq]].
           rewrite Hpeq by lia. eapply gamma_v_implies_bits; [exact Hcw' | lia].
      * replace (sl_modu s <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm).
        rewrite Z.mod_small by exact Hr.
        intros w0 Hwmod Hwle Hwlt. unfold abs_rem in Hwmod; simpl in *.
        apply Hwin1; assumption.
    + apply gamma_slice_isotropic_iff.
      * unfold wf_slice; simpl.
        split; [exact Hlh | split; [lia | split; [lia | split; [apply vou_join_wf; apply vou_topify_wf; assumption | intros _; split; reflexivity]]]].
      * simpl. apply vou_join_isotropic; apply vou_topify_isotropic.
      * simpl. intros p Hp.
        destruct (Hbits p ltac:(lia)) as [Hsame | Hnew].
        -- rewrite Hsame.
           apply vou_is_included_sound_bit with (vou_topify (sl_val s));
             [apply vou_topify_wf; exact Hwvs | apply vou_join_wf; apply vou_topify_wf; assumption
             | apply vou_topify_isotropic | apply vou_join_incl_l; apply vou_topify_wf; assumption |].
           pose proof (gamma_slice_implies_bit le s M p Hws' Hg Hp) as Hb.
           destruct (sl_val s) as [? [| | ? ? ? ? |]]; simpl in *; exact Hb.
        -- apply vou_is_included_sound_bit with (vou_topify v);
             [apply vou_topify_wf; exact Hwv | apply vou_join_wf; apply vou_topify_wf; assumption
             | apply vou_topify_isotropic | apply vou_join_incl_r; apply vou_topify_wf; assumption |].
           destruct v as [? [| | ? ? ? ? |]]; simpl in *; exact Hnew.
Qed.

Lemma om_add_weak_multi_aligned_sound : forall le lo hi size v m M M',
  wf_offsetmap m -> wf_vou v ->
  0 < size -> 0 <= lo -> lo <= hi -> hi < om_size m ->
  (hi + 1 - lo) mod size = 0 ->
  (forall p, (p < lo \/ hi < p) -> M' p = M p) ->
  (forall w0, lo <= w0 -> w0 + size - 1 <= hi -> w0 mod size = lo mod size ->
     (forall p, w0 <= p < w0 + size -> M' p = M p) \/
     gamma_v le size v (mem_read_slice M' w0)) ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le (om_add false lo hi 0 size v m) M'.
Proof.
  intros le lo hi size v m M M' Hwf Hwv Hsz Hlo Hlh Hhi Hspan Hout Hwin Hg.
  unfold om_add.
  replace (hi <? lo) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (om_size m <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  cbn [orb].
  replace (Z.min (om_size m - 1) hi <? Z.max 0 lo) with false
    by (symmetry; apply Z.ltb_ge; lia).
  apply om_add_weak_aux_sound_gen with (M := M) (start := 0);
    [exact Hlh | exact Hwv | apply wf_slices_from_raw; exact Hwf | | | exact Hg].
  - intros p Hp. symmetry. apply Hout; exact Hp.
  - intros s Hws Hs1 Hs2 Hgs.
    eapply slice_weak_update_multi_aligned; eassumption.
Qed.

Lemma om_add_weak_multi_isotropic_sound : forall le lo hi v m M M',
  wf_offsetmap m -> wf_vou v -> vou_is_isotropic v = true ->
  0 <= lo -> lo <= hi -> hi < om_size m ->
  (forall p, (p < lo \/ hi < p) -> M' p = M p) ->
  (forall p, lo <= p <= hi -> M' p = M p \/ gamma_bit v (M' p)) ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le (om_add false lo hi 0 1 v m) M'.
Proof.
  intros le lo hi v m M M' Hwf Hwv Hisov Hlo Hlh Hhi Hout Hbits Hg.
  unfold om_add.
  replace (hi <? lo) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (om_size m <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  cbn [orb].
  replace (Z.min (om_size m - 1) hi <? Z.max 0 lo) with false
    by (symmetry; apply Z.ltb_ge; lia).
  apply om_add_weak_aux_sound_gen with (M := M) (start := 0);
    [exact Hlh | exact Hwv | apply wf_slices_from_raw; exact Hwf | | | exact Hg].
  - intros p Hp. symmetry. apply Hout; exact Hp.
  - intros s Hws Hs1 Hs2 Hgs.
    eapply slice_weak_update_multi_isotropic; eassumption.
Qed.

(** Constructive multi-block induction on [l]: track a decidable boolean
    predicate [in_set : Z -> bool] for the modified offsets! *)
Lemma om_add_weak_set_multi_bool : forall le size v (in_set : Z -> bool) l m M M',
  wf_offsetmap m -> wf_vou v -> 0 < size ->
  (forall o, in_set o = true ->
     In o l /\ 0 <= o /\ o + size <= om_size m /\ gamma_v le size v (mem_read_slice M' o)) ->
  (forall o1 o2, in_set o1 = true -> in_set o2 = true -> o1 <> o2 ->
     o1 + size <= o2 \/ o2 + size <= o1) ->
  (forall p, (forall o, in_set o = true -> p < o \/ o + size <= p) -> M' p = M p) ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le (om_add_weak_set size v l m) M'.
Proof.
  intros le size v in_set l. revert in_set.
  induction l as [| o1 tl IH]; intros in_set m M M' Hwf Hwv Hsz HP Hdisj Hout Hg; simpl.
  - eapply LmapModel.gamma_offsetmap_ext; [| exact Hg].
    intros p. symmetry. apply Hout. intros o Ho.
    destruct (HP o Ho) as [Hin _]. contradiction.
  - set (in_set' := fun o => in_set o && negb (Z.eqb o o1)).
    destruct (in_set o1) eqn:Eo1.
    + destruct (HP o1 Eo1) as (_ & Ho1_lo & Ho1_hi & Hv1).
      set (M1 := mem_write_slice M o1 size (mem_read_slice M' o1)).
      apply (IH in_set' (om_add false o1 (o1 + size - 1) 0 size v m) M1 M').
      * apply om_add_wf; assumption.
      * exact Hwv.
      * exact Hsz.
      * intros o Ho. unfold in_set' in Ho. rewrite andb_true_iff, negb_true_iff, Z.eqb_neq in Ho.
        destruct Ho as [Ho Hne].
        destruct (HP o Ho) as [[Eeq | Hin] [Hlo [Hhi Hv]]]; [congruence |].
        rewrite om_add_size by assumption. repeat split; assumption.
      * intros a b Ha Hb Hne.
        unfold in_set' in Ha, Hb. rewrite !andb_true_iff in Ha, Hb.
        apply Hdisj; [exact (proj1 Ha) | exact (proj1 Hb) | exact Hne].
      * intros p Hnot. unfold M1, mem_write_slice.
        destruct ((o1 <=? p) && (p <? o1 + size)) eqn:Ein.
        -- apply andb_true_iff in Ein. destruct Ein as [E1 E2].
           apply Z.leb_le in E1. apply Z.ltb_lt in E2.
           unfold mem_read_slice. f_equal. lia.
        -- apply Hout. intros o Ho.
           destruct (Z.eq_dec o o1) as [-> | Hne].
           ++ apply andb_false_iff in Ein. destruct Ein as [E1 | E2].
              ** apply Z.leb_gt in E1. left; lia.
              ** apply Z.ltb_ge in E2. right; lia.
           ++ apply Hnot. unfold in_set'. rewrite Ho. cbn [andb]. rewrite negb_true_iff, Z.eqb_neq. exact Hne.
      * unfold M1. apply om_add_weak_aligned_write_sound; try assumption; try lia.
        rewrite Z.add_0_r. reflexivity.
    + apply (IH in_set (om_add false o1 (o1 + size - 1) 0 size v m) M M').
      * apply om_add_wf; assumption.
      * exact Hwv.
      * exact Hsz.
      * intros o Ho.
        destruct (HP o Ho) as [[Eeq | Hin] [Hlo [Hhi Hv]]].
        -- subst o1. rewrite Ho in Eo1. discriminate.
        -- rewrite om_add_size by assumption. repeat split; assumption.
      * exact Hdisj.
      * exact Hout.
      * apply om_add_weak_unchanged; assumption.
Qed.

Lemma om_add_weak_interval_loop_multi_bool : forall fuel le cur modu size v (in_set : Z -> bool) m M M',
  wf_offsetmap m -> wf_vou v -> 0 < size -> size <= modu ->
  (forall o, in_set o = true ->
     (exists k, (k < fuel)%nat /\ o = cur + Z.of_nat k * modu) /\
     0 <= o /\ o + size <= om_size m /\ gamma_v le size v (mem_read_slice M' o)) ->
  (forall p, (forall o, in_set o = true -> p < o \/ o + size <= p) -> M' p = M p) ->
  gamma_offsetmap le m M ->
  gamma_offsetmap le (om_add_weak_interval_loop fuel cur modu size v m) M'.
Proof.
  induction fuel as [| f IH]; intros le cur modu size v in_set m M M' Hwf Hwv Hsz Hsm HP Hout Hg; simpl.
  - eapply LmapModel.gamma_offsetmap_ext; [| exact Hg].
    intros p. symmetry. apply Hout. intros o Ho.
    destruct (HP o Ho) as [[k [Hk _]] _]. lia.
  - set (in_set' := fun o => in_set o && negb (Z.eqb o cur)).
    destruct (in_set cur) eqn:Ecur.
    + destruct (HP cur Ecur) as (_ & Hlo & Hhi & Hv1).
      set (M1 := mem_write_slice M cur size (mem_read_slice M' cur)).
      apply (IH le (cur + modu) modu size v in_set'
               (om_add false cur (cur + size - 1) 0 size v m) M1 M').
      * apply om_add_wf; assumption.
      * exact Hwv.
      * exact Hsz.
      * exact Hsm.
      * intros o Ho. unfold in_set' in Ho. rewrite andb_true_iff, negb_true_iff, Z.eqb_neq in Ho.
        destruct Ho as [Ho Hne].
        destruct (HP o Ho) as [[k [Hk Eeq]] [Hlo' [Hhi' Hv']]].
        destruct k as [| k']; [simpl in Eeq; lia |].
        rewrite om_add_size by assumption.
        repeat split; try assumption.
        exists k'. split; [lia |]. rewrite Nat2Z.inj_succ in Eeq. lia.
      * intros p Hnot. unfold M1, mem_write_slice.
        destruct ((cur <=? p) && (p <? cur + size)) eqn:Ein.
        -- apply andb_true_iff in Ein. destruct Ein as [E1 E2].
           apply Z.leb_le in E1. apply Z.ltb_lt in E2.
           unfold mem_read_slice. f_equal. lia.
        -- apply Hout. intros o Ho.
           destruct (Z.eq_dec o cur) as [-> | Hne].
           ++ apply andb_false_iff in Ein. destruct Ein as [E1 | E2].
              ** apply Z.leb_gt in E1. left; lia.
              ** apply Z.ltb_ge in E2. right; lia.
           ++ apply Hnot. unfold in_set'. rewrite Ho. cbn [andb]. rewrite negb_true_iff, Z.eqb_neq. exact Hne.
      * unfold M1. apply om_add_weak_aligned_write_sound; try assumption; try lia.
        rewrite Z.add_0_r. reflexivity.
    + apply (IH le (cur + modu) modu size v in_set
               (om_add false cur (cur + size - 1) 0 size v m) M M').
      * apply om_add_wf; assumption.
      * exact Hwv.
      * exact Hsz.
      * exact Hsm.
      * intros o Ho.
        destruct (HP o Ho) as [[k [Hk Eeq]] [Hlo' [Hhi' Hv']]].
        destruct k as [| k'].
        -- simpl in Eeq. assert (Eo : o = cur) by lia. rewrite Eo in Ho. rewrite Ho in Ecur. discriminate.
        -- rewrite om_add_size by assumption.
           repeat split; try assumption.
           exists k'. split; [lia |]. rewrite Nat2Z.inj_succ in Eeq. lia.
      * exact Hout.
      * apply om_add_weak_unchanged; assumption.
Qed.

(** Multi-block soundness for [om_update] with [exact = false]. *)
Lemma om_update_multi_weak_sound : forall le validity offsets size v plevel m M M' o0 cnt,
  wf_offsetmap m -> wf_ival_in offsets -> wf_validity validity -> wf_vou v ->
  size_from_validity validity = Value (om_size m) ->
  0 < size -> 0 < cnt ->
  gamma_offsetmap le m M ->
  (forall j, 0 <= j < cnt ->
     gamma_ival_in offsets (o0 + j * size) /\
     valid_access validity (o0 + j * size) size /\
     gamma_v le size v (mem_read_slice M' (o0 + j * size))) ->
  (forall p, (p < o0 \/ o0 + cnt * size <= p) -> M' p = M p) ->
  exists m',
    om_update le false validity offsets size v plevel m = Value m' /\
    gamma_offsetmap le m' M'.
Proof.
  intros le validity offsets size v plevel m M M' o0 cnt Hwf Hwiv Hwval Hwv Hszv Hsz Hcnt Hg Hall Hout.
  pose proof (trim_by_validity_wf offsets size validity Hwiv) as Hwtr.
  assert (Hcov : forall j, 0 <= j < cnt ->
    tr_offset_covers size (trim_by_validity offsets size validity) (o0 + j * size)).
  { intros j Hj. destruct (Hall j Hj) as (Hgo & Hva & _).
    exact (trim_by_validity_sound offsets size validity (o0 + j * size) Hwiv Hgo Hva). }
  assert (Hbd_j : forall j, 0 <= j < cnt ->
    0 <= o0 + j * size /\ o0 + j * size + size <= om_size m).
  { intros j Hj. destruct (Hall j Hj) as (_ & Hva & _).
    destruct (LmapModel.valid_access_bounds _ _ _ _ Hwval Hszv Hva) as (_ & H1 & H2). auto. }
  set (in_set := fun o =>
    (o0 <=? o) && (o <? o0 + cnt * size) && ((o - o0) mod size =? 0)).
  assert (Hin_iff : forall o, in_set o = true <-> exists j, 0 <= j < cnt /\ o = o0 + j * size).
  { intro o. unfold in_set. rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt, Z.eqb_eq. split.
    - intros [[H1 H2] H3]. exists ((o - o0) / size). split.
      + split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia].
      + pose proof (Z.div_mod (o - o0) size ltac:(lia)) as Hdm. rewrite H3 in Hdm. lia.
    - intros [j [Hj ->]]. repeat split; try nia.
      replace (o0 + j * size - o0) with (j * size) by lia. apply Z.mod_mul; lia. }
  assert (Hout_in : forall p, (forall o, in_set o = true -> p < o \/ o + size <= p) -> M' p = M p).
  { intros p Hnot.
    destruct (Z_lt_ge_dec p o0) as [H1 | H1]; [apply Hout; left; exact H1 |].
    destruct (Z_le_gt_dec (o0 + cnt * size) p) as [H2 | H2]; [apply Hout; right; exact H2 |].
    exfalso.
    set (j := (p - o0) / size).
    assert (Hj : 0 <= j < cnt) by (unfold j; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]).
    assert (Hin : in_set (o0 + j * size) = true) by (apply Hin_iff; exists j; auto).
    specialize (Hnot _ Hin).
    pose proof (Z.div_mod (p - o0) size ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (p - o0) size ltac:(lia)) as Hmb.
    unfold j in *. lia. }
  unfold om_update.
  destruct (trim_by_validity offsets size validity) as [| l | lo hi modu | lo hi] eqn:Etr; simpl in *.
  - exfalso. exact (Hcov 0 ltac:(lia)).
  - destruct l as [| o1 [| o2 tl]].
    + exfalso. exact (Hcov 0 ltac:(lia)).
    + assert (Hcnt1 : cnt = 1).
      { destruct (Z.eq_dec cnt 1) as [-> | Hne]; [reflexivity |].
        pose proof (Hcov 0 ltac:(lia)) as Hc0.
        pose proof (Hcov 1 ltac:(lia)) as Hc1.
        cbn [In] in Hc0, Hc1. destruct Hc0 as [E0 | []]; destruct Hc1 as [E1 | []]. lia. }
      subst cnt.
      pose proof (Hcov 0 ltac:(lia)) as Hc0. destruct Hc0 as [E0 | []].
      assert (Eo1 : o1 = o0) by lia. subst o1.
      destruct (Hall 0 ltac:(lia)) as (_ & _ & Hv0).
      destruct (Hbd_j 0 ltac:(lia)) as [Ho0 Hbd0].
      replace (o0 + 0 * size) with o0 in * by lia.
      eexists; split; [reflexivity |].
      eapply LmapModel.gamma_offsetmap_ext;
        [| apply om_add_weak_aligned_write_sound with (M := M) (o := o0) (cw := mem_read_slice M' o0);
           try assumption; try lia; rewrite Z.add_0_r; reflexivity].
      intros p. unfold mem_write_slice, mem_read_slice.
      destruct ((o0 <=? p) && (p <? o0 + size)) eqn:Ein.
      * apply andb_true_iff in Ein; destruct Ein as [E1 E2].
        apply Z.leb_le in E1; apply Z.ltb_lt in E2. f_equal. lia.
      * apply andb_false_iff in Ein. symmetry. apply Hout.
        destruct Ein as [E1 | E2]; [apply Z.leb_gt in E1; left; lia | apply Z.ltb_ge in E2; right; lia].
    + eexists; split; [reflexivity |].
      apply (om_add_weak_set_multi_bool le size v in_set (o1 :: o2 :: tl) m M M' Hwf Hwv Hsz).
      * intros o Ho. apply Hin_iff in Ho. destruct Ho as [j [Hj ->]].
        destruct (Hall j Hj) as (_ & _ & H3).
        destruct (Hbd_j j Hj) as [H1 H2].
        repeat split; [exact (Hcov j Hj) | exact H1 | exact H2 | exact H3].
      * intros a b Ha Hb Hne. apply Hin_iff in Ha; apply Hin_iff in Hb.
        destruct Ha as [j1 [_ ->]]; destruct Hb as [j2 [_ ->]].
        assert (Hj12 : j1 <> j2) by (intro E; subst; apply Hne; reflexivity).
        destruct (Z_lt_ge_dec j1 j2); [left; nia | right; nia].
      * exact Hout_in.
      * exact Hg.
  - destruct Hwtr as (_ & Hsm & Hlh & Hmod_hi & Hval_lo & Hval_hi).
    set (n_steps := (hi - lo) / modu + 1).
    destruct ((0 <? n_steps) && (n_steps <=? Z.min (Z.max 0 plevel) 1000)) eqn:Esmall.
    + eexists; split; [reflexivity |].
      apply (om_add_weak_interval_loop_multi_bool (Z.to_nat n_steps) le lo modu size v in_set m M M'
               Hwf Hwv Hsz Hsm).
      * intros o Ho. apply Hin_iff in Ho. destruct Ho as [j [Hj ->]].
        destruct (Hall j Hj) as (_ & _ & H3).
        destruct (Hbd_j j Hj) as [H1 H2].
        destruct (Hcov j Hj) as [Hlohi Hmod_o].
        repeat split; try assumption.
        exists (Z.to_nat ((o0 + j * size - lo) / modu)).
        assert (Hq_nn : 0 <= (o0 + j * size - lo) / modu) by (apply Z.div_pos; lia).
        assert (Hq_lt : (o0 + j * size - lo) / modu < n_steps).
        { unfold n_steps. assert ((o0 + j * size - lo) / modu <= (hi - lo) / modu) by (apply Z.div_le_mono; lia). lia. }
        split; [apply Z2Nat.inj_lt; lia |].
        rewrite Z2Nat.id by exact Hq_nn.
        pose proof (Z.div_mod (o0 + j * size - lo) modu ltac:(lia)) as Hdm.
        rewrite Hmod_o in Hdm. lia.
      * exact Hout_in.
      * exact Hg.
    + destruct (LmapModel.valid_access_bounds _ _ _ _ Hwval Hszv Hval_lo) as (_ & Hlo_nn & _).
      destruct (LmapModel.valid_access_bounds _ _ _ _ Hwval Hszv Hval_hi) as (_ & _ & Hhi_bd).
      destruct (Hcov 0 ltac:(lia)) as [Hc0_bd Hc0_m].
      destruct (Hcov (cnt - 1) ltac:(lia)) as [Hc1_bd _].
      destruct (modu mod size =? 0) eqn:Hdiv.
      * apply Z.eqb_eq in Hdiv.
        eexists; split; [reflexivity |].
        assert (Hdiv_span : (hi + size - 1 + 1 - lo) mod size = 0).
        { pose proof (Z.div_mod (hi - lo) modu ltac:(lia)) as Hdm1.
          rewrite Hmod_hi, Z.add_0_r in Hdm1.
          pose proof (Z.div_mod modu size ltac:(lia)) as Hdm2.
          rewrite Hdiv, Z.add_0_r in Hdm2.
          replace (hi + size - 1 + 1 - lo) with (((hi - lo) / modu * (modu / size) + 1) * size) by nia.
          apply Z.mod_mul; lia. }
        assert (Ho0_mod : o0 mod size = lo mod size).
        { assert (Hc0_m' : (o0 - lo) mod modu = 0) by (replace (o0 - lo) with (o0 + 0 * size - lo) by lia; exact Hc0_m).
          pose proof (Z.div_mod (o0 - lo) modu ltac:(lia)) as Hdm1.
          rewrite Hc0_m', Z.add_0_r in Hdm1.
          pose proof (Z.div_mod modu size ltac:(lia)) as Hdm2.
          rewrite Hdiv, Z.add_0_r in Hdm2.
          replace o0 with (lo + ((o0 - lo) / modu * (modu / size)) * size) by nia.
          rewrite Z.mod_add by lia. reflexivity. }
        apply om_add_weak_multi_aligned_sound with (M := M);
          try assumption; try lia.
        -- intros p [Hp1 | Hp2]; apply Hout; [left; lia | right; nia].
        -- intros w0 Hw1 Hw2 Hwm.
           destruct (Z_lt_ge_dec w0 o0) as [Hlt | Hge].
           ++ left. intros p Hp. apply Hout. left.
              assert (Hdif : (o0 - w0) mod size = 0).
              { rewrite Zminus_mod, Ho0_mod, Hwm, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
              pose proof (Z.div_mod (o0 - w0) size ltac:(lia)) as Hdm.
              rewrite Hdif, Z.add_0_r in Hdm.
              assert (Hq : 1 <= (o0 - w0) / size) by nia. nia.
           ++ destruct (Z_le_gt_dec (o0 + cnt * size) w0) as [Hhiw | Hlow].
              ** left. intros p Hp. apply Hout. right. lia.
              ** right.
                 assert (Hdif : (w0 - o0) mod size = 0).
                 { rewrite Zminus_mod, Hwm, Ho0_mod, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
                 set (j := (w0 - o0) / size).
                 assert (Hj : 0 <= j < cnt)
                   by (unfold j; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]).
                 assert (Hw0_eq : w0 = o0 + j * size).
                 { unfold j. pose proof (Z.div_mod (w0 - o0) size ltac:(lia)) as Hdm.
                   rewrite Hdif in Hdm. lia. }
                 rewrite Hw0_eq. exact (proj2 (proj2 (Hall j Hj))).
      * eexists; split; [reflexivity |].
        apply om_add_weak_multi_isotropic_sound with (M := M);
          [exact Hwf | apply vou_topify_wf; exact Hwv | apply vou_topify_isotropic
          | exact Hlo_nn | lia | lia | | | exact Hg].
        -- intros p [Hp1 | Hp2]; apply Hout; [left; lia | right; nia].
        -- intros p Hp.
           destruct (Z_lt_ge_dec p o0) as [H1 | H1]; [left; apply Hout; left; exact H1 |].
           destruct (Z_le_gt_dec (o0 + cnt * size) p) as [H2 | H2]; [left; apply Hout; right; exact H2 |].
           right.
           set (j := (p - o0) / size).
           assert (Hj : 0 <= j < cnt)
             by (unfold j; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]).
           pose proof (proj2 (proj2 (Hall j Hj))) as Hvj.
           pose proof (Z.div_mod (p - o0) size ltac:(lia)) as Hdm.
           pose proof (Z.mod_pos_bound (p - o0) size ltac:(lia)) as Hmb.
           pose proof (gamma_v_implies_bits le size v (mem_read_slice M' (o0 + j * size))
                         ((p - o0) mod size) Hvj Hmb) as Hb.
           unfold mem_read_slice in Hb.
           replace (o0 + j * size + (p - o0) mod size) with p in Hb by (unfold j; lia).
           destruct v as [? [| | ? ? ? ? |]]; simpl in *; exact Hb.
  - destruct Hwtr as (_ & Hlh & Hvb).
    destruct (validity_bounds validity) as [[vmin vmax] |] eqn:Evb; [| contradiction].
    pose proof (size_from_validity_bounds validity (om_size m) vmin vmax Hwval Hszv Evb) as Hsz_bd.
    destruct (Hcov 0 ltac:(lia)) as [Hc0_lo _].
    destruct (Hcov (cnt - 1) ltac:(lia)) as [_ Hc1_hi].
    eexists; split; [reflexivity |].
    apply om_add_weak_multi_isotropic_sound with (M := M);
      [exact Hwf | apply vou_topify_wf; exact Hwv | apply vou_topify_isotropic
      | lia | lia | lia | | | exact Hg].
    + intros p [Hp1 | Hp2]; apply Hout; [left; lia | right; nia].
    + intros p Hp.
      destruct (Z_lt_ge_dec p o0) as [H1 | H1]; [left; apply Hout; left; exact H1 |].
      destruct (Z_le_gt_dec (o0 + cnt * size) p) as [H2 | H2]; [left; apply Hout; right; exact H2 |].
      right.
      set (j := (p - o0) / size).
      assert (Hj : 0 <= j < cnt)
        by (unfold j; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]).
      pose proof (proj2 (proj2 (Hall j Hj))) as Hvj.
      pose proof (Z.div_mod (p - o0) size ltac:(lia)) as Hdm.
      pose proof (Z.mod_pos_bound (p - o0) size ltac:(lia)) as Hmb.
      pose proof (gamma_v_implies_bits le size v (mem_read_slice M' (o0 + j * size))
                    ((p - o0) mod size) Hvj Hmb) as Hb.
      unfold mem_read_slice in Hb.
      replace (o0 + j * size + (p - o0) mod size) with p in Hb by (unfold j; lia).
      destruct v as [? [| | ? ? ? ? |]]; simpl in *; exact Hb.
Qed.

(** A reachable weak [m_add_indeterminate_binding] preserves the pre-state. *)
Lemma m_add_indeterminate_binding_weak_unchanged : forall env le st loc v cs,
  wf_model env st -> wf_loc loc -> wf_vou v ->
  gamma_model env le st cs ->
  LmapModel.m_is_reachable (LmapModel.m_add_indeterminate_binding env le false st loc v) = true ->
  gamma_model env le (LmapModel.m_add_indeterminate_binding env le false st loc v) cs.
Proof.
  intros env le [| | m] loc v cs Hw [Hwa _] Hv Hg Hr;
    unfold LmapModel.m_add_indeterminate_binding in *;
    destruct (vou_is_bottom v) eqn:Ebot; try discriminate; try exact I; try contradiction.
  destruct (LmapModel.addr_top_all (loc_addr loc)) eqn:Et; [exact I |].
  pose proof (LmapModel.loc_keys_ok _ Hwa) as Hk.
  pose proof (LmapModel.wf_mmap_sorted _ _ Hw) as Hs.
  destruct (loc_size loc) as [n |].
  - destruct (n <=? 0) eqn:En; [exact Hg |].
    unfold LmapModel.mm_write in *.
    destruct (LmapModel.write_nb env m (LmapModel.loc_keys (loc_addr loc))
                (LmapModel.upd_value env le (false && LmapModel.single_key (LmapModel.loc_keys (loc_addr loc))) v n));
      [| discriminate].
    intros b Hb. rewrite LmapModel.mm_update_keys_fod by (exact Hs || exact (proj1 Hk)).
    destruct (am_find b (LmapModel.loc_keys (loc_addr loc))) as [a |] eqn:Ek; [| exact (Hg b Hb)].
    refine (LmapModel.gamma_base_mono _ _ _ _ _ _ _ (Hg b Hb)).
    intros om E _ G. rewrite E. simpl.
    cbn [andb].
    destruct (LmapModel.upd_value env le false v n b a om) as [| om'] eqn:Eu.
    + exists om. split; [reflexivity | exact G].
    + exists om'. split; [reflexivity |].
      destruct (LmapModel.fod_wf _ _ _ _ Hw E) as [Hwo _].
      exact (om_update_weak_unchanged le false _ _ _ _ _ _ _ _ Hwo Hv (or_introl eq_refl) Eu G).
  - unfold LmapModel.mm_write in *.
    destruct (LmapModel.write_nb env m (LmapModel.loc_keys (loc_addr loc)) (LmapModel.upd_imprecise env v));
      [| discriminate].
    intros b Hb. rewrite LmapModel.mm_update_keys_fod by (exact Hs || exact (proj1 Hk)).
    destruct (am_find b (LmapModel.loc_keys (loc_addr loc))) as [a |] eqn:Ek; [| exact (Hg b Hb)].
    refine (LmapModel.gamma_base_mono _ _ _ _ _ _ _ (Hg b Hb)).
    intros om E _ G. rewrite E. simpl.
    destruct (LmapModel.upd_imprecise env v b a om) as [| om'] eqn:Eu.
    + exists om. split; [reflexivity | exact G].
    + exists om'. split; [reflexivity |].
      destruct (LmapModel.fod_wf _ _ _ _ Hw E) as [Hwo _].
      exact (LmapModel.om_update_imprecise_everywhere_unchanged le _ v om om' _ Hwo Hv Eu G).
Qed.

(** Guarded weak update for an arbitrary number [cnt >= 0] of consecutive
    [size]-bit blocks at [(b, o0 + j * size)]. *)
Theorem m_add_indeterminate_binding_multi_sound :
  forall env le st loc v cs cs' b o0 size cnt,
    wf_env env -> wf_model env st -> wf_loc loc -> wf_vou v ->
    loc_size loc = SValue size -> 0 < size -> 0 <= cnt ->
    gamma_model env le st cs ->
    LmapModel.cs_agree_except cs cs' b ->
    0 <= b -> cs_live cs b = true -> cs_live cs' b = true ->
    (forall j, 0 <= j < cnt ->
       gamma_loc loc b (o0 + j * size) /\
       valid_access (env_validity env b) (o0 + j * size) size /\
       gamma_v le size v (mem_read_slice (cs_mem cs' b) (o0 + j * size))) ->
    (forall p, (p < o0 \/ o0 + cnt * size <= p) -> cs_mem cs' b p = cs_mem cs b p) ->
    let st_raw := LmapModel.m_add_indeterminate_binding env le false st loc v in
    let st_res := if LmapModel.m_is_reachable st_raw then st_raw else st in
    gamma_model env le st_res cs'.
Proof.
  intros env le st loc v cs cs' b o0 size cnt He Hw Hwl Hv Hsz Hpos Hcnt Hg Hagr Hb Hl Hl' Hall Hout.
  simpl.
  destruct (Z.eq_dec cnt 0) as [-> | Hcnt_pos].
  - assert (Hg' : gamma_model env le st cs').
    { eapply LmapModel.gamma_model_ext; [| | exact Hg].
      - intro b'. destruct (Z.eq_dec b' b) as [-> | Hne]; [congruence | exact (proj1 (Hagr b' Hne))].
      - intros b' p. destruct (Z.eq_dec b' b) as [-> | Hne].
        + apply Hout. lia.
        + exact (proj2 (Hagr b' Hne) p). }
    destruct (LmapModel.m_is_reachable (LmapModel.m_add_indeterminate_binding env le false st loc v)) eqn:Er;
      [| exact Hg'].
    exact (m_add_indeterminate_binding_weak_unchanged env le st loc v cs' Hw Hwl Hv Hg' Er).
  - assert (Hgt : 0 < cnt) by lia.
    destruct (Hall 0 ltac:(lia)) as (Hgl0 & Hva0 & Hcw0).
    assert (Hnbot : vou_is_bottom v = false).
    { destruct (vou_is_bottom v) eqn:Eb; [| reflexivity].
      exfalso. exact (vou_is_bottom_empty v le size _ Hpos Eb Hcw0). }
    assert (Hraw : gamma_model env le (LmapModel.m_add_indeterminate_binding env le false st loc v) cs').
    { destruct Hwl as [Hwa _].
      unfold LmapModel.m_add_indeterminate_binding. rewrite Hnbot.
      destruct st as [| | m]; [contradiction | exact I |].
      destruct (LmapModel.addr_top_all (loc_addr loc)) eqn:Et; [exact I |].
      rewrite Hsz. replace (size <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hpos).
      pose proof (LmapModel.loc_keys_ok _ Hwa) as Hk.
      destruct (LmapModel.loc_keys_hit _ _ _ Hwa Hgl0 Et) as [iv [Ek Giv0]].
      destruct (LmapModel.keys_find_ok _ _ _ Hk Ek) as [_ Hwiv].
      pose proof (LmapModel.valid_access_not_invalid _ _ _ Hva0) as Hvi.
      apply (LmapModel.mm_write_sound _ env le m _ _ cs cs' b iv);
        try assumption; try exact (proj1 Hk).
      - intros om E G.
        destruct (LmapModel.fod_wf _ _ _ _ Hw E) as [Hwo Hz].
        unfold LmapModel.upd_value. cbn [andb].
        refine (om_update_multi_weak_sound le (env_validity env b) iv size v LmapModel.model_plevel
                  om (cs_mem cs b) (cs_mem cs' b) o0 cnt Hwo Hwiv
                  (LmapModel.wf_env_validity env b He Hb) Hv Hz Hpos Hgt G _ Hout).
        intros j Hj. destruct (Hall j Hj) as (Hglj & Hvaj & Hcwj).
        destruct (LmapModel.loc_keys_hit _ _ _ Hwa Hglj Et) as [iv' [Ek' Givj]].
        assert (Eiv : iv' = iv) by congruence. subst iv'.
        split; [exact Givj | split; [exact Hvaj | exact Hcwj]].
      - intros b' a om om' Hne Hb' Ek' E Eu G.
        destruct (LmapModel.fod_wf _ _ _ _ Hw E) as [Hwo _].
        unfold LmapModel.upd_value in Eu. cbn [andb] in Eu.
        exact (om_update_weak_unchanged le false _ _ _ _ _ _ _ _ Hwo Hv (or_introl eq_refl) Eu G). }
    pose proof (reach_of_gamma _ _ _ _ Hraw) as Er.
    cbv zeta; rewrite Er. exact Hraw.
Qed.

(** ========================================================================= *)
(** Section 3: [builtin_memcpy] and [builtin_memmove]                         *)
(** ========================================================================= *)

(** Core copy engine shared by [memcpy] and [memmove].
    Reads always come from the pre-state [src_state], so overlapping [memmove]
    transfers are handled identically and soundly. *)
Definition compute_memcpy (env : model_env) (le : bool) (max_bit_size : Z)
  (src dst : addr_bits) (size_bits : ival_in) (st : model)
  : model * zone * zone :=
  let src_state := st in
  let '(size_min, size_max) := min_max_size max_bit_size size_bits in
  let '(st1, sure1, over1) :=
    if 0 <? size_min then
      match LmapModel.m_copy_offsetmap env le src_state src size_min with
      | Bottom => (LmapModel.m_bottom, MemoryZone.z_bottom, MemoryZone.z_bottom)
      | Value om =>
          let st' := LmapModel.m_paste_offsetmap env le true st om dst size_min in
          if LmapModel.m_is_reachable st' then
            let dst_loc := LocationsSpec.loc_make dst (SValue size_min) in
            let dst_zone := LocationsSpec.loc_enumerate_valid_bits env AKWrite dst_loc in
            let exact := LocationsSpec.ab_cardinal_zero_or_one env dst in
            let sure := if exact then dst_zone else MemoryZone.z_bottom in
            (st', sure, dst_zone)
          else
            (st', MemoryZone.z_bottom, MemoryZone.z_bottom)
      end
    else (st, MemoryZone.z_bottom, MemoryZone.z_bottom) in
  if negb (LmapModel.m_is_reachable st1) || (size_max <=? size_min) then
    (st1, sure1, over1)
  else
    let src_tail := char_location src size_min size_max in
    let dst_tail := char_location dst size_min size_max in
    let over2 :=
      MemoryZone.z_join over1
        (LocationsSpec.loc_enumerate_valid_bits env AKWrite dst_tail) in
    let v := LmapModel.m_find_indeterminate env le false src_state src_tail in
    let st_tail := LmapModel.m_add_indeterminate_binding env le false st1 dst_tail v in
    let st2 := if LmapModel.m_is_reachable st_tail then st_tail else st1 in
    (st2, sure1, over2).

Definition builtin_memcpy (env : model_env) (le : bool) (max_bit_size : Z)
  (st : model) (dst_cval src_cval size_cval : addr_bytes) : mem_builtin_res :=
  let size_bytes :=
    match ab_project_ival size_cval with
    | Some iv => iv
    | None => LocationsSpec.ii_top
    end in
  let size_bits := ii_scale 8 size_bytes in
  let src_raw := LocationsSpec.ab_of_bytes src_cval in
  let dst_raw := LocationsSpec.ab_of_bytes dst_cval in
  let src := reduce_to_valid_loc env src_raw size_bits AKRead in
  let dst := reduce_to_valid_loc env dst_raw size_bits AKWrite in
  let '(st', sure, over) := compute_memcpy env le max_bit_size src dst size_bits st in
  let ret := if LmapModel.m_is_reachable st' then Some dst_cval else None in
  mk_mem_res ret st' sure over.

Definition builtin_memmove (env : model_env) (le : bool) (max_bit_size : Z)
  (st : model) (dst_cval src_cval size_cval : addr_bytes) : mem_builtin_res :=
  builtin_memcpy env le max_bit_size st dst_cval src_cval size_cval.

Lemma compute_memcpy_wf : forall env le max_bit_size src dst size_bits st,
  wf_model env st -> wf_addr src -> wf_addr dst ->
  let '(st', sure, over) := compute_memcpy env le max_bit_size src dst size_bits st in
  wf_model env st' /\ wf_zone sure /\ wf_zone over.
Proof.
  intros env le max_bit_size src dst size_bits st Hst Hsrc Hdst.
  unfold compute_memcpy.
  destruct (min_max_size max_bit_size size_bits) as [size_min size_max] eqn:Emm.
  assert (Hstep1 :
    let '(st1, sure1, over1) :=
      if 0 <? size_min then
        match LmapModel.m_copy_offsetmap env le st src size_min with
        | Bottom => (LmapModel.m_bottom, MemoryZone.z_bottom, MemoryZone.z_bottom)
        | Value om =>
            let st' := LmapModel.m_paste_offsetmap env le true st om dst size_min in
            if LmapModel.m_is_reachable st' then
              let dst_loc := LocationsSpec.loc_make dst (SValue size_min) in
              let dst_zone := LocationsSpec.loc_enumerate_valid_bits env AKWrite dst_loc in
              let exact := LocationsSpec.ab_cardinal_zero_or_one env dst in
              let sure := if exact then dst_zone else MemoryZone.z_bottom in
              (st', sure, dst_zone)
            else
              (st', MemoryZone.z_bottom, MemoryZone.z_bottom)
        end
      else (st, MemoryZone.z_bottom, MemoryZone.z_bottom) in
    wf_model env st1 /\ wf_zone sure1 /\ wf_zone over1).
  { destruct (0 <? size_min) eqn:Hpos.
    - apply Z.ltb_lt in Hpos.
      destruct (LmapModel.m_copy_offsetmap env le st src size_min) as [| om] eqn:Ecp.
      + split3; [apply LmapModel.m_bottom_wf | apply MemoryZone.z_bottom_wf | apply MemoryZone.z_bottom_wf].
      + destruct (LmapModel.m_copy_offsetmap_wf _ _ _ _ _ _ Hst Ecp) as [Hwom _].
        assert (Hw1 : wf_model env (LmapModel.m_paste_offsetmap env le true st om dst size_min))
          by (apply LmapModel.m_paste_offsetmap_wf; assumption).
        destruct_reach.
        * assert (Hzw : wf_zone (LocationsSpec.loc_enumerate_valid_bits env AKWrite
                                   (LocationsSpec.loc_make dst (SValue size_min)))).
          { apply LocationsSpec.loc_enumerate_valid_bits_wf.
            apply LocationsSpec.loc_make_wf; [exact Hdst | lia]. }
          split3; [exact Hw1 | destruct (LocationsSpec.ab_cardinal_zero_or_one env dst); [exact Hzw | apply MemoryZone.z_bottom_wf] | exact Hzw].
        * split3; [exact Hw1 | apply MemoryZone.z_bottom_wf | apply MemoryZone.z_bottom_wf].
    - split3; [exact Hst | apply MemoryZone.z_bottom_wf | apply MemoryZone.z_bottom_wf]. }
  set (r1 := if 0 <? size_min then _ else _) in *.
  destruct r1 as [[st1 sure1] over1].
  destruct Hstep1 as (Hw1 & Hs1 & Ho1).
  destruct (negb (LmapModel.m_is_reachable st1) || (size_max <=? size_min)); [auto |].
  assert (Hwt_src : wf_loc (char_location src size_min size_max)) by (apply char_location_wf; exact Hsrc).
  assert (Hwt_dst : wf_loc (char_location dst size_min size_max)) by (apply char_location_wf; exact Hdst).
  assert (Hwv : wf_vou (LmapModel.m_find_indeterminate env le false st (char_location src size_min size_max)))
    by (apply LmapModel.m_find_indeterminate_wf; assumption).
  assert (Hwtail : wf_model env (LmapModel.m_add_indeterminate_binding env le false st1
                                   (char_location dst size_min size_max)
                                   (LmapModel.m_find_indeterminate env le false st (char_location src size_min size_max))))
    by (apply LmapModel.m_add_indeterminate_binding_wf; assumption).
  split3.
  - destruct_reach; [exact Hwtail | exact Hw1].
  - exact Hs1.
  - apply MemoryZone.z_join_wf; [exact Ho1 |].
    apply LocationsSpec.loc_enumerate_valid_bits_wf. exact Hwt_dst.
Qed.

Theorem builtin_memcpy_wf : forall env le max_bit_size st dst src sz,
  wf_model env st -> wf_addr dst -> wf_addr src ->
  let r := builtin_memcpy env le max_bit_size st dst src sz in
  wf_model env (mbr_state r) /\
  (match mbr_ret r with Some a => wf_addr a | None => True end) /\
  wf_zone (mbr_sure_zone r) /\ wf_zone (mbr_over_zone r).
Proof.
  intros env le max_bit_size st dst src sz Hst Hdst Hsrc.
  unfold builtin_memcpy.
  set (size_bytes := match ab_project_ival sz with Some iv => iv | None => LocationsSpec.ii_top end).
  set (size_bits := ii_scale 8 size_bytes).
  assert (Hwsrc : wf_addr (reduce_to_valid_loc env (LocationsSpec.ab_of_bytes src) size_bits AKRead))
    by (apply reduce_to_valid_loc_wf, LocationsSpec.ab_of_bytes_wf; exact Hsrc).
  assert (Hwdst : wf_addr (reduce_to_valid_loc env (LocationsSpec.ab_of_bytes dst) size_bits AKWrite))
    by (apply reduce_to_valid_loc_wf, LocationsSpec.ab_of_bytes_wf; exact Hdst).
  pose proof (compute_memcpy_wf env le max_bit_size _ _ size_bits st Hst Hwsrc Hwdst) as Hc.
  destruct (compute_memcpy env le max_bit_size _ _ size_bits st) as [[st' sure] over].
  destruct Hc as (H1 & H2 & H3). simpl.
  refine (conj H1 (conj _ (conj H2 H3))).
  destruct (LmapModel.m_is_reachable st'); [exact Hdst | exact I].
Qed.

Theorem builtin_memmove_wf : forall env le max_bit_size st dst src sz,
  wf_model env st -> wf_addr dst -> wf_addr src ->
  let r := builtin_memmove env le max_bit_size st dst src sz in
  wf_model env (mbr_state r) /\
  (match mbr_ret r with Some a => wf_addr a | None => True end) /\
  wf_zone (mbr_sure_zone r) /\ wf_zone (mbr_over_zone r).
Proof. exact builtin_memcpy_wf. Qed.

(** Soundness of [compute_memcpy] for any concrete [n_bytes >= 0]
    (covering [n = 0], exact [n > 0], overlapping [bs = bd], and imprecise [n]). *)
Lemma compute_memcpy_sound : forall env le max_bit_size src dst size_bits st cs bs os bd od n_bytes,
  wf_env env -> wf_model env st -> wf_addr src -> wf_addr dst -> wf_ival_in size_bits ->
  gamma_model env le st cs ->
  0 <= n_bytes -> 8 * n_bytes <= max_bit_size ->
  max_bit_size mod 8 = 0 ->
  (forall z, gamma_ival_in size_bits z -> z mod 8 = 0) ->
  gamma_ival_in size_bits (8 * n_bytes) ->
  (0 < n_bytes ->
     gamma_addr src bs os /\ cs_live cs bs = true /\ valid_access (env_validity env bs) os (8 * n_bytes) /\
     gamma_addr dst bd od /\ cs_live cs bd = true /\ valid_access (env_validity env bd) od (8 * n_bytes)) ->
  let '(st', sure, over) := compute_memcpy env le max_bit_size src dst size_bits st in
  gamma_model env le st' (cs_memcpy_bits cs bs os bd od (8 * n_bytes)).
Proof.
  intros env le max_bit_size src dst size_bits st cs bs os bd od n_bytes
    He Hst Hsrc Hdst Hwsz Hg Hn0 Hnmax Hmax8 Hsz8 Hgn Hacc.
  unfold compute_memcpy.
  pose proof (min_max_size_bounds max_bit_size size_bits) as Hmbd.
  pose proof (min_max_size_sound max_bit_size size_bits (8 * n_bytes) ltac:(lia) Hgn) as Hmsnd.
  pose proof (min_max_size_mod8 max_bit_size size_bits Hwsz Hmax8 Hsz8) as Hm8.
  destruct (min_max_size max_bit_size size_bits) as [size_min size_max] eqn:Emm.
  destruct Hmbd as [Hmn0 Hmnmx].
  destruct Hmsnd as [Hmn_le Hmx_ge].
  destruct Hm8 as [Hmn8 Hmx8].
  set (cs1 := cs_memcpy_bits cs bs os bd od size_min).
  set (cs_fin := cs_memcpy_bits cs bs os bd od (8 * n_bytes)).
  assert (Hstep1 :
    let '(st1, sure1, over1) :=
      if 0 <? size_min then
        match LmapModel.m_copy_offsetmap env le st src size_min with
        | Bottom => (LmapModel.m_bottom, MemoryZone.z_bottom, MemoryZone.z_bottom)
        | Value om =>
            let st' := LmapModel.m_paste_offsetmap env le true st om dst size_min in
            if LmapModel.m_is_reachable st' then
              let dst_loc := LocationsSpec.loc_make dst (SValue size_min) in
              let dst_zone := LocationsSpec.loc_enumerate_valid_bits env AKWrite dst_loc in
              let exact := LocationsSpec.ab_cardinal_zero_or_one env dst in
              let sure := if exact then dst_zone else MemoryZone.z_bottom in
              (st', sure, dst_zone)
            else
              (st', MemoryZone.z_bottom, MemoryZone.z_bottom)
        end
      else (st, MemoryZone.z_bottom, MemoryZone.z_bottom) in
    wf_model env st1 /\ gamma_model env le st1 cs1).
  { destruct (0 <? size_min) eqn:Hpos.
    - apply Z.ltb_lt in Hpos.
      assert (Hnpos : 0 < n_bytes) by lia.
      destruct (Hacc Hnpos) as (Hgs & Hls & Hvs & Hgd & Hld & Hvd).
      assert (Hvs1 : valid_access (env_validity env bs) os size_min)
        by (eapply valid_access_shrink; [exact Hvs | exact Hpos | exact Hmn_le]).
      assert (Hvd1 : valid_access (env_validity env bd) od size_min)
        by (eapply valid_access_shrink; [exact Hvd | exact Hpos | exact Hmn_le]).
      destruct (LmapModel.m_memcpy_sound env le true st src dst size_min cs bs os bd od
                  He Hst Hsrc Hdst Hg Hgs Hls Hvs1 Hgd Hld Hvd1) as [om [Ecp Hgp]].
      rewrite Ecp.
      destruct (LmapModel.m_copy_offsetmap_wf _ _ _ _ _ _ Hst Ecp) as [Hwom _].
      assert (Hw1 : wf_model env (LmapModel.m_paste_offsetmap env le true st om dst size_min))
        by (apply LmapModel.m_paste_offsetmap_wf; assumption).
      assert (Hgp1 : gamma_model env le (LmapModel.m_paste_offsetmap env le true st om dst size_min) cs1).
      { unfold cs1, cs_memcpy_bits.
        replace (size_min <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hpos).
        exact Hgp. }
      pose proof (reach_of_gamma _ _ _ _ Hgp1) as Er.
      cbv zeta; rewrite Er. split; assumption.
    - apply Z.ltb_ge in Hpos.
      assert (Hmn_z : size_min = 0) by lia.
      unfold cs1, cs_memcpy_bits. rewrite Hmn_z. simpl. split; assumption. }
  set (r1 := if 0 <? size_min then _ else _) in *.
  destruct r1 as [[st1 sure1] over1].
  destruct Hstep1 as [Hw1 Hg1].
  pose proof (reach_of_gamma _ _ _ _ Hg1) as Er1.
  cbv zeta; rewrite Er1. cbn [negb orb].
  destruct (size_max <=? size_min) eqn:Eeq.
  - apply Z.leb_le in Eeq.
    assert (Heqn : 8 * n_bytes = size_min) by lia.
    unfold cs_fin. rewrite Heqn. exact Hg1.
  - apply Z.leb_gt in Eeq.
    set (cnt := (8 * n_bytes - size_min) / 8).
    assert (Hcnt_eq : 8 * n_bytes = size_min + cnt * 8).
    { unfold cnt.
      assert (Hdm : (8 * n_bytes - size_min) mod 8 = 0).
      { rewrite Zminus_mod, Hmn8, Z.sub_0_r, Z.mul_comm, Z.mod_mul, Z.mod_0_l by lia. reflexivity. }
      pose proof (Z.div_mod (8 * n_bytes - size_min) 8 ltac:(lia)) as Hd.
      rewrite Hdm in Hd. lia. }
    assert (Hcnt_nn : 0 <= cnt) by lia.
    destruct (Z.eq_dec cnt 0) as [Hcnt0 | Hcnt_pos].
    + assert (Heq_cs : cs_fin = cs1) by (unfold cs_fin, cs1; rewrite Hcnt_eq, Hcnt0; f_equal; lia).
      rewrite Heq_cs.
      destruct_reach_eqn Ert; [| exact Hg1].
      apply m_add_indeterminate_binding_weak_unchanged.
      all: first [exact Hw1 | exact Hg1 | exact Ert | (apply char_location_wf; exact Hdst)
                 | (apply LmapModel.m_find_indeterminate_wf; exact Hst)].
    + assert (Hnpos : 0 < n_bytes) by lia.
      destruct (Hacc Hnpos) as (Hgs & Hls & Hvs & Hgd & Hld & Hvd).
      pose proof (LocationsSpec.gamma_addr_nonneg _ _ _ Hsrc Hgs) as Hbs0.
      pose proof (LocationsSpec.gamma_addr_nonneg _ _ _ Hdst Hgd) as Hbd0.
      set (v_tail := LmapModel.m_find_indeterminate env le false st (char_location src size_min size_max)).
      assert (Hwv : wf_vou v_tail)
        by (unfold v_tail; apply LmapModel.m_find_indeterminate_wf; exact Hst).
      assert (Hagr : LmapModel.cs_agree_except cs1 cs_fin bd).
      { intros b' Hne. unfold cs1, cs_fin, cs_memcpy_bits.
        destruct (size_min <=? 0), (8 * n_bytes <=? 0);
          split; try reflexivity; intro p;
          unfold cs_write, cs_set_mem; simpl;
          destruct (Z.eqb_spec b' bd); try contradiction; reflexivity. }
      assert (Hl1 : cs_live cs1 bd = true)
        by (unfold cs1, cs_memcpy_bits; destruct (size_min <=? 0); exact Hld).
      assert (Hl2 : cs_live cs_fin bd = true)
        by (unfold cs_fin, cs_memcpy_bits; destruct (8 * n_bytes <=? 0); exact Hld).
      assert (Hall : forall j, 0 <= j < cnt ->
        gamma_loc (char_location dst size_min size_max) bd (od + size_min + j * 8) /\
        valid_access (env_validity env bd) (od + size_min + j * 8) 8 /\
        gamma_v le 8 v_tail (mem_read_slice (cs_mem cs_fin bd) (od + size_min + j * 8))).
      { intros j Hj.
        assert (Hd_mod : (size_min + j * 8) mod 8 = 0).
        { rewrite Z.add_mod, Hmn8, Z.mod_mul, Z.add_0_r, Z.mod_0_l by lia. reflexivity. }
        assert (Hvs_j : valid_access (env_validity env bs) (os + (size_min + j * 8)) 8).
        { destruct Hvs as [_ Hvb]. split; [lia |].
          destruct (validity_bounds (env_validity env bs)) as [[vmin vmax] |]; [| contradiction]. lia. }
        assert (Hvd_j : valid_access (env_validity env bd) (od + (size_min + j * 8)) 8).
        { destruct Hvd as [_ Hvb]. split; [lia |].
          destruct (validity_bounds (env_validity env bd)) as [[vmin vmax] |]; [| contradiction]. lia. }
        replace (od + size_min + j * 8) with (od + (size_min + j * 8)) by lia.
        split; [| split].
        - apply char_location_sound; [exact Hdst | exact Hgd | lia | lia | exact Hd_mod].
        - exact Hvd_j.
        - assert (Hread_eq : cword_eq_on 8
                     (cs_read cs bs (os + (size_min + j * 8)))
                     (mem_read_slice (cs_mem cs_fin bd) (od + (size_min + j * 8)))).
          { intros k Hk. unfold cs_read, cs_fin, cs_memcpy_bits.
            replace (8 * n_bytes <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
            unfold cs_write, cs_set_mem, mem_write_slice, mem_read_slice. cbn [cs_mem cs_read].
            rewrite Z.eqb_refl.
            replace ((od <=? od + (size_min + j * 8) + k) && (od + (size_min + j * 8) + k <? od + 8 * n_bytes))
              with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
            unfold cs_read, mem_read_slice. f_equal. lia. }
          eapply gamma_v_eq_on; [exact Hread_eq |].
          unfold v_tail.
          apply (LmapModel.m_find_indeterminate_sound_false env le st (char_location src size_min size_max)
                   cs bs (os + (size_min + j * 8)) 8 He Hst (char_location_wf _ _ _ Hsrc) Hg);
            [| exact Hbs0 | exact Hls | reflexivity | exact Hvs_j].
          apply char_location_sound; [exact Hsrc | exact Hgs | lia | lia | exact Hd_mod]. }
      assert (Hout : forall p, (p < od + size_min \/ od + size_min + cnt * 8 <= p) ->
        cs_mem cs_fin bd p = cs_mem cs1 bd p).
      { intros p Hp. unfold cs_fin, cs1, cs_memcpy_bits.
        replace (8 * n_bytes <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
        destruct (Z.leb_spec size_min 0) as [Hle0 | Hgt0].
        - assert (Hmn0' : size_min = 0) by lia. rewrite Hmn0' in Hp.
          unfold cs_write, cs_set_mem, mem_write_slice. cbn [cs_mem]. rewrite Z.eqb_refl.
          replace ((od <=? p) && (p <? od + 8 * n_bytes)) with false; [reflexivity |].
          symmetry. apply andb_false_iff.
          destruct Hp as [H1 | H2]; [left; apply Z.leb_gt; lia | right; apply Z.ltb_ge; lia].
        - unfold cs_write, cs_set_mem, mem_write_slice. cbn [cs_mem]. rewrite Z.eqb_refl.
          destruct Hp as [H1 | H2].
          + destruct (Z.leb_spec od p) as [Hge | Hlt]; cbn [andb]; [| reflexivity].
            replace (p <? od + 8 * n_bytes) with true by (symmetry; apply Z.ltb_lt; lia).
            replace (p <? od + size_min) with true by (symmetry; apply Z.ltb_lt; lia).
            reflexivity.
          + replace (p <? od + 8 * n_bytes) with false by (symmetry; apply Z.ltb_ge; lia).
            replace (p <? od + size_min) with false by (symmetry; apply Z.ltb_ge; lia).
            rewrite !andb_false_r. reflexivity. }
      pose proof (m_add_indeterminate_binding_multi_sound env le st1
                    (char_location dst size_min size_max) v_tail cs1 cs_fin bd (od + size_min) 8 cnt
                    He Hw1 (char_location_wf _ _ _ Hdst) Hwv eq_refl ltac:(lia) Hcnt_nn Hg1
                    Hagr Hbd0 Hl1 Hl2 Hall Hout) as Hres.
      cbv zeta in Hres |- *. exact Hres.
Qed.

(** Main end-to-end soundness theorem for [builtin_memcpy]. *)
Theorem builtin_memcpy_sound :
  forall env le max_bit_size st dst_cval src_cval size_cval cs bs obs bd obd n_bytes,
    wf_env env -> wf_model env st ->
    wf_addr dst_cval -> wf_addr src_cval -> wf_addr size_cval ->
    gamma_model env le st cs ->
    gamma_addr dst_cval bd obd ->
    gamma_addr src_cval bs obs ->
    gamma_addr size_cval base_null n_bytes ->
    0 <= n_bytes -> 8 * n_bytes <= max_bit_size -> max_bit_size mod 8 = 0 ->
    (0 < n_bytes ->
       cs_live cs bs = true /\ valid_access (env_validity env bs) (8 * obs) (8 * n_bytes) /\
       cs_live cs bd = true /\ valid_access (env_validity env bd) (8 * obd) (8 * n_bytes) /\
       bi_read_only (env bd) = false) ->
    let r := builtin_memcpy env le max_bit_size st dst_cval src_cval size_cval in
    gamma_model env le (mbr_state r) (cs_memcpy_bits cs bs (8 * obs) bd (8 * obd) (8 * n_bytes)) /\
    exists ret_a, mbr_ret r = Some ret_a /\ gamma_addr ret_a bd obd.
Proof.
  intros env le max_bit_size st dst_cval src_cval size_cval cs bs obs bd obd n_bytes
    He Hst Hdst Hsrc Hsz Hg Hgd Hgs Hgn Hn0 Hnmax Hmax8 Hacc.
  unfold builtin_memcpy.
  set (size_bytes := match ab_project_ival size_cval with Some iv => iv | None => LocationsSpec.ii_top end).
  assert (Hwsb : wf_ival_in size_bytes).
  { unfold size_bytes. destruct (ab_project_ival size_cval) as [iv |] eqn:Ep.
    - eapply ab_project_ival_wf; eassumption.
    - exact LocationsSpec.ii_top_wf. }
  assert (Hgsb : gamma_ival_in size_bytes n_bytes).
  { unfold size_bytes. destruct (ab_project_ival size_cval) as [iv |] eqn:Ep.
    - eapply ab_project_ival_sound; eassumption.
    - apply LocationsSpec.ii_top_gamma. }
  set (size_bits := ii_scale 8 size_bytes).
  assert (Hwbits : wf_ival_in size_bits) by (apply ii_scale_wf; exact Hwsb).
  assert (Hgbits : gamma_ival_in size_bits (8 * n_bytes)) by (apply ii_scale_sound; assumption).
  assert (Hbits8 : forall z, gamma_ival_in size_bits z -> z mod 8 = 0).
  { intros z Hz. exact (ii_scale8_mod8 size_bytes z Hwsb Hz). }

  set (src_raw := LocationsSpec.ab_of_bytes src_cval).
  set (dst_raw := LocationsSpec.ab_of_bytes dst_cval).
  assert (Hwsrc_r : wf_addr src_raw) by (apply LocationsSpec.ab_of_bytes_wf; exact Hsrc).
  assert (Hwdst_r : wf_addr dst_raw) by (apply LocationsSpec.ab_of_bytes_wf; exact Hdst).
  assert (Hwsrc : wf_addr (reduce_to_valid_loc env src_raw size_bits AKRead))
    by (apply reduce_to_valid_loc_wf; exact Hwsrc_r).
  assert (Hwdst : wf_addr (reduce_to_valid_loc env dst_raw size_bits AKWrite))
    by (apply reduce_to_valid_loc_wf; exact Hwdst_r).
  pose proof (compute_memcpy_sound env le max_bit_size
                (reduce_to_valid_loc env src_raw size_bits AKRead)
                (reduce_to_valid_loc env dst_raw size_bits AKWrite)
                size_bits st cs bs (8 * obs) bd (8 * obd) n_bytes
                He Hst Hwsrc Hwdst Hwbits Hg Hn0 Hnmax Hmax8 Hbits8 Hgbits) as Hcm.
  assert (Hacc' : 0 < n_bytes ->
    gamma_addr (reduce_to_valid_loc env src_raw size_bits AKRead) bs (8 * obs) /\
    cs_live cs bs = true /\ valid_access (env_validity env bs) (8 * obs) (8 * n_bytes) /\
    gamma_addr (reduce_to_valid_loc env dst_raw size_bits AKWrite) bd (8 * obd) /\
    cs_live cs bd = true /\ valid_access (env_validity env bd) (8 * obd) (8 * n_bytes)).
  { intro Hpos. destruct (Hacc Hpos) as (Hls & Hvs & Hld & Hvd & Hro).
    split; [| split; [exact Hls | split; [exact Hvs | split; [| split; [exact Hld | exact Hvd]]]]].
    - apply reduce_to_valid_loc_sound with (n := 8 * n_bytes); try assumption.
      + first [apply (proj1 (LocationsSpec.ab_of_bytes_iff _ _ _ Hsrc)); exact Hgs | apply (proj1 (LocationsSpec.ab_of_bytes_iff _ _ _ Hdst)); exact Hgd].
      + rewrite Z.mul_comm; apply Z.mod_mul; lia.
      + left; reflexivity.
    - apply reduce_to_valid_loc_sound with (n := 8 * n_bytes); try assumption.
      + first [apply (proj1 (LocationsSpec.ab_of_bytes_iff _ _ _ Hsrc)); exact Hgs | apply (proj1 (LocationsSpec.ab_of_bytes_iff _ _ _ Hdst)); exact Hgd].
      + rewrite Z.mul_comm; apply Z.mod_mul; lia.
      + right; split; [reflexivity | exact Hro]. }
  specialize (Hcm Hacc').
  destruct (compute_memcpy env le max_bit_size _ _ size_bits st) as [[st' sure] over].
  simpl. split; [exact Hcm |].
  pose proof (reach_of_gamma _ _ _ _ Hcm) as Er.
  cbv zeta; rewrite Er. exists dst_cval. split; [reflexivity | exact Hgd].
Qed.

(** Overlapping [memmove] soundness (including [bs = bd] with arbitrary
    overlapping offsets [obs] and [obd]). *)
Theorem builtin_memmove_sound :
  forall env le max_bit_size st dst_cval src_cval size_cval cs b obs obd n_bytes,
    wf_env env -> wf_model env st ->
    wf_addr dst_cval -> wf_addr src_cval -> wf_addr size_cval ->
    gamma_model env le st cs ->
    gamma_addr dst_cval b obd ->
    gamma_addr src_cval b obs ->
    gamma_addr size_cval base_null n_bytes ->
    0 <= n_bytes -> 8 * n_bytes <= max_bit_size -> max_bit_size mod 8 = 0 ->
    (0 < n_bytes ->
       cs_live cs b = true /\
       valid_access (env_validity env b) (8 * obs) (8 * n_bytes) /\
       valid_access (env_validity env b) (8 * obd) (8 * n_bytes) /\
       bi_read_only (env b) = false) ->
    let r := builtin_memmove env le max_bit_size st dst_cval src_cval size_cval in
    gamma_model env le (mbr_state r) (cs_memcpy_bits cs b (8 * obs) b (8 * obd) (8 * n_bytes)) /\
    exists ret_a, mbr_ret r = Some ret_a /\ gamma_addr ret_a b obd.
Proof.
  intros env le max_bit_size st dst_cval src_cval size_cval cs b obs obd n_bytes
    He Hst Hdst Hsrc Hsz Hg Hgd Hgs Hgn Hn0 Hnmax Hmax8 Hacc.
  eapply builtin_memcpy_sound; try eassumption.
  intro Hpos. destruct (Hacc Hpos) as (Hl & Hvs & Hvd & Hro). exact (conj Hl (conj Hvs (conj Hl (conj Hvd Hro)))).
Qed.

(** Special case: [n_bytes = 0] leaves state unchanged and returns [dst]. *)
Theorem builtin_memcpy_sound_zero :
  forall env le max_bit_size st dst_cval src_cval cs bd obd,
    wf_env env -> wf_model env st -> wf_addr dst_cval -> wf_addr src_cval ->
    gamma_model env le st cs ->
    gamma_addr dst_cval bd obd ->
    0 <= max_bit_size -> max_bit_size mod 8 = 0 ->
    let r := builtin_memcpy env le max_bit_size st dst_cval src_cval ab_singleton_zero in
    mbr_state r = st /\ mbr_ret r = Some dst_cval /\ gamma_model env le (mbr_state r) cs.
Proof.
  intros env le max_bit_size st dst_cval src_cval cs bd obd He Hst Hdst Hsrc Hg Hgd Hmax0 Hmax8.
  unfold builtin_memcpy, ab_singleton_zero, ab_inject_ival, ii_zero.
  cbn [ab_project_ival LocationsSpec.ab_inject ival_in_singleton].
  rewrite Z.eqb_refl.
  unfold compute_memcpy. simpl.
  pose proof (reach_of_gamma _ _ _ _ Hg) as Er.
  cbv zeta; rewrite Er. simpl. rewrite ?Er. split3; [reflexivity | reflexivity | exact Hg].
Qed.

(** Over-approximation zone soundness for [builtin_memcpy]. *)
Theorem builtin_memcpy_over_zone_sound :
  forall env le max_bit_size st dst_cval src_cval size_cval cs bs obs bd obd n_bytes p,
    wf_env env -> wf_model env st ->
    wf_addr dst_cval -> wf_addr src_cval -> wf_addr size_cval ->
    gamma_model env le st cs ->
    gamma_addr dst_cval bd obd ->
    gamma_addr src_cval bs obs ->
    gamma_addr size_cval base_null n_bytes ->
    0 < n_bytes -> 8 * n_bytes <= max_bit_size -> max_bit_size mod 8 = 0 ->
    cs_live cs bs = true -> valid_access (env_validity env bs) (8 * obs) (8 * n_bytes) ->
    cs_live cs bd = true -> valid_access (env_validity env bd) (8 * obd) (8 * n_bytes) ->
    bi_read_only (env bd) = false ->
    8 * obd <= p < 8 * obd + 8 * n_bytes ->
    gamma_zone (mbr_over_zone (builtin_memcpy env le max_bit_size st dst_cval src_cval size_cval)) bd p.
Proof.
  intros env le max_bit_size st dst_cval src_cval size_cval cs bs obs bd obd n_bytes p
    He Hst Hdst Hsrc Hsz Hg Hgd Hgs Hgn Hnpos Hnmax Hmax8 Hls Hvs Hld Hvd Hro Hp.
  unfold builtin_memcpy.
  set (size_bytes := match ab_project_ival size_cval with Some iv => iv | None => LocationsSpec.ii_top end).
  assert (Hwsb : wf_ival_in size_bytes).
  { unfold size_bytes. destruct (ab_project_ival size_cval) as [iv |] eqn:Ep;
      [eapply ab_project_ival_wf; eassumption | exact LocationsSpec.ii_top_wf]. }
  assert (Hgsb : gamma_ival_in size_bytes n_bytes).
  { unfold size_bytes. destruct (ab_project_ival size_cval) as [iv |] eqn:Ep;
      [eapply ab_project_ival_sound; eassumption | apply LocationsSpec.ii_top_gamma]. }
  set (size_bits := ii_scale 8 size_bytes).
  assert (Hwbits : wf_ival_in size_bits) by (apply ii_scale_wf; exact Hwsb).
  assert (Hgbits : gamma_ival_in size_bits (8 * n_bytes)) by (apply ii_scale_sound; assumption).
  assert (Hbits8 : forall z, gamma_ival_in size_bits z -> z mod 8 = 0).
  { intros z Hz. exact (ii_scale8_mod8 size_bytes z Hwsb Hz). }

  set (src := reduce_to_valid_loc env (LocationsSpec.ab_of_bytes src_cval) size_bits AKRead).
  set (dst := reduce_to_valid_loc env (LocationsSpec.ab_of_bytes dst_cval) size_bits AKWrite).
  assert (Hwsrc : wf_addr src) by (apply reduce_to_valid_loc_wf, LocationsSpec.ab_of_bytes_wf; exact Hsrc).
  assert (Hwdst : wf_addr dst) by (apply reduce_to_valid_loc_wf, LocationsSpec.ab_of_bytes_wf; exact Hdst).
  assert (Hgs' : gamma_addr src bs (8 * obs)).
  { apply reduce_to_valid_loc_sound with (n := 8 * n_bytes); try assumption;
      [apply LocationsSpec.ab_of_bytes_wf; exact Hsrc
      | first [apply (proj1 (LocationsSpec.ab_of_bytes_iff _ _ _ Hsrc)); exact Hgs | apply (proj1 (LocationsSpec.ab_of_bytes_iff _ _ _ Hdst)); exact Hgd]
      | rewrite Z.mul_comm; apply Z.mod_mul; lia
      | left; reflexivity]. }
  assert (Hgd' : gamma_addr dst bd (8 * obd)).
  { apply reduce_to_valid_loc_sound with (n := 8 * n_bytes); try assumption;
      [apply LocationsSpec.ab_of_bytes_wf; exact Hdst
      | first [apply (proj1 (LocationsSpec.ab_of_bytes_iff _ _ _ Hsrc)); exact Hgs | apply (proj1 (LocationsSpec.ab_of_bytes_iff _ _ _ Hdst)); exact Hgd]
      | rewrite Z.mul_comm; apply Z.mod_mul; lia
      | right; split; [reflexivity | exact Hro]]. }
  unfold compute_memcpy.
  pose proof (min_max_size_bounds max_bit_size size_bits) as Hmbd.
  pose proof (min_max_size_sound max_bit_size size_bits (8 * n_bytes) ltac:(lia) Hgbits) as Hmsnd.
  pose proof (min_max_size_mod8 max_bit_size size_bits Hwbits Hmax8 Hbits8) as Hm8.
  destruct (min_max_size max_bit_size size_bits) as [size_min size_max] eqn:Emm.
  destruct Hmbd as [Hmn0 Hmnmx]. destruct Hmsnd as [Hmn_le Hmx_ge]. destruct Hm8 as [Hmn8 Hmx8].
  assert (Hz1 :
    let '(st1, sure1, over1) :=
      if 0 <? size_min then
        match LmapModel.m_copy_offsetmap env le st src size_min with
        | Bottom => (LmapModel.m_bottom, MemoryZone.z_bottom, MemoryZone.z_bottom)
        | Value om =>
            let st' := LmapModel.m_paste_offsetmap env le true st om dst size_min in
            if LmapModel.m_is_reachable st' then
              let dst_loc := LocationsSpec.loc_make dst (SValue size_min) in
              let dst_zone := LocationsSpec.loc_enumerate_valid_bits env AKWrite dst_loc in
              let exact := LocationsSpec.ab_cardinal_zero_or_one env dst in
              let sure := if exact then dst_zone else MemoryZone.z_bottom in
              (st', sure, dst_zone)
            else
              (st', MemoryZone.z_bottom, MemoryZone.z_bottom)
        end
      else (st, MemoryZone.z_bottom, MemoryZone.z_bottom) in
    LmapModel.m_is_reachable st1 = true /\
    wf_zone over1 /\
    (p < 8 * obd + size_min -> gamma_zone over1 bd p)).
  { destruct (0 <? size_min) eqn:Hpos.
    - apply Z.ltb_lt in Hpos.
      assert (Hvs1 : valid_access (env_validity env bs) (8 * obs) size_min)
        by (eapply valid_access_shrink; [exact Hvs | exact Hpos | exact Hmn_le]).
      assert (Hvd1 : valid_access (env_validity env bd) (8 * obd) size_min)
        by (eapply valid_access_shrink; [exact Hvd | exact Hpos | exact Hmn_le]).
      destruct (LmapModel.m_memcpy_sound env le true st src dst size_min cs bs (8 * obs) bd (8 * obd)
                  He Hst Hwsrc Hwdst Hg Hgs' Hls Hvs1 Hgd' Hld Hvd1) as [om [Ecp Hgp]].
      rewrite Ecp.
      pose proof (reach_of_gamma _ _ _ _ Hgp) as Er. cbv zeta; rewrite Er.
      split; [exact Er |].
      split.
      + apply LocationsSpec.loc_enumerate_valid_bits_wf. apply LocationsSpec.loc_make_wf; [exact Hwdst | lia].
      + intro Hplt. replace p with (8 * obd + (p - 8 * obd)) by lia.
        apply LocationsSpec.loc_enumerate_valid_bits_sound;
          [apply LocationsSpec.loc_make_wf; [exact Hwdst | lia] | exact Hgd' | | cbn [LocationsSpec.loc_make loc_size]; lia].
        cbn [char_location LocationsSpec.loc_make LocationsSpec.proj_size loc_size].
        apply LocationsSpec.valid_access_possibly_valid; [exact Hvd1 | right; auto].
    - apply Z.ltb_ge in Hpos.
      split; [exact (reach_of_gamma _ _ _ _ Hg) |].
      split; [apply MemoryZone.z_bottom_wf | lia]. }
  set (r1 := if 0 <? size_min then _ else _) in *.
  destruct r1 as [[st1 sure1] over1].
  destruct Hz1 as (Er1 & Hwo1 & Hcov1).
  cbv zeta; rewrite Er1. cbn [negb orb].
  destruct (size_max <=? size_min) eqn:Eeq.
  - apply Z.leb_le in Eeq. simpl. apply Hcov1. lia.
  - apply Z.leb_gt in Eeq. simpl.
    apply MemoryZone.z_join_sound;
      [exact Hwo1 | apply LocationsSpec.loc_enumerate_valid_bits_wf; apply char_location_wf; exact Hwdst |].
    destruct (Z_lt_ge_dec p (8 * obd + size_min)) as [Hlt | Hge]; [left; apply Hcov1; exact Hlt |].
    right.
    set (j := (p - 8 * obd - size_min) / 8).
    set (delta := size_min + j * 8).
    assert (Hd_mod : delta mod 8 = 0).
    { unfold delta. rewrite Z.add_mod, Hmn8, Z.mod_mul, Z.add_0_r, Z.mod_0_l by lia. reflexivity. }
    pose proof (Z.div_mod (p - 8 * obd - size_min) 8 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (p - 8 * obd - size_min) 8 ltac:(lia)) as Hmb.
    assert (Hj_nn : 0 <= j) by (unfold j; apply Z.div_pos; lia).
    assert (Hd_hi : delta + 8 <= size_max).
    { unfold delta, j.
      assert (Hle : (p - 8 * obd - size_min) / 8 <= (8 * n_bytes - size_min - 1) / 8)
        by (apply Z.div_le_mono; lia).
      assert (Hdm2 : (8 * n_bytes - size_min) mod 8 = 0).
      { rewrite Zminus_mod, Hmn8, Z.sub_0_r, Z.mul_comm, Z.mod_mul, Z.mod_0_l by lia. reflexivity. }
      pose proof (Z.div_mod (8 * n_bytes - size_min) 8 ltac:(lia)) as Hd2.
      rewrite Hdm2 in Hd2.
      assert (Hlt2 : (p - 8 * obd - size_min) / 8 < (8 * n_bytes - size_min) / 8)
        by (apply Z.div_lt_upper_bound; lia).
      lia. }
    replace p with ((8 * obd + delta) + (p - 8 * obd - size_min) mod 8) by (unfold delta, j; lia).
    apply LocationsSpec.loc_enumerate_valid_bits_sound;
      [apply char_location_wf; exact Hwdst
      | apply char_location_sound; [exact Hwdst | exact Hgd' | unfold delta; lia | exact Hd_hi | exact Hd_mod]
      | | simpl; exact Hmb].
    cbn [char_location LocationsSpec.loc_make LocationsSpec.proj_size loc_size].
    apply LocationsSpec.valid_access_possibly_valid; [| right; auto].
    destruct Hvd as [_ Hvb]. unfold env_validity in Hvb. split; [lia |].
    destruct (validity_bounds (bi_validity (env bd))) as [[vmin vmax] |]; [| contradiction].
    assert (Hd_n : delta + 8 <= 8 * n_bytes).
    { unfold delta, j.
      assert (Hdm2 : (8 * n_bytes - size_min) mod 8 = 0).
      { rewrite Zminus_mod, Hmn8, Z.sub_0_r, Z.mul_comm, Z.mod_mul, Z.mod_0_l by lia. reflexivity. }
      pose proof (Z.div_mod (8 * n_bytes - size_min) 8 ltac:(lia)) as Hd2.
      rewrite Hdm2 in Hd2.
      assert (Hlt2 : (p - 8 * obd - size_min) / 8 < (8 * n_bytes - size_min) / 8)
        by (apply Z.div_lt_upper_bound; lia).
      lia. }
    unfold delta in *; lia.
Qed.

(** ========================================================================= *)
(** Section 4: [builtin_memset] (endian-safe, reachable-guarded, weak-guarded)*)
(** ========================================================================= *)

(** Endian-safe [(unsigned char)c] fill byte abstraction.
    FIXES upstream [builtins_memory.ml:544-549] which used
    [extract_bits ~start:0 ~stop:7 ~size:32], reading the MSB on big-endian. *)
Definition memset_byte_val (c_val : addr_bytes) : v_or_uninit :=
  match ab_project_ival c_val with
  | Some iv => vou_of_ival (ii_cast_int 8 false iv)
  | None => LmapModel.vou_make_initialized vou_top
  end.

Lemma memset_byte_val_wf : forall c_val,
  wf_addr c_val -> wf_vou (memset_byte_val c_val).
Proof.
  intros c_val Hwf. unfold memset_byte_val.
  destruct (ab_project_ival c_val) as [iv |] eqn:Ep.
  - apply vou_of_ival_wf, ii_cast_int_wf. eapply ab_project_ival_wf; eassumption.
  - apply LmapModel.vou_make_initialized_wf. exact vou_top_wf.
Qed.

Lemma memset_byte_val_sound : forall le c_val c,
  wf_addr c_val ->
  gamma_addr c_val base_null c ->
  gamma_v le 8 (memset_byte_val c_val) (cword_of_Z le 8 (c mod 256)).
Proof.
  intros le c_val c Hwf Hgc. unfold memset_byte_val.
  destruct (ab_project_ival c_val) as [iv |] eqn:Ep.
  - pose proof (ab_project_ival_wf c_val iv Hwf Ep) as Hwiv.
    pose proof (ab_project_ival_sound c_val iv c Ep Hgc) as Hgi.
    pose proof (ii_cast_int_sound 8 false iv c ltac:(lia) Hwiv Hgi) as Hgc8.
    replace (c_wrap_int 8 false c) with (c mod 256) in Hgc8 by reflexivity.
    destruct (ii_cast_int 8 false iv) as [| lo hi r m] eqn:Ec8; [contradiction |].
    unfold vou_of_ival.
    destruct (mk_v_int lo hi r m) as [| | lo' hi' r' m' |] eqn:Emk; simpl.
    + unfold mk_v_int in Emk. destruct lo as [a |], hi as [b |]; try discriminate.
      * destruct ((a =? 0) && (b =? 0)); discriminate.
      * destruct (m =? 1); discriminate.
    + intros k Hk. unfold cword_of_Z. simpl.
      unfold mk_v_int in Emk. destruct lo as [a |], hi as [b |]; try discriminate;
        [| destruct (m =? 1); discriminate].
      destruct ((a =? 0) && (b =? 0)) eqn:Ez; [| discriminate].
      apply andb_true_iff in Ez; destruct Ez as [Ea Eb].
      apply Z.eqb_eq in Ea; apply Z.eqb_eq in Eb. subst a b.
      destruct Hgc8 as (H1 & H2 & _). simpl in H1, H2.
      assert (Hc0 : c mod 256 = 0) by lia. rewrite Hc0.
      apply Z.bits_0.
    + exists (c mod 256).
      assert (Heq : lo' = lo /\ hi' = hi /\ r' = r /\ m' = m).
      { unfold mk_v_int in Emk. destruct lo as [a |], hi as [b |];
          try (inversion Emk; auto).
        - destruct ((a =? 0) && (b =? 0)); [discriminate | inversion Emk; auto].
        - destruct (m =? 1); [discriminate | inversion Emk; auto]. }
      destruct Heq as (-> & -> & -> & ->).
      split; [exact Hgc8 |].
      intros k Hk. unfold cword_of_Z. reflexivity.
    + intros k Hk. unfold cword_of_Z. exact I.
  - intros k Hk. unfold cword_of_Z. exact I.
Qed.

(** Core [memset] transfer:
    1. Exact prefix [[0 .. size_min - 1]] via [om_create] + [m_paste_offsetmap].
    2. Imprecise tail [[size_min .. size_max - 1]] via [m_add_binding ~exact:false]
       WITH [m_is_reachable] guard (fixing upstream [builtins_memory.ml:290-296]).
    3. Overlapping-range [sure_zone] strong write ONLY on non-weak single bases
       with byte-aligned offsets (fixing upstream [builtins_memory.ml:305-329]). *)
Definition compute_memset (env : model_env) (le : bool) (max_bit_size : Z)
  (dst : addr_bits) (byte_v : v_or_uninit) (size_bits : ival_in) (st : model)
  : model * zone * zone :=
  let '(size_min, size_max) := min_max_size max_bit_size size_bits in
  let exact := LocationsSpec.ab_cardinal_zero_or_one env dst in
  let byte_init := LmapModel.vou_make_initialized byte_v in
  let '(st1, min_zone) :=
    if 0 <? size_min then
      let from := om_create size_min byte_init 8 in
      let st' := LmapModel.m_paste_offsetmap env le exact st from dst size_min in
      let loc := LocationsSpec.loc_make dst (SValue size_min) in
      let z := LocationsSpec.loc_enumerate_valid_bits env AKWrite loc in
      (st', z)
    else (st, MemoryZone.z_bottom) in
  let '(st2, extra_zone) :=
    if LmapModel.m_is_reachable st1 && (size_min <? size_max) then
      let tail_loc := char_location dst size_min size_max in
      let st_tail := LmapModel.m_add_binding env le false st1 tail_loc byte_init in
      let st' := if LmapModel.m_is_reachable st_tail then st_tail else st1 in
      let z := LocationsSpec.loc_enumerate_valid_bits env AKWrite tail_loc in
      (st', z)
    else (st1, MemoryZone.z_bottom) in
  let over_zone := MemoryZone.z_join min_zone extra_zone in
  if exact then
    (st2, (if LmapModel.m_is_reachable st2 then min_zone else MemoryZone.z_bottom), over_zone)
  else if LmapModel.m_is_reachable st2 then
    match dst with
    | ABMap [(b, IRange (Some minb) (Some maxb) _ modu)] =>
        if negb (bi_is_weak (env b)) && Z.eqb (modu mod 8) 0 then
          let sure := minb + size_min - maxb in
          if 0 <? sure then
            let dst_sure := LocationsSpec.ab_inject b (ival_in_singleton maxb) in
            let from_sure := om_create sure byte_init 8 in
            let st3 := LmapModel.m_paste_offsetmap env le true st2 from_sure dst_sure sure in
            let sure_loc := LocationsSpec.loc_make dst_sure (SValue sure) in
            let sure_zone := LocationsSpec.loc_enumerate_valid_bits env AKWrite sure_loc in
            if LmapModel.m_is_reachable st3 then (st3, sure_zone, over_zone)
            else (st2, MemoryZone.z_bottom, over_zone)
          else (st2, MemoryZone.z_bottom, over_zone)
        else (st2, MemoryZone.z_bottom, over_zone)
    | _ => (st2, MemoryZone.z_bottom, over_zone)
    end
  else (st2, MemoryZone.z_bottom, over_zone).

Definition builtin_memset (env : model_env) (le : bool) (max_bit_size : Z)
  (st : model) (dst_cval c_cval size_cval : addr_bytes) : mem_builtin_res :=
  let size_bytes :=
    match ab_project_ival size_cval with
    | Some iv => iv
    | None => LocationsSpec.ii_top
    end in
  let size_bits := ii_scale 8 size_bytes in
  let dst_raw := LocationsSpec.ab_of_bytes dst_cval in
  let dst := reduce_to_valid_loc env dst_raw size_bits AKWrite in
  let byte_v := memset_byte_val c_cval in
  let '(st', sure, over) := compute_memset env le max_bit_size dst byte_v size_bits st in
  let ret := if LmapModel.m_is_reachable st' then Some dst_cval else None in
  mk_mem_res ret st' sure over.

Lemma compute_memset_wf : forall env le max_bit_size dst byte_v size_bits st,
  wf_model env st -> wf_addr dst -> wf_vou byte_v ->
  let '(st', sure, over) := compute_memset env le max_bit_size dst byte_v size_bits st in
  wf_model env st' /\ wf_zone sure /\ wf_zone over.
Proof.
  intros env le max_bit_size dst byte_v size_bits st Hst Hdst Hbv.
  unfold compute_memset.
  destruct (min_max_size max_bit_size size_bits) as [size_min size_max].
  set (byte_init := LmapModel.vou_make_initialized byte_v).
  assert (Hbi : wf_vou byte_init) by (apply LmapModel.vou_make_initialized_wf; exact Hbv).
  assert (Hstep1 :
    let '(st1, min_zone) :=
      if 0 <? size_min then
        let from := om_create size_min byte_init 8 in
        let st' := LmapModel.m_paste_offsetmap env le (LocationsSpec.ab_cardinal_zero_or_one env dst) st from dst size_min in
        let loc := LocationsSpec.loc_make dst (SValue size_min) in
        let z := LocationsSpec.loc_enumerate_valid_bits env AKWrite loc in
        (st', z)
      else (st, MemoryZone.z_bottom) in
    wf_model env st1 /\ wf_zone min_zone).
  { destruct (0 <? size_min) eqn:Hpos.
    - apply Z.ltb_lt in Hpos. split.
      + apply LmapModel.m_paste_offsetmap_wf; [exact Hst | exact Hdst | apply om_create_wf; exact Hbi].
      + apply LocationsSpec.loc_enumerate_valid_bits_wf. apply LocationsSpec.loc_make_wf; [exact Hdst | lia].
    - split; [exact Hst | apply MemoryZone.z_bottom_wf]. }
  set (r1 := if 0 <? size_min then _ else _) in *.
  destruct r1 as [st1 min_zone]. destruct Hstep1 as [Hw1 Hz1].
  assert (Hstep2 :
    let '(st2, extra_zone) :=
      if LmapModel.m_is_reachable st1 && (size_min <? size_max) then
        let tail_loc := char_location dst size_min size_max in
        let st_tail := LmapModel.m_add_binding env le false st1 tail_loc byte_init in
        let st' := if LmapModel.m_is_reachable st_tail then st_tail else st1 in
        let z := LocationsSpec.loc_enumerate_valid_bits env AKWrite tail_loc in
        (st', z)
      else (st1, MemoryZone.z_bottom) in
    wf_model env st2 /\ wf_zone extra_zone).
  { destruct (LmapModel.m_is_reachable st1 && (size_min <? size_max)).
    - assert (Hwt : wf_loc (char_location dst size_min size_max)) by (apply char_location_wf; exact Hdst).
      assert (Hws : wf_model env (LmapModel.m_add_binding env le false st1
                                    (char_location dst size_min size_max) byte_init))
        by (apply LmapModel.m_add_binding_wf; assumption).
      split; [destruct_reach; [exact Hws | exact Hw1]
             | apply LocationsSpec.loc_enumerate_valid_bits_wf; exact Hwt].
    - split; [exact Hw1 | apply MemoryZone.z_bottom_wf]. }
  set (r2 := if LmapModel.m_is_reachable st1 && (size_min <? size_max) then _ else _) in *.
  destruct r2 as [st2 extra_zone]. destruct Hstep2 as [Hw2 Hz2].
  assert (Hwo : wf_zone (MemoryZone.z_join min_zone extra_zone))
    by (apply MemoryZone.z_join_wf; assumption).
  destruct (LocationsSpec.ab_cardinal_zero_or_one env dst).
  - split3; [exact Hw2 | destruct (LmapModel.m_is_reachable st2); [exact Hz1 | apply MemoryZone.z_bottom_wf] | exact Hwo].
  - destruct (LmapModel.m_is_reachable st2);
      [| split3; [exact Hw2 | apply MemoryZone.z_bottom_wf | exact Hwo]].
    destruct dst as [bs org | [| [b [| [minb |] [maxb |] r modu]] [| p tl]]];
      try (split3; [exact Hw2 | apply MemoryZone.z_bottom_wf | exact Hwo]).
    destruct (negb (bi_is_weak (env b)) && (modu mod 8 =? 0));
      [| split3; [exact Hw2 | apply MemoryZone.z_bottom_wf | exact Hwo]].
    destruct (0 <? minb + size_min - maxb) eqn:Hsure;
      [| split3; [exact Hw2 | apply MemoryZone.z_bottom_wf | exact Hwo]].
    apply Z.ltb_lt in Hsure.
    destruct Hdst as [_ Hf]. inversion Hf as [| ? ? [Hb0 _] _]; subst. simpl in Hb0.
    assert (Hwa_s : wf_addr (LocationsSpec.ab_inject b (ival_in_singleton maxb)))
      by (apply LocationsSpec.ab_inject_wf; [exact Hb0 | apply wf_ival_in_singleton]).
    assert (Hw3 : wf_model env (LmapModel.m_paste_offsetmap env le true st2
                                  (om_create (minb + size_min - maxb) byte_init 8)
                                  (LocationsSpec.ab_inject b (ival_in_singleton maxb))
                                  (minb + size_min - maxb)))
      by (apply LmapModel.m_paste_offsetmap_wf; [exact Hw2 | exact Hwa_s | apply om_create_wf; exact Hbi]).
    destruct_reach.
    + split3; [exact Hw3 | | exact Hwo].
      apply LocationsSpec.loc_enumerate_valid_bits_wf.
      apply LocationsSpec.loc_make_wf; [exact Hwa_s | lia].
    + split3; [exact Hw2 | apply MemoryZone.z_bottom_wf | exact Hwo].
Qed.

Theorem builtin_memset_wf : forall env le max_bit_size st dst c_val sz,
  wf_model env st -> wf_addr dst -> wf_addr c_val ->
  let r := builtin_memset env le max_bit_size st dst c_val sz in
  wf_model env (mbr_state r) /\
  (match mbr_ret r with Some a => wf_addr a | None => True end) /\
  wf_zone (mbr_sure_zone r) /\ wf_zone (mbr_over_zone r).
Proof.
  intros env le max_bit_size st dst c_val sz Hst Hdst Hc.
  unfold builtin_memset.
  set (size_bytes := match ab_project_ival sz with Some iv => iv | None => LocationsSpec.ii_top end).
  set (size_bits := ii_scale 8 size_bytes).
  assert (Hwdst : wf_addr (reduce_to_valid_loc env (LocationsSpec.ab_of_bytes dst) size_bits AKWrite))
    by (apply reduce_to_valid_loc_wf, LocationsSpec.ab_of_bytes_wf; exact Hdst).
  assert (Hwb : wf_vou (memset_byte_val c_val)) by (apply memset_byte_val_wf; exact Hc).
  pose proof (compute_memset_wf env le max_bit_size _ _ size_bits st Hst Hwdst Hwb) as Hm.
  destruct (compute_memset env le max_bit_size _ _ size_bits st) as [[st' sure] over].
  destruct Hm as (H1 & H2 & H3). simpl.
  refine (conj H1 (conj _ (conj H2 H3))).
  destruct (LmapModel.m_is_reachable st'); [exact Hdst | exact I].
Qed.

Lemma cword_of_Z_all_bits : forall le w n, cword_all_bits w (cword_of_Z le w n).
Proof.
  intros le w n k Hk. unfold cword_of_Z. eexists. reflexivity.
Qed.

Lemma om_create_memset_sound : forall le size byte_v c,
  wf_vou byte_v -> 0 < size ->
  gamma_v le 8 byte_v (cword_of_Z le 8 (c mod 256)) ->
  gamma_offsetmap le (om_create size (LmapModel.vou_make_initialized byte_v) 8)
    (fun p => cword_of_Z le 8 (c mod 256) (p mod 8)).
Proof.
  intros le size byte_v c Hwv Hsz Hgv.
  apply om_create_sound; [apply LmapModel.vou_make_initialized_wf; exact Hwv | exact Hsz | lia |].
  intros w0 Hwmod Hwle Hwlt.
  exists (cword_of_Z le 8 (c mod 256)). split.
  - rewrite LmapModel.vou_make_initialized_eq.
    apply vou_remove_indeterminateness_sound; [exact Hgv | apply cword_of_Z_all_bits].
  - intros p Hp. f_equal.
    pose proof (Z.div_mod w0 8 ltac:(lia)) as Hdm. rewrite Hwmod, Z.add_0_r in Hdm.
    replace p with ((p - w0) + (w0 / 8) * 8) at 1 by lia.
    rewrite Z_mod_plus_full, Z.mod_small by lia. reflexivity.
Qed.

Lemma compute_memset_sound :
  forall env le max_bit_size dst byte_v size_bits st cs bd od c n_bytes,
    wf_env env -> wf_model env st -> wf_addr dst -> wf_vou byte_v -> wf_ival_in size_bits ->
    gamma_model env le st cs ->
    gamma_v le 8 byte_v (cword_of_Z le 8 (c mod 256)) ->
    0 <= n_bytes -> 8 * n_bytes <= max_bit_size -> max_bit_size mod 8 = 0 ->
    (forall z, gamma_ival_in size_bits z -> z mod 8 = 0) ->
    gamma_ival_in size_bits (8 * n_bytes) ->
    (0 < n_bytes ->
       gamma_addr dst bd od /\ cs_live cs bd = true /\
       valid_access (env_validity env bd) od (8 * n_bytes)) ->
    let '(st', sure, over) := compute_memset env le max_bit_size dst byte_v size_bits st in
    gamma_model env le st' (cs_memset_bytes le cs bd od c n_bytes).
Proof.
  intros env le max_bit_size dst byte_v size_bits st cs bd od c n_bytes
    He Hst Hdst Hbv Hwsz Hg Hgc Hn0 Hnmax Hmax8 Hsz8 Hgn Hacc.
  unfold compute_memset.
  pose proof (min_max_size_bounds max_bit_size size_bits) as Hmbd.
  pose proof (min_max_size_sound max_bit_size size_bits (8 * n_bytes) ltac:(lia) Hgn) as Hmsnd.
  pose proof (min_max_size_mod8 max_bit_size size_bits Hwsz Hmax8 Hsz8) as Hm8.
  destruct (min_max_size max_bit_size size_bits) as [size_min size_max] eqn:Emm.
  destruct Hmbd as [Hmn0 Hmnmx]. destruct Hmsnd as [Hmn_le Hmx_ge]. destruct Hm8 as [Hmn8 Hmx8].
  set (byte_init := LmapModel.vou_make_initialized byte_v).
  assert (Hbi : wf_vou byte_init) by (apply LmapModel.vou_make_initialized_wf; exact Hbv).
  assert (Hgi : gamma_v le 8 byte_init (cword_of_Z le 8 (c mod 256))).
  { unfold byte_init. rewrite LmapModel.vou_make_initialized_eq.
    apply vou_remove_indeterminateness_sound; [exact Hgc | apply cword_of_Z_all_bits]. }
  assert (Hmn_div : size_min = 8 * (size_min / 8)).
  { pose proof (Z.div_mod size_min 8 ltac:(lia)) as Hdm. rewrite Hmn8 in Hdm. lia. }
  set (cs1 := cs_memset_bytes le cs bd od c (size_min / 8)).
  set (cs_fin := cs_memset_bytes le cs bd od c n_bytes).
  assert (Hstep1 :
    let '(st1, min_zone) :=
      if 0 <? size_min then
        let from := om_create size_min byte_init 8 in
        let st' := LmapModel.m_paste_offsetmap env le (LocationsSpec.ab_cardinal_zero_or_one env dst) st from dst size_min in
        let loc := LocationsSpec.loc_make dst (SValue size_min) in
        let z := LocationsSpec.loc_enumerate_valid_bits env AKWrite loc in
        (st', z)
      else (st, MemoryZone.z_bottom) in
    wf_model env st1 /\ gamma_model env le st1 cs1).
  { destruct (0 <? size_min) eqn:Hpos.
    - apply Z.ltb_lt in Hpos.
      assert (Hnpos : 0 < n_bytes) by lia.
      destruct (Hacc Hnpos) as (Hgd & Hld & Hvd).
      assert (Hvd1 : valid_access (env_validity env bd) od size_min)
        by (eapply valid_access_shrink; [exact Hvd | exact Hpos | exact Hmn_le]).
      split.
      + apply LmapModel.m_paste_offsetmap_wf; [exact Hst | exact Hdst | apply om_create_wf; exact Hbi].
      + pose proof (LmapModel.m_paste_offsetmap_sound env le
                      (LocationsSpec.ab_cardinal_zero_or_one env dst)
                      st (om_create size_min byte_init 8) dst size_min cs
                      (fun p => cword_of_Z le 8 (c mod 256) (p mod 8)) bd od
                      He Hst Hdst (om_create_wf size_min byte_init 8 Hbi) (om_create_size size_min byte_init 8 ltac:(lia))
                      (om_create_memset_sound le size_min byte_v c Hbv Hpos Hgc)
                      Hg Hgd Hld Hvd1) as Hgp.
        eapply LmapModel.gamma_model_ext; [| | exact Hgp];
          [intro b'; unfold cs1, cs_memset_bytes; destruct (size_min / 8 <=? 0); reflexivity |].
        intros b' p. unfold cs1, cs_memset_bytes.
        replace (size_min / 8 <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
        unfold cs_set_mem, mem_write_slice, mem_read_slice, mem_memset_bytes. cbn [cs_mem].
        destruct (Z.eqb b' bd); [| reflexivity].
        rewrite <- Hmn_div.
        destruct ((od <=? p) && (p <? od + size_min)); [f_equal; f_equal; lia | reflexivity].
    - apply Z.ltb_ge in Hpos.
      assert (Hmn_z : size_min = 0) by lia.
      unfold cs1, cs_memset_bytes. rewrite Hmn_z. simpl. split; assumption. }
  set (r1 := if 0 <? size_min then _ else _) in *.
  destruct r1 as [st1 min_zone]. destruct Hstep1 as [Hw1 Hg1].
  pose proof (reach_of_gamma _ _ _ _ Hg1) as Er1.
  assert (Hstep2 :
    let '(st2, extra_zone) :=
      if LmapModel.m_is_reachable st1 && (size_min <? size_max) then
        let tail_loc := char_location dst size_min size_max in
        let st_tail := LmapModel.m_add_binding env le false st1 tail_loc byte_init in
        let st' := if LmapModel.m_is_reachable st_tail then st_tail else st1 in
        let z := LocationsSpec.loc_enumerate_valid_bits env AKWrite tail_loc in
        (st', z)
      else (st1, MemoryZone.z_bottom) in
    wf_model env st2 /\ gamma_model env le st2 cs_fin).
  { cbv zeta; rewrite Er1. cbn [andb].
    destruct (size_min <? size_max) eqn:Hlt.
    - apply Z.ltb_lt in Hlt.
      set (cnt := n_bytes - size_min / 8).
      assert (Hcnt_nn : 0 <= cnt) by lia.
      assert (Hwt_dst : wf_loc (char_location dst size_min size_max))
        by (apply char_location_wf; exact Hdst).
      assert (Hw_tail : wf_model env (LmapModel.m_add_binding env le false st1
                                        (char_location dst size_min size_max) byte_init))
        by (apply LmapModel.m_add_binding_wf; assumption).
      split; [destruct_reach; [exact Hw_tail | exact Hw1] |].
      destruct (Z.eq_dec cnt 0) as [Hcnt0 | Hcnt_pos].
      + assert (Heq : cs_fin = cs1) by (unfold cs_fin, cs1; f_equal; lia).
        rewrite Heq.
        unfold LmapModel.m_add_binding.
        destruct_reach_eqn Ert; [| exact Hg1].
        apply m_add_indeterminate_binding_weak_unchanged.
        all: first [exact Hw1 | exact Hwt_dst | exact Hg1 | exact Ert
                   | (apply LmapModel.vou_make_initialized_wf; exact Hbi)].
      + assert (Hnpos : 0 < n_bytes) by lia.
        destruct (Hacc Hnpos) as (Hgd & Hld & Hvd).
        pose proof (LocationsSpec.gamma_addr_nonneg _ _ _ Hdst Hgd) as Hbd0.
        unfold LmapModel.m_add_binding.
        assert (Hagr : LmapModel.cs_agree_except cs1 cs_fin bd).
        { intros b' Hne. unfold cs1, cs_fin, cs_memset_bytes.
          destruct (size_min / 8 <=? 0), (n_bytes <=? 0); split; try reflexivity;
            intro p; unfold cs_set_mem; cbn [cs_mem]; destruct (Z.eqb_spec b' bd); try contradiction; reflexivity. }
        assert (Hl1 : cs_live cs1 bd = true)
          by (unfold cs1, cs_memset_bytes; destruct (size_min / 8 <=? 0); exact Hld).
        assert (Hl2 : cs_live cs_fin bd = true)
          by (unfold cs_fin, cs_memset_bytes; destruct (n_bytes <=? 0); exact Hld).
        assert (Hall : forall j, 0 <= j < cnt ->
          gamma_loc (char_location dst size_min size_max) bd (od + size_min + j * 8) /\
          valid_access (env_validity env bd) (od + size_min + j * 8) 8 /\
          gamma_v le 8 (LmapModel.vou_make_initialized byte_init)
            (mem_read_slice (cs_mem cs_fin bd) (od + size_min + j * 8))).
        { intros j Hj.
          assert (Hd_mod : (size_min + j * 8) mod 8 = 0).
          { rewrite Z.add_mod, Hmn8, Z.mod_mul, Z.add_0_r, Z.mod_0_l by lia. reflexivity. }
          assert (Hvd_j : valid_access (env_validity env bd) (od + (size_min + j * 8)) 8).
          { destruct Hvd as [_ Hvb]. split; [lia |].
            destruct (validity_bounds (env_validity env bd)) as [[vmin vmax] |]; [| contradiction]. lia. }
          split; [| split].
          - replace (od + size_min + j * 8) with (od + (size_min + j * 8)) by lia.
            apply char_location_sound; [exact Hdst | exact Hgd | lia | lia | exact Hd_mod].
          - replace (od + size_min + j * 8) with (od + (size_min + j * 8)) by lia.
            exact Hvd_j.
          - pose proof (cs_memset_bytes_byte le cs bd od c n_bytes (size_min / 8 + j) ltac:(lia)) as Hbyte.
            unfold cs_read in Hbyte.
            replace (od + 8 * (size_min / 8 + j)) with (od + size_min + j * 8) in Hbyte by lia.
            eapply gamma_v_eq_on; [apply cword_eq_on_sym; exact Hbyte |].
            rewrite LmapModel.vou_make_initialized_eq.
            apply vou_remove_indeterminateness_sound; [exact Hgi | apply cword_of_Z_all_bits]. }
        assert (Hout : forall p, (p < od + size_min \/ od + size_min + cnt * 8 <= p) ->
          cs_mem cs_fin bd p = cs_mem cs1 bd p).
        { intros p Hp. unfold cs_fin, cs1, cs_memset_bytes.
          replace (n_bytes <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
          destruct (Z.leb_spec (size_min / 8) 0) as [Hle0 | Hgt0].
          - assert (Hmn0' : size_min = 0) by lia. rewrite Hmn0' in Hp.
            unfold cs_set_mem, mem_memset_bytes. cbn [cs_mem]. rewrite Z.eqb_refl.
            replace ((od <=? p) && (p <? od + 8 * n_bytes)) with false; [reflexivity |].
            symmetry. apply andb_false_iff.
            destruct Hp as [H1 | H2]; [left; apply Z.leb_gt; lia | right; apply Z.ltb_ge; lia].
          - unfold cs_set_mem, mem_memset_bytes. cbn [cs_mem]. rewrite Z.eqb_refl.
            rewrite <- Hmn_div.
            destruct Hp as [H1 | H2].
            + destruct (Z.leb_spec od p) as [Hge | Hltp]; cbn [andb]; [| reflexivity].
              replace (p <? od + 8 * n_bytes) with true by (symmetry; apply Z.ltb_lt; lia).
              replace (p <? od + size_min) with true by (symmetry; apply Z.ltb_lt; lia).
              reflexivity.
            + replace (p <? od + 8 * n_bytes) with false by (symmetry; apply Z.ltb_ge; lia).
              replace (p <? od + size_min) with false by (symmetry; apply Z.ltb_ge; lia).
              rewrite !andb_false_r. reflexivity. }
        pose proof (m_add_indeterminate_binding_multi_sound env le st1
                      (char_location dst size_min size_max) (LmapModel.vou_make_initialized byte_init)
                      cs1 cs_fin bd (od + size_min) 8 cnt
                      He Hw1 Hwt_dst (LmapModel.vou_make_initialized_wf _ Hbi) eq_refl ltac:(lia) Hcnt_nn Hg1
                      Hagr Hbd0 Hl1 Hl2 Hall Hout) as Hres.
        cbv zeta in Hres |- *. exact Hres.
    - apply Z.ltb_ge in Hlt.
      assert (Heq : n_bytes = size_min / 8) by lia.
      unfold cs_fin. rewrite Heq. split; assumption. }
  set (r2 := if LmapModel.m_is_reachable st1 && (size_min <? size_max) then _ else _) in *.
  destruct r2 as [st2 extra_zone]. destruct Hstep2 as [Hw2 Hg2].
  destruct (LocationsSpec.ab_cardinal_zero_or_one env dst); [exact Hg2 |].
  pose proof (reach_of_gamma _ _ _ _ Hg2) as Er2.
  cbv zeta; rewrite Er2.
  destruct dst as [bs org | [| [b [| [minb |] [maxb |] r modu]] [| q tl]]]; try exact Hg2.
  destruct (negb (bi_is_weak (env b)) && (modu mod 8 =? 0)) eqn:Ewk; [| exact Hg2].
  apply andb_true_iff in Ewk. destruct Ewk as [_ Hmod8]. apply Z.eqb_eq in Hmod8.
  destruct (0 <? minb + size_min - maxb) eqn:Hsure; [| exact Hg2].
  apply Z.ltb_lt in Hsure.
  destruct Hdst as [_ Hf]. inversion Hf as [| ? ? (Hb0 & Hwiv_b & _) _]; subst.
  simpl in Hb0, Hwiv_b. destruct Hwiv_b as (Hmp & Hrp & Hclo & Hchi & Hord).
  assert (Hsize_pos : 0 < size_min) by lia.
  assert (Hnpos : 0 < n_bytes) by lia.
  destruct (Hacc Hnpos) as (Hgd & Hld & Hvd).
  destruct Hgd as [iv' [Efind Ggd]]. simpl in Efind.
  destruct (Z.eqb_spec b bd) as [<- | Hne]; [| destruct (bd <? b); discriminate].
  inversion Efind; subst iv'.
  destruct Ggd as (Hlo_od & Hhi_od & Hmod_od). simpl in Hlo_od, Hhi_od.
  set (sure := minb + size_min - maxb).
  assert (Hvd_sure : valid_access (env_validity env b) maxb sure).
  { destruct Hvd as [_ Hvb]. split; [exact Hsure |].
    destruct (validity_bounds (env_validity env b)) as [[vmin vmax] |]; [| contradiction]. lia. }
  assert (Halign : (maxb - od) mod 8 = 0).
  { assert (Hd_m : (maxb - od) mod modu = 0).
    { rewrite Zminus_mod, Hchi, Hmod_od, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
    pose proof (Z.div_mod (maxb - od) modu ltac:(lia)) as Hdm1.
    rewrite Hd_m, Z.add_0_r in Hdm1.
    pose proof (Z.div_mod modu 8 ltac:(lia)) as Hdm2.
    rewrite Hmod8, Z.add_0_r in Hdm2.
    replace (maxb - od) with (((maxb - od) / modu * (modu / 8)) * 8) by nia.
    apply Z.mod_mul; lia. }
  pose proof (LmapModel.m_paste_offsetmap_sound env le true st2
                (om_create sure byte_init 8)
                (LocationsSpec.ab_inject b (ival_in_singleton maxb)) sure cs_fin
                (fun p => cword_of_Z le 8 (c mod 256) (p mod 8)) b maxb
                He Hw2
                (LocationsSpec.ab_inject_wf b (ival_in_singleton maxb) Hb0 (wf_ival_in_singleton maxb))
                (om_create_wf sure byte_init 8 Hbi) (om_create_size sure byte_init 8 ltac:(unfold sure; lia))
                (om_create_memset_sound le sure byte_v c Hbv Hsure Hgc)
                Hg2
                (proj2 (LocationsSpec.ab_inject_iff b (ival_in_singleton maxb) b maxb)
                   (conj eq_refl (proj2 (gamma_ival_in_singleton maxb maxb) eq_refl)))
                (ltac:(unfold cs_fin, cs_memset_bytes; destruct (n_bytes <=? 0); exact Hld))
                Hvd_sure) as Hgp3.
  assert (Hext3 : gamma_model env le
    (LmapModel.m_paste_offsetmap env le true st2
       (om_create sure byte_init 8)
       (LocationsSpec.ab_inject b (ival_in_singleton maxb)) sure) cs_fin).
  { eapply LmapModel.gamma_model_ext; [| | exact Hgp3]; [intros; reflexivity |].
    intros b' p. unfold cs_set_mem, mem_write_slice, mem_read_slice. cbn [cs_mem].
    destruct (Z.eqb_spec b' b) as [-> | _]; [| reflexivity].
    destruct ((maxb <=? p) && (p <? maxb + sure)) eqn:Ein; [| reflexivity].
    apply andb_true_iff in Ein; destruct Ein as [E1 E2].
    apply Z.leb_le in E1; apply Z.ltb_lt in E2.
    unfold cs_fin, cs_memset_bytes.
    replace (n_bytes <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hnpos).
    unfold cs_set_mem, mem_memset_bytes. cbn [cs_mem]. rewrite Z.eqb_refl.
    replace ((od <=? p) && (p <? od + 8 * n_bytes)) with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; unfold sure in *; lia).
    f_equal.
    replace (p - od) with ((p - maxb) + (maxb - od)) by lia.
    rewrite Z.add_mod, Halign, Z.add_0_r, Z.mod_mod by lia.
    replace (0 + (p - maxb)) with (p - maxb) by lia. reflexivity. }
  pose proof (reach_of_gamma _ _ _ _ Hext3) as Er3.
  cbv zeta; rewrite Er3. exact Hext3.
Qed.

(** End-to-end soundness theorem for [builtin_memset] (both [le = true] and
    [le = false], any integer fill value [c], any [n_bytes >= 0], including
    imprecise [n] whose [size_max] exceeds buffer bounds). *)
Theorem builtin_memset_sound :
  forall env le max_bit_size st dst_cval c_cval size_cval cs bd obd c n_bytes,
    wf_env env -> wf_model env st ->
    wf_addr dst_cval -> wf_addr c_cval -> wf_addr size_cval ->
    gamma_model env le st cs ->
    gamma_addr dst_cval bd obd ->
    gamma_addr c_cval base_null c ->
    gamma_addr size_cval base_null n_bytes ->
    0 <= n_bytes -> 8 * n_bytes <= max_bit_size -> max_bit_size mod 8 = 0 ->
    (0 < n_bytes ->
       cs_live cs bd = true /\
       valid_access (env_validity env bd) (8 * obd) (8 * n_bytes) /\
       bi_read_only (env bd) = false) ->
    let r := builtin_memset env le max_bit_size st dst_cval c_cval size_cval in
    gamma_model env le (mbr_state r) (cs_memset_bytes le cs bd (8 * obd) c n_bytes) /\
    exists ret_a, mbr_ret r = Some ret_a /\ gamma_addr ret_a bd obd.
Proof.
  intros env le max_bit_size st dst_cval c_cval size_cval cs bd obd c n_bytes
    He Hst Hdst Hc Hsz Hg Hgd Hgc Hgn Hn0 Hnmax Hmax8 Hacc.
  unfold builtin_memset.
  set (size_bytes := match ab_project_ival size_cval with Some iv => iv | None => LocationsSpec.ii_top end).
  assert (Hwsb : wf_ival_in size_bytes).
  { unfold size_bytes. destruct (ab_project_ival size_cval) as [iv |] eqn:Ep;
      [eapply ab_project_ival_wf; eassumption | exact LocationsSpec.ii_top_wf]. }
  assert (Hgsb : gamma_ival_in size_bytes n_bytes).
  { unfold size_bytes. destruct (ab_project_ival size_cval) as [iv |] eqn:Ep;
      [eapply ab_project_ival_sound; eassumption | apply LocationsSpec.ii_top_gamma]. }
  set (size_bits := ii_scale 8 size_bytes).
  assert (Hwbits : wf_ival_in size_bits) by (apply ii_scale_wf; exact Hwsb).
  assert (Hgbits : gamma_ival_in size_bits (8 * n_bytes)) by (apply ii_scale_sound; assumption).
  assert (Hbits8 : forall z, gamma_ival_in size_bits z -> z mod 8 = 0).
  { intros z Hz. exact (ii_scale8_mod8 size_bytes z Hwsb Hz). }

  set (dst_raw := LocationsSpec.ab_of_bytes dst_cval).
  assert (Hwdst_r : wf_addr dst_raw) by (apply LocationsSpec.ab_of_bytes_wf; exact Hdst).
  assert (Hwdst : wf_addr (reduce_to_valid_loc env dst_raw size_bits AKWrite))
    by (apply reduce_to_valid_loc_wf; exact Hwdst_r).
  pose proof (compute_memset_sound env le max_bit_size
                (reduce_to_valid_loc env dst_raw size_bits AKWrite)
                (memset_byte_val c_cval) size_bits st cs bd (8 * obd) c n_bytes
                He Hst Hwdst (memset_byte_val_wf c_cval Hc) Hwbits Hg
                (memset_byte_val_sound le c_cval c Hc Hgc)
                Hn0 Hnmax Hmax8 Hbits8 Hgbits) as Hcm.
  assert (Hacc' : 0 < n_bytes ->
    gamma_addr (reduce_to_valid_loc env dst_raw size_bits AKWrite) bd (8 * obd) /\
    cs_live cs bd = true /\
    valid_access (env_validity env bd) (8 * obd) (8 * n_bytes)).
  { intro Hpos. destruct (Hacc Hpos) as (Hld & Hvd & Hro).
    split; [| split; [exact Hld | exact Hvd]].
    apply reduce_to_valid_loc_sound with (n := 8 * n_bytes); try assumption.
    - first [apply (proj1 (LocationsSpec.ab_of_bytes_iff _ _ _ Hsrc)); exact Hgs | apply (proj1 (LocationsSpec.ab_of_bytes_iff _ _ _ Hdst)); exact Hgd].
    - rewrite Z.mul_comm; apply Z.mod_mul; lia.
    - right; split; [reflexivity | exact Hro]. }
  specialize (Hcm Hacc').
  destruct (compute_memset env le max_bit_size _ _ size_bits st) as [[st' sure] over].
  simpl. split; [exact Hcm |].
  pose proof (reach_of_gamma _ _ _ _ Hcm) as Er.
  cbv zeta; rewrite Er. exists dst_cval. split; [reflexivity | exact Hgd].
Qed.

(** Special case: [n_bytes = 0] in [builtin_memset]. *)
Theorem builtin_memset_sound_zero :
  forall env le max_bit_size st dst_cval c_cval cs bd obd,
    wf_env env -> wf_model env st -> wf_addr dst_cval -> wf_addr c_cval ->
    gamma_model env le st cs ->
    gamma_addr dst_cval bd obd ->
    0 <= max_bit_size -> max_bit_size mod 8 = 0 ->
    let r := builtin_memset env le max_bit_size st dst_cval c_cval ab_singleton_zero in
    mbr_state r = st /\ mbr_ret r = Some dst_cval /\ gamma_model env le (mbr_state r) cs.
Proof.
  intros env le max_bit_size st dst_cval c_cval cs bd obd He Hst Hdst Hc Hg Hgd Hmax0 Hmax8.
  cbv zeta.
  unfold builtin_memset, ab_singleton_zero, ab_inject_ival, ii_zero, ival_in_singleton.
  cbn [ab_project_ival LocationsSpec.ab_inject].
  rewrite Z.eqb_refl.
  set (dst := reduce_to_valid_loc env (LocationsSpec.ab_of_bytes dst_cval) (ii_scale 8 (IRange (Some 0) (Some 0) 0 1)) AKWrite).
  assert (Hwdst : wf_addr dst)
    by (unfold dst; apply reduce_to_valid_loc_wf, LocationsSpec.ab_of_bytes_wf; exact Hdst).
  unfold compute_memset.
  pose proof (reach_of_gamma _ _ _ _ Hg) as Er.
  replace (min_max_size max_bit_size (ii_scale 8 (IRange (Some 0) (Some 0) 0 1)))
    with (0, 0) by reflexivity.
  cbv zeta iota. change (0 <? 0) with false. cbv zeta iota. rewrite ?Er, ?andb_false_r. cbv zeta iota. rewrite ?Er.
  change (reduce_to_valid_loc env (LocationsSpec.ab_of_bytes dst_cval) (ii_scale 8 (IRange (Some 0) (Some 0) 0 1)) AKWrite) with dst.
  destruct (LocationsSpec.ab_cardinal_zero_or_one env dst).
  - cbn [mbr_state mbr_ret]. rewrite ?Er. split3; [reflexivity | reflexivity | exact Hg].
  - destruct dst as [bs org | [| [b [| [minb |] [maxb |] r modu]] [| q tl]]];
      try (cbn [mbr_state mbr_ret]; rewrite ?Er; split3; [reflexivity | reflexivity | exact Hg]).
    destruct (negb (bi_is_weak (env b)) && (modu mod 8 =? 0));
      [| cbn [mbr_state mbr_ret]; rewrite ?Er; split3; [reflexivity | reflexivity | exact Hg]].
    destruct Hwdst as [_ Hf]. inversion Hf as [| ? ? Hhd _]; subst.
    destruct Hhd as (_ & (_ & _ & _ & _ & Hord) & _).
    simpl in Hord.
    replace (0 <? minb + 0 - maxb) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [mbr_state mbr_ret]. rewrite ?Er. split3; [reflexivity | reflexivity | exact Hg].
Qed.

(** [sure_zone] soundness for [builtin_memset]: every bit in [mbr_sure_zone]
    belongs to a NON-WEAK base (fixing upstream [builtins_memory.ml:305-329]). *)
Theorem builtin_memset_sure_zone_nonweak :
  forall env le max_bit_size st dst_cval c_cval size_cval b p,
    wf_addr dst_cval ->
    gamma_zone (mbr_sure_zone (builtin_memset env le max_bit_size st dst_cval c_cval size_cval)) b p ->
    bi_is_weak (env b) = false.
Proof.
  intros env le max_bit_size st dst_cval c_cval size_cval b p Hdst Hgz.
  unfold builtin_memset in Hgz. simpl in Hgz.
  set (size_bits := ii_scale 8 (match ab_project_ival size_cval with Some iv => iv | None => LocationsSpec.ii_top end)) in *.
  set (dst := reduce_to_valid_loc env (LocationsSpec.ab_of_bytes dst_cval) size_bits AKWrite) in *.
  assert (Hwdst : wf_addr dst)
    by (unfold dst; apply reduce_to_valid_loc_wf, LocationsSpec.ab_of_bytes_wf; exact Hdst).
  unfold compute_memset in Hgz.
  destruct (min_max_size max_bit_size size_bits) as [size_min size_max].
  set (r1 := if 0 <? size_min then _ else _) in Hgz.
  assert (Hz1_w : forall b' p', gamma_zone (snd r1) b' p' ->
            LocationsSpec.ab_cardinal_zero_or_one env dst = true -> bi_is_weak (env b') = false).
  { intros b' p' Hz' Hc01. unfold r1 in Hz'.
    destruct (0 <? size_min) eqn:Hpos; [| exfalso; exact (MemoryZone.z_bottom_empty _ _ Hz')].
    simpl in Hz'.
    destruct dst as [bs org | [| [b1 iv1] [| q tl]]]; simpl in Hc01; try discriminate.
    - destruct Hz' as [? [? _]]; discriminate.
    - apply andb_true_iff in Hc01. destruct Hc01 as [Hnw _]. apply negb_true_iff in Hnw.
      unfold LocationsSpec.loc_enumerate_valid_bits in Hz'. simpl in Hz'.
      apply LocationsSpec.zfm_gamma in Hz'; [| exact I].
      destruct Hz' as [iv' [Ef _]]. simpl in Ef.
      destruct (Z.eqb_spec b1 b') as [-> | _]; [exact Hnw | destruct (b' <? b1); discriminate]. }
  destruct r1 as [st1 min_zone]. simpl in Hz1_w.
  set (r2 := if LmapModel.m_is_reachable st1 && (size_min <? size_max) then _ else _) in Hgz.
  destruct r2 as [st2 extra_zone].
  destruct (LocationsSpec.ab_cardinal_zero_or_one env dst) eqn:Ecard.
  - simpl in Hgz. destruct (LmapModel.m_is_reachable st2);
      [exact (Hz1_w b p Hgz eq_refl) | destruct Hgz as [? [? _]]; discriminate].
  - destruct (LmapModel.m_is_reachable st2);
      [| simpl in Hgz; destruct Hgz as [? [? _]]; discriminate].
    destruct dst as [bs org | [| [b1 [| [minb |] [maxb |] r modu]] [| q tl]]];
      try (simpl in Hgz; destruct Hgz as [? [? _]]; discriminate).
    destruct (negb (bi_is_weak (env b1)) && (modu mod 8 =? 0)) eqn:Ewk;
      [| simpl in Hgz; destruct Hgz as [? [? _]]; discriminate].
    apply andb_true_iff in Ewk; destruct Ewk as [Hnw _]; apply negb_true_iff in Hnw.
    destruct (0 <? minb + size_min - maxb);
      [| simpl in Hgz; destruct Hgz as [? [? _]]; discriminate].
    revert Hgz; destruct_reach; intro Hgz;
      [| simpl in Hgz; destruct Hgz as [? [? _]]; discriminate].
    simpl in Hgz.
    unfold LocationsSpec.loc_enumerate_valid_bits, LocationsSpec.ab_inject in Hgz. simpl in Hgz.
    apply LocationsSpec.zfm_gamma in Hgz; [| exact I].
    destruct Hgz as [iv' [Ef _]]. simpl in Ef.
    destruct (Z.eqb_spec b1 b) as [-> | _]; [exact Hnw | destruct (b <? b1); discriminate].
Qed.

(** ========================================================================= *)
(** Section 5: Helper builtins ([is_base_aligned], [offset], [interval_split],*)
(**            [ungarble])                                                    *)
(** ========================================================================= *)

(** Helper: check [alignof b mod a = 0] for all [a] in [[cur .. hi]] with step [modu]. *)
Fixpoint check_align_steps (fuel : nat) (al cur modu : Z) : bool :=
  match fuel with
  | O => true
  | S f => Z.eqb (al mod cur) 0 && check_align_steps f al (cur + modu) modu
  end.

Lemma check_align_steps_sound : forall fuel al cur modu k,
  check_align_steps fuel al cur modu = true ->
  (k < fuel)%nat ->
  al mod (cur + Z.of_nat k * modu) = 0.
Proof.
  induction fuel as [| f IH]; intros al cur modu k H Hk; [lia |].
  simpl in H. apply andb_true_iff in H. destruct H as [H0 Hr].
  apply Z.eqb_eq in H0.
  destruct k as [| k'].
  - replace (cur + Z.of_nat 0 * modu) with cur by lia. exact H0.
  - replace (cur + Z.of_nat (S k') * modu) with ((cur + modu) + Z.of_nat k' * modu)
      by (rewrite Nat2Z.inj_succ; lia).
    apply IH; [exact Hr | lia].
Qed.

(** Total [Frama_C_is_base_aligned]: guarded against [alignment <= 0] so it
    never raises [Division_by_zero] (fixing upstream [builtins_memory.ml:584-585]). *)
Definition builtin_is_base_aligned (alignof : base_id -> Z)
  (ptr align_val : addr_bytes) : addr_bytes :=
  match ab_project_ival align_val, ptr with
  | Some (IRange (Some lo) (Some hi) _ modu), ABMap m =>
      if (0 <? lo) && (0 <? modu) then
        let n_steps := (hi - lo) / modu + 1 in
        if (0 <? n_steps) && (n_steps <=? 256) then
          if forallb (fun kv => check_align_steps (Z.to_nat n_steps) (alignof (fst kv)) lo modu) m
          then ab_singleton_one
          else ab_zero_or_one
        else ab_zero_or_one
      else ab_zero_or_one
  | _, _ => ab_zero_or_one
  end.

Theorem builtin_is_base_aligned_wf : forall alignof ptr align_val,
  wf_addr (builtin_is_base_aligned alignof ptr align_val).
Proof.
  intros alignof ptr align_val. unfold builtin_is_base_aligned.
  destruct (ab_project_ival align_val) as [[| [lo |] [hi |] r modu] |];
    try (apply ab_inject_ival_wf; exact ii_zero_or_one_wf).
  destruct ptr as [bs org | m];
    try (apply ab_inject_ival_wf; exact ii_zero_or_one_wf).
  destruct ((0 <? lo) && (0 <? modu));
    [| apply ab_inject_ival_wf; exact ii_zero_or_one_wf].
  destruct ((0 <? (hi - lo) / modu + 1) && ((hi - lo) / modu + 1 <=? 256));
    [| apply ab_inject_ival_wf; exact ii_zero_or_one_wf].
  destruct (forallb _ m); apply ab_inject_ival_wf;
    [exact ii_one_wf | exact ii_zero_or_one_wf].
Qed.

Theorem builtin_is_base_aligned_sound : forall alignof ptr align_val b o a,
  wf_addr ptr -> wf_addr align_val ->
  gamma_addr ptr b o ->
  gamma_addr align_val base_null a ->
  0 < a ->
  let res := if Z.eqb (alignof b mod a) 0 then 1 else 0 in
  gamma_addr (builtin_is_base_aligned alignof ptr align_val) base_null res.
Proof.
  intros alignof ptr align_val b o a Hptr Hal Hgp Hga Ha.
  assert (Hz01 : gamma_addr ab_zero_or_one base_null (if Z.eqb (alignof b mod a) 0 then 1 else 0)).
  { apply ab_inject_ival_iff. split; [reflexivity |].
    apply ii_zero_or_one_gamma. destruct (Z.eqb (alignof b mod a) 0); auto. }
  unfold builtin_is_base_aligned.
  destruct (ab_project_ival align_val) as [[| [lo |] [hi |] r modu] |] eqn:Ep; try exact Hz01.
  destruct ptr as [bs org | m]; try exact Hz01.
  destruct ((0 <? lo) && (0 <? modu)) eqn:Epos; try exact Hz01.
  set (n_steps := (hi - lo) / modu + 1).
  destruct ((0 <? n_steps) && (n_steps <=? 256)) eqn:Esm; try exact Hz01.
  destruct (forallb (fun kv => check_align_steps (Z.to_nat n_steps) (alignof (fst kv)) lo modu) m) eqn:Eall;
    try exact Hz01.
  apply andb_true_iff in Epos; destruct Epos as [Hlo_pos Hmod_pos].
  apply Z.ltb_lt in Hlo_pos; apply Z.ltb_lt in Hmod_pos.
  pose proof (ab_project_ival_wf _ _ Hal Ep) as Hwiv.
  pose proof (ab_project_ival_sound _ _ _ Ep Hga) as Hgi.
  destruct Hwiv as (_ & _ & Hclo & Hchi & Hord).
  destruct Hgi as (Ha_lo & Ha_hi & Ha_mod). simpl in Ha_lo, Ha_hi.
  destruct (LocationsSpec.gamma_abmap_in m b o Hptr Hgp) as (iv & _ & Hin & _).
  rewrite forallb_forall in Eall. specialize (Eall (b, iv) Hin). simpl in Eall.
  assert (Hdif : (a - lo) mod modu = 0).
  { rewrite Zminus_mod, Ha_mod, Hclo, Z.sub_diag, Z.mod_0_l by lia. reflexivity. }
  assert (Hq_nn : 0 <= (a - lo) / modu) by (apply Z.div_pos; lia).
  assert (Hq_lt : (a - lo) / modu < n_steps).
  { unfold n_steps. assert ((a - lo) / modu <= (hi - lo) / modu) by (apply Z.div_le_mono; lia). lia. }
  assert (Ha_eq : a = lo + Z.of_nat (Z.to_nat ((a - lo) / modu)) * modu).
  { rewrite Z2Nat.id by exact Hq_nn.
    pose proof (Z.div_mod (a - lo) modu ltac:(lia)) as Hdm. rewrite Hdif in Hdm. lia. }
  assert (Hdiv0 : alignof b mod a = 0).
  { rewrite Ha_eq. apply (check_align_steps_sound (Z.to_nat n_steps)); [exact Eall | apply Z2Nat.inj_lt; lia]. }
  rewrite Hdiv0, Z.eqb_refl.
  apply ab_inject_ival_iff. split; [reflexivity | apply ii_one_gamma; reflexivity].
Qed.

(** [Frama_C_offset]: join all byte offsets across bases, or [top_int] on [ABTop]. *)
Definition builtin_offset (x : addr_bytes) : addr_bytes :=
  match x with
  | ABTop _ _ => ab_top_int
  | ABMap m =>
      ab_inject_ival (fold_left (fun acc kv => LocationsSpec.ii_hull acc (snd kv)) m IBot)
  end.

Lemma fold_ii_hull_wf : forall (m : list (base_id * ival_in)) acc,
  wf_ival_in acc ->
  Forall (fun kv => wf_ival_in (snd kv)) m ->
  wf_ival_in (fold_left (fun a kv => LocationsSpec.ii_hull a (snd kv)) m acc).
Proof.
  induction m as [| [b iv] r IH]; intros acc Hacc Hf; simpl; [exact Hacc |].
  inversion Hf as [| ? ? Hiv Hr]; subst.
  apply IH; [apply LocationsSpec.ii_hull_wf; assumption | exact Hr].
Qed.

Lemma fold_ii_hull_mono : forall (m : list (base_id * ival_in)) acc z,
  gamma_ival_in acc z ->
  gamma_ival_in (fold_left (fun a kv => LocationsSpec.ii_hull a (snd kv)) m acc) z.
Proof.
  induction m as [| [b iv] r IH]; intros acc z Hg; simpl; [exact Hg |].
  apply IH. apply LocationsSpec.ii_hull_sound. left. exact Hg.
Qed.

Lemma fold_ii_hull_in : forall (m : list (base_id * ival_in)) acc b iv z,
  In (b, iv) m -> gamma_ival_in iv z ->
  gamma_ival_in (fold_left (fun a kv => LocationsSpec.ii_hull a (snd kv)) m acc) z.
Proof.
  induction m as [| [b1 iv1] r IH]; intros acc b iv z Hin Hg; simpl in *; [contradiction |].
  destruct Hin as [E | Hin].
  - inversion E; subst. apply fold_ii_hull_mono.
    apply LocationsSpec.ii_hull_sound. right. exact Hg.
  - apply (IH _ b iv z Hin Hg).
Qed.

Theorem builtin_offset_wf : forall x, wf_addr x -> wf_addr (builtin_offset x).
Proof.
  intros [bs org | m] Hx; cbn [builtin_offset].
  - apply ab_inject_ival_wf. exact LocationsSpec.ii_top_wf.
  - apply ab_inject_ival_wf. apply fold_ii_hull_wf; [exact I |].
    destruct Hx as [_ Hf]. eapply Forall_impl; [| exact Hf].
    intros [b iv] (_ & Hw & _). exact Hw.
Qed.

Theorem builtin_offset_sound : forall x b o,
  wf_addr x -> gamma_addr x b o ->
  gamma_addr (builtin_offset x) base_null o.
Proof.
  intros [bs org | m] b o Hx Hg; cbn [builtin_offset].
  - apply ab_inject_ival_iff. split; [reflexivity | apply LocationsSpec.ii_top_gamma].
  - apply ab_inject_ival_iff. split; [reflexivity |].
    destruct (LocationsSpec.gamma_abmap_in m b o Hx Hg) as (iv & _ & Hin & Hgi & _).
    eapply fold_ii_hull_in; eassumption.
Qed.

(** Total [Frama_C_interval_split] bounded by [max_split] (no [Self.abort]). *)
Fixpoint split_aux (fuel : nat) (cur : Z) : list addr_bytes :=
  match fuel with
  | O => []
  | S f => ab_inject_ival (ival_in_singleton cur) :: split_aux f (cur + 1)
  end.

Lemma split_aux_wf : forall fuel cur, Forall wf_addr (split_aux fuel cur).
Proof.
  induction fuel as [| f IH]; intro cur; cbn [split_aux]; constructor.
  - apply ab_inject_ival_wf, wf_ival_in_singleton.
  - apply IH.
Qed.

Lemma split_aux_in : forall fuel cur z,
  cur <= z < cur + Z.of_nat fuel ->
  In (ab_inject_ival (ival_in_singleton z)) (split_aux fuel cur).
Proof.
  induction fuel as [| f IH]; intros cur z Hz; [lia |].
  simpl. destruct (Z.eq_dec cur z) as [-> | Hne]; [left; reflexivity |].
  right. apply IH. rewrite Nat2Z.inj_succ in Hz. lia.
Qed.

Definition builtin_interval_split (lo_v hi_v : addr_bytes) (max_split : Z)
  : option (list addr_bytes) :=
  match ab_project_ival lo_v, ab_project_ival hi_v with
  | Some iv_lo, Some iv_hi =>
      match ival_in_project_singleton iv_lo, ival_in_project_singleton iv_hi with
      | Some lo, Some hi =>
          if hi <? lo then Some []
          else
            let cnt := hi - lo + 1 in
            if cnt <=? max_split then Some (split_aux (Z.to_nat cnt) lo)
            else None
      | _, _ => None
      end
  | _, _ => None
  end.

Theorem builtin_interval_split_wf : forall lo_v hi_v cap l,
  builtin_interval_split lo_v hi_v cap = Some l ->
  Forall wf_addr l.
Proof.
  intros lo_v hi_v cap l H. unfold builtin_interval_split in H.
  destruct (ab_project_ival lo_v) as [iv_lo |]; try discriminate.
  destruct (ab_project_ival hi_v) as [iv_hi |]; try discriminate.
  destruct (ival_in_project_singleton iv_lo) as [lo |]; try discriminate.
  destruct (ival_in_project_singleton iv_hi) as [hi |]; try discriminate.
  destruct (hi <? lo); [inversion H; constructor |].
  destruct (hi - lo + 1 <=? cap); [| discriminate].
  inversion H; subst. apply split_aux_wf.
Qed.

Theorem builtin_interval_split_sound : forall lo_v hi_v cap l lo hi z,
  builtin_interval_split lo_v hi_v cap = Some l ->
  gamma_addr lo_v base_null lo ->
  gamma_addr hi_v base_null hi ->
  lo <= z <= hi ->
  exists a, In a l /\ gamma_addr a base_null z.
Proof.
  intros lo_v hi_v cap l lo hi z H Hlo Hhi Hz.
  unfold builtin_interval_split in H.
  destruct (ab_project_ival lo_v) as [iv_lo |] eqn:Elo; try discriminate.
  destruct (ab_project_ival hi_v) as [iv_hi |] eqn:Ehi; try discriminate.
  destruct (ival_in_project_singleton iv_lo) as [lo' |] eqn:Slo; try discriminate.
  destruct (ival_in_project_singleton iv_hi) as [hi' |] eqn:Shi; try discriminate.
  pose proof (ab_project_ival_sound _ _ _ Elo Hlo) as Glo.
  pose proof (ab_project_ival_sound _ _ _ Ehi Hhi) as Ghi.
  assert (Hproj_eq : forall iv x y, ival_in_project_singleton iv = Some y -> gamma_ival_in iv x -> x = y).
  { intros [| [a |] [b |] r m] x y Hp Hg; simpl in *; try discriminate.
    destruct (Z.eqb_spec a b) as [-> |]; [| discriminate].
    inversion Hp; subst. destruct Hg as (H1 & H2 & _). simpl in H1, H2. lia. }
  pose proof (Hproj_eq iv_lo lo lo' Slo Glo) as E1.
  pose proof (Hproj_eq iv_hi hi hi' Shi Ghi) as E2.
  subst lo' hi'.
  destruct (Z.ltb_spec hi lo); [lia |].
  destruct (hi - lo + 1 <=? cap); [| discriminate].
  inversion H; subst l.
  exists (ab_inject_ival (ival_in_singleton z)). split.
  - apply split_aux_in. rewrite Z2Nat.id by lia. lia.
  - apply ab_inject_ival_iff. split; [reflexivity | apply gamma_ival_in_singleton; reflexivity].
Qed.

(** [Frama_C_ungarble]: converts garbled mixes to [top_int], keeping precise values. *)
Definition builtin_ungarble (x : addr_bytes) : addr_bytes :=
  if ab_is_imprecise x then ab_top_int else x.

Theorem builtin_ungarble_wf : forall x, wf_addr x -> wf_addr (builtin_ungarble x).
Proof.
  intros [bs org | m] Hx; cbn [builtin_ungarble ab_is_imprecise];
    [apply ab_inject_ival_wf; exact LocationsSpec.ii_top_wf | exact Hx].
Qed.

Theorem builtin_ungarble_sound_int : forall x o,
  gamma_addr x base_null o ->
  gamma_addr (builtin_ungarble x) base_null o.
Proof.
  intros [bs org | m] o Hg; cbn [builtin_ungarble ab_is_imprecise]; [| exact Hg].
  apply ab_inject_ival_iff. split; [reflexivity | apply LocationsSpec.ii_top_gamma].
Qed.

Theorem builtin_ungarble_precise : forall m,
  builtin_ungarble (ABMap m) = ABMap m.
Proof. reflexivity. Qed.
