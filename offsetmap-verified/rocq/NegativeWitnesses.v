(** Formal refutations of 4 confirmed live Frama-C 34.0~beta bugs in
    [V_Offsetmap] and [V_Or_Uninitialized], paired with proofs that our fixed
    [Offsetmap_core] implementations satisfy the exact same specifications.

    All 4 bugs have been independently reproduced live against Frama-C 34.0~beta
    [Frama_c_kernel]:
      1. [bug_paste_slice_bottom] ([offsetmap.ml:2022-2023] + [2019]):
         [paste_slice] crashes with unhandled [Abstract_interp.Error_Bottom] on
         [offsets = Ival.bottom], and inconsistently returns [`Value dst] on
         [Base.Invalid] with [size = 0] while [update] returns [`Bottom].
      2. [bug_update_under_overlap] ([offsetmap.ml:1795, 1878-1889]):
         [update_aux_tr_offsets_approximates] returns [false] on [Overlap],
         causing [update_under] to topify and overwrite [dst] with [Top_int]
         instead of leaving [dst] unchanged.
      3. [bug_v_or_uninit_widen] ([cvalue.ml:714-715]):
         [V_Or_Uninitialized.widen t1 t2] copies [get_flags t2] and drops [t1]'s
         uninitialized/escaping flags whenever [t1] is not included in [t2].
      4. [bug_update_itv_isotropic] ([offsetmap.ml:1666, 1683]):
         [update_itv_with_rem] skips topification on weak updates of isotropic
         values when [size > write_max - new_offset], losing mixed old/new bits
         (e.g. concrete value [240 = 0xF0] dropped from [{0; 255}]). *)

From Stdlib Require Import ZArith Lia Bool List.
From OffsetmapVerified Require Import
  BitVal TrOffset VOrUninit
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice.
Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Part 1: Bug 1 - Frama-C 34.0~beta offsetmap.ml:2019, 2022-2023            *)
(**   paste_slice crashes with Error_Bottom on Ival.bottom and disagrees      *)
(**   with update on Base.Invalid / size = 0                                  *)
(** ========================================================================= *)

Inductive paste_outcome : Type :=
| PBottom : paste_outcome
| PValue : offsetmap -> paste_outcome
| PCrash_Error_Bottom : paste_outcome.

Definition lift_paste_outcome (r : or_bottom offsetmap) : paste_outcome :=
  match r with
  | Bottom => PBottom
  | Value m => PValue m
  end.

(** Faithful model of Frama-C 34.0~beta [offsetmap.ml:2019-2023]:
    - Line 2019: [if Int.(equal size zero) then `Value dst] (before checking
      [validity = Base.Invalid]!).
    - Lines 2022-2023: [let min, max, r, m = Ival.min_max_r_mod offsets]
      evaluated unconditionally before emptiness check -> raises unhandled
      [Abstract_interp.Error_Bottom] on [offsets = IBot]! *)
Definition buggy_paste_slice (validity : base_validity) (exact : bool)
  (src : offsetmap) (size : Z) (offsets : ival_in) (dst : offsetmap)
  : paste_outcome :=
  if Z.eqb size 0 then
    PValue dst
  else
    match offsets with
    | IBot => PCrash_Error_Bottom
    | IRange _ _ _ _ =>
        lift_paste_outcome (om_paste_slice validity exact src size offsets dst)
    end.

Definition fixed_paste_slice (validity : base_validity) (exact : bool)
  (src : offsetmap) (size : Z) (offsets : ival_in) (dst : offsetmap)
  : paste_outcome :=
  lift_paste_outcome (om_paste_slice validity exact src size offsets dst).

(** Specification for total, crash-free, consistent [paste_slice]. *)
Definition paste_slice_spec
  (fn : base_validity -> bool -> offsetmap -> Z -> ival_in -> offsetmap -> paste_outcome)
  : Prop :=
  (forall validity exact src size offsets dst,
     fn validity exact src size offsets dst <> PCrash_Error_Bottom) /\
  (forall validity exact src size dst,
     fn validity exact src size IBot dst = PBottom) /\
  (forall exact src size offsets dst,
     fn VInvalid exact src size offsets dst = PBottom) /\
  (forall validity exact src size offsets dst m',
     wf_offsetmap src -> wf_offsetmap dst ->
     fn validity exact src size offsets dst = PValue m' ->
     wf_offsetmap m' /\ om_size m' = om_size dst) /\
  (forall le validity exact src size offsets dst M_src M_dst o,
     wf_offsetmap src -> wf_offsetmap dst -> wf_ival_in offsets -> wf_validity validity ->
     om_size src = size ->
     gamma_offsetmap le src M_src -> gamma_offsetmap le dst M_dst ->
     gamma_ival_in offsets o ->
     valid_access validity o size ->
     0 <= o -> o + size <= om_size dst ->
     exists m',
       fn validity exact src size offsets dst = PValue m' /\
       gamma_offsetmap le m' (mem_write_slice M_dst o size (mem_read_slice M_src 0))).

(** Refutation 1a: live reproducer witness [validity = Known (0, 31)],
    [exact = true], [size = 8], [offsets = IBot] triggers [Error_Bottom]. *)
Theorem refute_buggy_paste_slice_bottom :
  ~ paste_slice_spec buggy_paste_slice.
Proof.
  intros [Hno_crash _].
  set (src := om_create_isotropic 8 vou_zero).
  set (dst := om_create_isotropic 32 vou_zero).
  specialize (Hno_crash (VKnown 0 31) true src 8 IBot dst).
  apply Hno_crash. reflexivity.
Qed.

(** Refutation 1b: [validity = VInvalid] and [size = 0] returns [PValue dst]
    instead of [PBottom], disagreeing with [om_update]. *)
Theorem refute_buggy_paste_slice_invalid_zero :
  ~ (forall exact src size offsets dst,
       buggy_paste_slice VInvalid exact src size offsets dst = PBottom).
Proof.
  intros Hinv.
  specialize (Hinv true om_empty 0 (ival_in_singleton 0) (om_create_isotropic 32 vou_zero)).
  simpl in Hinv. discriminate.
Qed.

(** Fixed [om_paste_slice] satisfies the full [paste_slice_spec]. *)
Theorem fixed_paste_slice_satisfies_spec :
  paste_slice_spec fixed_paste_slice.
Proof.
  unfold paste_slice_spec, fixed_paste_slice, lift_paste_outcome.
  split; [| split; [| split; [| split]]].
  - intros validity ex src size offsets dst.
    destruct (om_paste_slice validity ex src size offsets dst); discriminate.
  - intros validity ex src size dst.
    rewrite om_paste_slice_bottom. reflexivity.
  - intros ex src size offsets dst.
    rewrite om_paste_slice_invalid. reflexivity.
  - intros validity ex src size offsets dst m' Hws Hwd Heq.
    destruct (om_paste_slice validity ex src size offsets dst) as [| m0] eqn:Hp;
      [discriminate |].
    inversion Heq; subst m0.
    eapply om_paste_slice_wf; [exact Hws | exact Hwd | exact Hp].
  - intros le validity ex src size offsets dst M_src M_dst o
      Hws Hwd Hwiv Hwval Hsz Hgs Hgd Hgo Hva Ho Hbound.
    destruct (om_paste_slice_sound le validity ex src size offsets dst M_src M_dst o
                Hws Hwd Hwiv Hwval Hsz Hgs Hgd Hgo Hva Ho Hbound)
      as [m' [Hp Hgm']].
    exists m'. rewrite Hp. split; [reflexivity | exact Hgm'].
Qed.

(** ========================================================================= *)
(** Part 2: Bug 2 - Frama-C 34.0~beta offsetmap.ml:1795, 1878-1889            *)
(**   update_under treats Overlap as exact and overwrites dst with Top_int    *)
(** ========================================================================= *)

(** Faithful model of Frama-C 34.0~beta [offsetmap.ml:1795, 1878-1889]:
    [update_aux_tr_offsets_approximates] returns [false] for [TrOverlap], so
    [update_under] executes [update_aux_tr_offsets] on [TrOverlap lo hi], which
    calls [V.topify_with_origin] and weakly adds [Top_int] over [lo .. hi]. *)
Definition buggy_update_under (le exact : bool) (validity : base_validity)
  (offsets : ival_in) (size : Z) (v : v_or_uninit) (plevel : Z) (m : offsetmap)
  : or_bottom offsetmap :=
  match trim_by_validity offsets size validity with
  | TrInvalid => Bottom
  | TrOverlap lo hi => Value (om_add false lo hi 0 1 (vou_topify v) m)
  | TrSet [o] =>
      if exact && negb (is_weak_validity validity) then
        Value (om_add true o (o + size - 1) 0 size v m)
      else Value m
  | _ => Value m
  end.

(** Under-approximation specification for [update_under]:
    - On [TrOverlap lo hi], [m] MUST NOT be over-approximated (returns [Value m],
      preserving the exact concretization without admitting spurious memories).
    - Preserves well-formedness and size.
    - Sound on exact single-offset updates. *)
Definition update_under_spec
  (fn : bool -> bool -> base_validity -> ival_in -> Z -> v_or_uninit -> Z -> offsetmap ->
        or_bottom offsetmap) : Prop :=
  (forall le exact validity offsets size v plevel m m',
     wf_offsetmap m -> wf_vou v ->
     fn le exact validity offsets size v plevel m = Value m' ->
     wf_offsetmap m' /\ om_size m' = om_size m) /\
  (forall le exact validity offsets size v plevel m lo hi,
     trim_by_validity offsets size validity = TrOverlap lo hi ->
     fn le exact validity offsets size v plevel m = Value m) /\
  (forall le exact validity offsets size v plevel m lo hi m' M,
     wf_offsetmap m -> wf_vou v ->
     trim_by_validity offsets size validity = TrOverlap lo hi ->
     fn le exact validity offsets size v plevel m = Value m' ->
     gamma_offsetmap le m' M ->
     gamma_offsetmap le m M) /\
  (forall le validity offsets size v plevel m M o cw,
     wf_offsetmap m -> wf_vou v ->
     is_weak_validity validity = false ->
     trim_by_validity offsets size validity = TrSet [o] ->
     0 < size -> 0 <= o -> o + size <= om_size m ->
     gamma_offsetmap le m M ->
     gamma_v le size v cw ->
     exists m',
       fn le true validity offsets size v plevel m = Value m' /\
       gamma_offsetmap le m' (mem_write_slice M o size cw)).

(** Refutation 2: exact live reproducer from Frama-C 34.0~beta:
    [validity = Known (0, 71)], [exact = false], [offsets = [0..64] 0%4],
    [size = 8], [v = {1}], [dst = 72-bit zero map].
    [buggy_update_under] overwrites [0..71] with [VTop], admitting the
    all-ones concrete memory [M_ones] which is NOT in [gamma dst]. *)
Theorem refute_buggy_update_under_overlap :
  ~ update_under_spec buggy_update_under.
Proof.
  intros [_ [_ [Hno_overapprox _]]].
  set (val := VKnown 0 71).
  set (offs := IRange (Some 0) (Some 64) 0 4).
  set (v := vou_singleton 1).
  set (dst := om_create_isotropic 72 vou_zero).
  set (M_ones := (fun _ : Z => CB_bit true) : mem).
  assert (Hwf_dst : wf_offsetmap dst)
    by (apply om_create_isotropic_wf; apply vou_zero_wf).
  assert (Hwf_v : wf_vou v) by apply vou_singleton_wf.
  assert (Htrim : trim_by_validity offs 8 val = TrOverlap 0 71) by reflexivity.
  assert (Hcall : buggy_update_under true false val offs 8 v 100 dst =
                  Value [mk_slice 0 71 0 1 (mk_vou (mk_v_flags true false) VTop)]).
  { vm_compute. reflexivity. }
  assert (Hg_top : gamma_offsetmap true
                     [mk_slice 0 71 0 1 (mk_vou (mk_v_flags true false) VTop)] M_ones).
  { constructor; [| constructor].
    intros w0 _ _ _.
    exists (fun _ => CB_bit true). split.
    - intros k Hk. exact I.
    - intros p _. reflexivity. }
  pose proof (Hno_overapprox true false val offs 8 v 100 dst 0 71
                [mk_slice 0 71 0 1 (mk_vou (mk_v_flags true false) VTop)] M_ones
                Hwf_dst Hwf_v Htrim Hcall Hg_top) as Hg_dst.
  unfold dst, om_create_isotropic, gamma_offsetmap in Hg_dst.
  simpl in Hg_dst. inversion Hg_dst as [| ? ? Hs _]; subst.
  unfold gamma_slice in Hs; simpl in Hs.
  specialize (Hs 0 ltac:(reflexivity) ltac:(lia) ltac:(lia)).
  destruct Hs as [cw [Hcw Heq]].
  specialize (Heq 0 ltac:(lia)).
  specialize (Hcw 0 ltac:(lia)).
  unfold M_ones in Heq. simpl in Heq. rewrite <- Heq in Hcw.
  simpl in Hcw. discriminate.
Qed.

(** Fixed [om_update_under] satisfies the full [update_under_spec]. *)
Theorem fixed_update_under_satisfies_spec :
  update_under_spec om_update_under.
Proof.
  unfold update_under_spec. split; [| split; [| split]].
  - exact om_update_under_wf.
  - exact om_update_under_overlap_unchanged.
  - intros le exact validity offsets size v plevel m lo hi m' M _ _ Htr Hcall Hgm'.
    rewrite (om_update_under_overlap_unchanged le exact validity offsets size v plevel m lo hi Htr)
      in Hcall.
    inversion Hcall; subst m'. exact Hgm'.
  - exact om_update_under_sound_exact.
Qed.

(** ========================================================================= *)
(** Part 3: Bug 3 - Frama-C 34.0~beta cvalue.ml:714-715                       *)
(**   V_Or_Uninitialized.widen copies flags from t2 and drops t1's flags      *)
(** ========================================================================= *)

(** Faithful model of Frama-C 34.0~beta [cvalue.ml:714-715]:
    [create (get_flags t2) (V.widen (get_v t1) (get_v t2))] -- copies
    [vou_flags v2] verbatim instead of joining [v_init]/[v_esc] flags. *)
Definition buggy_vou_widen (v1 v2 : v_or_uninit) : v_or_uninit :=
  if vou_is_bottom v1 then v2
  else if vou_is_bottom v2 then v1
  else mk_vou (vou_flags v2) (v_scalar_widen (vou_val v1) (vou_val v2)).

(** Soundness specification for [V_Or_Uninitialized.widen] matching
    [offsetmap_lattice_with_isotropy.ml:21] ("widen is an over-approximation
    of join v1 v2"). *)
Definition vou_widen_spec (fn : v_or_uninit -> v_or_uninit -> v_or_uninit) : Prop :=
  (forall v1 v2, wf_vou v1 -> wf_vou v2 -> wf_vou (fn v1 v2)) /\
  (forall v1 v2, wf_vou v1 -> wf_vou v2 ->
     vou_is_included (vou_join v1 v2) (fn v1 v2) = true) /\
  (forall le w v1 v2 cw, wf_vou v1 -> wf_vou v2 -> 0 < w ->
     gamma_v le w v1 cw -> gamma_v le w (fn v1 v2) cw) /\
  (forall le w v1 v2 cw, wf_vou v1 -> wf_vou v2 -> 0 < w ->
     gamma_v le w v2 cw -> gamma_v le w (fn v1 v2) cw).

(** Refutation 3: exact live reproducer from Frama-C 34.0~beta:
    [v1 = C_uninit_noesc {0}], [v2 = C_init_noesc {1}].
    [buggy_vou_widen v1 v2] returns [C_init_noesc [0..+oo]], dropping
    [CB_uninit] so [vou_is_included (vou_join v1 v2) w = false] and the
    uninitialized concrete word [fun _ => CB_uninit] is lost. *)
Theorem refute_buggy_v_or_uninit_widen :
  ~ vou_widen_spec buggy_vou_widen.
Proof.
  intros [_ [_ [Hsound_l _]]].
  set (v1 := mk_vou (mk_v_flags false false) VZero).
  set (v2 := vou_singleton 1).
  set (cw_u := (fun _ : Z => CB_uninit) : cword).
  assert (Hw1 : wf_vou v1) by exact I.
  assert (Hw2 : wf_vou v2) by apply vou_singleton_wf.
  assert (Hg1 : gamma_v true 8 v1 cw_u).
  { intros k Hk. reflexivity. }
  pose proof (Hsound_l true 8 v1 v2 cw_u Hw1 Hw2 ltac:(lia) Hg1) as Hgw.
  assert (Heq : buggy_vou_widen v1 v2 =
                mk_vou (mk_v_flags true false) (VInt (Some 0) None 0 1)).
  { vm_compute. reflexivity. }
  rewrite Heq in Hgw.
  destruct Hgw as [n [_ Hbits]].
  specialize (Hbits 0 ltac:(lia)).
  unfold cw_u in Hbits. discriminate.
Qed.

(** Fixed [vou_widen] satisfies the full [vou_widen_spec]. *)
Theorem fixed_v_or_uninit_widen_satisfies_spec :
  vou_widen_spec vou_widen.
Proof.
  unfold vou_widen_spec. repeat split.
  - exact vou_widen_wf.
  - exact vou_join_incl_widen.
  - exact vou_widen_sound_l.
  - exact vou_widen_sound_r.
Qed.

(** ========================================================================= *)
(** Part 4: Bug 4 - Frama-C 34.0~beta offsetmap.ml:1666, 1683                 *)
(**   update_itv_with_rem skips topification on weak isotropic writes when    *)
(**   size > new_node_size, dropping concrete mixed old/new bits (240 = 0xF0) *)
(** ========================================================================= *)

(** Faithful model of Frama-C 34.0~beta [offsetmap.ml:1666, 1683] inside
    [update_itv_with_rem] (weak update, [exact = false], [once = false]):
    [new_node_size = sl_hi - sl_lo] (off-by-one: [length - 1]); when
    [vou_is_isotropic v && (new_node_size <? write_size)], Frama-C skips
    topification and keeps [(sl_rem, sl_modu)] with [vou_join (sl_val s) v]. *)
Definition buggy_slice_weak_update_iso (write_size : Z) (v : v_or_uninit) (s : slice) : slice :=
  let new_node_size := sl_hi s - sl_lo s in
  if vou_is_isotropic (sl_val s) && vou_is_isotropic v then
    mk_slice (sl_lo s) (sl_hi s) 0 1 (vou_join (sl_val s) v)
  else if vou_is_isotropic v && (new_node_size <? write_size) then
    mk_norm_slice (sl_lo s) (sl_hi s) (sl_rem s) (sl_modu s) (vou_join (sl_val s) v)
  else
    mk_slice (sl_lo s) (sl_hi s) 0 1 (vou_join (vou_topify (sl_val s)) (vou_topify v)).

Fixpoint buggy_om_add_weak_iso_aux (lo hi write_size : Z) (v : v_or_uninit) (m : offsetmap)
  : offsetmap :=
  match m with
  | [] => []
  | s :: tl =>
      let tl' := buggy_om_add_weak_iso_aux lo hi write_size v tl in
      if (sl_hi s <? lo) || (hi <? sl_lo s) then
        cons_coalesce s tl'
      else
        let a := Z.max (sl_lo s) lo in
        let b := Z.min (sl_hi s) hi in
        let mid := buggy_slice_weak_update_iso write_size v (slice_restrict s a b) in
        let after_mid :=
          if b <? sl_hi s then cons_coalesce (slice_restrict s (b + 1) (sl_hi s)) tl'
          else tl' in
        let with_mid := cons_coalesce mid after_mid in
        if sl_lo s <? a then cons_coalesce (slice_restrict s (sl_lo s) (a - 1)) with_mid
        else with_mid
  end.

Definition buggy_om_add_weak_iso (lo hi write_size : Z) (v : v_or_uninit) (m : offsetmap)
  : offsetmap :=
  let sz := om_size m in
  if (hi <? lo) || (sz <=? 0) then m
  else buggy_om_add_weak_iso_aux lo hi write_size v m.

Definition fixed_om_add_weak_iso (lo hi _write_size : Z) (v : v_or_uninit) (m : offsetmap)
  : offsetmap :=
  om_add false lo hi 0 1 v m.

(** Soundness specification for a weak isotropic write of width [write_size]
    anywhere inside [[lo .. hi]]: MUST remain sound for EVERY concrete write
    of width [write_size] at ANY offset [o] with [[o .. o + write_size - 1] <= [lo .. hi]]. *)
Definition om_add_weak_isotropic_spec
  (fn : Z -> Z -> Z -> v_or_uninit -> offsetmap -> offsetmap) : Prop :=
  (forall lo hi w v m,
     wf_offsetmap m -> wf_vou v ->
     wf_offsetmap (fn lo hi w v m) /\ om_size (fn lo hi w v m) = om_size m) /\
  (forall le lo hi w v m M o cw,
     wf_offsetmap m -> wf_vou v ->
     vou_is_isotropic v = true ->
     0 < w -> lo <= o -> o + w - 1 <= hi ->
     0 <= o -> o + w <= om_size m ->
     gamma_offsetmap le m M ->
     gamma_v le w v cw ->
     gamma_offsetmap le (fn lo hi w v m) (mem_write_slice M o w cw)).

(** Refutation 4: exact 16-bit live reproducer for Frama-C 34.0~beta
    [bug_update_itv_isotropic]:
    [m1 = [0..3]->{0}; [4..11]->(rem=0, modu=8, {-1}); [12..15]->{0}]
    (all 8 bits of [-1] in two's complement are [1], i.e. [0xFF]).
    Weakly writing 8-bit isotropic [{0}] over [[0..15]] with concrete write at
    [o = 0] ([0..7]) overwrites bits [4..7] with [0] while preserving bits
    [8..11] = [0xF], producing bit pattern [0xF0] (unsigned [240] / signed [-16]).
    [buggy_om_add_weak_iso] keeps [[4..11] -> (rem=0, modu=8, [-1..0])], whose
    only integers are [-1] (bit 0 = true) and [0] (bit 4 = false) -- dropping
    the concrete mixed word [0xF0]! *)
Theorem refute_buggy_update_itv_isotropic :
  ~ om_add_weak_isotropic_spec buggy_om_add_weak_iso.
Proof.
  intros [_ Hsound].
  set (s0 := mk_slice 0 3 0 1 vou_zero).
  set (s1 := mk_slice 4 11 0 8 (vou_singleton (-1))).
  set (s2 := mk_slice 12 15 0 1 vou_zero).
  set (m1 := ([s0; s1; s2] : offsetmap)).
  set (M := (fun p : Z => if (4 <=? p) && (p <=? 11) then CB_bit true else CB_bit false) : mem).
  assert (Hwf_m1 : wf_offsetmap m1).
  { unfold m1, s0, s1, s2, wf_offsetmap, wf_slices_from, wf_slice, wf_vou, wf_v_scalar,
           vou_zero, vou_singleton, mk_v_int, slices_can_coalesce, vou_eqb.
    simpl. repeat split; try lia; try discriminate; reflexivity. }
  assert (Hg_m1 : gamma_offsetmap true m1 M).
  { unfold m1, gamma_offsetmap. constructor; [| constructor; [| constructor; [| constructor]]].
    - intros w0 _ Hw0hi Hw0lo. exists cword_zero. split.
      + intros k Hk. reflexivity.
      + intros p Hp. unfold s0, M, cword_zero in *. simpl in *.
        replace (4 <=? p) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
    - intros w0 Hmod Hw0hi Hw0lo.
      unfold s1, abs_rem in *. simpl in *.
      assert (Hw0 : w0 = 4).
      { pose proof (Z.div_mod w0 8 ltac:(lia)) as Hdm.
        change (4 mod 8) with 4 in Hmod. rewrite Hmod in Hdm. lia. }
      subst w0.
      exists (cword_of_Z true 8 (-1)). split.
      + unfold vou_singleton, mk_v_int; simpl.
        exists (-1). split; [simpl; repeat split; try lia; reflexivity |].
        intros k Hk. reflexivity.
      + intros p Hp. unfold M, cword_of_Z, bit_pos.
        replace (4 <=? p) with true by (symmetry; apply Z.leb_le; lia).
        replace (p <=? 11) with true by (symmetry; apply Z.leb_le; lia).
        simpl. f_equal.
        assert (Hidx : p - 4 = 0 \/ p - 4 = 1 \/ p - 4 = 2 \/ p - 4 = 3 \/
                       p - 4 = 4 \/ p - 4 = 5 \/ p - 4 = 6 \/ p - 4 = 7) by lia.
        destruct Hidx as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]; reflexivity.
    - intros w0 _ Hw0hi Hw0lo. exists cword_zero. split.
      + intros k Hk. reflexivity.
      + intros p Hp. unfold s2, M, cword_zero in *. simpl in *.
        replace (p <=? 11) with false by (symmetry; apply Z.leb_gt; lia).
        rewrite andb_false_r. reflexivity. }
  assert (Hsz_m1 : om_size m1 = 16) by reflexivity.
  assert (Hgcw : gamma_v true 8 vou_zero cword_zero).
  { intros k Hk. reflexivity. }
  pose proof (Hsound true 0 15 8 vou_zero m1 M 0 cword_zero
                Hwf_m1 vou_zero_wf eq_refl ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) Hg_m1 Hgcw) as Hg_res.
  assert (Hres_eq : buggy_om_add_weak_iso 0 15 8 vou_zero m1 =
                    [mk_slice 0 3 0 1 vou_zero;
                     mk_slice 4 11 0 8 (mk_vou (mk_v_flags true false) (VInt (Some (-1)) (Some 0) 0 1));
                     mk_slice 12 15 0 1 vou_zero]).
  { vm_compute. reflexivity. }
  rewrite Hres_eq in Hg_res.
  inversion Hg_res as [| ? ? _ Htl]; subst.
  inversion Htl as [| ? ? Hs1' _]; subst.
  unfold gamma_slice in Hs1'; simpl in Hs1'.
  specialize (Hs1' 4 ltac:(reflexivity) ltac:(lia) ltac:(lia)).
  destruct Hs1' as [cw [Hcw Hmatch]].
  destruct Hcw as [n [[Hlo [Hhi _]] Hbits]].
  (* n is in [-1..0], so n = -1 or n = 0! *)
  assert (Hn_cases : n = -1 \/ n = 0) by (simpl in Hlo, Hhi; lia).
  (* Concrete memory at p = 4 (bit 0 of [4..11]) is CB_bit false (overwritten by 0),
     while at p = 8 (bit 4 of [4..11]) is CB_bit true (untouched bit of -1 = 0xFF)! *)
  pose proof (Hmatch 4 ltac:(lia)) as Hm4.
  pose proof (Hmatch 8 ltac:(lia)) as Hm8.
  pose proof (Hbits 0 ltac:(lia)) as Hb0.
  pose proof (Hbits 4 ltac:(lia)) as Hb4.
  unfold mem_write_slice, M, cword_zero in Hm4, Hm8.
  simpl in Hm4, Hm8.
  rewrite <- Hm4 in Hb0. rewrite <- Hm8 in Hb4.
  destruct Hn_cases as [-> | ->]; simpl in *; discriminate.
Qed.

(** Fixed [om_add false lo hi 0 1 v m] satisfies [om_add_weak_isotropic_spec]. *)
Theorem fixed_update_itv_isotropic_satisfies_spec :
  om_add_weak_isotropic_spec fixed_om_add_weak_iso.
Proof.
  unfold om_add_weak_isotropic_spec, fixed_om_add_weak_iso. split.
  - intros lo hi w v m Hwm Hwv. split.
    + apply om_add_wf; assumption.
    + apply om_add_size; assumption.
  - intros le lo hi w v m M o cw Hwm Hwv Hiso Hw Hlo Hhi Ho Hbound Hgm Hgcw.
    apply om_add_weak_isotropic_write_sound; assumption.
Qed.
