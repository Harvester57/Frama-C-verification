(** * BuiltinsMalloc: verified dynamic-allocation builtins of [BuiltinsMem_core].

    Formally verifies Frama-C 34.0~beta Eva Cvalue dynamic-allocation builtins
    ([builtins_malloc.ml]) in Rocq 9.2 on top of [BuiltinsMemTypes],
    [ModelVerified], and [OffsetmapVerified]:
    - Exact [Z] size extraction and overflow checks ([extract_size],
      [alloc_size_ok], [ab_mul_nonneg], [ab_narrow_ok_size]);
    - Heap base allocation and validity widening across all four strategies
      ([AM_Fresh], [AM_FreshWeak], [AM_ByStack], [AM_Imprecise]);
    - Offsetmap extension and initialization ([offsm_with_v],
      [add_uninitialized], [add_zeroes]);
    - Escaping / dangling pointer marking ([make_escaping_vou],
      [make_escaping_offsm], [make_escaping_model]) and weak-safe [free_bases];
    - Total [freeable] and [resolve_bases_to_free] (handling [ABTop] garbled
      mix safely without crashing and counting weak bases with cardinality >= 2);
    - [builtin_malloc], [builtin_vla_alloc], [builtin_alloca], [builtin_calloc],
      [builtin_free], weak-safe [builtin_vla_free] and
      [builtin_free_automatic_bases], [builtin_realloc] (including sound byte
      copying in [AM_Imprecise]), [builtin_reallocarray], and
      [builtin_check_leak].

    All definitions are strictly non-dependent and total (zero [assert false],
    zero [Obj.magic] upon extraction). *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapWrite OffsetmapLattice OffsetmapSlice.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require MemoryZone LocationsSpec LmapModel.
From BuiltinsMemVerified Require Import BuiltinsMemTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Size extraction, exact [Z] overflow checks, interval helpers   *)
(** ========================================================================= *)

Definition ii_is_zero (iv : ival_in) : bool :=
  match iv with
  | IRange (Some a) (Some b) r _ => Z.eqb a 0 && Z.eqb b 0 && Z.eqb r 0
  | _ => false
  end.

Lemma ii_is_zero_sound : forall iv z,
  ii_is_zero iv = true -> gamma_ival_in iv z -> z = 0.
Proof.
  intros [| [a |] [b |] r m] z Hiz Hg; simpl in *; try discriminate.
  rewrite !andb_true_iff, !Z.eqb_eq in Hiz. destruct Hiz as [[-> ->] ->].
  destruct Hg as (H1 & H2 & _). lia.
Qed.

Lemma ii_is_zero_contains_zero : forall iv,
  wf_ival_in iv -> ii_is_zero iv = true -> gamma_ival_in iv 0.
Proof.
  intros [| [a |] [b |] r m] Hwf Hiz; simpl in *; try discriminate.
  rewrite !andb_true_iff, !Z.eqb_eq in Hiz. destruct Hiz as [[-> ->] ->].
  destruct Hwf as (Hm & _). split; [lia | split; [lia | rewrite Z.mod_0_l by lia; reflexivity]].
Qed.

(** Total size extraction in bytes: returns [(smin, smax)] clamped to
    [[0 .. max 0 max_byte_size]].  Unlike upstream [builtins_malloc.ml:111-122],
    never raises [Assert_failure] on negative or unbounded intervals. *)
Definition extract_size (max_byte_size : Z) (sizev_bytes : addr_bytes) : Z * Z :=
  let mx := Z.max 0 max_byte_size in
  match ab_project_ival sizev_bytes with
  | Some (IRange lo hi _ _) =>
      let smin := match lo with
                  | Some a => Z.min mx (Z.max 0 a)
                  | None => 0
                  end in
      let smax := match hi with
                  | Some b => Z.min mx (Z.max smin b)
                  | None => mx
                  end in
      (smin, smax)
  | Some IBot => (0, 0)
  | None => (0, mx)
  end.

Lemma extract_size_bounds : forall max_byte_size sizev smin smax,
  0 <= max_byte_size ->
  extract_size max_byte_size sizev = (smin, smax) ->
  0 <= smin /\ smin <= smax /\ smax <= max_byte_size.
Proof.
  intros mx sizev smin smax Hmx Heq.
  unfold extract_size in Heq.
  rewrite (Z.max_r 0 mx Hmx) in Heq.
  destruct (ab_project_ival sizev) as [[| lo hi r m] |] eqn:Ep;
    inversion Heq; subst; try lia.
  destruct lo as [a |], hi as [b |]; lia.
Qed.

Lemma extract_size_sound : forall max_byte_size sizev smin smax sz,
  0 <= sz <= max_byte_size ->
  gamma_addr sizev base_null sz ->
  extract_size max_byte_size sizev = (smin, smax) ->
  smin <= sz /\ sz <= smax.
Proof.
  intros mx sizev smin smax sz Hsz Hg Heq.
  unfold extract_size in Heq.
  assert (Hmx : 0 <= mx) by lia.
  rewrite (Z.max_r 0 mx Hmx) in Heq.
  destruct (ab_project_ival sizev) as [iv |] eqn:Ep.
  - pose proof (ab_project_ival_sound sizev iv sz Ep Hg) as Hiv.
    destruct iv as [| lo hi r m]; [contradiction |].
    inversion Heq; subst. destruct Hiv as (Hlo & Hhi & _).
    destruct lo as [a |], hi as [b |]; simpl in *; lia.
  - inversion Heq; subst. lia.
Qed.

Definition zero_to_max_bytes (max_byte_size : Z) : ival_in :=
  ii_mk_range (Some 0) (Some (Z.max 0 max_byte_size)) 0 1.

Lemma zero_to_max_bytes_wf : forall max_byte_size,
  wf_ival_in (zero_to_max_bytes max_byte_size).
Proof. intro mx. apply ii_mk_range_wf. Qed.

Lemma zero_to_max_bytes_iff : forall max_byte_size z,
  0 <= max_byte_size ->
  (gamma_ival_in (zero_to_max_bytes max_byte_size) z <-> 0 <= z <= max_byte_size).
Proof.
  intros mx z Hmx. unfold zero_to_max_bytes.
  rewrite ii_mk_range_iff by lia. simpl.
  rewrite Z.max_r by lia. rewrite !Z.mod_1_r. lia.
Qed.

Definition ab_mul_nonneg (a b : addr_bytes) : addr_bytes :=
  match ab_project_ival a, ab_project_ival b with
  | Some iv1, Some iv2 => ab_inject_ival (ii_mul_nonneg iv1 iv2)
  | _, _ => ab_top_int
  end.

Lemma ab_top_int_wf : wf_addr ab_top_int.
Proof. apply ab_inject_ival_wf. exact LocationsSpec.ii_top_wf. Qed.

Lemma ab_top_int_sound : forall z, gamma_addr ab_top_int base_null z.
Proof.
  intro z. apply ab_inject_ival_iff. split; [reflexivity | exact (LocationsSpec.ii_top_gamma z)].
Qed.

Lemma ab_singleton_zero_wf : wf_addr ab_singleton_zero.
Proof. apply ab_inject_ival_wf. exact ii_zero_wf. Qed.

Lemma ab_singleton_zero_sound : gamma_addr ab_singleton_zero base_null 0.
Proof. apply ab_inject_ival_iff. split; [reflexivity | apply ii_zero_gamma; reflexivity]. Qed.

Lemma ab_mul_nonneg_wf : forall a b, wf_addr (ab_mul_nonneg a b).
Proof.
  intros a b. unfold ab_mul_nonneg.
  destruct (ab_project_ival a) as [iv1 |], (ab_project_ival b) as [iv2 |];
    try apply ab_top_int_wf.
  apply ab_inject_ival_wf. apply ii_mul_nonneg_wf.
Qed.

Lemma ab_mul_nonneg_sound : forall a b x y,
  0 <= x -> 0 <= y ->
  gamma_addr a base_null x -> gamma_addr b base_null y ->
  gamma_addr (ab_mul_nonneg a b) base_null (x * y).
Proof.
  intros a b x y Hx Hy Ha Hb. unfold ab_mul_nonneg.
  destruct (ab_project_ival a) as [iv1 |] eqn:Ea,
           (ab_project_ival b) as [iv2 |] eqn:Eb;
    try apply ab_top_int_sound.
  apply ab_inject_ival_iff. split; [reflexivity |].
  apply ii_mul_nonneg_sound;
    [exact Hx | exact Hy | eapply ab_project_ival_sound; eauto | eapply ab_project_ival_sound; eauto].
Qed.

(** Exact mathematical [Z] overflow check for [calloc] and [reallocarray]. *)
Definition alloc_size_ok (max_byte_size : Z) (intended_size : addr_bytes) : freeable_truth :=
  let ok := zero_to_max_bytes max_byte_size in
  match ab_project_ival intended_size with
  | Some iv =>
      if ii_is_included iv ok then FT_True
      else if ii_intersects iv ok then FT_Unknown
      else FT_False
  | None => FT_Unknown
  end.

Lemma alloc_size_ok_sound_true : forall max_byte_size intended sz,
  0 <= max_byte_size -> wf_addr intended ->
  alloc_size_ok max_byte_size intended = FT_True ->
  gamma_addr intended base_null sz ->
  0 <= sz <= max_byte_size.
Proof.
  intros mx intended sz Hmx Hwa Hok Hg.
  unfold alloc_size_ok in Hok.
  destruct (ab_project_ival intended) as [iv |] eqn:Ep; [| discriminate].
  destruct (ii_is_included iv (zero_to_max_bytes mx)) eqn:Einc;
    [| destruct (ii_intersects iv (zero_to_max_bytes mx)); discriminate].
  apply (zero_to_max_bytes_iff mx sz Hmx).
  eapply ii_is_included_sound.
  - eapply ab_project_ival_wf; eassumption.
  - apply zero_to_max_bytes_wf.
  - exact Einc.
  - eapply ab_project_ival_sound; eassumption.
Qed.

Lemma alloc_size_ok_sound_false : forall max_byte_size intended sz,
  0 <= max_byte_size -> wf_addr intended ->
  alloc_size_ok max_byte_size intended = FT_False ->
  gamma_addr intended base_null sz ->
  ~ (0 <= sz <= max_byte_size).
Proof.
  intros mx intended sz Hmx Hwa Hok Hg Hbd.
  unfold alloc_size_ok in Hok.
  destruct (ab_project_ival intended) as [iv |] eqn:Ep; [| discriminate].
  destruct (ii_is_included iv (zero_to_max_bytes mx)) eqn:Einc; [discriminate |].
  destruct (ii_intersects iv (zero_to_max_bytes mx)) eqn:Eint; [discriminate |].
  assert (Hiv : wf_ival_in iv) by (eapply ab_project_ival_wf; eassumption).
  assert (Hgz : gamma_ival_in iv sz) by (eapply ab_project_ival_sound; eassumption).
  assert (Hokz : gamma_ival_in (zero_to_max_bytes mx) sz)
    by (apply zero_to_max_bytes_iff; assumption).
  pose proof (ii_intersects_sound iv (zero_to_max_bytes mx) sz Hiv (zero_to_max_bytes_wf mx) Hgz Hokz).
  congruence.
Qed.

Definition ab_narrow_ok_size (max_byte_size : Z) (intended_size : addr_bytes) : addr_bytes :=
  let ok := zero_to_max_bytes max_byte_size in
  match ab_project_ival intended_size with
  | Some iv => ab_inject_ival (LocationsSpec.ii_narrow iv ok)
  | None => ab_inject_ival ok
  end.

Lemma ab_narrow_ok_size_wf : forall max_byte_size intended,
  wf_addr intended -> wf_addr (ab_narrow_ok_size max_byte_size intended).
Proof.
  intros mx intended Hwa. unfold ab_narrow_ok_size.
  destruct (ab_project_ival intended) as [iv |] eqn:Ep.
  - apply ab_inject_ival_wf. apply LocationsSpec.ii_narrow_wf.
    + eapply ab_project_ival_wf; eassumption.
    + apply zero_to_max_bytes_wf.
  - apply ab_inject_ival_wf. apply zero_to_max_bytes_wf.
Qed.

Lemma ab_narrow_ok_size_sound : forall max_byte_size intended sz,
  0 <= sz <= max_byte_size -> wf_addr intended ->
  gamma_addr intended base_null sz ->
  gamma_addr (ab_narrow_ok_size max_byte_size intended) base_null sz.
Proof.
  intros mx intended sz Hsz Hwa Hg. unfold ab_narrow_ok_size.
  assert (Hmx : 0 <= mx) by lia.
  assert (Hokz : gamma_ival_in (zero_to_max_bytes mx) sz)
    by (apply zero_to_max_bytes_iff; assumption).
  destruct (ab_project_ival intended) as [iv |] eqn:Ep.
  - apply ab_inject_ival_iff. split; [reflexivity |].
    apply LocationsSpec.ii_narrow_sound.
    + eapply ab_project_ival_wf; eassumption.
    + apply zero_to_max_bytes_wf.
    + eapply ab_project_ival_sound; eassumption.
    + exact Hokz.
  - apply ab_inject_ival_iff. split; [reflexivity | exact Hokz].
Qed.

(** ========================================================================= *)
(** Section 2: Offsetmap extension, initialization, escaping & uninit maps    *)
(** ========================================================================= *)

(** Extend an offsetmap to [new_size] bits by appending a [vou_top] tail when
    widening a dynamic base's [am_max_alloc].  Sound for any pre-existing
    concrete memory because [vou_top] accepts every concrete bit. *)
Definition om_extend_top (new_size : Z) (om : offsetmap) : offsetmap :=
  let cur_sz := om_size om in
  if new_size <=? cur_sz then om
  else om_append_coalesce om [mk_slice cur_sz (new_size - 1) 0 1 vou_top].

Lemma om_extend_top_tail_wf : forall new_size om,
  om_size om < new_size ->
  match om with
  | [] => wf_slices_from 0 [mk_slice (om_size om) (new_size - 1) 0 1 vou_top]
  | _ :: _ => wf_slices_from (om_last_hi om + 1)
                [mk_slice (om_size om) (new_size - 1) 0 1 vou_top]
  end.
Proof.
  intros new_size om Hgt.
  assert (Hws : wf_slice (mk_slice (om_size om) (new_size - 1) 0 1 vou_top)).
  { unfold wf_slice; simpl. repeat split; try lia; try exact vou_top_wf; intros _; auto. }
  destruct om as [| s tl]; simpl.
  - split; [exact Hws | split; [unfold om_size; simpl; lia | split; exact I]].
  - split; [exact Hws | split; [unfold om_size; reflexivity | split; exact I]].
Qed.

Lemma om_extend_top_wf : forall new_size om,
  wf_offsetmap om -> wf_offsetmap (om_extend_top new_size om).
Proof.
  intros new_size om Hwf. unfold om_extend_top.
  destruct (Z.leb_spec new_size (om_size om)) as [Hle | Hgt]; [exact Hwf |].
  exact (proj1 (om_append_coalesce_wf 0 om [mk_slice (om_size om) (new_size - 1) 0 1 vou_top]
                  (wf_slices_from_raw 0 om Hwf) (om_extend_top_tail_wf new_size om Hgt))).
Qed.

Lemma om_extend_top_size : forall new_size om,
  wf_offsetmap om -> om_size om <= new_size ->
  om_size (om_extend_top new_size om) = new_size.
Proof.
  intros new_size om Hwf Hle. unfold om_extend_top.
  destruct (Z.leb_spec new_size (om_size om)) as [Hle2 | Hgt]; [lia |].
  pose proof (proj2 (om_append_coalesce_wf 0 om [mk_slice (om_size om) (new_size - 1) 0 1 vou_top]
                       (wf_slices_from_raw 0 om Hwf) (om_extend_top_tail_wf new_size om Hgt))) as Hhi.
  unfold om_size at 1. rewrite Hhi by (right; discriminate). simpl. lia.
Qed.

Lemma gamma_slice_top : forall le lo hi M,
  lo <= hi -> gamma_slice le (mk_slice lo hi 0 1 vou_top) M.
Proof.
  intros le lo hi M Hlh w0 _ _ _.
  exists (fun j => M (w0 + j)). split.
  - apply LmapModel.gamma_v_top.
  - intros p _. f_equal. lia.
Qed.

Lemma om_extend_top_sound : forall le new_size om M,
  wf_offsetmap om -> gamma_offsetmap le om M ->
  gamma_offsetmap le (om_extend_top new_size om) M.
Proof.
  intros le new_size om M Hwf Hg. unfold om_extend_top.
  destruct (Z.leb_spec new_size (om_size om)) as [Hle | Hgt]; [exact Hg |].
  apply (proj2 (om_append_coalesce_gamma_iff le 0 om
                  [mk_slice (om_size om) (new_size - 1) 0 1 vou_top] M
                  (wf_slices_from_raw 0 om Hwf) (om_extend_top_tail_wf new_size om Hgt))).
  split; [exact Hg |].
  constructor; [apply gamma_slice_top; lia | constructor].
Qed.

(** Create an offsetmap for [val] initialized with isotropic [v] on
    [[0 .. max_alloc]] and [vou_bottom] beyond [max_alloc]. *)
Definition offsm_with_v (v : v_or_uninit) (val : base_validity) (max_alloc : Z) : offsetmap :=
  match size_from_validity val with
  | Bottom => om_empty
  | Value size =>
      if Z.leb size 0 then om_empty
      else
        let base_om := om_create_isotropic size vou_bottom in
        if Z.ltb max_alloc 0 then base_om
        else
          let hi := Z.min max_alloc (size - 1) in
          om_add true 0 hi 0 1 v base_om
  end.

Lemma offsm_with_v_wf : forall v val max_alloc,
  wf_vou v -> wf_offsetmap (offsm_with_v v val max_alloc).
Proof.
  intros v val max_alloc Hwv. unfold offsm_with_v.
  destruct (size_from_validity val) as [| sz]; [exact om_empty_wf |].
  destruct (Z.leb_spec sz 0); [exact om_empty_wf |].
  destruct (Z.ltb_spec max_alloc 0); [apply om_create_isotropic_wf; exact vou_bottom_wf |].
  apply om_add_wf; [apply om_create_isotropic_wf; exact vou_bottom_wf | exact Hwv].
Qed.

Lemma offsm_with_v_size : forall v val max_alloc sz,
  wf_vou v -> size_from_validity val = Value sz ->
  om_size (offsm_with_v v val max_alloc) = sz.
Proof.
  intros v val max_alloc sz Hwv Hsz.
  pose proof (size_from_validity_nonneg _ _ Hsz) as Hnn.
  unfold offsm_with_v. rewrite Hsz.
  destruct (Z.leb_spec sz 0) as [Hle | Hgt].
  - rewrite LmapModel.om_empty_size. lia.
  - destruct (Z.ltb_spec max_alloc 0).
    + apply LmapModel.om_create_isotropic_size. lia.
    + rewrite om_add_size; [apply LmapModel.om_create_isotropic_size; lia | | exact Hwv].
      apply om_create_isotropic_wf. exact vou_bottom_wf.
Qed.

Lemma offsm_with_v_full_sound : forall le v val max_alloc sz M,
  wf_vou v -> vou_is_isotropic v = true ->
  size_from_validity val = Value sz ->
  sz - 1 <= max_alloc ->
  (forall p, 0 <= p < sz -> gamma_bit v (M p)) ->
  gamma_offsetmap le (offsm_with_v v val max_alloc) M.
Proof.
  intros le v val max_alloc sz M Hwv Hiso Hsz Hma Hbits.
  pose proof (size_from_validity_nonneg _ _ Hsz) as Hnn.
  unfold offsm_with_v. rewrite Hsz.
  destruct (Z.leb_spec sz 0) as [Hle | Hgt]; [constructor |].
  destruct (Z.ltb_spec max_alloc 0) as [Hlt | Hge]; [lia |].
  replace (Z.min max_alloc (sz - 1)) with (sz - 1) by lia.
  unfold om_add.
  assert (Hsz_om : om_size (om_create_isotropic sz vou_bottom) = sz)
    by (apply LmapModel.om_create_isotropic_size; lia).
  rewrite Hsz_om.
  replace ((sz - 1 <? 0) || (sz <=? 0)) with false by (destruct (Z.ltb_spec (sz - 1) 0); destruct (Z.leb_spec sz 0); simpl; lia || reflexivity).
  replace (Z.max 0 0) with 0 by lia.
  replace (Z.min (sz - 1) (sz - 1)) with (sz - 1) by lia.
  replace (sz - 1 <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  unfold om_create_isotropic.
  replace (sz <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
  simpl om_take_before. simpl om_drop_through.
  rewrite Z.leb_refl. simpl om_append_coalesce. simpl cons_coalesce.
  unfold mk_norm_slice. rewrite Hiso.
  constructor; [| constructor].
  intros w0 _ Hw1 Hw2. simpl in Hw1, Hw2.
  exists (fun _ => M w0). split.
  - destruct v as [fl [| | lo hi r m |]]; simpl in *; try discriminate;
      intros k Hk; apply Hbits; lia.
  - intros p Hp. simpl in Hp. assert (p = w0) by lia. subst. reflexivity.
Qed.

(** Escaping / dangling pointer transformation on [v_or_uninit], [offsetmap],
    and [model]. *)
Definition cbit_escape (c c' : cbit) : Prop :=
  c' = c \/ (match c with CB_bit _ => True | _ => False end /\ c' = CB_esc).

Definition mem_escape (M M' : mem) : Prop :=
  forall p, cbit_escape (M p) (M' p).

Definition make_escaping_vou (v : v_or_uninit) : v_or_uninit :=
  if vou_is_bottom v then v
  else mk_vou (mk_v_flags (v_init (vou_flags v)) true) (vou_val v).

Lemma make_escaping_vou_wf : forall v, wf_vou v -> wf_vou (make_escaping_vou v).
Proof.
  intros v Hw. unfold make_escaping_vou.
  destruct (vou_is_bottom v); [exact Hw | exact Hw].
Qed.

Lemma make_escaping_vou_iso : forall v,
  vou_is_isotropic (make_escaping_vou v) = vou_is_isotropic v.
Proof.
  intros [fl sc]. unfold make_escaping_vou, vou_is_isotropic.
  destruct (vou_is_bottom _); reflexivity.
Qed.

Lemma make_escaping_vou_sound : forall le w v cw cw',
  0 < w -> wf_vou v ->
  gamma_v le w v cw ->
  (forall k, 0 <= k < w -> cw' k = cw k \/ cw' k = CB_esc) ->
  gamma_v le w (make_escaping_vou v) cw'.
Proof.
  intros le w [fl sc] cw cw' Hw Hwf Hg Hesc.
  unfold make_escaping_vou.
  destruct (vou_is_bottom (mk_vou fl sc)) eqn:Eb.
  - unfold vou_is_bottom in Eb. simpl in Eb.
    destruct sc; try discriminate.
    rewrite andb_true_iff, negb_true_iff in Eb. destruct Eb as [Hi He].
    exfalso. specialize (Hg 0 ltac:(lia)). destruct (cw 0); simpl in Hg; congruence.
  - destruct sc as [| | lo hi r m |]; simpl in *.
    + intros k Hk. destruct (Hesc k Hk) as [-> | ->]; [| reflexivity].
      specialize (Hg k Hk). destruct (cw k); simpl in *; auto.
    + intros k Hk. destruct (Hesc k Hk) as [-> | ->]; [| reflexivity].
      specialize (Hg k Hk). destruct (cw k); simpl in *; auto.
    + destruct Hg as [n [Hn Hk]]. exists n. split; [exact Hn |].
      intros k Hkr. destruct (Hesc k Hkr) as [-> | ->]; [| reflexivity].
      specialize (Hk k Hkr). destruct (cw k); auto.
    + intros k Hk. destruct (Hesc k Hk) as [-> | ->]; [| reflexivity].
      specialize (Hg k Hk). destruct (cw k); simpl in *; auto.
Qed.

Definition make_escaping_offsm (om : offsetmap) : offsetmap :=
  om_map_on_values make_escaping_vou om.

Lemma make_escaping_offsm_wf : forall om,
  wf_offsetmap om -> wf_offsetmap (make_escaping_offsm om).
Proof.
  intros om Hw. apply om_map_on_values_wf; [exact make_escaping_vou_wf | exact Hw].
Qed.

Lemma make_escaping_offsm_size : forall om,
  wf_offsetmap om -> om_size (make_escaping_offsm om) = om_size om.
Proof.
  intros om Hw. apply om_map_on_values_size; [exact make_escaping_vou_wf | exact Hw].
Qed.

(** Generic slice-preserving value map soundness under pointwise bit weakening
    (used for both [make_escaping_offsm] and [om_mark_uninit]). *)
Lemma om_map_on_values_bit_weak_sound :
  forall le (f : v_or_uninit -> v_or_uninit) (P : cbit -> Prop) om M M',
  (forall v, wf_vou v -> wf_vou (f v)) ->
  (forall v, vou_is_isotropic (f v) = vou_is_isotropic v) ->
  (forall w v cw cw', 0 < w -> wf_vou v -> gamma_v le w v cw ->
     (forall k, 0 <= k < w -> cw' k = cw k \/ P (cw' k)) ->
     gamma_v le w (f v) cw') ->
  (forall p, M' p = M p \/ P (M' p)) ->
  wf_offsetmap om ->
  gamma_offsetmap le om M ->
  gamma_offsetmap le (om_map_on_values f om) M'.
Proof.
  intros le f P om M M' Hfw Hiso Hfv Hbit Hwf Hg.
  assert (Haux : forall start l,
    raw_wf_from start l ->
    gamma_offsetmap le l M ->
    wf_slices_from start (om_map_on_values f l) /\
    gamma_offsetmap le (om_map_on_values f l) M').
  { intros start l. revert start.
    induction l as [| s tl IH]; intros start Hrw Hgl; simpl in *.
    - split; [exact I | constructor].
    - destruct Hrw as (Hws & Hlo & Htl).
      inversion Hgl as [| ? ? Hgs Hgtl]; subst.
      destruct (IH (sl_hi s + 1) Htl Hgtl) as [Hwf_tl Hg_tl].
      set (s' := mk_norm_slice (sl_lo s) (sl_hi s) (sl_rem s) (sl_modu s) (f (sl_val s))).
      assert (Hws' : wf_slice s').
      { destruct Hws as (Hlh & Hm & Hr & Hwv & _).
        apply mk_norm_slice_wf; [exact Hlh | apply Hfw; exact Hwv]. }
      assert (Hs'_fields :
        sl_lo s' = sl_lo s /\ sl_hi s' = sl_hi s /\
        sl_modu s' = sl_modu s /\ sl_rem s' = sl_rem s /\
        sl_val s' = f (sl_val s)).
      { destruct Hws as (Hlh & Hm & Hr & Hwv & His).
        unfold s', mk_norm_slice. rewrite Hiso.
        destruct (vou_is_isotropic (sl_val s)) eqn:Ei.
        - destruct (His eq_refl) as [Hr0 Hm1]. simpl. repeat split; lia.
        - replace (sl_modu s <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hm).
          simpl. rewrite Z.mod_small by exact Hr. repeat split; reflexivity. }
      destruct Hs'_fields as (Elo & Ehi & Emod & Erem & Eval).
      assert (Hgs' : gamma_slice le s' M').
      { intros w0 Hmod Hw1 Hw2.
        rewrite Elo, Ehi, Emod in *.
        assert (Habs : abs_rem s' = abs_rem s).
        { unfold abs_rem. rewrite Elo, Erem, Emod. reflexivity. }
        rewrite Habs in Hmod.
        destruct (Hgs w0 Hmod Hw1 Hw2) as [cw [Hgcw Hmp]].
        set (cw' := fun j =>
          if (Z.max (sl_lo s) w0 <=? w0 + j) &&
             (w0 + j <=? Z.min (sl_hi s) (w0 + sl_modu s - 1))
          then M' (w0 + j) else cw j).
        exists cw'. split.
        - rewrite Eval. destruct Hws as (_ & Hm & _ & Hwv & _).
          eapply Hfv; [exact Hm | exact Hwv | exact Hgcw |].
          intros k Hk. unfold cw'.
          destruct ((Z.max (sl_lo s) w0 <=? w0 + k) &&
                    (w0 + k <=? Z.min (sl_hi s) (w0 + sl_modu s - 1))) eqn:Ein;
            [| left; reflexivity].
          rewrite andb_true_iff, !Z.leb_le in Ein.
          destruct (Hbit (w0 + k)) as [Heq | Hp]; [| right; exact Hp].
          left. rewrite Heq. rewrite Hmp by exact Ein. f_equal. lia.
        - intros p Hp. unfold cw'.
          replace (w0 + (p - w0)) with p by lia.
          replace ((Z.max (sl_lo s) w0 <=? p) &&
                   (p <=? Z.min (sl_hi s) (w0 + sl_modu s - 1))) with true
            by (symmetry; rewrite andb_true_iff, !Z.leb_le; exact Hp).
          reflexivity. }
      split.
      + rewrite <- Elo. apply cons_coalesce_wf; [exact Hws' | rewrite Ehi; exact Hwf_tl].
      + apply (proj2 (cons_coalesce_gamma_iff le s' (om_map_on_values f tl) M'
                        Hws' (ltac:(rewrite Ehi; exact Hwf_tl)))).
        split; [exact Hgs' | exact Hg_tl]. }
  exact (proj2 (Haux 0 om (wf_slices_from_raw 0 om Hwf) Hg)).
Qed.

Lemma make_escaping_offsm_sound : forall le om M M',
  wf_offsetmap om ->
  gamma_offsetmap le om M ->
  (forall p, M' p = M p \/ M' p = CB_esc) ->
  gamma_offsetmap le (make_escaping_offsm om) M'.
Proof.
  intros le om M M' Hwf Hg Hesc.
  eapply om_map_on_values_bit_weak_sound with (P := fun c => c = CB_esc);
    [exact make_escaping_vou_wf | exact make_escaping_vou_iso
     | intros w v cw cw' Hw Hwv Hgcw Hcw'; eapply make_escaping_vou_sound; eauto
     | exact Hesc | exact Hwf | exact Hg].
Qed.

Lemma make_escaping_offsm_mono : forall le om M,
  wf_offsetmap om -> gamma_offsetmap le om M ->
  gamma_offsetmap le (make_escaping_offsm om) M.
Proof.
  intros le om M Hwf Hg. eapply make_escaping_offsm_sound; [exact Hwf | exact Hg |].
  intro p. left. reflexivity.
Qed.

Definition make_escaping_model (st : model) : model :=
  match st with
  | MBottom => MBottom
  | MTop => MTop
  | MMap m => MMap (am_map (fun _ om => make_escaping_offsm om) m)
  end.

Lemma make_escaping_model_wf : forall env st,
  wf_model env st -> wf_model env (make_escaping_model st).
Proof.
  intros env [| | m] Hw; simpl in *; try exact I.
  destruct Hw as [Hs Hf].
  apply LmapModel.wf_mmap_intro; [apply am_map_sorted; exact Hs |].
  intros b om Hfind. rewrite am_find_map in Hfind by exact Hs.
  destruct (am_find b m) as [om0 |] eqn:E0; [| discriminate].
  inversion Hfind; subst om.
  destruct (LmapModel.wf_mmap_find env m b om0 (conj Hs Hf) E0) as (Hb & Hwo & Hsz).
  repeat split; [exact Hb | apply make_escaping_offsm_wf; exact Hwo |].
  rewrite make_escaping_offsm_size by exact Hwo. exact Hsz.
Qed.

Lemma default_offsetmap_escape : forall le bi om M M',
  default_offsetmap bi = Value om ->
  gamma_offsetmap le om M ->
  mem_escape M M' ->
  gamma_offsetmap le om M'.
Proof.
  intros le bi om M M' Hdef Hg Hesc.
  unfold default_offsetmap in Hdef.
  destruct (size_from_validity (bi_validity bi)) as [| sz] eqn:Hsz; [discriminate |].
  inversion Hdef; subst om.
  unfold om_create_isotropic in *.
  destruct (Z.leb_spec sz 0); [constructor |].
  inversion Hg as [| ? ? Hgs _]; subst.
  constructor; [| constructor].
  intros w0 Hmod Hw1 Hw2. simpl in Hw1, Hw2.
  destruct (Hgs w0 Hmod Hw1 Hw2) as [cw [Hgcw Hmp]].
  exists (fun _ => M' w0). split.
  - assert (Hmw0 : M w0 = cw 0).
    { rewrite Hmp by (simpl; lia). f_equal. lia. }
    destruct (bi_kind bi); simpl in *;
      pose proof (Hgcw 0 ltac:(lia)) as Hgb; rewrite <- Hmw0 in Hgb;
      (destruct (Hesc w0) as [-> | [Hcb _]];
       [intros k _; exact Hgb
        | destruct (M w0); simpl in Hcb; try contradiction; simpl in Hgb; congruence]).
  - intros p Hp. simpl in Hp. assert (p = w0) by lia. subst. reflexivity.
Qed.

Lemma make_escaping_model_sound : forall env le st cs cs',
  wf_model env st ->
  gamma_model env le st cs ->
  (forall b, 0 <= b -> cs_live cs' b = cs_live cs b) ->
  (forall b, 0 <= b -> cs_live cs' b = true -> mem_escape (cs_mem cs b) (cs_mem cs' b)) ->
  gamma_model env le (make_escaping_model st) cs'.
Proof.
  intros env le [| | m] cs cs' Hw Hg Hlive Hesc; simpl in *; try contradiction; try exact I.
  pose proof (LmapModel.wf_mmap_sorted _ _ Hw) as Hs.
  intros b Hb. specialize (Hg b Hb).
  unfold find_or_default in *. rewrite am_find_map by exact Hs.
  unfold gamma_base in *.
  destruct (bi_validity (env b)) eqn:Ev; try exact I.
  all: destruct Hg as [Hst Hlv]; split;
       [intro Hnk; rewrite Hlive by exact Hb; apply Hst; exact Hnk |
        intro Hlb; pose proof Hlb as Hlb'; rewrite Hlive in Hlb' by exact Hb;
        destruct (Hlv Hlb') as [om [Eom Hgom]];
        destruct (am_find b m) as [om0 |] eqn:E0;
        [inversion Eom; subst om0;
         exists (make_escaping_offsm om); split; [reflexivity |];
         eapply make_escaping_offsm_sound;
         [exact (proj1 (proj2 (LmapModel.wf_mmap_find env m b om Hw E0))) | exact Hgom |];
         intro p; destruct (Hesc b Hb Hlb p) as [Heq | [_ Heq]]; [left | right]; exact Heq
        | exists om; split; [exact Eom |];
          eapply default_offsetmap_escape; [exact Eom | exact Hgom | apply Hesc; assumption]]].
Qed.

(** Mark values as possibly uninitialized (preserving [v_esc] and [vou_val]),
    used for sound [realloc] prefix/suffix mixing. *)
Definition vou_mark_uninit (v : v_or_uninit) : v_or_uninit :=
  mk_vou (mk_v_flags false (v_esc (vou_flags v))) (vou_val v).

Lemma vou_mark_uninit_wf : forall v, wf_vou v -> wf_vou (vou_mark_uninit v).
Proof. intros [fl sc] Hw. exact Hw. Qed.

Lemma vou_mark_uninit_iso : forall v,
  vou_is_isotropic (vou_mark_uninit v) = vou_is_isotropic v.
Proof. intros [fl sc]. reflexivity. Qed.

Lemma vou_mark_uninit_sound : forall le w v cw cw',
  0 < w -> wf_vou v ->
  gamma_v le w v cw ->
  (forall k, 0 <= k < w -> cw' k = cw k \/ cw' k = CB_uninit) ->
  gamma_v le w (vou_mark_uninit v) cw'.
Proof.
  intros le w [fl sc] cw cw' Hw Hwf Hg Hu.
  destruct sc as [| | lo hi r m |]; simpl in *.
  - intros k Hk. destruct (Hu k Hk) as [-> | ->]; [| reflexivity].
    specialize (Hg k Hk). destruct (cw k); simpl in *; auto.
  - intros k Hk. destruct (Hu k Hk) as [-> | ->]; [| reflexivity].
    specialize (Hg k Hk). destruct (cw k); simpl in *; auto.
  - destruct Hg as [n [Hn Hk]]. exists n. split; [exact Hn |].
    intros k Hkr. destruct (Hu k Hkr) as [-> | ->]; [| reflexivity].
    specialize (Hk k Hkr). destruct (cw k); auto.
  - intros k Hk. destruct (Hu k Hk) as [-> | ->]; [| reflexivity].
    specialize (Hg k Hk). destruct (cw k); simpl in *; auto.
Qed.

Definition om_mark_uninit (om : offsetmap) : offsetmap :=
  om_map_on_values vou_mark_uninit om.

Lemma om_mark_uninit_wf : forall om,
  wf_offsetmap om -> wf_offsetmap (om_mark_uninit om).
Proof.
  intros om Hw. apply om_map_on_values_wf; [exact vou_mark_uninit_wf | exact Hw].
Qed.

Lemma om_mark_uninit_size : forall om,
  wf_offsetmap om -> om_size (om_mark_uninit om) = om_size om.
Proof.
  intros om Hw. apply om_map_on_values_size; [exact vou_mark_uninit_wf | exact Hw].
Qed.

Lemma om_mark_uninit_sound : forall le om M M',
  wf_offsetmap om ->
  gamma_offsetmap le om M ->
  (forall p, M' p = M p \/ M' p = CB_uninit) ->
  gamma_offsetmap le (om_mark_uninit om) M'.
Proof.
  intros le om M M' Hwf Hg Hu.
  eapply om_map_on_values_bit_weak_sound with (P := fun c => c = CB_uninit);
    [exact vou_mark_uninit_wf | exact vou_mark_uninit_iso
     | intros w v cw cw' Hw Hwv Hgcw Hcw'; eapply vou_mark_uninit_sound; eauto
     | exact Hu | exact Hwf | exact Hg].
Qed.

(** Add isotropic value [v] to base [b] in [st], joining with any existing
    offsetmap when reusing a weak base. *)
Definition add_v (v : v_or_uninit) (st : alloc_state) (b : base_id)
  (max_valid_bits : Z) : alloc_state :=
  let he := as_heap st in
  let env := heap_model_env he in
  let val := bi_validity (env b) in
  match size_from_validity val with
  | Bottom => st
  | Value sz =>
      let eff_max := Z.max max_valid_bits (sz - 1) in
      let offsm := offsm_with_v v val eff_max in
      match as_model st with
      | MBottom => st
      | MTop => st
      | MMap mm =>
          let new_offsm :=
            match am_find b mm with
            | Some cur => om_join offsm cur
            | None => offsm
            end in
          mk_alloc_state he (LmapModel.m_add_base b new_offsm (MMap mm))
      end
  end.

Definition add_uninitialized (st : alloc_state) (b : base_id) (max_valid_bits : Z) : alloc_state :=
  add_v vou_uninitialized st b max_valid_bits.

Definition add_zeroes (st : alloc_state) (b : base_id) (max_valid_bits : Z) : alloc_state :=
  add_v vou_zero st b max_valid_bits.

Lemma add_v_heap : forall v st b mv, as_heap (add_v v st b mv) = as_heap st.
Proof.
  intros v [he [| | mm]] b mv; unfold add_v; simpl;
    destruct (size_from_validity _); reflexivity.
Qed.

Lemma add_v_wf : forall v st b mv,
  wf_vou v -> 0 <= b -> wf_alloc_state st -> wf_alloc_state (add_v v st b mv).
Proof.
  intros v [he m] b mv Hwv Hb [Hhe Hmod].
  unfold wf_alloc_state, add_v; cbn [as_heap as_model] in *.
  destruct (size_from_validity (bi_validity (heap_model_env he b))) as [| sz] eqn:Hsz;
    [split; assumption |].
  destruct m as [| | mm]; [split; assumption | split; assumption |].
  cbn [as_heap as_model].
  split; [exact Hhe |].
  set (offsm := offsm_with_v v (bi_validity (heap_model_env he b)) (Z.max mv (sz - 1))).
  assert (Hwo : wf_offsetmap offsm) by (apply offsm_with_v_wf; exact Hwv).
  assert (Hso : om_size offsm = sz) by (apply offsm_with_v_size; assumption).
  apply LmapModel.m_add_base_wf; [exact Hmod |].
  destruct (am_find b mm) as [cur |] eqn:Ecur.
  - destruct (LmapModel.wf_mmap_find _ _ _ _ Hmod Ecur) as (_ & Hwc & Hsc).
    assert (Hsz_eq : om_size offsm = om_size cur).
    { rewrite Hsz in Hsc. inversion Hsc. lia. }
    repeat split; [exact Hb | apply om_join_wf; assumption |].
    rewrite om_join_size by assumption. rewrite Hso. exact Hsz.
  - repeat split; [exact Hb | exact Hwo | rewrite Hso; exact Hsz].
Qed.

Lemma add_v_sound_new : forall le v st b mv cs cs',
  wf_vou v -> vou_is_isotropic v = true ->
  0 <= b -> wf_alloc_state st ->
  bi_validity (heap_model_env (as_heap st) b) <> VInvalid ->
  cs_live cs' b = true ->
  LmapModel.cs_agree_except cs cs' b ->
  match as_model st with
  | MBottom => False
  | MTop => True
  | MMap mm =>
      forall b', 0 <= b' -> b' <> b ->
        gamma_base le (heap_model_env (as_heap st) b')
          (find_or_default (heap_model_env (as_heap st)) b' mm)
          (cs_live cs b') (cs_mem cs b')
  end ->
  (forall p, gamma_bit v (cs_mem cs' b p)) ->
  gamma_model (heap_model_env (as_heap st)) le (as_model (add_v v st b mv)) cs'.
Proof.
  intros le v [he m] b mv cs cs' Hwv Hiso Hb [Hhe Hmod] Hninv Hlive' Hagr Hother Hbits.
  destruct m as [| | mm]; [contradiction | |].
  - unfold add_v; simpl. destruct (size_from_validity _); exact I.
  - pose proof (wf_heap_model_env he Hhe b Hb) as [Hwfv _].
    destruct (size_from_validity (bi_validity (heap_model_env he b))) as [| sz] eqn:Hsz.
    { exfalso. destruct (bi_validity (heap_model_env he b)) eqn:Ev;
        simpl in *; try discriminate; try contradiction;
        destruct Hwfv as [? ?];
        match goal with
        | H : (if 0 <=? ?x then Value ?x else Bottom) = Bottom |- _ =>
            destruct (Z.leb_spec 0 x); [discriminate | lia]
        end. }
    unfold add_v; simpl in *. rewrite Hsz.
    set (offsm := offsm_with_v v (bi_validity (heap_model_env he b)) (Z.max mv (sz - 1))).
    assert (Hwo : wf_offsetmap offsm) by (apply offsm_with_v_wf; exact Hwv).
    assert (Hso : om_size offsm = sz) by (apply offsm_with_v_size; assumption).
    assert (Hgo : gamma_offsetmap le offsm (cs_mem cs' b)).
    { eapply offsm_with_v_full_sound; [exact Hwv | exact Hiso | exact Hsz | lia |].
      intros p _. apply Hbits. }
    assert (Hgm : gamma_offsetmap le
                    (match am_find b mm with Some cur => om_join offsm cur | None => offsm end)
                    (cs_mem cs' b)).
    { destruct (am_find b mm) as [cur |] eqn:Ecur; [| exact Hgo].
      destruct (LmapModel.wf_mmap_find _ _ _ _ Hmod Ecur) as (_ & Hwc & Hsc).
      rewrite Hsz in Hsc. inversion Hsc.
      apply om_join_sound_l; [exact Hwo | exact Hwc | lia | exact Hgo]. }
    intros b' Hb'.
    rewrite LmapModel.fod_add by (eapply LmapModel.wf_mmap_sorted; exact Hmod).
    destruct (Z.eqb_spec b b') as [Eb | Eb].
    + subst b'. unfold gamma_base.
      destruct (bi_validity (heap_model_env he b)); try exact I;
        (split; [intros _; exact Hlive' | intros _; eexists; split; [reflexivity | exact Hgm]]).
    + destruct (Hagr b' ltac:(congruence)) as [Hl Hm].
      apply (LmapModel.gamma_base_agree _ _ _ cs cs' b' Hl Hm).
      apply Hother; [exact Hb' | congruence].
Qed.

Lemma add_v_sound_keep : forall le v st b mv cs,
  wf_vou v ->
  0 <= b -> wf_alloc_state st ->
  gamma_model (heap_model_env (as_heap st)) le (as_model st) cs ->
  (match as_model st with
   | MMap mm => am_find b mm <> None \/ cs_live cs b = false
   | _ => True
   end) ->
  gamma_model (heap_model_env (as_heap st)) le (as_model (add_v v st b mv)) cs.
Proof.
  intros le v [he m] b mv cs Hwv Hb [Hhe Hmod] Hg Hbd.
  destruct m as [| | mm]; [contradiction | |].
  - unfold add_v; simpl. destruct (size_from_validity _); exact I.
  - unfold add_v; simpl in *.
    destruct (size_from_validity (bi_validity (heap_model_env he b))) as [| sz] eqn:Hsz;
      [exact Hg |].
    set (offsm := offsm_with_v v (bi_validity (heap_model_env he b)) (Z.max mv (sz - 1))).
    assert (Hwo : wf_offsetmap offsm) by (apply offsm_with_v_wf; exact Hwv).
    assert (Hso : om_size offsm = sz) by (apply offsm_with_v_size; assumption).
    intros b' Hb'.
    rewrite LmapModel.fod_add by (eapply LmapModel.wf_mmap_sorted; exact Hmod).
    destruct (Z.eqb_spec b b') as [Eb | Eb]; [| exact (Hg b' Hb')].
    subst b'. specialize (Hg b Hb). unfold find_or_default in Hg.
    destruct (am_find b mm) as [cur |] eqn:Ecur.
    + destruct (LmapModel.wf_mmap_find _ _ _ _ Hmod Ecur) as (_ & Hwc & Hsc).
      rewrite Hsz in Hsc. inversion Hsc.
      unfold gamma_base in *.
      destruct (bi_validity (heap_model_env he b)); try exact I;
        (destruct Hg as [Hst Hlv]; split; [exact Hst |];
         intro Hlb; destruct (Hlv Hlb) as [om [Eom Hgom]]; inversion Eom; subst om;
         eexists; split; [reflexivity | apply om_join_sound_r; [exact Hwo | exact Hwc | lia | exact Hgom]]).
    + destruct Hbd as [Hcon | Hdead]; [contradiction |].
      unfold gamma_base in *.
      destruct (bi_validity (heap_model_env he b)); try exact I;
        (destruct Hg as [Hst _]; split; [exact Hst | intro Hc; congruence]).
Qed.



(** ========================================================================= *)
(** Section 3: Heap environment queries and base allocation                   *)
(** ========================================================================= *)

Definition is_dyn_base (he : heap_env) (b : base_id) : bool :=
  match am_find b (he_dyn he) with
  | Some _ => true
  | None => false
  end.

Definition is_malloc_base (he : heap_env) (b : base_id) : bool :=
  match am_find b (he_dyn he) with
  | Some m => negb (is_auto_region (am_region m))
  | None => false
  end.

Definition is_weak_base (he : heap_env) (b : base_id) : bool :=
  match am_find b (he_dyn he) with
  | Some m => am_weak m
  | None => bi_is_weak (he_base he b)
  end.

Definition get_weakest_base (he : heap_env) (reg : alloc_region) : option base_id :=
  match reg with
  | AR_Malloc => he_weakest_malloc he
  | AR_VLA => he_weakest_vla he
  | AR_Alloca => he_weakest_alloca he
  end.

Definition set_weakest_base (he : heap_env) (reg : alloc_region) (ob : option base_id)
  : heap_env :=
  match reg with
  | AR_Malloc =>
      mk_heap_env (he_base he) (he_dyn he) (he_next_base he)
        ob (he_weakest_vla he) (he_weakest_alloca he)
        (he_max_byte_size he) (he_mlevel he) (he_alloc_returns_null he) (he_alignof he)
  | AR_VLA =>
      mk_heap_env (he_base he) (he_dyn he) (he_next_base he)
        (he_weakest_malloc he) ob (he_weakest_alloca he)
        (he_max_byte_size he) (he_mlevel he) (he_alloc_returns_null he) (he_alignof he)
  | AR_Alloca =>
      mk_heap_env (he_base he) (he_dyn he) (he_next_base he)
        (he_weakest_malloc he) (he_weakest_vla he) ob
        (he_max_byte_size he) (he_mlevel he) (he_alloc_returns_null he) (he_alignof he)
  end.

Definition he_with_dyn (he : heap_env) (dyn' : list (base_id * alloc_meta)) (next' : base_id)
  : heap_env :=
  mk_heap_env (he_base he) dyn' next'
    (he_weakest_malloc he) (he_weakest_vla he) (he_weakest_alloca he)
    (he_max_byte_size he) (he_mlevel he) (he_alloc_returns_null he) (he_alignof he).

Lemma alloc_region_eqb_iff : forall r1 r2, alloc_region_eqb r1 r2 = true <-> r1 = r2.
Proof. intros [] []; simpl; split; congruence || reflexivity. Qed.

Lemma he_dyn_bound_lt : forall he b m,
  wf_heap_env he -> am_find b (he_dyn he) = Some m ->
  0 < b /\ b < he_next_base he /\ wf_alloc_meta m.
Proof.
  intros he b m (_ & Hs & _ & _ & _ & Hf & _) E.
  apply (proj1 (am_find_In _ _ _ _ Hs)) in E.
  rewrite Forall_forall in Hf. exact (Hf (b, m) E).
Qed.

Lemma he_next_base_unbound_dyn : forall he b,
  wf_heap_env he -> he_next_base he <= b -> am_find b (he_dyn he) = None.
Proof.
  intros he b Hwf Hge. destruct (am_find b (he_dyn he)) as [m |] eqn:E; [| reflexivity].
  destruct (he_dyn_bound_lt he b m Hwf E) as (_ & Hlt & _). lia.
Qed.

Lemma he_next_base_unbound_model : forall he mm b,
  wf_heap_env he -> wf_model (heap_model_env he) (MMap mm) ->
  he_next_base he <= b -> am_find b mm = None.
Proof.
  intros he mm b Hhe Hmod Hge. destruct (am_find b mm) as [om |] eqn:E; [| reflexivity].
  destruct (LmapModel.wf_mmap_find _ _ _ _ Hmod E) as (_ & _ & Hsz).
  unfold heap_model_env in Hsz.
  rewrite (he_next_base_unbound_dyn he b Hhe Hge) in Hsz.
  destruct Hhe as (_ & _ & _ & _ & _ & _ & Hinv & _).
  destruct (Hinv b Hge) as [_ Ev]. rewrite Ev in Hsz. discriminate.
Qed.

(** Allocate a fresh dynamic base [he_next_base he]. *)
Definition alloc_fresh (weak : bool) (reg : alloc_region) (stack_id : Z)
  (sizev : addr_bytes) (st : alloc_state) : base_id * Z * alloc_state :=
  let he := as_heap st in
  let '(smin, smax) := extract_size (he_max_byte_size he) sizev in
  let min_alloc := 8 * smin - 1 in
  let max_alloc := 8 * smax - 1 in
  let b := he_next_base he in
  let meta := mk_alloc_meta reg weak min_alloc max_alloc stack_id in
  let he' := he_with_dyn he (am_add b meta (he_dyn he)) (b + 1) in
  (b, max_alloc, mk_alloc_state he' (as_model st)).

(** Widen an existing dynamic base's validity and extend its model offsetmap
    when [am_max_alloc] grows so [wf_alloc_state] is preserved immediately. *)
Definition update_variable_validity (make_weak : bool) (b : base_id)
  (sizev : addr_bytes) (st : alloc_state) : base_id * Z * alloc_state :=
  let he := as_heap st in
  let '(smin, smax) := extract_size (he_max_byte_size he) sizev in
  let req_min := 8 * smin - 1 in
  let req_max := 8 * smax - 1 in
  match am_find b (he_dyn he) with
  | Some m =>
      let new_weak := am_weak m || make_weak in
      let new_min := Z.min (am_min_alloc m) req_min in
      let new_max := Z.max (am_max_alloc m) req_max in
      let m' := mk_alloc_meta (am_region m) new_weak new_min new_max (am_stack_id m) in
      let he' := he_with_dyn he (am_add b m' (he_dyn he)) (he_next_base he) in
      let mod' :=
        match as_model st with
        | MMap mm =>
            match am_find b mm with
            | Some om => MMap (am_add b (om_extend_top (new_max + 1) om) mm)
            | None => MMap mm
            end
        | other => other
        end in
      (b, req_max, mk_alloc_state he' mod')
  | None => (b, req_max, st)
  end.

(** Allocate or reuse the single weakest base for [reg] ([AM_Imprecise]). *)
Definition alloc_weakest_base (reg : alloc_region) (st : alloc_state)
  : base_id * Z * alloc_state :=
  let he := as_heap st in
  match get_weakest_base he reg with
  | Some b =>
      update_variable_validity true b ab_top_int st
  | None =>
      let b := he_next_base he in
      let max_alloc := 8 * Z.max 0 (he_max_byte_size he) - 1 in
      let meta := mk_alloc_meta reg true (-1) max_alloc (-1) in
      let he1 := he_with_dyn he (am_add b meta (he_dyn he)) (b + 1) in
      let he' := set_weakest_base he1 reg (Some b) in
      (b, max_alloc, mk_alloc_state he' (as_model st))
  end.

Fixpoint alloc_by_stack_loop (nb : Z) (vars : list base_id)
  (reg : alloc_region) (stack_id : Z) (sizev : addr_bytes) (st : alloc_state)
  : base_id * Z * alloc_state :=
  match vars with
  | [] => alloc_fresh false reg stack_id sizev st
  | b :: q =>
      match LmapModel.m_find_base b (as_model st) with
      | LmapModel.BLValue _ | LmapModel.BLTop =>
          if Z.leb (he_mlevel (as_heap st)) nb then
            update_variable_validity true b sizev st
          else
            alloc_by_stack_loop (nb + 1) q reg stack_id sizev st
      | LmapModel.BLUnbound =>
          update_variable_validity false b sizev st
      | LmapModel.BLBottom =>
          alloc_fresh false reg stack_id sizev st
      end
  end.

Definition alloc_by_stack (reg : alloc_region) (stack_id : Z)
  (sizev : addr_bytes) (st : alloc_state) : base_id * Z * alloc_state :=
  let vars :=
    map fst (am_filter (fun _ m => alloc_region_eqb (am_region m) reg &&
                                   Z.eqb (am_stack_id m) stack_id)
                       (he_dyn (as_heap st))) in
  alloc_by_stack_loop 0 vars reg stack_id sizev st.

Definition choose_base_allocation (mode : alloc_mode) (reg : alloc_region)
  (stack_id : Z) (sizev : addr_bytes) (st : alloc_state)
  : base_id * Z * alloc_state :=
  match mode with
  | AM_Fresh => alloc_fresh false reg stack_id sizev st
  | AM_FreshWeak => alloc_fresh true reg stack_id sizev st
  | AM_ByStack => alloc_by_stack reg stack_id sizev st
  | AM_Imprecise => alloc_weakest_base reg st
  end.

(** Unified postcondition for all four allocation strategies. *)
Definition alloc_choice_post (reg : alloc_region) (sizev : addr_bytes)
  (st st1 : alloc_state) (b : base_id) : Prop :=
  wf_alloc_state st1 /\
  0 < b /\ b < he_next_base (as_heap st1) /\
  he_max_byte_size (as_heap st1) = he_max_byte_size (as_heap st) /\
  he_alloc_returns_null (as_heap st1) = he_alloc_returns_null (as_heap st) /\
  (exists m,
     am_find b (he_dyn (as_heap st1)) = Some m /\
     am_region m = reg /\
     wf_alloc_meta m /\
     (forall sz, 0 <= sz <= he_max_byte_size (as_heap st) ->
        gamma_addr sizev base_null sz ->
        am_min_alloc m <= 8 * sz - 1 /\ 8 * sz - 1 <= am_max_alloc m)) /\
  (forall b', b' <> b -> am_find b' (he_dyn (as_heap st1)) = am_find b' (he_dyn (as_heap st))) /\
  (forall b', b' <> b -> heap_model_env (as_heap st1) b' = heap_model_env (as_heap st) b') /\
  (forall le cs,
     gamma_model (heap_model_env (as_heap st)) le (as_model st) cs ->
     match as_model st1 with
     | MBottom => False
     | MTop => True
     | MMap mm1 =>
         forall b', 0 <= b' -> b' <> b ->
           gamma_base le (heap_model_env (as_heap st1) b')
             (find_or_default (heap_model_env (as_heap st1)) b' mm1)
             (cs_live cs b') (cs_mem cs b')
     end).

Lemma opt_weakest_wf_add_fresh : forall he b meta reg0 ob,
  wf_heap_env he ->
  b = he_next_base he ->
  opt_weakest_wf he reg0 ob ->
  opt_weakest_wf (he_with_dyn he (am_add b meta (he_dyn he)) (b + 1)) reg0 ob.
Proof.
  intros he b meta reg0 [bw |] Hhe Hb Hw; [| exact I].
  destruct Hhe as (_ & Hs & _).
  destruct Hw as (Hpos & Hlt & m0 & Ef & Er & Ew).
  simpl. split; [exact Hpos | split; [lia |]].
  exists m0. rewrite am_find_add by exact Hs.
  replace (Z.eqb b bw) with false by (symmetry; apply Z.eqb_neq; lia).
  repeat split; assumption.
Qed.

Lemma alloc_fresh_spec : forall weak reg stack_id sizev st b mv st1,
  wf_alloc_state st ->
  alloc_fresh weak reg stack_id sizev st = (b, mv, st1) ->
  alloc_choice_post reg sizev st st1 b.
Proof.
  intros weak reg stack_id sizev [he mod_st] b mv st1 [Hhe Hmod] Heq.
  unfold alloc_fresh in Heq. cbn [as_heap as_model] in *.
  destruct (extract_size (he_max_byte_size he) sizev) as [smin smax] eqn:Es.
  inversion Heq; subst b mv st1. clear Heq.
  pose proof Hhe as Hhe0.
  destruct Hhe as (Henv & Hs & Hnb & Hmx & Hml & Hf & Hinv & Hwm & Hwv & Hwa).
  pose proof (extract_size_bounds (he_max_byte_size he) sizev smin smax ltac:(lia) Es)
    as (Hsmin & Hsm & Hsmax).
  set (b := he_next_base he).
  set (meta := mk_alloc_meta reg weak (8 * smin - 1) (8 * smax - 1) stack_id).
  set (he' := he_with_dyn he (am_add b meta (he_dyn he)) (b + 1)).
  assert (Hwf_meta : wf_alloc_meta meta).
  { unfold wf_alloc_meta, meta; cbn [am_min_alloc am_max_alloc]. split; lia. }
  assert (Hhe' : wf_heap_env he').
  { unfold wf_heap_env, he', he_with_dyn; cbn [he_base he_dyn he_next_base he_max_byte_size he_mlevel he_weakest_malloc he_weakest_vla he_weakest_alloca].
    split; [exact Henv |].
    split; [apply am_add_sorted; exact Hs |].
    split; [lia |]. split; [lia |]. split; [lia |].
    split.
    - apply Forall_forall. intros [k v] Hin.
      pose proof (am_add_sorted _ b meta (he_dyn he) Hs) as Hs'.
      apply (proj2 (am_find_In _ _ _ _ Hs')) in Hin.
      rewrite am_find_add in Hin by exact Hs.
      destruct (Z.eqb_spec b k) as [Ek | Ek].
      + inversion Hin; subst. simpl. split; [lia | split; [lia | exact Hwf_meta]].
      + apply (proj1 (am_find_In _ _ _ _ Hs)) in Hin.
        rewrite Forall_forall in Hf. destruct (Hf _ Hin) as (H1 & H2 & H3).
        simpl in *. split; [lia | split; [lia | exact H3]].
    - split; [intros b0 Hb0; apply Hinv; lia |].
      split; [apply opt_weakest_wf_add_fresh; [exact Hhe0 | reflexivity | exact Hwm] |].
      split; [apply opt_weakest_wf_add_fresh; [exact Hhe0 | reflexivity | exact Hwv] |].
      apply opt_weakest_wf_add_fresh; [exact Hhe0 | reflexivity | exact Hwa]. }
  assert (Hfind_other : forall b', b' <> b -> am_find b' (he_dyn he') = am_find b' (he_dyn he)).
  { intros b' Hne. unfold he', he_with_dyn; simpl.
    rewrite am_find_add by exact Hs.
    replace (Z.eqb b b') with false by (symmetry; apply Z.eqb_neq; congruence). reflexivity. }
  assert (Henv_other : forall b', b' <> b -> heap_model_env he' b' = heap_model_env he b').
  { intros b' Hne. unfold heap_model_env. rewrite Hfind_other by exact Hne. reflexivity. }
  assert (Hmod' : wf_model (heap_model_env he') mod_st).
  { destruct mod_st as [| | mm]; [exact I | exact I |].
    destruct Hmod as [Hsmm Hfmm]. split; [exact Hsmm |].
    apply Forall_forall. intros [k om] Hin.
    rewrite Forall_forall in Hfmm. pose proof (Hfmm _ Hin) as Hbk.
    assert (Hne : k <> b).
    { intro Ek. subst k.
      apply (proj2 (am_find_In _ _ _ _ Hsmm)) in Hin.
      pose proof (he_next_base_unbound_model he mm b Hhe0 (conj Hsmm (proj2 (Forall_forall _ _) Hfmm)) ltac:(lia)).
      congruence. }
    unfold wf_binding in *. simpl in *. rewrite Henv_other by exact Hne. exact Hbk. }
  unfold alloc_choice_post; cbn [as_heap as_model].
  split; [split; [exact Hhe' | exact Hmod'] |].
  split; [unfold b; lia | split; [unfold he', he_with_dyn, b; simpl; lia | split; [reflexivity | split; [reflexivity |]]]].
  split.
  - exists meta. split; [unfold he', he_with_dyn; simpl; rewrite am_find_add by exact Hs; rewrite Z.eqb_refl; reflexivity |].
    split; [reflexivity | split; [exact Hwf_meta |]].
    intros sz Hsz Hgsz.
    destruct (extract_size_sound (he_max_byte_size he) sizev smin smax sz Hsz Hgsz Es).
    unfold meta; cbn [am_min_alloc am_max_alloc]. split; lia.
  - split; [exact Hfind_other | split; [exact Henv_other |]].
    intros le cs Hg. destruct mod_st as [| | mm]; [contradiction | exact I |].
    intros b' Hb' Hne. unfold find_or_default. rewrite !Henv_other by exact Hne.
    exact (Hg b' Hb').
Qed.

Lemma opt_weakest_wf_update_meta : forall he b m m' reg0 ob,
  wf_heap_env he ->
  am_find b (he_dyn he) = Some m ->
  am_region m' = am_region m ->
  (am_weak m = true -> am_weak m' = true) ->
  opt_weakest_wf he reg0 ob ->
  opt_weakest_wf (he_with_dyn he (am_add b m' (he_dyn he)) (he_next_base he)) reg0 ob.
Proof.
  intros he b m m' reg0 [bw |] Hhe Ef Hreg Hwk Hw; [| exact I].
  destruct Hhe as (_ & Hs & _).
  destruct Hw as (Hpos & Hlt & m0 & Ef0 & Er0 & Ew0).
  simpl. split; [exact Hpos | split; [exact Hlt |]].
  rewrite am_find_add by exact Hs.
  destruct (Z.eqb_spec b bw) as [Eb | Eb].
  - subst bw. rewrite Ef in Ef0. inversion Ef0; subst m0.
    exists m'. split; [reflexivity | split; [congruence | apply Hwk; exact Ew0]].
  - exists m0. repeat split; assumption.
Qed.

Lemma update_variable_validity_spec : forall make_weak b m sizev st b' mv st1,
  wf_alloc_state st ->
  am_find b (he_dyn (as_heap st)) = Some m ->
  update_variable_validity make_weak b sizev st = (b', mv, st1) ->
  b' = b /\
  alloc_choice_post (am_region m) sizev st st1 b /\
  (forall le cs,
     gamma_model (heap_model_env (as_heap st)) le (as_model st) cs ->
     (match as_model st with
      | MMap mm => am_find b mm <> None \/ cs_live cs b = false
      | _ => True
      end) ->
     gamma_model (heap_model_env (as_heap st1)) le (as_model st1) cs).
Proof.
  intros make_weak b m sizev [he mod_st] b' mv st1 [Hhe Hmod] Ef Heq.
  unfold update_variable_validity in Heq; cbn [as_heap as_model] in *.
  destruct (extract_size (he_max_byte_size he) sizev) as [smin smax] eqn:Es.
  rewrite Ef in Heq. inversion Heq; subst b' mv st1. clear Heq.
  pose proof Hhe as Hhe0.
  destruct (he_dyn_bound_lt he b m Hhe Ef) as (Hbpos & Hblt & Hwfm).
  destruct Hhe as (Henv & Hs & Hnb & Hmx & Hml & Hf & Hinv & Hwm & Hwv & Hwa).
  pose proof (extract_size_bounds (he_max_byte_size he) sizev smin smax ltac:(lia) Es)
    as (Hsmin & Hsm & Hsmax).
  set (req_min := 8 * smin - 1).
  set (req_max := 8 * smax - 1).
  set (new_min := Z.min (am_min_alloc m) req_min).
  set (new_max := Z.max (am_max_alloc m) req_max).
  set (m' := mk_alloc_meta (am_region m) (am_weak m || make_weak) new_min new_max (am_stack_id m)).
  set (he' := he_with_dyn he (am_add b m' (he_dyn he)) (he_next_base he)).
  assert (Hwf_m' : wf_alloc_meta m').
  { unfold wf_alloc_meta, m', new_min, new_max, req_min, req_max; cbn [am_min_alloc am_max_alloc].
    destruct Hwfm as [Hmn1 Hmn2]. split; lia. }
  assert (Hhe' : wf_heap_env he').
  { unfold wf_heap_env, he', he_with_dyn; cbn [he_base he_dyn he_next_base he_max_byte_size he_mlevel he_weakest_malloc he_weakest_vla he_weakest_alloca].
    split; [exact Henv |].
    split; [apply am_add_sorted; exact Hs |].
    split; [lia |]. split; [lia |]. split; [lia |].
    split.
    - apply Forall_forall. intros [k v] Hin.
      pose proof (am_add_sorted _ b m' (he_dyn he) Hs) as Hs'.
      apply (proj2 (am_find_In _ _ _ _ Hs')) in Hin.
      rewrite am_find_add in Hin by exact Hs.
      destruct (Z.eqb_spec b k) as [Ek | Ek].
      + inversion Hin; subst. simpl. split; [exact Hbpos | split; [exact Hblt | exact Hwf_m']].
      + apply (proj1 (am_find_In _ _ _ _ Hs)) in Hin.
        rewrite Forall_forall in Hf. exact (Hf _ Hin).
    - split; [exact Hinv |].
      split; [eapply opt_weakest_wf_update_meta; [exact Hhe0 | exact Ef | reflexivity | | exact Hwm]; simpl; intro H; rewrite H; reflexivity |].
      split; [eapply opt_weakest_wf_update_meta; [exact Hhe0 | exact Ef | reflexivity | | exact Hwv]; simpl; intro H; rewrite H; reflexivity |].
      eapply opt_weakest_wf_update_meta; [exact Hhe0 | exact Ef | reflexivity | | exact Hwa]; simpl; intro H; rewrite H; reflexivity. }
  assert (Hfind_b : am_find b (he_dyn he') = Some m').
  { unfold he', he_with_dyn; simpl. rewrite am_find_add by exact Hs. rewrite Z.eqb_refl. reflexivity. }
  assert (Hfind_other : forall b0, b0 <> b -> am_find b0 (he_dyn he') = am_find b0 (he_dyn he)).
  { intros b0 Hne. unfold he', he_with_dyn; simpl. rewrite am_find_add by exact Hs.
    replace (Z.eqb b b0) with false by (symmetry; apply Z.eqb_neq; congruence). reflexivity. }
  assert (Henv_other : forall b0, b0 <> b -> heap_model_env he' b0 = heap_model_env he b0).
  { intros b0 Hne. unfold heap_model_env. rewrite Hfind_other by exact Hne. reflexivity. }
  assert (Hsz_m' : size_from_validity (bi_validity (heap_model_env he' b)) = Value (new_max + 1)).
  { unfold heap_model_env. rewrite Hfind_b. unfold alloc_meta_to_base_info; simpl.
    destruct Hwf_m' as [H1 H2]. simpl in H1, H2.
    replace (0 <=? new_max + 1) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  set (mod' := match mod_st with
               | MBottom => MBottom
               | MTop => MTop
               | MMap mm =>
                   match am_find b mm with
                   | Some om => MMap (am_add b (om_extend_top (new_max + 1) om) mm)
                   | None => MMap mm
                   end
               end).
  assert (Hmod' : wf_model (heap_model_env he') mod').
  { destruct mod_st as [| | mm]; unfold mod'; [exact I | exact I |].
    pose proof (LmapModel.wf_mmap_sorted _ _ Hmod) as Hsmm.
    destruct (am_find b mm) as [om |] eqn:Eom.
    - destruct (LmapModel.wf_mmap_find _ _ _ _ Hmod Eom) as (_ & Hwo & Hso).
      assert (Hso_val : om_size om = am_max_alloc m + 1).
      { unfold heap_model_env in Hso. rewrite Ef in Hso.
        unfold alloc_meta_to_base_info in Hso; simpl in Hso.
        destruct Hwfm as [H1 H2].
        replace (0 <=? am_max_alloc m + 1) with true in Hso by (symmetry; apply Z.leb_le; lia).
        inversion Hso. reflexivity. }
      apply LmapModel.wf_mmap_intro; [apply am_add_sorted; exact Hsmm |].
      intros k ok Hfk. rewrite am_find_add in Hfk by exact Hsmm.
      destruct (Z.eqb_spec b k) as [Ek | Ek].
      + subst k. inversion Hfk; subst ok. repeat split; [lia | apply om_extend_top_wf; exact Hwo |].
        rewrite om_extend_top_size; [exact Hsz_m' | exact Hwo | unfold new_max; lia].
      + unfold wf_binding. rewrite Henv_other by congruence. eapply LmapModel.wf_mmap_find; eassumption.
    - apply LmapModel.wf_mmap_intro; [exact Hsmm |].
      intros k ok Hfk.
      assert (Hne : k <> b) by (intro Ek; subst; congruence).
      unfold wf_binding. rewrite Henv_other by exact Hne. eapply LmapModel.wf_mmap_find; eassumption. }
  split; [reflexivity |].
  split.
  - unfold alloc_choice_post, wf_alloc_state; cbn [as_heap as_model].
    split; [split; [exact Hhe' | exact Hmod'] |].
    split; [exact Hbpos | split; [unfold he', he_with_dyn; simpl; exact Hblt | split; [reflexivity | split; [reflexivity |]]]].
    split.
    + exists m'. split; [exact Hfind_b | split; [reflexivity | split; [exact Hwf_m' |]]].
      intros sz Hsz Hgsz.
      destruct (extract_size_sound (he_max_byte_size he) sizev smin smax sz Hsz Hgsz Es).
      unfold m', new_min, new_max, req_min, req_max; cbn [am_min_alloc am_max_alloc]. split; lia.
    + split; [exact Hfind_other | split; [exact Henv_other |]].
      intros le cs Hg. destruct mod_st as [| | mm]; [contradiction | exact I |].
      unfold mod'. destruct (am_find b mm) as [om |] eqn:Eom.
      * intros b0 Hb0 Hne.
        rewrite LmapModel.fod_add by (eapply LmapModel.wf_mmap_sorted; exact Hmod).
        replace (Z.eqb b b0) with false by (symmetry; apply Z.eqb_neq; congruence).
        unfold find_or_default. rewrite !Henv_other by exact Hne.
        exact (Hg b0 Hb0).
      * intros b0 Hb0 Hne. unfold find_or_default. rewrite !Henv_other by exact Hne. exact (Hg b0 Hb0).
  - intros le cs Hg Hbd. destruct mod_st as [| | mm]; [contradiction | exact I |].
    unfold mod'; cbn [as_heap as_model].
    pose proof (LmapModel.wf_mmap_sorted _ _ Hmod) as Hsmm.
    destruct (am_find b mm) as [om |] eqn:Eom.
    + intros b0 Hb0.
      destruct (Z.eqb_spec b b0) as [Eb0 | Eb0].
      * subst b0.
        rewrite LmapModel.fod_add by exact Hsmm. rewrite Z.eqb_refl.
        destruct (LmapModel.wf_mmap_find _ _ _ _ Hmod Eom) as (_ & Hwo & _).
        specialize (Hg b Hb0). unfold find_or_default in Hg. rewrite Eom in Hg.
        unfold heap_model_env in *. rewrite Ef in Hg.
        unfold he_with_dyn; cbn [he_dyn]. rewrite am_find_add by exact Hs. rewrite Z.eqb_refl.
        unfold alloc_meta_to_base_info in *; simpl in *.
        destruct Hg as [Hst Hlv]. split; [exact Hst |].
        intro Hlb. destruct (Hlv Hlb) as [om0 [Eom0 Hgom]]. inversion Eom0; subst om0.
        eexists; split; [reflexivity | apply om_extend_top_sound; assumption].
      * rewrite LmapModel.fod_add by exact Hsmm.
        replace (Z.eqb b b0) with false by (symmetry; apply Z.eqb_neq; congruence).
        unfold find_or_default. rewrite !Henv_other by congruence.
        exact (Hg b0 Hb0).
    + destruct Hbd as [Hcon | Hdead]; [contradiction |].
      intros b0 Hb0.
      destruct (Z.eqb_spec b b0) as [Eb0 | Eb0].
      * subst b0. unfold heap_model_env, he_with_dyn; cbn [he_dyn].
        rewrite am_find_add by exact Hs. rewrite Z.eqb_refl.
        unfold alloc_meta_to_base_info, gamma_base; simpl.
        split; [intro H; contradiction | intro H; congruence].
      * unfold find_or_default. rewrite !Henv_other by congruence. exact (Hg b0 Hb0).
Qed.

Lemma alloc_weakest_base_spec : forall reg sizev st b mv st1,
  wf_alloc_state st ->
  alloc_weakest_base reg st = (b, mv, st1) ->
  alloc_choice_post reg sizev st st1 b.
Proof.
  intros reg sizev [he mod_st] b mv st1 [Hhe Hmod] Heq.
  unfold alloc_weakest_base in Heq; cbn [as_heap as_model] in *.
  destruct (get_weakest_base he reg) as [bw |] eqn:Eget.
  - assert (Hopt : opt_weakest_wf he reg (Some bw)).
    { destruct Hhe as (_ & _ & _ & _ & _ & _ & _ & Hwm & Hwv & Hwa).
      destruct reg; simpl in Eget; rewrite Eget in *; assumption. }
    destruct Hopt as (Hpos & Hlt & m & Ef & Er & Ew).
    destruct (update_variable_validity_spec true bw m ab_top_int
                (mk_alloc_state he mod_st) b mv st1 (conj Hhe Hmod) Ef Heq)
      as (Eb & Hpost & _).
    subst b. rewrite Er in Hpost.
    destruct Hpost as (H1 & H2 & H3 & H4 & H5 & [m' (Ef' & Er' & Hw' & Hsz')] & H6 & H7 & H8).
    unfold alloc_choice_post.
    split; [exact H1 | split; [exact H2 | split; [exact H3 | split; [exact H4 | split; [exact H5 |]]]]].
    split; [| split; [exact H6 | split; [exact H7 | exact H8]]].
    exists m'. split; [exact Ef' | split; [exact Er' | split; [exact Hw' |]]].
    intros sz Hsz _. apply Hsz'; [exact Hsz | apply ab_top_int_sound].
  - inversion Heq; subst b mv st1. clear Heq.
    pose proof Hhe as Hhe0.
    destruct Hhe as (Henv & Hs & Hnb & Hmx & Hml & Hf & Hinv & Hwm & Hwv & Hwa).
    set (b := he_next_base he).
    set (max_alloc := 8 * Z.max 0 (he_max_byte_size he) - 1).
    set (meta := mk_alloc_meta reg true (-1) max_alloc (-1)).
    set (he1 := he_with_dyn he (am_add b meta (he_dyn he)) (b + 1)).
    set (he' := set_weakest_base he1 reg (Some b)).
    assert (Hwf_meta : wf_alloc_meta meta).
    { unfold wf_alloc_meta, meta, max_alloc; cbn [am_min_alloc am_max_alloc]. split; lia. }
    assert (Hhe'_fields :
      he_base he' = he_base he /\
      he_dyn he' = am_add b meta (he_dyn he) /\
      he_next_base he' = b + 1 /\
      he_max_byte_size he' = he_max_byte_size he /\
      he_mlevel he' = he_mlevel he /\
      he_alloc_returns_null he' = he_alloc_returns_null he).
    { unfold he', set_weakest_base, he1, he_with_dyn. destruct reg; simpl; repeat split. }
    destruct Hhe'_fields as (Fbase & Fdyn & Fnext & Fmax & Fml & Fnull).
    assert (Hfind_b : am_find b (he_dyn he') = Some meta).
    { rewrite Fdyn, am_find_add by exact Hs. rewrite Z.eqb_refl. reflexivity. }
    assert (Hfind_other : forall b', b' <> b -> am_find b' (he_dyn he') = am_find b' (he_dyn he)).
    { intros b' Hne. rewrite Fdyn, am_find_add by exact Hs.
      replace (Z.eqb b b') with false by (symmetry; apply Z.eqb_neq; congruence). reflexivity. }
    assert (Henv_other : forall b', b' <> b -> heap_model_env he' b' = heap_model_env he b').
    { intros b' Hne. unfold heap_model_env. rewrite Fbase, Hfind_other by exact Hne. reflexivity. }
    assert (Hopt_new : opt_weakest_wf he' reg (Some b)).
    { unfold opt_weakest_wf. rewrite Fnext. split; [unfold b; lia | split; [lia |]].
      exists meta. split; [exact Hfind_b | split; reflexivity]. }
    assert (Hopt_old : forall reg0 ob, opt_weakest_wf he reg0 ob -> opt_weakest_wf he' reg0 ob).
    { intros reg0 [bw |] Hw; [| exact I].
      destruct Hw as (Hp & Hl & m0 & Ef0 & Er0 & Ew0).
      unfold opt_weakest_wf. rewrite Fnext. split; [exact Hp | split; [unfold b; lia |]].
      exists m0. rewrite Hfind_other by (unfold b; lia). split; [exact Ef0 | split; assumption]. }
    assert (Hhe' : wf_heap_env he').
    { unfold wf_heap_env. rewrite Fbase, Fdyn, Fnext, Fmax, Fml.
      split; [exact Henv |].
      split; [apply am_add_sorted; exact Hs |].
      split; [unfold b; lia |]. split; [lia |]. split; [lia |].
      split.
      - apply Forall_forall. intros [k v] Hin.
        pose proof (am_add_sorted _ b meta (he_dyn he) Hs) as Hs'.
        apply (proj2 (am_find_In _ _ _ _ Hs')) in Hin.
        rewrite am_find_add in Hin by exact Hs.
        destruct (Z.eqb_spec b k) as [Ek | Ek].
        + inversion Hin; subst. simpl. split; [unfold b; lia | split; [lia | exact Hwf_meta]].
        + apply (proj1 (am_find_In _ _ _ _ Hs)) in Hin.
          rewrite Forall_forall in Hf. destruct (Hf _ Hin) as (H1 & H2 & H3).
          simpl in *. split; [lia | split; [unfold b; lia | exact H3]].
      - split; [intros b0 Hb0; apply Hinv; unfold b in Hb0; lia |].
        split; [destruct reg; unfold he', set_weakest_base; simpl;
                [exact Hopt_new | apply Hopt_old; exact Hwm | apply Hopt_old; exact Hwm] |].
        split; [destruct reg; unfold he', set_weakest_base; simpl;
                [apply Hopt_old; exact Hwv | exact Hopt_new | apply Hopt_old; exact Hwv] |].
        destruct reg; unfold he', set_weakest_base; simpl;
          [apply Hopt_old; exact Hwa | apply Hopt_old; exact Hwa | exact Hopt_new]. }
    assert (Hmod' : wf_model (heap_model_env he') mod_st).
    { destruct mod_st as [| | mm]; [exact I | exact I |].
      destruct Hmod as [Hsmm Hfmm]. split; [exact Hsmm |].
      apply Forall_forall. intros [k om] Hin.
      rewrite Forall_forall in Hfmm. pose proof (Hfmm _ Hin) as Hbk.
      assert (Hne : k <> b).
      { intro Ek. subst k.
        apply (proj2 (am_find_In _ _ _ _ Hsmm)) in Hin.
        pose proof (he_next_base_unbound_model he mm b Hhe0 (conj Hsmm (proj2 (Forall_forall _ _) Hfmm)) ltac:(unfold b; lia)).
        congruence. }
      unfold wf_binding in *. simpl in *. rewrite Henv_other by exact Hne. exact Hbk. }
    unfold alloc_choice_post, wf_alloc_state; cbn [as_heap as_model].
    split; [split; [exact Hhe' | exact Hmod'] |].
    split; [unfold b; lia |].
    split; [destruct reg; simpl; lia |].
    split; [destruct reg; reflexivity |].
    split; [destruct reg; reflexivity |].
    split.
    + exists meta. split; [exact Hfind_b | split; [reflexivity | split; [exact Hwf_meta |]]].
      intros sz Hsz _. unfold meta, max_alloc; cbn [am_min_alloc am_max_alloc]. split; lia.
    + split; [exact Hfind_other | split; [exact Henv_other |]].
      intros le cs Hg. destruct mod_st as [| | mm]; [contradiction | exact I |].
      intros b' Hb' Hne. unfold find_or_default. rewrite !Henv_other by exact Hne. exact (Hg b' Hb').
Qed.

Lemma alloc_by_stack_loop_spec : forall nb vars reg stack_id sizev st b mv st1,
  wf_alloc_state st ->
  (forall v, In v vars -> exists m, am_find v (he_dyn (as_heap st)) = Some m /\ am_region m = reg) ->
  alloc_by_stack_loop nb vars reg stack_id sizev st = (b, mv, st1) ->
  alloc_choice_post reg sizev st st1 b.
Proof.
  intros nb vars. revert nb.
  induction vars as [| v q IH]; intros nb reg stack_id sizev st b mv st1 Hwf Hvars Heq; simpl in Heq.
  - eapply alloc_fresh_spec; eassumption.
  - destruct (Hvars v (or_introl eq_refl)) as [m [Ef Er]].
    destruct (LmapModel.m_find_base v (as_model st)).
    + eapply alloc_fresh_spec; eassumption.
    + destruct (Z.leb (he_mlevel (as_heap st)) nb).
      * destruct (update_variable_validity_spec true v m sizev st b mv st1 Hwf Ef Heq)
          as (Eb & Hpost & _). subst b. rewrite Er in Hpost. exact Hpost.
      * eapply IH; [exact Hwf | intros x Hx; apply Hvars; right; exact Hx | exact Heq].
    + destruct (Z.leb (he_mlevel (as_heap st)) nb).
      * destruct (update_variable_validity_spec true v m sizev st b mv st1 Hwf Ef Heq)
          as (Eb & Hpost & _). subst b. rewrite Er in Hpost. exact Hpost.
      * eapply IH; [exact Hwf | intros x Hx; apply Hvars; right; exact Hx | exact Heq].
    + destruct (update_variable_validity_spec false v m sizev st b mv st1 Hwf Ef Heq)
        as (Eb & Hpost & _). subst b. rewrite Er in Hpost. exact Hpost.
Qed.

Lemma alloc_by_stack_spec : forall reg stack_id sizev st b mv st1,
  wf_alloc_state st ->
  alloc_by_stack reg stack_id sizev st = (b, mv, st1) ->
  alloc_choice_post reg sizev st st1 b.
Proof.
  intros reg stack_id sizev st b mv st1 Hwf Heq.
  unfold alloc_by_stack in Heq.
  eapply alloc_by_stack_loop_spec; [exact Hwf | | exact Heq].
  intros v Hin. destruct Hwf as [Hhe _].
  destruct Hhe as (_ & Hs & _).
  apply in_map_iff in Hin. destruct Hin as [[k m] [Ek Hin]]. simpl in Ek. subst k.
  pose proof (am_filter_sorted _ (fun _ m0 => alloc_region_eqb (am_region m0) reg &&
                                              Z.eqb (am_stack_id m0) stack_id)
                (he_dyn (as_heap st)) Hs) as Hsf.
  apply (proj2 (am_find_In _ _ _ _ Hsf)) in Hin.
  rewrite am_find_filter in Hin by exact Hs.
  destruct (am_find v (he_dyn (as_heap st))) as [m0 |] eqn:Ef; [| discriminate].
  destruct (alloc_region_eqb (am_region m0) reg && Z.eqb (am_stack_id m0) stack_id) eqn:Ep;
    [| discriminate].
  inversion Hin; subst m0. rewrite andb_true_iff in Ep. destruct Ep as [Er _].
  apply alloc_region_eqb_iff in Er. exists m. split; assumption.
Qed.

Theorem choose_base_allocation_spec : forall mode reg stack_id sizev st b mv st1,
  wf_alloc_state st ->
  choose_base_allocation mode reg stack_id sizev st = (b, mv, st1) ->
  alloc_choice_post reg sizev st st1 b.
Proof.
  intros [] reg stack_id sizev st b mv st1 Hwf Heq; simpl in Heq.
  - eapply alloc_fresh_spec; eassumption.
  - eapply alloc_fresh_spec; eassumption.
  - eapply alloc_by_stack_spec; eassumption.
  - eapply alloc_weakest_base_spec; eassumption.
Qed.

(** ========================================================================= *)
(** Section 4: Total [freeable], [resolve_bases_to_free], and [free_bases]    *)
(** ========================================================================= *)

(** Total [freeable] predicate: handles [ABTop] garbled mix without crashing. *)
Definition freeable (he : heap_env) (arg : addr_bytes) : freeable_truth :=
  match arg with
  | ABTop (CvalTypes.BSFin []) _ => FT_True
  | ABTop bs _ =>
      if existsb (fun kv => negb (is_auto_region (am_region (snd kv))) && bs_memb (fst kv) bs)
                 (he_dyn he)
      then FT_Unknown
      else FT_False
  | ABMap m =>
      let '(all_ok, one_ok) :=
        fold_left (fun acc kv =>
          let '(all_ok, one_ok) := acc in
          let '(b, iv) := kv in
          if is_malloc_base he b then
            (all_ok && ii_is_zero iv, one_ok || ii_contains_zero iv)
          else
            (false, one_ok)) m (true, false) in
      match all_ok, one_ok with
      | true, _ => FT_True
      | false, true => FT_Unknown
      | false, false => FT_False
      end
  end.

Lemma freeable_fold_spec : forall he l a0 o0 a1 o1,
  fold_left (fun acc kv =>
    let '(all_ok, one_ok) := acc in
    let '(b, iv) := kv in
    if is_malloc_base he b then
      (all_ok && ii_is_zero iv, one_ok || ii_contains_zero iv)
    else
      (false, one_ok)) l (a0, o0) = (a1, o1) ->
  (a1 = true -> a0 = true /\ Forall (fun kv => is_malloc_base he (fst kv) = true /\ ii_is_zero (snd kv) = true) l) /\
  (o1 = false -> o0 = false /\ Forall (fun kv => is_malloc_base he (fst kv) = true -> ii_contains_zero (snd kv) = false) l).
Proof.
  intros he l. induction l as [| [b iv] tl IH]; intros a0 o0 a1 o1 Heq; simpl in Heq.
  - inversion Heq; subst. split; (intro H; split; [exact H | constructor]).
  - destruct (is_malloc_base he b) eqn:Emb.
    + destruct (IH (a0 && ii_is_zero iv) (o0 || ii_contains_zero iv) a1 o1 Heq) as [Ha Ho].
      split.
      * intro H1. destruct (Ha H1) as [H2 H3]. rewrite andb_true_iff in H2. destruct H2 as [H2a H2b].
        split; [exact H2a | constructor; [simpl; auto | exact H3]].
      * intro H1. destruct (Ho H1) as [H2 H3]. rewrite orb_false_iff in H2. destruct H2 as [H2a H2b].
        split; [exact H2a | constructor; [simpl; intros _; exact H2b | exact H3]].
    + destruct (IH false o0 a1 o1 Heq) as [Ha Ho].
      split.
      * intro H1. destruct (Ha H1) as [H2 _]. discriminate.
      * intro H1. destruct (Ho H1) as [H2 H3].
        split; [exact H2 | constructor; [simpl; intro Hc; congruence | exact H3]].
Qed.

Theorem freeable_sound_true : forall he arg b o,
  wf_heap_env he -> wf_addr arg ->
  freeable he arg = FT_True ->
  gamma_addr arg b o ->
  o = 0 /\ exists m, am_find b (he_dyn he) = Some m /\ am_region m = AR_Malloc.
Proof.
  intros he arg b o Hhe Hwa Hft Hg.
  destruct arg as [[| bs] org | m]; simpl in *.
  - destruct (existsb _ (he_dyn he)); discriminate.
  - destruct bs as [| b0 bs']; [contradiction |].
    destruct (existsb _ (he_dyn he)); discriminate.
  - destruct Hwa as [Hs Hf].
    destruct (fold_left _ m (true, false)) as [a1 o1] eqn:Efold.
    destruct a1; [| destruct o1; discriminate].
    destruct (proj1 (freeable_fold_spec he m true false true o1 Efold) eq_refl) as [_ Hall].
    destruct Hg as [iv [Efind Hgo]].
    apply (proj1 (am_find_In _ _ _ _ Hs)) in Efind.
    rewrite Forall_forall in Hall. destruct (Hall (b, iv) Efind) as [Hmb Hiz]. simpl in Hmb, Hiz.
    split; [eapply ii_is_zero_sound; eassumption |].
    unfold is_malloc_base in Hmb.
    destruct (am_find b (he_dyn he)) as [meta |] eqn:Em; [| discriminate].
    exists meta. split; [reflexivity |].
    destruct (am_region meta); simpl in Hmb; congruence || reflexivity.
Qed.

Theorem freeable_sound_false : forall he arg b o m,
  wf_heap_env he -> wf_addr arg ->
  freeable he arg = FT_False ->
  gamma_addr arg b o ->
  am_find b (he_dyn he) = Some m ->
  am_region m = AR_Malloc ->
  o <> 0.
Proof.
  intros he arg b o m Hhe Hwa Hft Hg Em Er Ho0. subst o.
  destruct arg as [bs org | mm]; simpl in *.
  - destruct bs as [| [| b0 bs']]; try discriminate.
    + destruct (existsb _ (he_dyn he)) eqn:Eex; [discriminate |].
      destruct Hhe as (_ & Hsd & _).
      pose proof (proj1 (am_find_In _ _ _ _ Hsd) Em) as Hin.
      assert (Htr : existsb (fun kv => negb (is_auto_region (am_region (snd kv))) &&
                                       bs_memb (fst kv) CvalTypes.BSTop) (he_dyn he) = true).
      { apply existsb_exists. exists (b, m). split; [exact Hin |].
        simpl. rewrite Er. simpl. apply (proj2 (bs_memb_spec b CvalTypes.BSTop)). exact Hg. }
      congruence.
    + destruct (existsb _ (he_dyn he)) eqn:Eex; [discriminate |].
      destruct Hhe as (_ & Hsd & _).
      pose proof (proj1 (am_find_In _ _ _ _ Hsd) Em) as Hin.
      assert (Htr : existsb (fun kv => negb (is_auto_region (am_region (snd kv))) &&
                                       bs_memb (fst kv) (CvalTypes.BSFin (b0 :: bs'))) (he_dyn he) = true).
      { apply existsb_exists. exists (b, m). split; [exact Hin |].
        simpl. rewrite Er. simpl. apply (proj2 (bs_memb_spec b (CvalTypes.BSFin (b0 :: bs')))). exact Hg. }
      congruence.
  - destruct Hwa as [Hs Hf].
    destruct (fold_left _ mm (true, false)) as [a1 o1] eqn:Efold.
    destruct a1; [discriminate |]. destruct o1; [discriminate |].
    destruct (proj2 (freeable_fold_spec he mm true false false false Efold) eq_refl) as [_ Hnone].
    destruct Hg as [iv [Efind Hgo]].
    apply (proj1 (am_find_In _ _ _ _ Hs)) in Efind.
    rewrite Forall_forall in Hnone, Hf.
    destruct (Hf (b, iv) Efind) as (_ & Hwiv & _). simpl in Hwiv.
    assert (Hmb : is_malloc_base he b = true).
    { unfold is_malloc_base. rewrite Em, Er. reflexivity. }
    pose proof (Hnone (b, iv) Efind Hmb) as Hnc. simpl in Hnc.
    apply (proj2 (ii_contains_zero_spec iv Hwiv)) in Hgo. congruence.
Qed.

(** Resolved bases to free: total on [ABTop] and counting weak bases as >= 2. *)
Record resolved_free : Type := mk_resolved_free {
  rf_bases : list base_id;
  rf_card : Z;
  rf_has_null : bool
}.

Definition resolve_step (he : heap_env) (acc : resolved_free)
  (kv : base_id * ival_in) : resolved_free :=
  let '(b, iv) := kv in
  if ii_contains_zero iv then
    if is_dyn_base he b then
      let bc := if is_weak_base he b then 2 else 1 in
      mk_resolved_free (b :: rf_bases acc) (rf_card acc + bc) (rf_has_null acc)
    else if Z.eqb b base_null then
      mk_resolved_free (rf_bases acc) (rf_card acc + 1) true
    else acc
  else acc.

Definition resolve_bases_to_free (he : heap_env) (arg : addr_bytes) : resolved_free :=
  match arg with
  | ABTop bs _ =>
      let bs_dyn := map fst (am_filter (fun b _ => bs_memb b bs) (he_dyn he)) in
      let has_null := bs_memb base_null bs in
      let card := match bs_dyn, has_null with
                  | [], false => 0
                  | _, _ => 2
                  end in
      mk_resolved_free bs_dyn card has_null
  | ABMap m =>
      fold_left (resolve_step he) m (mk_resolved_free [] 0 false)
  end.

Lemma resolve_fold_step_mono : forall he l acc,
  let res := fold_left (resolve_step he) l acc in
  rf_card acc <= rf_card res /\
  (forall b, In b (rf_bases acc) -> In b (rf_bases res)) /\
  (rf_has_null acc = true -> rf_has_null res = true) /\
  (Forall (fun b => is_dyn_base he b = true) (rf_bases acc) ->
   Forall (fun b => is_dyn_base he b = true) (rf_bases res)) /\
  (forall b iv, In (b, iv) l -> ii_contains_zero iv = true -> is_dyn_base he b = true ->
     In b (rf_bases res) /\ rf_card acc + (if is_weak_base he b then 2 else 1) <= rf_card res) /\
  (forall iv, In (base_null, iv) l -> ii_contains_zero iv = true -> is_dyn_base he base_null = false ->
     rf_has_null res = true /\ rf_card acc + 1 <= rf_card res).
Proof.
  intros he l. induction l as [| [b0 iv0] tl IH]; intro acc; cbn [fold_left].
  - repeat split; try lia; try auto; intros; contradiction.
  - set (acc1 := resolve_step he acc (b0, iv0)).
    destruct (IH acc1) as (Hcard & Hbas & Hnull & Hdyn & Hhit_dyn & Hhit_null).
    assert (Hstep_card : rf_card acc <= rf_card acc1).
    { unfold acc1, resolve_step. destruct (ii_contains_zero iv0); [| lia].
      destruct (is_dyn_base he b0); [destruct (is_weak_base he b0); simpl; lia |].
      destruct (Z.eqb b0 base_null); simpl; lia. }
    assert (Hstep_bas : forall b, In b (rf_bases acc) -> In b (rf_bases acc1)).
    { intros b Hb. unfold acc1, resolve_step. destruct (ii_contains_zero iv0); [| exact Hb].
      destruct (is_dyn_base he b0); [right; exact Hb |].
      destruct (Z.eqb b0 base_null); exact Hb. }
    assert (Hstep_null : rf_has_null acc = true -> rf_has_null acc1 = true).
    { intro Hn. unfold acc1, resolve_step. destruct (ii_contains_zero iv0); [| exact Hn].
      destruct (is_dyn_base he b0); [exact Hn |].
      destruct (Z.eqb b0 base_null); [reflexivity | exact Hn]. }
    assert (Hstep_dyn : Forall (fun b => is_dyn_base he b = true) (rf_bases acc) ->
                        Forall (fun b => is_dyn_base he b = true) (rf_bases acc1)).
    { intro Hd. unfold acc1, resolve_step. destruct (ii_contains_zero iv0); [| exact Hd].
      destruct (is_dyn_base he b0) eqn:Ed; [constructor; [exact Ed | exact Hd] |].
      destruct (Z.eqb b0 base_null); exact Hd. }
    split; [lia |].
    split; [intros b Hb; apply Hbas, Hstep_bas, Hb |].
    split; [intro Hn; apply Hnull, Hstep_null, Hn |].
    split; [intro Hd; apply Hdyn, Hstep_dyn, Hd |].
    split.
    + intros b iv [Heq | Hin] Hcz Hdb.
      * inversion Heq; subst b0 iv0.
        assert (H1 : In b (rf_bases acc1) /\
                     rf_card acc + (if is_weak_base he b then 2 else 1) <= rf_card acc1).
        { unfold acc1, resolve_step. rewrite Hcz, Hdb. simpl. split; [left; reflexivity | lia]. }
        destruct H1 as [Hin1 Hc1]. split; [apply Hbas; exact Hin1 | lia].
      * destruct (Hhit_dyn b iv Hin Hcz Hdb) as [Hin2 Hc2]. split; [exact Hin2 | lia].
    + intros iv [Heq | Hin] Hcz Hnd.
      * inversion Heq; subst b0 iv0.
        assert (H1 : rf_has_null acc1 = true /\ rf_card acc + 1 <= rf_card acc1).
        { unfold acc1, resolve_step. rewrite Hcz, Hnd, Z.eqb_refl. simpl. split; [reflexivity | lia]. }
        destruct H1 as [Hn1 Hc1]. split; [apply Hnull; exact Hn1 | lia].
      * destruct (Hhit_null iv Hin Hcz Hnd) as [Hn2 Hc2]. split; [exact Hn2 | lia].
Qed.

Lemma resolve_bases_to_free_dyn : forall he arg b m,
  wf_heap_env he -> wf_addr arg ->
  gamma_addr arg b 0 ->
  am_find b (he_dyn he) = Some m ->
  In b (rf_bases (resolve_bases_to_free he arg)) /\
  (if am_weak m then 2 else 1) <= rf_card (resolve_bases_to_free he arg).
Proof.
  intros he arg b m Hhe Hwa Hg Em.
  destruct arg as [bs org | mm]; simpl in *.
  - destruct Hhe as (_ & Hsd & _).
    assert (Hin : In b (map fst (am_filter (fun b0 _ => bs_memb b0 bs) (he_dyn he)))).
    { apply in_map_iff. exists (b, m). split; [reflexivity |].
      apply (proj1 (am_find_In _ _ _ _ (am_filter_sorted _ _ _ Hsd))).
      rewrite am_find_filter by exact Hsd. rewrite Em.
      rewrite (proj2 (bs_memb_spec b bs) Hg). reflexivity. }
    split; [exact Hin |].
    destruct (map fst _) as [| b0 r]; [contradiction |].
    destruct (am_weak m); lia.
  - destruct Hwa as [Hs Hf].
    destruct Hg as [iv [Efind Hgo]].
    apply (proj1 (am_find_In _ _ _ _ Hs)) in Efind.
    rewrite Forall_forall in Hf. destruct (Hf (b, iv) Efind) as (_ & Hwiv & _). simpl in Hwiv.
    apply (proj2 (ii_contains_zero_spec iv Hwiv)) in Hgo.
    assert (Hdb : is_dyn_base he b = true) by (unfold is_dyn_base; rewrite Em; reflexivity).
    assert (Hwk : is_weak_base he b = am_weak m) by (unfold is_weak_base; rewrite Em; reflexivity).
    destruct (resolve_fold_step_mono he mm (mk_resolved_free [] 0 false))
      as (_ & _ & _ & _ & Hhit & _).
    destruct (Hhit b iv Efind Hgo Hdb) as [Hin Hc].
    rewrite Hwk in Hc. simpl in Hc. split; [exact Hin | lia].
Qed.

Lemma resolve_bases_to_free_null : forall he arg,
  wf_heap_env he -> wf_addr arg ->
  gamma_addr arg base_null 0 ->
  rf_has_null (resolve_bases_to_free he arg) = true /\
  1 <= rf_card (resolve_bases_to_free he arg).
Proof.
  intros he arg Hhe Hwa Hg.
  destruct arg as [bs org | mm]; simpl in *.
  - rewrite (proj2 (bs_memb_spec base_null bs) Hg).
    split; [reflexivity |].
    destruct (map fst _); lia.
  - destruct Hwa as [Hs Hf].
    destruct Hg as [iv [Efind Hgo]].
    apply (proj1 (am_find_In _ _ _ _ Hs)) in Efind.
    rewrite Forall_forall in Hf. destruct (Hf (base_null, iv) Efind) as (_ & Hwiv & _). simpl in Hwiv.
    apply (proj2 (ii_contains_zero_spec iv Hwiv)) in Hgo.
    assert (Hnd : is_dyn_base he base_null = false).
    { unfold is_dyn_base. destruct (am_find base_null (he_dyn he)) as [m |] eqn:Em; [| reflexivity].
      destruct (he_dyn_bound_lt he base_null m Hhe Em) as [Hp _].
      unfold base_null, CvalTypes.base_null in Hp. lia. }
    destruct (resolve_fold_step_mono he mm (mk_resolved_free [] 0 false))
      as (_ & _ & _ & _ & _ & Hhit).
    destruct (Hhit iv Efind Hgo Hnd) as [Hn Hc]. simpl in Hc. split; [exact Hn | lia].
Qed.

Lemma resolve_fold_strong_card : forall he l acc,
  let res := fold_left (resolve_step he) l acc in
  0 <= rf_card acc ->
  Z.of_nat (length (rf_bases acc)) + (if rf_has_null acc then 1 else 0) <= rf_card acc ->
  (rf_card acc <= 1 -> Forall (fun b => is_weak_base he b = false) (rf_bases acc)) ->
  Z.of_nat (length (rf_bases res)) + (if rf_has_null res then 1 else 0) <= rf_card res /\
  (rf_card res <= 1 -> Forall (fun b => is_weak_base he b = false) (rf_bases res)).
Proof.
  intros he l. induction l as [| [b0 iv0] tl IH]; intros acc res Hc0 Hlen0 Hwk0;
    unfold res; cbn [fold_left]; [split; assumption |].
  apply IH; unfold resolve_step.
  - destruct (ii_contains_zero iv0); [| exact Hc0].
    destruct (is_dyn_base he b0); [destruct (is_weak_base he b0); simpl; lia |].
    destruct (Z.eqb b0 base_null); simpl; lia.
  - destruct (ii_contains_zero iv0); [| exact Hlen0].
    destruct (is_dyn_base he b0);
      [destruct (is_weak_base he b0); cbn [rf_bases rf_card rf_has_null length]; rewrite Nat2Z.inj_succ; lia |].
    destruct (Z.eqb b0 base_null); cbn [rf_bases rf_card rf_has_null]; destruct (rf_has_null acc); lia.
  - destruct (ii_contains_zero iv0); [| exact Hwk0].
    destruct (is_dyn_base he b0).
    + destruct (is_weak_base he b0) eqn:Ew; simpl; [lia |].
      intro Hle. constructor; [exact Ew | apply Hwk0; lia].
    + destruct (Z.eqb b0 base_null); simpl; [intro Hle; apply Hwk0; lia | exact Hwk0].
Qed.

Lemma resolve_bases_to_free_strong_spec : forall he arg,
  let rf := resolve_bases_to_free he arg in
  rf_card rf <= 1 ->
  Forall (fun b => is_weak_base he b = false) (rf_bases rf) /\
  Z.of_nat (length (rf_bases rf)) + (if rf_has_null rf then 1 else 0) <= rf_card rf.
Proof.
  intros he arg rf Hc. unfold rf in *.
  destruct arg as [bs org | mm]; simpl in *.
  - destruct (map fst _) as [| b0 r], (bs_memb base_null bs); simpl in *; try lia.
    split; [constructor | lia].
  - destruct (resolve_fold_strong_card he mm (mk_resolved_free [] 0 false)
                ltac:(simpl; lia) ltac:(simpl; lia) ltac:(intros _; constructor))
      as [Hlen Hwk].
    split; [apply Hwk; exact Hc | exact Hlen].
Qed.

(** Free a list of dynamic bases: removes bases from the model ONLY when
    [exact = true] AND every base in [bases] is strong!  Always applies
    [make_escaping_model] when [bases <> []]. *)
Definition free_bases (exact : bool) (bases : list base_id) (st : alloc_state) : alloc_state :=
  match bases with
  | [] => st
  | _ =>
      let he := as_heap st in
      let strong := exact && forallb (fun b => negb (is_weak_base he b)) bases in
      let m1 := if strong then LmapModel.m_remove_variables bases (as_model st)
                else as_model st in
      mk_alloc_state he (make_escaping_model m1)
  end.

Lemma free_bases_heap : forall exact bases st,
  as_heap (free_bases exact bases st) = as_heap st.
Proof. intros exact [| b bs] [he m]; reflexivity. Qed.

Theorem free_bases_wf : forall exact bases st,
  wf_alloc_state st -> wf_alloc_state (free_bases exact bases st).
Proof.
  intros exact [| b bs] [he m] [Hhe Hmod]; [split; assumption |].
  unfold free_bases, wf_alloc_state; cbn [as_heap as_model].
  split; [exact Hhe |].
  apply make_escaping_model_wf.
  destruct (exact && forallb (fun b0 => negb (is_weak_base he b0)) (b :: bs));
    [apply LmapModel.m_remove_variables_wf; exact Hmod | exact Hmod].
Qed.

Theorem free_bases_sound : forall exact bases le st chs chs',
  wf_alloc_state st ->
  gamma_alloc_state le st chs ->
  (* Every base that is strongly removed must be dead in [chs'] *)
  (exact = true -> forallb (fun b => negb (is_weak_base (as_heap st) b)) bases = true ->
   forall b, In b bases -> cs_live (chs_cstate chs') b = false /\ chs_dyn chs' b = None) ->
  (* Every remaining live base was live in [chs] with escaping-only bit changes *)
  (forall b, 0 <= b -> cs_live (chs_cstate chs') b = true ->
     cs_live (chs_cstate chs) b = true /\
     mem_escape (cs_mem (chs_cstate chs) b) (cs_mem (chs_cstate chs') b)) ->
  (* Static bases stay live and [chs_dyn] only shrinks *)
  (forall b, 0 <= b -> bi_kind (heap_model_env (as_heap st) b) <> BKAllocated ->
     cs_live (chs_cstate chs') b = cs_live (chs_cstate chs) b) ->
  (forall b reg sz, chs_dyn chs' b = Some (reg, sz) ->
     chs_dyn chs b = Some (reg, sz) /\ cs_live (chs_cstate chs') b = true) ->
  (forall b, chs_dyn chs' b = None -> am_find b (he_dyn (as_heap st)) <> None ->
     cs_live (chs_cstate chs') b = false) ->
  (bases = [] -> chs' = chs) ->
  gamma_alloc_state le (free_bases exact bases st) chs'.
Proof.
  intros exact bases le [he m] chs chs' [Hhe Hmod] [Hgm [Hdyn1 Hdyn2]]
    Hrem Hlive Hstat Hdyn_sub Hdyn_dead Hnil.
  destruct bases as [| b0 bs];
    [rewrite (Hnil eq_refl); split; [exact Hgm | split; [exact Hdyn1 | exact Hdyn2]] |].
  unfold free_bases, gamma_alloc_state; cbn [as_heap as_model] in *.
  split; [| split].
  - set (strong := exact && forallb (fun b => negb (is_weak_base he b)) (b0 :: bs)).
    set (m1 := if strong then LmapModel.m_remove_variables (b0 :: bs) m else m).
    assert (Hmod1 : wf_model (heap_model_env he) m1).
    { unfold m1. destruct strong; [apply LmapModel.m_remove_variables_wf; exact Hmod | exact Hmod]. }
    assert (Hgm1 : gamma_model (heap_model_env he) le m1
                     (mk_cstate (cs_live (chs_cstate chs')) (cs_mem (chs_cstate chs)))).
    { unfold m1. destruct strong eqn:Estr.
      - unfold strong in Estr. rewrite andb_true_iff in Estr. destruct Estr as [Hex Hall].
        destruct m as [| | mm]; [contradiction | exact I |].
        intros b Hb. unfold LmapModel.m_remove_variables.
        rewrite LmapModel.fod_filter by (eapply LmapModel.wf_mmap_sorted; exact Hmod).
        destruct (negb (existsb (Z.eqb b) (b0 :: bs))) eqn:Enot.
        + specialize (Hgm b Hb). unfold gamma_base in *.
          destruct (bi_validity (heap_model_env he b)); try exact I;
            (destruct Hgm as [Hs0 Hl0]; split;
             [intro Hnk; simpl; rewrite Hstat by assumption; apply Hs0; exact Hnk
              | intro Hlb; simpl in Hlb; apply Hl0; exact (proj1 (Hlive b Hb Hlb))]).
        + apply negb_false_iff, LmapModel.existsb_eqb_in in Enot.
          destruct (Hrem Hex Hall b Enot) as [Hdead _].
          assert (Halloc : bi_kind (heap_model_env he b) = BKAllocated \/
                           cs_live (chs_cstate chs) b = false).
          { destruct (bi_kind (heap_model_env he b)) eqn:Ek;
              try (left; reflexivity);
              right; pose proof (Hstat b Hb ltac:(rewrite Ek; discriminate)); congruence. }
          unfold gamma_base.
          destruct (bi_validity (heap_model_env he b)) eqn:Ev; try exact I;
            (split;
             [intro Hnk; destruct Halloc as [Ha | Hd]; [contradiction |];
              specialize (Hgm b Hb); unfold gamma_base in Hgm; rewrite Ev in Hgm;
              destruct Hgm as [Hs0 _]; pose proof (Hs0 Hnk); congruence
              | intro Hc; simpl in Hc; congruence]).
      - destruct m as [| | mm]; [contradiction | exact I |].
        intros b Hb. specialize (Hgm b Hb). unfold gamma_base in *.
        destruct (bi_validity (heap_model_env he b)); try exact I;
          (destruct Hgm as [Hs0 Hl0]; split;
           [intro Hnk; simpl; rewrite Hstat by assumption; apply Hs0; exact Hnk
            | intro Hlb; simpl in Hlb; apply Hl0; exact (proj1 (Hlive b Hb Hlb))]). }
    eapply make_escaping_model_sound; [exact Hmod1 | exact Hgm1 | |].
    + intros b _. reflexivity.
    + intros b Hb Hlb. simpl. exact (proj2 (Hlive b Hb Hlb)).
  - intros b reg sz Hch.
    destruct (Hdyn_sub b reg sz Hch) as [Hch0 Hlb].
    destruct (Hdyn1 b reg sz Hch0) as (Hp & Hsz & _ & m0 & Ef & Er & Hmn & Hmx).
    repeat split; try assumption. exists m0. repeat split; assumption.
  - intros b Hn Hfind. apply Hdyn_dead; assumption.
Qed.



(** ========================================================================= *)
(** Section 5: Concrete heap steps and dynamic-allocation builtins            *)
(** ========================================================================= *)

(** Concrete heap allocation: binds base [b] as live in region [reg] with
    size [sz] bytes and initial memory [M_init]. *)
Definition chs_alloc (chs : cheap_state) (b : base_id) (reg : alloc_region)
  (sz : Z) (M_init : mem) : cheap_state :=
  let cs := chs_cstate chs in
  mk_cheap_state
    (mk_cstate (fun b' => if Z.eqb b' b then true else cs_live cs b')
               (fun b' => if Z.eqb b' b then M_init else cs_mem cs b'))
    (fun b' => if Z.eqb b' b then Some (reg, sz) else chs_dyn chs b').

(** Concrete heap free of a single live dynamic base [b]: marks [b] dead and
    allows initialized pointer bits in other live blocks to become [CB_esc]. *)
Definition chs_free_one (chs : cheap_state) (b : base_id) (chs' : cheap_state) : Prop :=
  cs_live (chs_cstate chs') b = false /\
  chs_dyn chs' b = None /\
  (forall b', b' <> b ->
     cs_live (chs_cstate chs') b' = cs_live (chs_cstate chs) b' /\
     chs_dyn chs' b' = chs_dyn chs b' /\
     (cs_live (chs_cstate chs') b' = true ->
        mem_escape (cs_mem (chs_cstate chs) b') (cs_mem (chs_cstate chs') b'))).

(** Concrete heap free of a set of bases [bs] (for automatic deallocation). *)
Definition chs_free_set (chs : cheap_state) (bs : list base_id) (chs' : cheap_state) : Prop :=
  (bs = [] -> chs' = chs) /\
  (forall b, In b bs -> cs_live (chs_cstate chs') b = false /\ chs_dyn chs' b = None) /\
  (forall b, ~ In b bs ->
     cs_live (chs_cstate chs') b = cs_live (chs_cstate chs) b /\
     chs_dyn chs' b = chs_dyn chs b /\
     (cs_live (chs_cstate chs') b = true ->
        mem_escape (cs_mem (chs_cstate chs) b) (cs_mem (chs_cstate chs') b))).

(** Concrete [realloc] block memory: preserves prefix
    [[0 .. 8 * min(old_sz, new_sz) - 1]] from [M_old] and sets grown suffix
    to [CB_uninit]. *)
Definition mem_realloc_copy (M_old : mem) (old_sz new_sz : Z) : mem :=
  fun p => if (0 <=? p) && (p <? 8 * Z.min old_sz new_sz) then M_old p else CB_uninit.

(** Concrete [realloc] transition from live dynamic base [b_old] (size [old_sz])
    to base [b_new] (size [new_sz]). *)
Definition chs_realloc (chs : cheap_state) (b_old b_new : base_id)
  (old_sz new_sz : Z) (chs' : cheap_state) : Prop :=
  cs_live (chs_cstate chs') b_new = true /\
  chs_dyn chs' b_new = Some (AR_Malloc, new_sz) /\
  cs_mem (chs_cstate chs') b_new = mem_realloc_copy (cs_mem (chs_cstate chs) b_old) old_sz new_sz /\
  (b_old <> b_new -> cs_live (chs_cstate chs') b_old = false /\ chs_dyn chs' b_old = None) /\
  (forall b', b' <> b_old -> b' <> b_new ->
     cs_live (chs_cstate chs') b' = cs_live (chs_cstate chs) b' /\
     chs_dyn chs' b' = chs_dyn chs b' /\
     (cs_live (chs_cstate chs') b' = true ->
        mem_escape (cs_mem (chs_cstate chs) b') (cs_mem (chs_cstate chs') b'))).

(** ------------------------------------------------------------------------- *)
(** [wrap_fallible_alloc], [builtin_malloc], [builtin_vla_alloc],             *)
(** [builtin_alloca], and [builtin_calloc]                                    *)
(** ------------------------------------------------------------------------- *)

Definition wrap_fallible_alloc (returns_null : option bool)
  (ret : addr_bytes) (orig_st new_st : alloc_state) : list alloc_outcome :=
  let may_fail :=
    match returns_null with
    | Some b => b
    | None => he_alloc_returns_null (as_heap orig_st)
    end in
  let success := mk_alloc_outcome (Some ret) new_st in
  if may_fail then
    let failure := mk_alloc_outcome (Some ab_singleton_zero) orig_st in
    [success; failure]
  else [success].

Lemma wrap_fallible_alloc_wf : forall returns_null ret orig_st new_st,
  wf_addr ret -> wf_alloc_state orig_st -> wf_alloc_state new_st ->
  Forall (fun o => wf_alloc_state (ao_state o) /\
                   match ao_ret o with Some r => wf_addr r | None => True end)
         (wrap_fallible_alloc returns_null ret orig_st new_st).
Proof.
  intros rn ret orig_st new_st Hwr Hwo Hwn. unfold wrap_fallible_alloc.
  destruct (match rn with Some b => b | None => he_alloc_returns_null (as_heap orig_st) end);
    constructor; simpl; try split; try assumption;
    try (constructor; [simpl; split; [exact Hwo | exact ab_singleton_zero_wf] | constructor]);
    constructor.
Qed.

Lemma alloc_and_init_sound : forall le mode reg stack_id sizev v st b mv st1 chs sz M_init,
  wf_vou v -> vou_is_isotropic v = true ->
  wf_alloc_state st ->
  gamma_alloc_state le st chs ->
  0 <= sz <= he_max_byte_size (as_heap st) ->
  gamma_addr sizev base_null sz ->
  (forall p, gamma_bit v (M_init p)) ->
  choose_base_allocation mode reg stack_id sizev st = (b, mv, st1) ->
  wf_alloc_state (add_v v st1 b mv) /\
  gamma_alloc_state le (add_v v st1 b mv) (chs_alloc chs b reg sz M_init).
Proof.
  intros le mode reg stack_id sizev v st b mv st1 chs sz M_init
    Hwv Hiso Hwf [Hgm [Hdyn1 Hdyn2]] Hsz Hgsz Hbits Heq.
  destruct (choose_base_allocation_spec mode reg stack_id sizev st b mv st1 Hwf Heq)
    as (Hwf1 & Hbpos & Hblt & _ & _ & [m (Ef & Er & Hwfm & Hszm)] & Hfo & Heo & Hoth).
  split.
  - apply add_v_wf; [exact Hwv | lia | exact Hwf1].
  - unfold gamma_alloc_state. rewrite add_v_heap.
    split.
    + eapply add_v_sound_new with (cs := chs_cstate chs).
      * exact Hwv.
      * exact Hiso.
      * lia.
      * exact Hwf1.
      * unfold heap_model_env. rewrite Ef. unfold alloc_meta_to_base_info; simpl. discriminate.
      * unfold chs_alloc; simpl. rewrite Z.eqb_refl. reflexivity.
      * intros b' Hne. unfold chs_alloc; simpl.
        replace (Z.eqb b' b) with false by (symmetry; apply Z.eqb_neq; exact Hne).
        split; reflexivity.
      * apply Hoth. exact Hgm.
      * unfold chs_alloc; simpl. rewrite Z.eqb_refl. exact Hbits.
    + split.
      * intros b' reg' sz' Hch. unfold chs_alloc in Hch; simpl in Hch.
        destruct (Z.eqb_spec b' b) as [Eb | Eb].
        -- subst b'. inversion Hch; subst reg' sz'.
           unfold chs_alloc; simpl. rewrite Z.eqb_refl.
           repeat split; [exact Hbpos | lia |].
           exists m. destruct (Hszm sz Hsz Hgsz) as [Hmn Hmx].
           split; [exact Ef | split; [exact Er | split; [exact Hmn | exact Hmx]]].
        -- destruct (Hdyn1 b' reg' sz' Hch) as (Hp & Hs0 & Hl & m0 & Ef0 & Er0 & Hmn & Hmx).
           unfold chs_alloc; simpl.
           replace (Z.eqb b' b) with false by (symmetry; apply Z.eqb_neq; exact Eb).
           split; [exact Hp | split; [exact Hs0 | split; [exact Hl |]]].
           exists m0. rewrite Hfo by exact Eb.
           split; [exact Ef0 | split; [exact Er0 | split; [exact Hmn | exact Hmx]]].
      * intros b' Hn Hfd. unfold chs_alloc in Hn; simpl in Hn.
        destruct (Z.eqb_spec b' b) as [Eb | Eb]; [discriminate |].
        unfold chs_alloc; simpl.
        replace (Z.eqb b' b) with false by (symmetry; apply Z.eqb_neq; exact Eb).
        rewrite Hfo in Hfd by exact Eb. apply Hdyn2; assumption.
Qed.

Definition builtin_malloc_aux (mode : alloc_mode) (reg : alloc_region)
  (returns_null : option bool) (stack_id : Z)
  (sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  match as_model st with
  | MBottom => mk_alloc_res [] false
  | _ =>
      let '(b, max_v, st1) := choose_base_allocation mode reg stack_id sizev st in
      let st2 := add_uninitialized st1 b max_v in
      let ret := LocationsSpec.ab_inject b ii_zero in
      mk_alloc_res (wrap_fallible_alloc returns_null ret st st2) false
  end.

Definition builtin_malloc (mode : alloc_mode) (stack_id : Z)
  (sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  builtin_malloc_aux mode AR_Malloc None stack_id sizev st.

Definition builtin_vla_alloc (mode : alloc_mode) (stack_id : Z)
  (sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  builtin_malloc_aux mode AR_VLA (Some false) stack_id sizev st.

Definition builtin_alloca (mode : alloc_mode) (stack_id : Z)
  (sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  builtin_malloc_aux mode AR_Alloca (Some false) stack_id sizev st.

Theorem builtin_malloc_aux_wf : forall mode reg rn stack_id sizev st,
  wf_alloc_state st ->
  Forall (fun o => wf_alloc_state (ao_state o) /\
                   match ao_ret o with Some r => wf_addr r | None => True end)
         (abr_outcomes (builtin_malloc_aux mode reg rn stack_id sizev st)).
Proof.
  intros mode reg rn stack_id sizev st Hwf.
  unfold builtin_malloc_aux.
  destruct (as_model st) eqn:Em; [simpl; constructor | |].
  all: destruct (choose_base_allocation mode reg stack_id sizev st) as [[b mv] st1] eqn:Ec;
       destruct (choose_base_allocation_spec mode reg stack_id sizev st b mv st1 Hwf Ec)
         as (Hwf1 & Hbpos & _);
       cbn [abr_outcomes]; apply wrap_fallible_alloc_wf;
       [apply LocationsSpec.ab_inject_wf; [lia | exact ii_zero_wf]
        | exact Hwf
        | apply add_v_wf; [exact vou_uninitialized_wf | lia | exact Hwf1]].
Qed.

Theorem builtin_malloc_wf : forall mode stack_id sizev st,
  wf_alloc_state st ->
  Forall (fun o => wf_alloc_state (ao_state o) /\
                   match ao_ret o with Some r => wf_addr r | None => True end)
         (abr_outcomes (builtin_malloc mode stack_id sizev st)).
Proof. intros. apply builtin_malloc_aux_wf; assumption. Qed.

Theorem builtin_vla_alloc_wf : forall mode stack_id sizev st,
  wf_alloc_state st ->
  Forall (fun o => wf_alloc_state (ao_state o) /\
                   match ao_ret o with Some r => wf_addr r | None => True end)
         (abr_outcomes (builtin_vla_alloc mode stack_id sizev st)).
Proof. intros. apply builtin_malloc_aux_wf; assumption. Qed.

Theorem builtin_alloca_wf : forall mode stack_id sizev st,
  wf_alloc_state st ->
  Forall (fun o => wf_alloc_state (ao_state o) /\
                   match ao_ret o with Some r => wf_addr r | None => True end)
         (abr_outcomes (builtin_alloca mode stack_id sizev st)).
Proof. intros. apply builtin_malloc_aux_wf; assumption. Qed.

Theorem builtin_malloc_aux_sound : forall le mode reg rn stack_id sizev st chs sz,
  wf_alloc_state st ->
  gamma_alloc_state le st chs ->
  0 <= sz <= he_max_byte_size (as_heap st) ->
  gamma_addr sizev base_null sz ->
  (exists o b,
     In o (abr_outcomes (builtin_malloc_aux mode reg rn stack_id sizev st)) /\
     (exists ret, ao_ret o = Some ret /\ gamma_addr ret b 0) /\
     gamma_alloc_state le (ao_state o) (chs_alloc chs b reg sz (fun _ => CB_uninit))) /\
  ((match rn with Some f => f | None => he_alloc_returns_null (as_heap st) end) = true ->
   exists o,
     In o (abr_outcomes (builtin_malloc_aux mode reg rn stack_id sizev st)) /\
     (exists ret, ao_ret o = Some ret /\ gamma_addr ret base_null 0) /\
     gamma_alloc_state le (ao_state o) chs).
Proof.
  intros le mode reg rn stack_id sizev st chs sz Hwf Hg Hsz Hgsz.
  unfold builtin_malloc_aux.
  destruct (as_model st) eqn:Em.
  { exfalso. destruct Hg as [Hgm _]. rewrite Em in Hgm. exact Hgm. }
  all: destruct (choose_base_allocation mode reg stack_id sizev st) as [[b mv] st1] eqn:Ec;
       destruct (alloc_and_init_sound le mode reg stack_id sizev vou_uninitialized st b mv st1 chs sz
                   (fun _ => CB_uninit) vou_uninitialized_wf eq_refl Hwf Hg Hsz Hgsz
                   (fun _ => eq_refl) Ec) as [_ Hg2];
       cbn [abr_outcomes ao_ret ao_state]; unfold wrap_fallible_alloc; split.
  - exists (mk_alloc_outcome (Some (LocationsSpec.ab_inject b ii_zero)) (add_uninitialized st1 b mv)), b.
    split; [destruct (match rn with Some f => f | None => he_alloc_returns_null (as_heap st) end);
            left; reflexivity |].
    split; [eexists; split; [reflexivity | apply LocationsSpec.ab_inject_iff; split; [reflexivity | apply ii_zero_gamma; reflexivity]] |].
    exact Hg2.
  - intro Hfail. rewrite Hfail.
    exists (mk_alloc_outcome (Some ab_singleton_zero) st).
    split; [right; left; reflexivity |].
    split; [eexists; split; [reflexivity | exact ab_singleton_zero_sound] | exact Hg].
  - exists (mk_alloc_outcome (Some (LocationsSpec.ab_inject b ii_zero)) (add_uninitialized st1 b mv)), b.
    split; [destruct (match rn with Some f => f | None => he_alloc_returns_null (as_heap st) end);
            left; reflexivity |].
    split; [eexists; split; [reflexivity | apply LocationsSpec.ab_inject_iff; split; [reflexivity | apply ii_zero_gamma; reflexivity]] |].
    exact Hg2.
  - intro Hfail. rewrite Hfail.
    exists (mk_alloc_outcome (Some ab_singleton_zero) st).
    split; [right; left; reflexivity |].
    split; [eexists; split; [reflexivity | exact ab_singleton_zero_sound] | exact Hg].
Qed.

Theorem builtin_malloc_sound : forall le mode stack_id sizev st chs sz,
  wf_alloc_state st -> gamma_alloc_state le st chs ->
  0 <= sz <= he_max_byte_size (as_heap st) -> gamma_addr sizev base_null sz ->
  (exists o b,
     In o (abr_outcomes (builtin_malloc mode stack_id sizev st)) /\
     (exists ret, ao_ret o = Some ret /\ gamma_addr ret b 0) /\
     gamma_alloc_state le (ao_state o) (chs_alloc chs b AR_Malloc sz (fun _ => CB_uninit))) /\
  (he_alloc_returns_null (as_heap st) = true ->
   exists o,
     In o (abr_outcomes (builtin_malloc mode stack_id sizev st)) /\
     (exists ret, ao_ret o = Some ret /\ gamma_addr ret base_null 0) /\
     gamma_alloc_state le (ao_state o) chs).
Proof. intros. apply builtin_malloc_aux_sound; assumption. Qed.

Theorem builtin_vla_alloc_sound : forall le mode stack_id sizev st chs sz,
  wf_alloc_state st -> gamma_alloc_state le st chs ->
  0 <= sz <= he_max_byte_size (as_heap st) -> gamma_addr sizev base_null sz ->
  exists o b,
    In o (abr_outcomes (builtin_vla_alloc mode stack_id sizev st)) /\
    (exists ret, ao_ret o = Some ret /\ gamma_addr ret b 0) /\
    gamma_alloc_state le (ao_state o) (chs_alloc chs b AR_VLA sz (fun _ => CB_uninit)).
Proof. intros. exact (proj1 (builtin_malloc_aux_sound le mode AR_VLA (Some false) stack_id sizev st chs sz H H0 H1 H2)). Qed.

Theorem builtin_alloca_sound : forall le mode stack_id sizev st chs sz,
  wf_alloc_state st -> gamma_alloc_state le st chs ->
  0 <= sz <= he_max_byte_size (as_heap st) -> gamma_addr sizev base_null sz ->
  exists o b,
    In o (abr_outcomes (builtin_alloca mode stack_id sizev st)) /\
    (exists ret, ao_ret o = Some ret /\ gamma_addr ret b 0) /\
    gamma_alloc_state le (ao_state o) (chs_alloc chs b AR_Alloca sz (fun _ => CB_uninit)).
Proof. intros. exact (proj1 (builtin_malloc_aux_sound le mode AR_Alloca (Some false) stack_id sizev st chs sz H H0 H1 H2)). Qed.

(** [calloc(nmemb, size)]: exact [Z] overflow check against [he_max_byte_size]
    (representing [SIZE_MAX] inclusive, fixing upstream BMEM-08 / #56 where
    [Bit_utils.max_byte_size ()] allowed [SIZE_MAX + 1]). *)
Definition builtin_calloc (mode : alloc_mode) (stack_id : Z)
  (nmemb sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  match as_model st with
  | MBottom => mk_alloc_res [] false
  | _ =>
      let max_sz := he_max_byte_size (as_heap st) in
      let total_size := ab_mul_nonneg nmemb sizev in
      let size_ok := alloc_size_ok max_sz total_size in
      match size_ok with
      | FT_False =>
          mk_alloc_res [mk_alloc_outcome (Some ab_singleton_zero) st] true
      | FT_True =>
          let '(b, max_v, st1) := choose_base_allocation mode AR_Malloc stack_id total_size st in
          let st2 := add_zeroes st1 b max_v in
          let ret := LocationsSpec.ab_inject b ii_zero in
          mk_alloc_res (wrap_fallible_alloc None ret st st2) false
      | FT_Unknown =>
          let valid_size := ab_narrow_ok_size max_sz total_size in
          let '(b, max_v, st1) := choose_base_allocation mode AR_Malloc stack_id valid_size st in
          let st2 := add_zeroes st1 b max_v in
          let ret := LocationsSpec.ab_inject b ii_zero in
          mk_alloc_res (wrap_fallible_alloc (Some true) ret st st2) true
      end
  end.

Theorem builtin_calloc_wf : forall mode stack_id nmemb sizev st,
  wf_alloc_state st ->
  Forall (fun o => wf_alloc_state (ao_state o) /\
                   match ao_ret o with Some r => wf_addr r | None => True end)
         (abr_outcomes (builtin_calloc mode stack_id nmemb sizev st)).
Proof.
  intros mode stack_id nmemb sizev st Hwf.
  unfold builtin_calloc.
  destruct (as_model st); [simpl; constructor | |].
  all: destruct (alloc_size_ok (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev));
       [| simpl; constructor; [simpl; split; [exact Hwf | exact ab_singleton_zero_wf] | constructor] |];
       match goal with
       | |- context[choose_base_allocation ?md ?rg ?sk ?sv ?s] =>
           destruct (choose_base_allocation md rg sk sv s) as [[b mv] st1] eqn:Ec;
           destruct (choose_base_allocation_spec md rg sk sv s b mv st1 Hwf Ec) as (Hwf1 & Hbpos & _);
           cbn [abr_outcomes]; apply wrap_fallible_alloc_wf;
           [apply LocationsSpec.ab_inject_wf; [lia | exact ii_zero_wf]
            | exact Hwf
            | apply add_v_wf; [exact vou_zero_wf | lia | exact Hwf1]]
       end.
Qed.

Theorem builtin_calloc_sound_ok : forall le mode stack_id nmemb sizev st chs n s,
  wf_alloc_state st -> gamma_alloc_state le st chs ->
  0 <= n -> 0 <= s -> n * s <= he_max_byte_size (as_heap st) ->
  gamma_addr nmemb base_null n -> gamma_addr sizev base_null s ->
  exists o b,
    In o (abr_outcomes (builtin_calloc mode stack_id nmemb sizev st)) /\
    (exists ret, ao_ret o = Some ret /\ gamma_addr ret b 0) /\
    gamma_alloc_state le (ao_state o) (chs_alloc chs b AR_Malloc (n * s) (fun _ => CB_bit false)).
Proof.
  intros le mode stack_id nmemb sizev st chs n s Hwf Hg Hn Hs Hbd Hgn Hgs.
  pose proof (ab_mul_nonneg_sound nmemb sizev n s Hn Hs Hgn Hgs) as Hmul.
  assert (Hns : 0 <= n * s <= he_max_byte_size (as_heap st)) by nia.
  assert (Hmx : 0 <= he_max_byte_size (as_heap st)) by lia.
  unfold builtin_calloc.
  destruct (as_model st) eqn:Em;
    [exfalso; destruct Hg as [Hgm _]; rewrite Em in Hgm; exact Hgm | |];
    destruct (alloc_size_ok (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev)) eqn:Hok.
  - destruct (choose_base_allocation mode AR_Malloc stack_id (ab_mul_nonneg nmemb sizev) st)
      as [[b mv] st1] eqn:Ec.
    destruct (alloc_and_init_sound le mode AR_Malloc stack_id (ab_mul_nonneg nmemb sizev)
                vou_zero st b mv st1 chs (n * s) (fun _ => CB_bit false)
                vou_zero_wf eq_refl Hwf Hg Hns Hmul (fun _ => eq_refl) Ec) as [_ Hg2].
    exists (mk_alloc_outcome (Some (LocationsSpec.ab_inject b ii_zero)) (add_zeroes st1 b mv)), b.
    cbn [abr_outcomes ao_ret ao_state]. unfold wrap_fallible_alloc.
    split; [destruct (he_alloc_returns_null (as_heap st)); left; reflexivity |].
    split; [eexists; split; [reflexivity | apply LocationsSpec.ab_inject_iff; split; [reflexivity | apply ii_zero_gamma; reflexivity]] | exact Hg2].
  - exfalso. eapply alloc_size_ok_sound_false;
      [exact Hmx | apply ab_mul_nonneg_wf | exact Hok | exact Hmul | exact Hns].
  - pose proof (ab_narrow_ok_size_sound (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev)
                  (n * s) Hns (ab_mul_nonneg_wf nmemb sizev) Hmul) as Hnar.
    destruct (choose_base_allocation mode AR_Malloc stack_id
                (ab_narrow_ok_size (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev)) st)
      as [[b mv] st1] eqn:Ec.
    destruct (alloc_and_init_sound le mode AR_Malloc stack_id
                (ab_narrow_ok_size (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev))
                vou_zero st b mv st1 chs (n * s) (fun _ => CB_bit false)
                vou_zero_wf eq_refl Hwf Hg Hns Hnar (fun _ => eq_refl) Ec) as [_ Hg2].
    exists (mk_alloc_outcome (Some (LocationsSpec.ab_inject b ii_zero)) (add_zeroes st1 b mv)), b.
    cbn [abr_outcomes ao_ret ao_state]. unfold wrap_fallible_alloc.
    split; [left; reflexivity |].
    split; [eexists; split; [reflexivity | apply LocationsSpec.ab_inject_iff; split; [reflexivity | apply ii_zero_gamma; reflexivity]] | exact Hg2].
  - destruct (choose_base_allocation mode AR_Malloc stack_id (ab_mul_nonneg nmemb sizev) st)
      as [[b mv] st1] eqn:Ec.
    destruct (alloc_and_init_sound le mode AR_Malloc stack_id (ab_mul_nonneg nmemb sizev)
                vou_zero st b mv st1 chs (n * s) (fun _ => CB_bit false)
                vou_zero_wf eq_refl Hwf Hg Hns Hmul (fun _ => eq_refl) Ec) as [_ Hg2].
    exists (mk_alloc_outcome (Some (LocationsSpec.ab_inject b ii_zero)) (add_zeroes st1 b mv)), b.
    cbn [abr_outcomes ao_ret ao_state]. unfold wrap_fallible_alloc.
    split; [destruct (he_alloc_returns_null (as_heap st)); left; reflexivity |].
    split; [eexists; split; [reflexivity | apply LocationsSpec.ab_inject_iff; split; [reflexivity | apply ii_zero_gamma; reflexivity]] | exact Hg2].
  - exfalso. eapply alloc_size_ok_sound_false;
      [exact Hmx | apply ab_mul_nonneg_wf | exact Hok | exact Hmul | exact Hns].
  - pose proof (ab_narrow_ok_size_sound (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev)
                  (n * s) Hns (ab_mul_nonneg_wf nmemb sizev) Hmul) as Hnar.
    destruct (choose_base_allocation mode AR_Malloc stack_id
                (ab_narrow_ok_size (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev)) st)
      as [[b mv] st1] eqn:Ec.
    destruct (alloc_and_init_sound le mode AR_Malloc stack_id
                (ab_narrow_ok_size (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev))
                vou_zero st b mv st1 chs (n * s) (fun _ => CB_bit false)
                vou_zero_wf eq_refl Hwf Hg Hns Hnar (fun _ => eq_refl) Ec) as [_ Hg2].
    exists (mk_alloc_outcome (Some (LocationsSpec.ab_inject b ii_zero)) (add_zeroes st1 b mv)), b.
    cbn [abr_outcomes ao_ret ao_state]. unfold wrap_fallible_alloc.
    split; [left; reflexivity |].
    split; [eexists; split; [reflexivity | apply LocationsSpec.ab_inject_iff; split; [reflexivity | apply ii_zero_gamma; reflexivity]] | exact Hg2].
Qed.

Theorem builtin_calloc_sound_overflow : forall le mode stack_id nmemb sizev st chs n s,
  wf_alloc_state st -> gamma_alloc_state le st chs ->
  0 <= n -> 0 <= s -> he_max_byte_size (as_heap st) < n * s ->
  gamma_addr nmemb base_null n -> gamma_addr sizev base_null s ->
  abr_alarm (builtin_calloc mode stack_id nmemb sizev st) = true /\
  exists o,
    In o (abr_outcomes (builtin_calloc mode stack_id nmemb sizev st)) /\
    (exists ret, ao_ret o = Some ret /\ gamma_addr ret base_null 0) /\
    gamma_alloc_state le (ao_state o) chs.
Proof.
  intros le mode stack_id nmemb sizev st chs n s Hwf Hg Hn Hs Hovf Hgn Hgs.
  pose proof (ab_mul_nonneg_sound nmemb sizev n s Hn Hs Hgn Hgs) as Hmul.
  assert (Hmx : 0 <= he_max_byte_size (as_heap st)) by (destruct Hwf as [[_ [_ [_ [H ?]]]] _]; lia).
  unfold builtin_calloc.
  destruct (as_model st) eqn:Em;
    [exfalso; destruct Hg as [Hgm _]; rewrite Em in Hgm; exact Hgm | |];
    destruct (alloc_size_ok (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev)) eqn:Hok.
  - exfalso. pose proof (alloc_size_ok_sound_true _ _ _ Hmx (ab_mul_nonneg_wf nmemb sizev) Hok Hmul). lia.
  - split; [reflexivity |].
    exists (mk_alloc_outcome (Some ab_singleton_zero) st).
    split; [left; reflexivity | split; [eexists; split; [reflexivity | exact ab_singleton_zero_sound] | exact Hg]].
  - destruct (choose_base_allocation mode AR_Malloc stack_id _ st) as [[b mv] st1].
    split; [reflexivity |].
    exists (mk_alloc_outcome (Some ab_singleton_zero) st).
    cbn [abr_outcomes ao_ret ao_state]. unfold wrap_fallible_alloc.
    split; [right; left; reflexivity | split; [eexists; split; [reflexivity | exact ab_singleton_zero_sound] | exact Hg]].
  - exfalso. pose proof (alloc_size_ok_sound_true _ _ _ Hmx (ab_mul_nonneg_wf nmemb sizev) Hok Hmul). lia.
  - split; [reflexivity |].
    exists (mk_alloc_outcome (Some ab_singleton_zero) st).
    split; [left; reflexivity | split; [eexists; split; [reflexivity | exact ab_singleton_zero_sound] | exact Hg]].
  - destruct (choose_base_allocation mode AR_Malloc stack_id _ st) as [[b mv] st1].
    split; [reflexivity |].
    exists (mk_alloc_outcome (Some ab_singleton_zero) st).
    cbn [abr_outcomes ao_ret ao_state]. unfold wrap_fallible_alloc.
    split; [right; left; reflexivity | split; [eexists; split; [reflexivity | exact ab_singleton_zero_sound] | exact Hg]].
Qed.

(** ------------------------------------------------------------------------- *)
(** [builtin_free], weak-safe [builtin_vla_free],                             *)
(** and weak-safe [builtin_free_automatic_bases]                              *)
(** ------------------------------------------------------------------------- *)

Lemma mem_escape_refl : forall M, mem_escape M M.
Proof. intros M p. left. reflexivity. Qed.

Definition builtin_free (arg : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  match as_model st with
  | MBottom => mk_alloc_res [] false
  | _ =>
      let he := as_heap st in
      let rf := resolve_bases_to_free he arg in
      if Z.leb (rf_card rf) 0 then
        mk_alloc_res [] true
      else
        let strong := Z.leb (rf_card rf) 1 in
        let st' := free_bases strong (rf_bases rf) st in
        let is_pure_null :=
          match arg with
          | ABMap [(b, iv)] => Z.eqb b base_null && ii_is_zero iv
          | _ => false
          end in
        let alarm :=
          match freeable he arg with
          | FT_True => false
          | _ => negb is_pure_null
          end in
        mk_alloc_res [mk_alloc_outcome None st'] alarm
  end.

Theorem builtin_free_wf : forall arg st,
  wf_alloc_state st ->
  Forall (fun o => wf_alloc_state (ao_state o) /\
                   match ao_ret o with Some r => wf_addr r | None => True end)
         (abr_outcomes (builtin_free arg st)).
Proof.
  intros arg st Hwf. unfold builtin_free.
  destruct (as_model st); [simpl; constructor | |].
  all: destruct (Z.leb (rf_card (resolve_bases_to_free (as_heap st) arg)) 0);
       [simpl; constructor | simpl; constructor; [simpl; split; [apply free_bases_wf; exact Hwf | exact I] | constructor]].
Qed.

Theorem builtin_free_sound_null : forall le arg st chs,
  wf_alloc_state st -> wf_addr arg ->
  gamma_alloc_state le st chs ->
  gamma_addr arg base_null 0 ->
  exists o,
    In o (abr_outcomes (builtin_free arg st)) /\
    ao_ret o = None /\
    gamma_alloc_state le (ao_state o) chs.
Proof.
  intros le arg st chs Hwf Hwa Hg Hgn.
  pose proof Hwf as [Hhe _].
  pose proof (resolve_bases_to_free_null (as_heap st) arg Hhe Hwa Hgn) as [Hn Hc].
  unfold builtin_free.
  destruct (as_model st) eqn:Em;
    [exfalso; destruct Hg as [Hgm _]; rewrite Em in Hgm; exact Hgm | |].
  all: replace (Z.leb (rf_card (resolve_bases_to_free (as_heap st) arg)) 0) with false
         by (symmetry; apply Z.leb_gt; lia);
       set (rf := resolve_bases_to_free (as_heap st) arg);
       exists (mk_alloc_outcome None (free_bases (Z.leb (rf_card rf) 1) (rf_bases rf) st));
       (split; [left; reflexivity | split; [reflexivity |]]);
       eapply free_bases_sound;
       [exact Hwf | exact Hg
        | intros Hex Hall b Hin; exfalso;
          apply Z.leb_le in Hex;
          destruct (resolve_bases_to_free_strong_spec (as_heap st) arg Hex) as [_ Hlen];
          change (resolve_bases_to_free (as_heap st) arg) with rf in Hlen, Hn;
          rewrite Hn in Hlen;
          destruct (rf_bases rf) as [| b0 bs]; [contradiction | simpl length in Hlen; rewrite Nat2Z.inj_succ in Hlen; lia]
        | intros b Hb Hlb; split; [exact Hlb | apply mem_escape_refl]
        | intros b Hb Hnk; reflexivity
        | intros b reg sz Hch; split; [exact Hch | destruct Hg as [_ [Hd1 _]]; exact (proj1 (proj2 (proj2 (Hd1 b reg sz Hch))))]
        | intros b Hnone Hfd; destruct Hg as [_ [_ Hd2]]; apply Hd2; assumption
        | intros _; reflexivity].
Qed.

Theorem builtin_free_sound_dyn : forall le arg st chs chs' b reg sz,
  wf_alloc_state st -> wf_addr arg ->
  gamma_alloc_state le st chs ->
  gamma_addr arg b 0 ->
  chs_dyn chs b = Some (reg, sz) ->
  chs_free_one chs b chs' ->
  exists o,
    In o (abr_outcomes (builtin_free arg st)) /\
    ao_ret o = None /\
    gamma_alloc_state le (ao_state o) chs'.
Proof.
  intros le arg st chs chs' b reg sz Hwf Hwa Hg Hgb Hdyn Hfr.
  pose proof Hwf as [Hhe _].
  pose proof Hg as [Hgm [Hdyn1 Hdyn2]].
  destruct (Hdyn1 b reg sz Hdyn) as (Hbpos & Hsz & Hlive_b & m & Em & Er & Hmn & Hmx).
  pose proof (resolve_bases_to_free_dyn (as_heap st) arg b m Hhe Hwa Hgb Em) as [Hin Hc].
  unfold builtin_free.
  destruct (as_model st) eqn:Emod;
    [exfalso; destruct Hg as [Hgm0 _]; rewrite Emod in Hgm0; exact Hgm0 | |].
  all: replace (Z.leb (rf_card (resolve_bases_to_free (as_heap st) arg)) 0) with false
         by (symmetry; apply Z.leb_gt; destruct (am_weak m); lia);
       set (rf := resolve_bases_to_free (as_heap st) arg);
       exists (mk_alloc_outcome None (free_bases (Z.leb (rf_card rf) 1) (rf_bases rf) st));
       (split; [left; reflexivity | split; [reflexivity |]]);
       eapply free_bases_sound;
       [exact Hwf | exact Hg
        | intros Hex Hall b' Hin';
          apply Z.leb_le in Hex;
          destruct (resolve_bases_to_free_strong_spec (as_heap st) arg Hex) as [_ Hlen];
          change (resolve_bases_to_free (as_heap st) arg) with rf in Hlen, Hin;
          destruct (rf_bases rf) as [| b0 [| b1 bs]];
            [contradiction | | simpl length in Hlen; destruct (rf_has_null rf); lia];
          destruct Hin as [Eb | []]; destruct Hin' as [Eb' | []]; subst b0 b';
          destruct Hfr as [H1 [H2 _]]; split; assumption
        | intros b' Hb' Hlb';
          destruct (Z.eqb_spec b' b) as [Eb | Eb];
          [subst b'; destruct Hfr as [Hd _]; congruence
           | destruct Hfr as (_ & _ & Hoth); destruct (Hoth b' Eb) as [Hl [_ He]];
             split; [congruence | apply He; exact Hlb']]
        | intros b' Hb' Hnk;
          destruct (Z.eqb_spec b' b) as [Eb | Eb];
          [subst b'; exfalso; apply Hnk; unfold heap_model_env; rewrite Em; reflexivity
           | destruct Hfr as (_ & _ & Hoth); exact (proj1 (Hoth b' Eb))]
        | intros b' reg' sz' Hch';
          destruct (Z.eqb_spec b' b) as [Eb | Eb];
          [subst b'; destruct Hfr as [_ [Hdn _]]; congruence
           | destruct Hfr as (_ & _ & Hoth); destruct (Hoth b' Eb) as [Hl [Hd _]];
             rewrite Hd in Hch'; split; [exact Hch' | rewrite Hl; exact (proj1 (proj2 (proj2 (Hdyn1 b' reg' sz' Hch'))))]]
        | intros b' Hn' Hfd;
          destruct (Z.eqb_spec b' b) as [Eb | Eb];
          [subst b'; exact (proj1 Hfr)
           | destruct Hfr as (_ & _ & Hoth); destruct (Hoth b' Eb) as [Hl [Hd _]];
             rewrite Hl; apply Hdyn2; [congruence | exact Hfd]]
        | intro Hnil; change (resolve_bases_to_free (as_heap st) arg) with rf in Hin;
          rewrite Hnil in Hin; contradiction].
Qed.

(** Weak-base-safe [__fc_vla_free]: fixes upstream [builtins_malloc.ml:665]
    (BMEM-06 / #54), which hardcoded [~strong:true] and corrupted live weak
    VLA bases in recursion/nested scopes. *)
Definition builtin_vla_free (arg : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  match as_model st with
  | MBottom => mk_alloc_res [] false
  | _ =>
      let he := as_heap st in
      let rf := resolve_bases_to_free he arg in
      if Z.leb (rf_card rf) 0 then
        mk_alloc_res [] true
      else
        let strong := Z.leb (rf_card rf) 1 &&
                      forallb (fun b => negb (is_weak_base he b)) (rf_bases rf) in
        let st' := free_bases strong (rf_bases rf) st in
        mk_alloc_res [mk_alloc_outcome None st'] false
  end.

Theorem builtin_vla_free_wf : forall arg st,
  wf_alloc_state st ->
  Forall (fun o => wf_alloc_state (ao_state o) /\
                   match ao_ret o with Some r => wf_addr r | None => True end)
         (abr_outcomes (builtin_vla_free arg st)).
Proof.
  intros arg st Hwf. unfold builtin_vla_free.
  destruct (as_model st); [simpl; constructor | |].
  all: destruct (Z.leb (rf_card (resolve_bases_to_free (as_heap st) arg)) 0);
       [simpl; constructor | simpl; constructor; [simpl; split; [apply free_bases_wf; exact Hwf | exact I] | constructor]].
Qed.

(** Soundness of [builtin_vla_free]: covers BOTH freeing a strong VLA base AND
    preserving a still-live concrete instance of a weak VLA base! *)
Theorem builtin_vla_free_sound : forall le arg st chs chs' b reg sz,
  wf_alloc_state st -> wf_addr arg ->
  gamma_alloc_state le st chs ->
  gamma_addr arg b 0 ->
  chs_dyn chs b = Some (reg, sz) ->
  (chs_free_one chs b chs' \/
   (is_weak_base (as_heap st) b = true /\
    (forall b', cs_live (chs_cstate chs') b' = cs_live (chs_cstate chs) b' /\
                chs_dyn chs' b' = chs_dyn chs b' /\
                (cs_live (chs_cstate chs') b' = true ->
                   mem_escape (cs_mem (chs_cstate chs) b') (cs_mem (chs_cstate chs') b'))))) ->
  exists o,
    In o (abr_outcomes (builtin_vla_free arg st)) /\
    ao_ret o = None /\
    gamma_alloc_state le (ao_state o) chs'.
Proof.
  intros le arg st chs chs' b reg sz Hwf Hwa Hg Hgb Hdyn Hcase.
  pose proof Hwf as [Hhe _].
  pose proof Hg as [Hgm [Hdyn1 Hdyn2]].
  destruct (Hdyn1 b reg sz Hdyn) as (Hbpos & Hsz & Hlive_b & m & Em & Er & Hmn & Hmx).
  pose proof (resolve_bases_to_free_dyn (as_heap st) arg b m Hhe Hwa Hgb Em) as [Hin Hc].
  unfold builtin_vla_free.
  destruct (as_model st) eqn:Emod;
    [exfalso; destruct Hg as [Hgm0 _]; rewrite Emod in Hgm0; exact Hgm0 | |].
  all: replace (Z.leb (rf_card (resolve_bases_to_free (as_heap st) arg)) 0) with false
         by (symmetry; apply Z.leb_gt; destruct (am_weak m); lia);
       set (rf := resolve_bases_to_free (as_heap st) arg);
       set (strong := Z.leb (rf_card rf) 1 &&
                      forallb (fun b0 => negb (is_weak_base (as_heap st) b0)) (rf_bases rf));
       exists (mk_alloc_outcome None (free_bases strong (rf_bases rf) st));
       (split; [left; reflexivity | split; [reflexivity |]]);
       eapply free_bases_sound;
       [exact Hwf | exact Hg
        | intros Hex Hall b' Hin';
          unfold strong in Hex; rewrite andb_true_iff in Hex; destruct Hex as [Hc1 _];
          apply Z.leb_le in Hc1;
          destruct (resolve_bases_to_free_strong_spec (as_heap st) arg Hc1) as [_ Hlen];
          change (resolve_bases_to_free (as_heap st) arg) with rf in Hlen, Hin;
          destruct Hcase as [Hfr | [Hwk _]];
          [destruct (rf_bases rf) as [| b0 [| b1 bs]];
             [contradiction | | simpl length in Hlen; destruct (rf_has_null rf); lia];
           destruct Hin as [Eb | []]; destruct Hin' as [Eb' | []]; subst b0 b';
           exact (conj (proj1 Hfr) (proj1 (proj2 Hfr)))
           | rewrite forallb_forall in Hall; pose proof (Hall b Hin) as Hnw;
             rewrite Hwk in Hnw; discriminate]
        | intros b' Hb' Hlb';
          destruct Hcase as [Hfr | [_ Hkeep]];
          [destruct (Z.eqb_spec b' b) as [Eb | Eb];
           [subst b'; destruct Hfr as [Hd _]; congruence
            | destruct Hfr as (_ & _ & Hoth); destruct (Hoth b' Eb) as [Hl [_ He]];
              split; [congruence | apply He; exact Hlb']]
           | destruct (Hkeep b') as [Hl [_ He]]; split; [congruence | apply He; exact Hlb']]
        | intros b' Hb' Hnk;
          destruct Hcase as [Hfr | [_ Hkeep]];
          [destruct (Z.eqb_spec b' b) as [Eb | Eb];
           [subst b'; exfalso; apply Hnk; unfold heap_model_env; rewrite Em; reflexivity
            | destruct Hfr as (_ & _ & Hoth); exact (proj1 (Hoth b' Eb))]
           | exact (proj1 (Hkeep b'))]
        | intros b' reg' sz' Hch';
          destruct Hcase as [Hfr | [_ Hkeep]];
          [destruct (Z.eqb_spec b' b) as [Eb | Eb];
           [subst b'; destruct Hfr as [_ [Hdn _]]; congruence
            | destruct Hfr as (_ & _ & Hoth); destruct (Hoth b' Eb) as [Hl [Hd _]];
              rewrite Hd in Hch'; split; [exact Hch' | rewrite Hl; exact (proj1 (proj2 (proj2 (Hdyn1 b' reg' sz' Hch'))))]]
           | destruct (Hkeep b') as [Hl [Hd _]]; rewrite Hd in Hch';
             split; [exact Hch' | rewrite Hl; exact (proj1 (proj2 (proj2 (Hdyn1 b' reg' sz' Hch'))))]]
        | intros b' Hn' Hfd;
          destruct Hcase as [Hfr | [_ Hkeep]];
          [destruct (Z.eqb_spec b' b) as [Eb | Eb];
           [subst b'; exact (proj1 Hfr)
            | destruct Hfr as (_ & _ & Hoth); destruct (Hoth b' Eb) as [Hl [Hd _]];
              rewrite Hl; apply Hdyn2; [congruence | exact Hfd]]
           | destruct (Hkeep b') as [Hl [Hd _]]; rewrite Hl; apply Hdyn2; [congruence | exact Hfd]]
        | intro Hnil; change (resolve_bases_to_free (as_heap st) arg) with rf in Hin;
          rewrite Hnil in Hin; contradiction].
Qed.

(** Weak-base-safe [free_automatic_bases]: partitions automatic bases at
    [stack_id] into strong bases (removed + escaped) and weak bases
    (escaped only, NEVER strongly removed, fixing [builtins_malloc.ml:692]). *)
Definition auto_bases_at_stack (stack_id : Z) (he : heap_env)
  : list base_id * list base_id :=
  let all_auto :=
    am_filter (fun _ m => is_auto_region (am_region m) && Z.eqb (am_stack_id m) stack_id)
              (he_dyn he) in
  let strong_bs := map fst (am_filter (fun _ m => negb (am_weak m)) all_auto) in
  let weak_bs := map fst (am_filter (fun _ m => am_weak m) all_auto) in
  (strong_bs, weak_bs).

Definition builtin_free_automatic_bases (stack_id : Z) (st : alloc_state) : alloc_state :=
  match as_model st with
  | MBottom => st
  | _ =>
      let '(strong_bs, weak_bs) := auto_bases_at_stack stack_id (as_heap st) in
      let st1 := free_bases true strong_bs st in
      free_bases false weak_bs st1
  end.

Theorem builtin_free_automatic_bases_wf : forall stack_id st,
  wf_alloc_state st -> wf_alloc_state (builtin_free_automatic_bases stack_id st).
Proof.
  intros stack_id st Hwf. unfold builtin_free_automatic_bases.
  destruct (as_model st); [exact Hwf | |];
    destruct (auto_bases_at_stack stack_id (as_heap st)) as [sbs wbs];
    apply free_bases_wf, free_bases_wf; exact Hwf.
Qed.

Lemma auto_bases_strong_in_dyn : forall stack_id he b,
  wf_heap_env he ->
  In b (fst (auto_bases_at_stack stack_id he)) ->
  exists m, am_find b (he_dyn he) = Some m /\
            is_auto_region (am_region m) = true /\
            am_stack_id m = stack_id /\
            am_weak m = false.
Proof.
  intros stack_id he b (_ & Hs & _) Hin.
  unfold auto_bases_at_stack in Hin; simpl in Hin.
  apply in_map_iff in Hin. destruct Hin as [[k m] [Ek Hin]]. simpl in Ek. subst k.
  set (f1 := fun (_ : Z) (m0 : alloc_meta) => is_auto_region (am_region m0) && Z.eqb (am_stack_id m0) stack_id).
  assert (Hs1 : sorted_keys (am_filter f1 (he_dyn he))) by (apply am_filter_sorted; exact Hs).
  assert (Hs2 : sorted_keys (am_filter (fun _ m0 => negb (am_weak m0)) (am_filter f1 (he_dyn he))))
    by (apply am_filter_sorted; exact Hs1).
  apply (proj2 (am_find_In _ _ _ _ Hs2)) in Hin.
  rewrite am_find_filter in Hin by exact Hs1.
  rewrite am_find_filter in Hin by exact Hs.
  destruct (am_find b (he_dyn he)) as [m0 |] eqn:Ef; [| discriminate].
  destruct (f1 b m0) eqn:Ef1; [| discriminate].
  destruct (negb (am_weak m0)) eqn:Enw; [| discriminate].
  inversion Hin; subst m0.
  unfold f1 in Ef1. rewrite andb_true_iff, Z.eqb_eq in Ef1. destruct Ef1 as [Ea Esk].
  apply negb_true_iff in Enw. exists m. repeat split; assumption.
Qed.

Theorem builtin_free_automatic_bases_sound : forall le stack_id st chs chs' freed_bs,
  wf_alloc_state st ->
  gamma_alloc_state le st chs ->
  (forall b, In b (fst (auto_bases_at_stack stack_id (as_heap st))) -> In b freed_bs) ->
  (forall b, In b freed_bs -> am_find b (he_dyn (as_heap st)) <> None) ->
  (freed_bs <> [] -> fst (auto_bases_at_stack stack_id (as_heap st)) <> [] \/
                     snd (auto_bases_at_stack stack_id (as_heap st)) <> []) ->
  chs_free_set chs freed_bs chs' ->
  gamma_alloc_state le (builtin_free_automatic_bases stack_id st) chs'.
Proof.
  intros le stack_id st chs chs' freed_bs Hwf Hg Hsub Hdynf Hne [Hfnil [Hrem Hkeep]].
  assert (Hstep_free : forall exact bs,
    bs <> [] ->
    (exact = true -> forall b, In b bs -> In b freed_bs) ->
    gamma_alloc_state le (free_bases exact bs st) chs').
  { intros exact bs Hbsne Hbs_sub.
    eapply free_bases_sound; [exact Hwf | exact Hg | | | | | | intro Hc; contradiction].
    - intros Hex _ b Hin. exact (Hrem b (Hbs_sub Hex b Hin)).
    - intros b Hb Hlb. destruct (in_dec Z.eq_dec b freed_bs) as [Hin | Hnin].
      + destruct (Hrem b Hin) as [Hd _]. congruence.
      + destruct (Hkeep b Hnin) as [Hl [_ He]]. split; [congruence | apply He; exact Hlb].
    - intros b Hb Hnk. destruct (in_dec Z.eq_dec b freed_bs) as [Hin | Hnin].
      + exfalso. apply Hnk. unfold heap_model_env.
        destruct (am_find b (he_dyn (as_heap st))) eqn:Ef;
          [reflexivity | exfalso; apply (Hdynf b Hin); exact Ef].
      + exact (proj1 (Hkeep b Hnin)).
    - intros b reg sz Hch. destruct (in_dec Z.eq_dec b freed_bs) as [Hin | Hnin].
      + destruct (Hrem b Hin) as [_ Hdn]. congruence.
      + destruct (Hkeep b Hnin) as [Hl [Hd _]]. rewrite Hd in Hch.
        destruct Hg as [_ [Hd1 _]].
        split; [exact Hch | rewrite Hl; exact (proj1 (proj2 (proj2 (Hd1 b reg sz Hch))))].
    - intros b Hn Hfd. destruct (in_dec Z.eq_dec b freed_bs) as [Hin | Hnin].
      + exact (proj1 (Hrem b Hin)).
      + destruct (Hkeep b Hnin) as [Hl [Hd _]]. rewrite Hl.
        destruct Hg as [_ [_ Hd2]]. apply Hd2; [congruence | exact Hfd]. }
  unfold builtin_free_automatic_bases.
  destruct (as_model st) eqn:Emod; [destruct Hg as [Hgm _]; rewrite Emod in Hgm; contradiction | |];
    destruct (auto_bases_at_stack stack_id (as_heap st)) as [sbs wbs] eqn:Eauto;
    simpl fst in *; simpl snd in *.
  all:
    destruct sbs as [| sb sbs'].
  - destruct wbs as [| wb wbs'].
    + destruct freed_bs as [| fb fbs];
        [rewrite (Hfnil eq_refl); exact Hg | exfalso; destruct (Hne ltac:(discriminate)) as [H1 | H2]; contradiction].
    + apply Hstep_free; [discriminate | intro Hc; discriminate].
  - assert (Hg1 : gamma_alloc_state le (free_bases true (sb :: sbs') st) chs').
    { apply Hstep_free; [discriminate | intros _ b Hin; exact (Hsub b Hin)]. }
    eapply free_bases_sound; [apply free_bases_wf; exact Hwf | exact Hg1 | | | | | |];
      try (intro Hc; discriminate);
      try (intros; split; [assumption | apply mem_escape_refl]);
      try (intros; reflexivity).
    + intros b reg sz Hch. split; [exact Hch | destruct Hg1 as [_ [Hd1 _]]; exact (proj1 (proj2 (proj2 (Hd1 b reg sz Hch))))].
    + intros b Hn Hfd. destruct Hg1 as [_ [_ Hd2]]. apply Hd2; assumption.
  - destruct wbs as [| wb wbs'].
    + destruct freed_bs as [| fb fbs];
        [rewrite (Hfnil eq_refl); exact Hg | exfalso; destruct (Hne ltac:(discriminate)) as [H1 | H2]; contradiction].
    + apply Hstep_free; [discriminate | intro Hc; discriminate].
  - assert (Hg1 : gamma_alloc_state le (free_bases true (sb :: sbs') st) chs').
    { apply Hstep_free; [discriminate | intros _ b Hin; exact (Hsub b Hin)]. }
    eapply free_bases_sound; [apply free_bases_wf; exact Hwf | exact Hg1 | | | | | |];
      try (intro Hc; discriminate);
      try (intros; split; [assumption | apply mem_escape_refl]);
      try (intros; reflexivity).
    + intros b reg sz Hch. split; [exact Hch | destruct Hg1 as [_ [Hd1 _]]; exact (proj1 (proj2 (proj2 (Hd1 b reg sz Hch))))].
    + intros b Hn Hfd. destruct Hg1 as [_ [_ Hd2]]. apply Hd2; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** [builtin_realloc] (FIXED [AM_Imprecise] byte copying for BMEM-07 / #55)   *)
(** and [builtin_reallocarray] (FIXED [SIZE_MAX] inclusive for BMEM-08 / #56) *)
(** ------------------------------------------------------------------------- *)

Definition base_size_bits (env : model_env) (b : base_id) : Z :=
  match size_from_validity (bi_validity (env b)) with
  | Value s => s
  | Bottom => 0
  end.

Lemma trim_by_validity_singleton_valid : forall o n val,
  0 < n -> valid_access val o n ->
  trim_by_validity (ival_in_singleton o) n val = TrSet [o].
Proof.
  intros o n val Hn [_ Hva]. unfold trim_by_validity.
  replace (n <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hn).
  destruct (validity_bounds val) as [[vmin vmax] |] eqn:Eb; [| contradiction].
  destruct Hva as [Hv1 Hv2].
  replace (vmax - n + 1 <? vmin) with false by (symmetry; apply Z.ltb_ge; lia).
  unfold ival_in_singleton. simpl.
  replace (Z.max o vmin) with o by lia.
  replace (Z.min o (vmax - n + 1)) with o by lia.
  assert (Hru : round_up_mod o 0 1 = o).
  { pose proof (round_up_mod_ge o 0 1 ltac:(lia)).
    pose proof (round_up_mod_least o 0 1 o ltac:(lia) ltac:(lia) ltac:(lia) (Z.mod_1_r o)).
    lia. }
  assert (Hrd : round_down_mod o 0 1 = o).
  { pose proof (round_down_mod_le o 0 1 ltac:(lia)).
    pose proof (round_down_mod_greatest o 0 1 o ltac:(lia) ltac:(lia) ltac:(lia) (Z.mod_1_r o)).
    lia. }
  rewrite Hru, Hrd.
  replace (o <? o) with false by (symmetry; apply Z.ltb_ge; lia).
  rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma m_paste_offsetmap_single_weak_unchanged : forall env le st from b o n cs,
  wf_env env -> wf_model env st ->
  wf_offsetmap from -> om_size from = n ->
  0 <= b -> 0 < n ->
  valid_access (env_validity env b) o n ->
  gamma_model env le st cs ->
  gamma_model env le
    (LmapModel.m_paste_offsetmap env le false st from (LocationsSpec.ab_inject b (ival_in_singleton o)) n)
    cs.
Proof.
  intros env le [| | mm] from b o n cs Henv Hmod Hwf Hsz Hb Hn Hva Hg;
    [contradiction | exact I |].
  unfold LmapModel.m_paste_offsetmap.
  replace (n <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hn).
  replace (LocationsSpec.ab_inject b (ival_in_singleton o)) with (ABMap [(b, ival_in_singleton o)])
    by reflexivity.
  unfold LmapModel.addr_top_all, LmapModel.addr_is_map, LmapModel.loc_keys;
    cbn [LmapModel.single_key andb].
  unfold LmapModel.mm_write, LmapModel.write_nb; cbn [existsb fst snd orb].
  unfold LmapModel.upd_paste.
  pose proof (LmapModel.wf_mmap_sorted _ _ Hmod) as Hsmm.
  destruct (find_or_default env b mm) as [| om] eqn:Efod.
  - exfalso. pose proof (LmapModel.valid_access_not_invalid _ _ _ Hva) as Hninv.
    unfold find_or_default in Efod. destruct (am_find b mm); [discriminate |].
    unfold default_offsetmap in Efod.
    destruct (size_from_validity (bi_validity (env b))) as [| sz] eqn:Esz; [| discriminate].
    destruct (Henv b Hb) as [Hwfv _].
    destruct (bi_validity (env b)) eqn:Ev; simpl in *; try discriminate; try contradiction;
      destruct Hwfv as [? ?];
      match goal with
      | H : (if 0 <=? ?x then Value ?x else Bottom) = Bottom |- _ =>
          destruct (Z.leb_spec 0 x); [discriminate | lia]
      end.
  - destruct (LmapModel.fod_wf env mm b om Hmod Efod) as [Hwom Hszom].
    assert (Hpaste_val : exists om',
      om_paste_slice (env_validity env b) false from n (ival_in_singleton o) om = Value om').
    { unfold om_paste_slice.
      pose proof (trim_by_validity_singleton_valid o n (env_validity env b) Hn Hva) as Htr.
      pose proof (LmapModel.valid_access_not_invalid _ _ _ Hva) as Hninv.
      destruct (env_validity env b) eqn:Ev; [contradiction | | | |];
        rewrite Htr; unfold ival_in_singleton; cbn [ival_in_is_bottom];
        replace (n <? 0) with false by (symmetry; apply Z.ltb_ge; lia);
        replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia);
        eexists; reflexivity. }
    destruct Hpaste_val as [om' Ep].
    rewrite Ep. simpl.
    intros b' Hb'.
    rewrite LmapModel.mm_update_keys_fod by (exact Hsmm || exact I).
    cbn [am_find].
    destruct (Z.eqb_spec b b') as [Eb | Eb].
    + subst b'. rewrite Efod. simpl. rewrite Ep.
      specialize (Hg b Hb). rewrite Efod in Hg.
      unfold gamma_base in *.
      destruct (bi_validity (env b)); try exact I;
        (destruct Hg as [Hst Hlv]; split; [exact Hst |];
         intro Hlb; destruct (Hlv Hlb) as [om0 [Eom0 Hgom]]; inversion Eom0; subst om0;
         eexists; split; [reflexivity |];
         eapply LmapModel.om_paste_slice_weak_unchanged;
         [exact Hwf | exact Hwom | exact Ep | exact Hgom]).
    + destruct (Z.ltb b' b); exact (Hg b' Hb').
Qed.

Definition realloc_copy_one (le : bool) (size_max : Z)
  (src_st dst_st : alloc_state) (new_base b : base_id) : alloc_state :=
  let src_env := heap_model_env (as_heap src_st) in
  let dst_env := heap_model_env (as_heap dst_st) in
  let src_sz := base_size_bits src_env b in
  let dst_sz := base_size_bits dst_env new_base in
  let size_to_copy := Z.min src_sz (Z.min dst_sz (8 * size_max)) in
  if Z.leb size_to_copy 0 then dst_st
  else
    let src_addr := LocationsSpec.ab_inject b ii_zero in
    match LmapModel.m_copy_offsetmap src_env le (as_model src_st) src_addr size_to_copy with
    | Bottom => dst_st
    | Value from_om =>
        let from_uninit := om_mark_uninit from_om in
        let dst_addr := LocationsSpec.ab_inject new_base ii_zero in
        let m' := LmapModel.m_paste_offsetmap dst_env le false (as_model dst_st)
                    from_uninit dst_addr size_to_copy in
        mk_alloc_state (as_heap dst_st) m'
    end.

Definition realloc_copy_exact_single (le : bool) (smin smax : Z)
  (src_st dst_st : alloc_state) (new_base b_old : base_id) : alloc_state :=
  let src_env := heap_model_env (as_heap src_st) in
  let dst_env := heap_model_env (as_heap dst_st) in
  let src_sz := base_size_bits src_env b_old in
  let dst_sz := base_size_bits dst_env new_base in
  let size_to_copy := Z.min src_sz (Z.min dst_sz (8 * smax)) in
  let sure_old :=
    match am_find b_old (he_dyn (as_heap src_st)) with
    | Some m => am_min_alloc m + 1
    | None => 0
    end in
  let sure_copy := Z.min sure_old (Z.min (8 * smin) size_to_copy) in
  let dst1 :=
    if Z.leb sure_copy 0 then dst_st
    else
      let src_addr := LocationsSpec.ab_inject b_old ii_zero in
      match LmapModel.m_copy_offsetmap src_env le (as_model src_st) src_addr sure_copy with
      | Bottom => dst_st
      | Value from_om =>
          let dst_addr := LocationsSpec.ab_inject new_base ii_zero in
          mk_alloc_state (as_heap dst_st)
            (LmapModel.m_paste_offsetmap dst_env le true (as_model dst_st)
               from_om dst_addr sure_copy)
      end in
  let off := Z.max 0 sure_copy in
  let rest_len := size_to_copy - off in
  if Z.leb rest_len 0 then dst1
  else
    let src_addr := LocationsSpec.ab_inject b_old (ival_in_singleton off) in
    match LmapModel.m_copy_offsetmap src_env le (as_model src_st) src_addr rest_len with
    | Bottom => dst1
    | Value from_om =>
        let from_uninit := om_mark_uninit from_om in
        let dst_addr := LocationsSpec.ab_inject new_base (ival_in_singleton off) in
        mk_alloc_state (as_heap dst1)
          (LmapModel.m_paste_offsetmap dst_env le false (as_model dst1)
             from_uninit dst_addr rest_len)
    end.

Lemma realloc_copy_one_heap : forall le smax src_st dst_st new_base b,
  as_heap (realloc_copy_one le smax src_st dst_st new_base b) = as_heap dst_st.
Proof.
  intros le smax src_st dst_st new_base b. unfold realloc_copy_one.
  destruct (Z.leb _ 0); [reflexivity |].
  destruct (LmapModel.m_copy_offsetmap _ _ _ _ _); reflexivity.
Qed.

Lemma realloc_copy_one_wf : forall le smax src_st dst_st new_base b,
  0 <= new_base -> wf_alloc_state src_st -> wf_alloc_state dst_st ->
  wf_alloc_state (realloc_copy_one le smax src_st dst_st new_base b).
Proof.
  intros le smax src_st dst_st new_base b Hnb [Hhs Hms] [Hhd Hmd].
  unfold realloc_copy_one.
  destruct (Z.leb _ 0); [split; assumption |].
  destruct (LmapModel.m_copy_offsetmap _ _ _ _ _) as [| from_om] eqn:Ecp;
    [split; assumption |].
  split; [exact Hhd |].
  apply LmapModel.m_paste_offsetmap_wf; [exact Hmd | |].
  - apply LocationsSpec.ab_inject_wf; [exact Hnb | exact ii_zero_wf].
  - apply om_mark_uninit_wf.
    exact (proj1 (LmapModel.m_copy_offsetmap_wf _ _ _ _ _ _ Hms Ecp)).
Qed.

Lemma realloc_copy_exact_single_heap : forall le smin smax src_st dst_st new_base b_old,
  as_heap (realloc_copy_exact_single le smin smax src_st dst_st new_base b_old) = as_heap dst_st.
Proof.
  intros le smin smax src_st dst_st new_base b_old.
  unfold realloc_copy_exact_single.
  destruct (Z.leb _ 0).
  - destruct (Z.leb _ 0); [reflexivity |].
    destruct (LmapModel.m_copy_offsetmap _ _ _ _ _); reflexivity.
  - destruct (LmapModel.m_copy_offsetmap _ _ _ _ _).
    + destruct (Z.leb _ 0); [reflexivity |].
      destruct (LmapModel.m_copy_offsetmap _ _ _ _ _); reflexivity.
    + destruct (Z.leb _ 0); [reflexivity |].
      destruct (LmapModel.m_copy_offsetmap _ _ _ _ _); reflexivity.
Qed.

Lemma realloc_copy_exact_single_wf : forall le smin smax src_st dst_st new_base b_old,
  0 <= new_base -> wf_alloc_state src_st -> wf_alloc_state dst_st ->
  wf_alloc_state (realloc_copy_exact_single le smin smax src_st dst_st new_base b_old).
Proof.
  intros le smin smax src_st dst_st new_base b_old Hnb [Hhs Hms] [Hhd Hmd].
  unfold realloc_copy_exact_single.
  assert (Hstep2 : forall d1 off rest_len,
    as_heap d1 = as_heap dst_st -> wf_alloc_state d1 ->
    wf_alloc_state
      (if Z.leb rest_len 0 then d1
       else
         match LmapModel.m_copy_offsetmap (heap_model_env (as_heap src_st)) le (as_model src_st)
                 (LocationsSpec.ab_inject b_old (ival_in_singleton off)) rest_len with
         | Bottom => d1
         | Value from_om =>
             mk_alloc_state (as_heap d1)
               (LmapModel.m_paste_offsetmap (heap_model_env (as_heap dst_st)) le false
                  (as_model d1) (om_mark_uninit from_om)
                  (LocationsSpec.ab_inject new_base (ival_in_singleton off)) rest_len)
         end)).
  { intros d1 off rest_len Hhe1 [Hd1h Hd1m].
    destruct (Z.leb rest_len 0); [split; assumption |].
    destruct (LmapModel.m_copy_offsetmap _ _ _ _ _) as [| from_om] eqn:Ecp; [split; assumption |].
    split; [exact Hd1h |]. rewrite Hhe1 in *.
    apply LmapModel.m_paste_offsetmap_wf; [exact Hd1m | |].
    - apply LocationsSpec.ab_inject_wf; [exact Hnb | apply wf_ival_in_singleton].
    - apply om_mark_uninit_wf.
      exact (proj1 (LmapModel.m_copy_offsetmap_wf _ _ _ _ _ _ Hms Ecp)). }
  apply Hstep2.
  - destruct (Z.leb _ 0); [reflexivity |].
    destruct (LmapModel.m_copy_offsetmap _ _ _ _ _); reflexivity.
  - destruct (Z.leb _ 0); [split; assumption |].
    destruct (LmapModel.m_copy_offsetmap _ _ _ _ _) as [| from_om] eqn:Ecp; [split; assumption |].
    split; [exact Hhd |].
    apply LmapModel.m_paste_offsetmap_wf; [exact Hmd | |].
    + apply LocationsSpec.ab_inject_wf; [exact Hnb | exact ii_zero_wf].
    + exact (proj1 (LmapModel.m_copy_offsetmap_wf _ _ _ _ _ _ Hms Ecp)).
Qed.

Lemma realloc_copy_one_weak_unchanged : forall le smax src_st dst_st new_base b m_new cs,
  wf_alloc_state src_st -> wf_alloc_state dst_st ->
  am_find new_base (he_dyn (as_heap dst_st)) = Some m_new ->
  gamma_model (heap_model_env (as_heap dst_st)) le (as_model dst_st) cs ->
  gamma_model (heap_model_env (as_heap dst_st)) le
    (as_model (realloc_copy_one le smax src_st dst_st new_base b)) cs.
Proof.
  intros le smax src_st dst_st new_base b m_new cs [Hhs Hms] [Hhd Hmd] Ef_new Hg.
  destruct (he_dyn_bound_lt _ _ _ Hhd Ef_new) as (Hnbpos & _ & Hwfm).
  unfold realloc_copy_one.
  set (src_sz := base_size_bits (heap_model_env (as_heap src_st)) b).
  set (dst_sz := base_size_bits (heap_model_env (as_heap dst_st)) new_base).
  set (stc := Z.min src_sz (Z.min dst_sz (8 * smax))).
  destruct (Z.leb_spec stc 0) as [Hle | Hgt]; [exact Hg |].
  destruct (LmapModel.m_copy_offsetmap _ _ _ _ _) as [| from_om] eqn:Ecp; [exact Hg |].
  simpl as_model.
  destruct (LmapModel.m_copy_offsetmap_wf _ _ _ _ _ _ Hms Ecp) as [Hwf_f Hsz_f].
  assert (Hdsz : dst_sz = am_max_alloc m_new + 1).
  { unfold dst_sz, base_size_bits, heap_model_env. rewrite Ef_new.
    unfold alloc_meta_to_base_info; simpl.
    destruct Hwfm as [H1 H2].
    replace (0 <=? am_max_alloc m_new + 1) with true by (symmetry; apply Z.leb_le; lia).
    reflexivity. }
  assert (Hva : valid_access (env_validity (heap_model_env (as_heap dst_st)) new_base) 0 stc).
  { unfold env_validity, heap_model_env. rewrite Ef_new.
    unfold alloc_meta_to_base_info, valid_access; simpl.
    assert (Hmx0 : 0 <= am_max_alloc m_new) by (unfold stc in Hgt; lia).
    replace (0 <=? am_max_alloc m_new) with true by (symmetry; apply Z.leb_le; exact Hmx0).
    split; [exact Hgt | unfold stc in *; lia]. }
  apply m_paste_offsetmap_single_weak_unchanged.
  - apply wf_heap_model_env; exact Hhd.
  - exact Hmd.
  - apply om_mark_uninit_wf; exact Hwf_f.
  - rewrite om_mark_uninit_size by exact Hwf_f. rewrite Hsz_f. lia.
  - lia.
  - exact Hgt.
  - exact Hva.
  - exact Hg.
Qed.

Lemma realloc_copy_one_sound : forall le smax src_st dst_st new_base b_old m_old m_new
  cs_src cs_dst old_sz new_sz,
  wf_alloc_state src_st -> wf_alloc_state dst_st ->
  am_find b_old (he_dyn (as_heap src_st)) = Some m_old ->
  am_find new_base (he_dyn (as_heap dst_st)) = Some m_new ->
  0 <= old_sz -> 0 <= new_sz -> new_sz <= smax ->
  8 * old_sz - 1 <= am_max_alloc m_old ->
  8 * new_sz - 1 <= am_max_alloc m_new ->
  gamma_model (heap_model_env (as_heap src_st)) le (as_model src_st) cs_src ->
  cs_live cs_src b_old = true ->
  gamma_model (heap_model_env (as_heap dst_st)) le (as_model dst_st) cs_dst ->
  cs_live cs_dst new_base = true ->
  cs_mem cs_dst new_base = (fun _ => CB_uninit) ->
  gamma_model (heap_model_env (as_heap dst_st)) le
    (as_model (realloc_copy_one le smax src_st dst_st new_base b_old))
    (cs_set_mem cs_dst new_base (mem_realloc_copy (cs_mem cs_src b_old) old_sz new_sz)).
Proof.
  intros le smax src_st dst_st new_base b_old m_old m_new cs_src cs_dst old_sz new_sz
    [Hhs Hms] [Hhd Hmd] Ef_old Ef_new Hoz Hnz Hnmax Holdmx Hnewmx
    Hg_src Hlive_old Hg_dst Hlive_new Hmem_uninit.
  destruct (he_dyn_bound_lt _ _ _ Hhs Ef_old) as (Hbopos & _ & Hwfmo).
  destruct (he_dyn_bound_lt _ _ _ Hhd Ef_new) as (Hnbpos & _ & Hwfmn).
  unfold realloc_copy_one; cbv zeta.
  set (src_sz := base_size_bits (heap_model_env (as_heap src_st)) b_old).
  set (dst_sz := base_size_bits (heap_model_env (as_heap dst_st)) new_base).
  set (stc := Z.min src_sz (Z.min dst_sz (8 * smax))).
  assert (Hssz : src_sz = am_max_alloc m_old + 1).
  { unfold src_sz, base_size_bits, heap_model_env. rewrite Ef_old.
    unfold alloc_meta_to_base_info; simpl. destruct Hwfmo as [H1 H2].
    replace (0 <=? am_max_alloc m_old + 1) with true by (symmetry; apply Z.leb_le; lia).
    reflexivity. }
  assert (Hdsz : dst_sz = am_max_alloc m_new + 1).
  { unfold dst_sz, base_size_bits, heap_model_env. rewrite Ef_new.
    unfold alloc_meta_to_base_info; simpl. destruct Hwfmn as [H1 H2].
    replace (0 <=? am_max_alloc m_new + 1) with true by (symmetry; apply Z.leb_le; lia).
    reflexivity. }
  assert (Hcb_le : 8 * Z.min old_sz new_sz <= stc) by (unfold stc; lia).
  destruct (Z.leb_spec stc 0) as [Hle | Hgt].
  - assert (Hcb0 : 8 * Z.min old_sz new_sz = 0) by lia.
    eapply LmapModel.gamma_model_ext; [| | exact Hg_dst]; [intro b'; reflexivity |].
    intros b' p. unfold cs_set_mem; simpl.
    destruct (Z.eqb_spec b' new_base) as [-> | Hne]; [| reflexivity].
    rewrite Hmem_uninit. unfold mem_realloc_copy. rewrite Hcb0.
    destruct (0 <=? p) eqn:E0; simpl; [| reflexivity].
    replace (p <? 0) with false by (symmetry; apply Z.ltb_ge; apply Z.leb_le in E0; lia).
    reflexivity.
  - assert (Hva_src : valid_access (env_validity (heap_model_env (as_heap src_st)) b_old) 0 stc).
    { unfold env_validity, heap_model_env. rewrite Ef_old.
      unfold alloc_meta_to_base_info, valid_access; simpl.
      replace (0 <=? am_max_alloc m_old) with true by (symmetry; apply Z.leb_le; unfold stc in Hgt; lia).
      split; [exact Hgt | unfold stc in *; lia]. }
    assert (Hva_dst : valid_access (env_validity (heap_model_env (as_heap dst_st)) new_base) 0 stc).
    { unfold env_validity, heap_model_env. rewrite Ef_new.
      unfold alloc_meta_to_base_info, valid_access; simpl.
      replace (0 <=? am_max_alloc m_new) with true by (symmetry; apply Z.leb_le; unfold stc in Hgt; lia).
      split; [exact Hgt | unfold stc in *; lia]. }
    destruct (LmapModel.m_copy_offsetmap_sound (heap_model_env (as_heap src_st)) le
                (as_model src_st) (LocationsSpec.ab_inject b_old ii_zero) stc cs_src b_old 0
                (wf_heap_model_env _ Hhs) Hms
                (LocationsSpec.ab_inject_wf b_old ii_zero ltac:(lia) ii_zero_wf)
                Hg_src (proj2 (LocationsSpec.ab_inject_iff b_old ii_zero b_old 0)
                          (conj eq_refl (proj2 (ii_zero_gamma 0) eq_refl)))
                Hlive_old Hgt Hva_src)
      as [from_om (Ecp & Hsz_f & Hwf_f & Hgf)].
    rewrite Ecp. simpl as_model.
    set (M_new := mem_realloc_copy (cs_mem cs_src b_old) old_sz new_sz).
    assert (Hg_uninit : gamma_offsetmap le (om_mark_uninit from_om) M_new).
    { eapply om_mark_uninit_sound; [exact Hwf_f | exact Hgf |].
      intro p. unfold M_new, mem_realloc_copy.
      destruct ((0 <=? p) && (p <? 8 * Z.min old_sz new_sz));
        [left; f_equal; lia | right; reflexivity]. }
    pose proof (LmapModel.m_paste_offsetmap_sound (heap_model_env (as_heap dst_st)) le false
                  (as_model dst_st) (om_mark_uninit from_om)
                  (LocationsSpec.ab_inject new_base ii_zero) stc cs_dst M_new new_base 0
                  (wf_heap_model_env _ Hhd) Hmd
                  (LocationsSpec.ab_inject_wf new_base ii_zero ltac:(lia) ii_zero_wf)
                  (om_mark_uninit_wf _ Hwf_f)
                  (eq_trans (om_mark_uninit_size _ Hwf_f) Hsz_f)
                  Hg_uninit Hg_dst
                  (proj2 (LocationsSpec.ab_inject_iff new_base ii_zero new_base 0)
                     (conj eq_refl (proj2 (ii_zero_gamma 0) eq_refl)))
                  Hlive_new Hva_dst) as Hpaste.
    eapply LmapModel.gamma_model_ext; [| | exact Hpaste]; [intro b'; reflexivity |].
    intros b' p. unfold cs_set_mem; cbn [cs_mem].
    destruct (Z.eqb_spec b' new_base) as [-> | Hne]; [| reflexivity].
    try rewrite Z.eqb_refl.
    unfold mem_write_slice, mem_read_slice.
    destruct ((0 <=? p) && (p <? 0 + stc)) eqn:Ein.
    + unfold M_new. f_equal. lia.
    + rewrite Hmem_uninit. unfold M_new, mem_realloc_copy.
      destruct (Z.leb_spec 0 p) as [Hp0 | Hp0]; cbn [andb]; [| reflexivity].
      apply andb_false_iff in Ein. destruct Ein as [E1 | E2];
        [discriminate | apply Z.ltb_ge in E2].
      replace (p <? 8 * Z.min old_sz new_sz) with false by (symmetry; apply Z.ltb_ge; lia).
      reflexivity.
Qed.

Lemma realloc_copy_exact_single_sound : forall le smin smax src_st dst_st new_base b_old
  m_old m_new cs_src cs_dst old_sz new_sz,
  wf_alloc_state src_st -> wf_alloc_state dst_st ->
  am_find b_old (he_dyn (as_heap src_st)) = Some m_old ->
  am_find new_base (he_dyn (as_heap dst_st)) = Some m_new ->
  0 <= old_sz -> 0 <= new_sz -> smin <= new_sz <= smax ->
  am_min_alloc m_old <= 8 * old_sz - 1 ->
  8 * old_sz - 1 <= am_max_alloc m_old ->
  8 * new_sz - 1 <= am_max_alloc m_new ->
  gamma_model (heap_model_env (as_heap src_st)) le (as_model src_st) cs_src ->
  cs_live cs_src b_old = true ->
  gamma_model (heap_model_env (as_heap dst_st)) le (as_model dst_st) cs_dst ->
  cs_live cs_dst new_base = true ->
  cs_mem cs_dst new_base = (fun _ => CB_uninit) ->
  gamma_model (heap_model_env (as_heap dst_st)) le
    (as_model (realloc_copy_exact_single le smin smax src_st dst_st new_base b_old))
    (cs_set_mem cs_dst new_base (mem_realloc_copy (cs_mem cs_src b_old) old_sz new_sz)).
Proof.
  intros le smin smax src_st dst_st new_base b_old m_old m_new cs_src cs_dst old_sz new_sz
    [Hhs Hms] [Hhd Hmd] Ef_old Ef_new Hoz Hnz [Hnmin Hnmax] Holdmn Holdmx Hnewmx
    Hg_src Hlive_old Hg_dst Hlive_new Hmem_uninit.
  destruct (he_dyn_bound_lt _ _ _ Hhs Ef_old) as (Hbopos & _ & Hwfmo).
  destruct (he_dyn_bound_lt _ _ _ Hhd Ef_new) as (Hnbpos & _ & Hwfmn).
  unfold realloc_copy_exact_single; cbv zeta. rewrite Ef_old.
  set (src_env := heap_model_env (as_heap src_st)).
  set (dst_env := heap_model_env (as_heap dst_st)).
  set (src_sz := base_size_bits src_env b_old).
  set (dst_sz := base_size_bits dst_env new_base).
  set (stc := Z.min src_sz (Z.min dst_sz (8 * smax))).
  set (sure_copy := Z.min (am_min_alloc m_old + 1) (Z.min (8 * smin) stc)).
  set (off := Z.max 0 sure_copy).
  set (rest_len := stc - off).
  set (M_new := mem_realloc_copy (cs_mem cs_src b_old) old_sz new_sz).
  assert (Hssz : src_sz = am_max_alloc m_old + 1).
  { unfold src_sz, base_size_bits, src_env, heap_model_env. rewrite Ef_old.
    unfold alloc_meta_to_base_info; simpl. destruct Hwfmo as [H1 H2].
    replace (0 <=? am_max_alloc m_old + 1) with true by (symmetry; apply Z.leb_le; lia).
    reflexivity. }
  assert (Hdsz : dst_sz = am_max_alloc m_new + 1).
  { unfold dst_sz, base_size_bits, dst_env, heap_model_env. rewrite Ef_new.
    unfold alloc_meta_to_base_info; simpl. destruct Hwfmn as [H1 H2].
    replace (0 <=? am_max_alloc m_new + 1) with true by (symmetry; apply Z.leb_le; lia).
    reflexivity. }
  assert (Hcb_le : 8 * Z.min old_sz new_sz <= stc) by (unfold stc; lia).
  assert (Hsc_le : off <= 8 * Z.min old_sz new_sz) by (unfold off, sure_copy; lia).
  assert (Hoff_le : off <= stc) by (unfold off, sure_copy, stc; lia).
  set (M1 := fun p => if (0 <=? p) && (p <? off) then cs_mem cs_src b_old p else CB_uninit).
  set (dst1 :=
    if Z.leb sure_copy 0 then dst_st
    else
      match LmapModel.m_copy_offsetmap src_env le (as_model src_st)
              (LocationsSpec.ab_inject b_old ii_zero) sure_copy with
      | Bottom => dst_st
      | Value from_om =>
          mk_alloc_state (as_heap dst_st)
            (LmapModel.m_paste_offsetmap dst_env le true (as_model dst_st)
               from_om (LocationsSpec.ab_inject new_base ii_zero) sure_copy)
      end).
  assert (Hd1_he : as_heap dst1 = as_heap dst_st).
  { unfold dst1. destruct (Z.leb _ 0); [reflexivity |].
    destruct (LmapModel.m_copy_offsetmap _ _ _ _ _); reflexivity. }
  assert (Hd1_wf : wf_model dst_env (as_model dst1)).
  { unfold dst1. destruct (Z.leb _ 0); [exact Hmd |].
    destruct (LmapModel.m_copy_offsetmap _ _ _ _ _) as [| from_om] eqn:Ecp; [exact Hmd |].
    cbn [as_model]. apply LmapModel.m_paste_offsetmap_wf; [exact Hmd | |].
    - apply LocationsSpec.ab_inject_wf; [lia | exact ii_zero_wf].
    - exact (proj1 (LmapModel.m_copy_offsetmap_wf _ _ _ _ _ _ Hms Ecp)). }
  assert (Hd1_gm : gamma_model dst_env le (as_model dst1) (cs_set_mem cs_dst new_base M1)).
  { unfold dst1. destruct (Z.leb_spec sure_copy 0) as [Hle | Hgt].
    - assert (Hoff0 : off = 0) by (unfold off; lia).
      eapply LmapModel.gamma_model_ext; [| | exact Hg_dst]; [intro b'; reflexivity |].
      intros b' p. unfold cs_set_mem; simpl.
      destruct (Z.eqb_spec b' new_base) as [-> | Hne]; [| reflexivity].
      rewrite Hmem_uninit. unfold M1. rewrite Hoff0.
      destruct (Z.leb_spec 0 p) as [Hp0 | Hp0]; simpl; [| reflexivity].
      replace (p <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    - assert (Hoff_eq : off = sure_copy) by (unfold off; lia).
      assert (Hva_s : valid_access (env_validity src_env b_old) 0 sure_copy).
      { unfold env_validity, src_env, heap_model_env. rewrite Ef_old.
        unfold alloc_meta_to_base_info, valid_access; simpl.
        replace (0 <=? am_max_alloc m_old) with true by (symmetry; apply Z.leb_le; lia).
        split; [exact Hgt | lia]. }
      assert (Hva_d : valid_access (env_validity dst_env new_base) 0 sure_copy).
      { unfold env_validity, dst_env, heap_model_env. rewrite Ef_new.
        unfold alloc_meta_to_base_info, valid_access; simpl.
        replace (0 <=? am_max_alloc m_new) with true by (symmetry; apply Z.leb_le; lia).
        split; [exact Hgt | lia]. }
      destruct (LmapModel.m_copy_offsetmap_sound src_env le (as_model src_st)
                  (LocationsSpec.ab_inject b_old ii_zero) sure_copy cs_src b_old 0
                  (wf_heap_model_env _ Hhs) Hms
                  (LocationsSpec.ab_inject_wf b_old ii_zero ltac:(lia) ii_zero_wf)
                  Hg_src (proj2 (LocationsSpec.ab_inject_iff b_old ii_zero b_old 0)
                            (conj eq_refl (proj2 (ii_zero_gamma 0) eq_refl)))
                  Hlive_old Hgt Hva_s)
        as [from_om (Ecp & Hsz_f & Hwf_f & Hgf)].
      rewrite Ecp. simpl as_model.
      pose proof (LmapModel.m_paste_offsetmap_sound dst_env le true (as_model dst_st)
                    from_om (LocationsSpec.ab_inject new_base ii_zero) sure_copy
                    cs_dst (fun p => cs_mem cs_src b_old (0 + p)) new_base 0
                    (wf_heap_model_env _ Hhd) Hmd
                    (LocationsSpec.ab_inject_wf new_base ii_zero ltac:(lia) ii_zero_wf)
                    Hwf_f Hsz_f Hgf Hg_dst
                    (proj2 (LocationsSpec.ab_inject_iff new_base ii_zero new_base 0)
                       (conj eq_refl (proj2 (ii_zero_gamma 0) eq_refl)))
                    Hlive_new Hva_d) as Hpaste.
      eapply LmapModel.gamma_model_ext; [| | exact Hpaste]; [intro b'; reflexivity |].
      intros b' p. unfold cs_set_mem; simpl.
      destruct (Z.eqb_spec b' new_base) as [-> | Hne]; [| reflexivity].
      unfold mem_write_slice, mem_read_slice, M1. rewrite Hoff_eq.
      destruct ((0 <=? p) && (p <? sure_copy)) eqn:Ein.
      + replace (0 + sure_copy) with sure_copy by lia. rewrite Ein. f_equal. lia.
      + replace (0 + sure_copy) with sure_copy by lia. rewrite Ein. rewrite Hmem_uninit. reflexivity. }
  destruct (Z.leb_spec rest_len 0) as [Hrle | Hrgt].
  - assert (Hcb_eq : 8 * Z.min old_sz new_sz = off) by (unfold rest_len in Hrle; lia).
    eapply LmapModel.gamma_model_ext; [| | exact Hd1_gm]; [intro b'; reflexivity |].
    intros b' p. unfold cs_set_mem; cbn [cs_mem].
    destruct (Z.eqb_spec b' new_base) as [-> | Hne]; [| reflexivity].
    unfold M1, M_new, mem_realloc_copy. rewrite Hcb_eq. reflexivity.
  - assert (Hva_s : valid_access (env_validity src_env b_old) off rest_len).
    { unfold env_validity, src_env, heap_model_env. rewrite Ef_old.
      unfold alloc_meta_to_base_info, valid_access; simpl.
      replace (0 <=? am_max_alloc m_old) with true by (symmetry; apply Z.leb_le; unfold rest_len in Hrgt; lia).
      split; [exact Hrgt | unfold rest_len, off, stc in *; lia]. }
    assert (Hva_d : valid_access (env_validity dst_env new_base) off rest_len).
    { unfold env_validity, dst_env, heap_model_env. rewrite Ef_new.
      unfold alloc_meta_to_base_info, valid_access; simpl.
      replace (0 <=? am_max_alloc m_new) with true by (symmetry; apply Z.leb_le; unfold rest_len in Hrgt; lia).
      split; [exact Hrgt | unfold rest_len, off, stc in *; lia]. }
    destruct (LmapModel.m_copy_offsetmap_sound src_env le (as_model src_st)
                (LocationsSpec.ab_inject b_old (ival_in_singleton off)) rest_len cs_src b_old off
                (wf_heap_model_env _ Hhs) Hms
                (LocationsSpec.ab_inject_wf b_old (ival_in_singleton off) ltac:(lia) (wf_ival_in_singleton off))
                Hg_src (proj2 (LocationsSpec.ab_inject_iff b_old (ival_in_singleton off) b_old off)
                          (conj eq_refl (proj2 (gamma_ival_in_singleton off off) eq_refl)))
                Hlive_old Hrgt Hva_s)
      as [from_om (Ecp & Hsz_f & Hwf_f & Hgf)].
    rewrite Ecp. simpl as_model.
    assert (Hg_uninit : gamma_offsetmap le (om_mark_uninit from_om) (fun p => M_new (off + p))).
    { eapply om_mark_uninit_sound; [exact Hwf_f | exact Hgf |].
      intro p. unfold M_new, mem_realloc_copy.
      destruct ((0 <=? off + p) && (off + p <? 8 * Z.min old_sz new_sz));
        [left; reflexivity | right; reflexivity]. }
    pose proof (LmapModel.m_paste_offsetmap_sound dst_env le false (as_model dst1)
                  (om_mark_uninit from_om)
                  (LocationsSpec.ab_inject new_base (ival_in_singleton off)) rest_len
                  (cs_set_mem cs_dst new_base M1) (fun p => M_new (off + p)) new_base off
                  (wf_heap_model_env _ Hhd) Hd1_wf
                  (LocationsSpec.ab_inject_wf new_base (ival_in_singleton off) ltac:(lia) (wf_ival_in_singleton off))
                  (om_mark_uninit_wf _ Hwf_f)
                  (eq_trans (om_mark_uninit_size _ Hwf_f) Hsz_f)
                  Hg_uninit Hd1_gm
                  (proj2 (LocationsSpec.ab_inject_iff new_base (ival_in_singleton off) new_base off)
                     (conj eq_refl (proj2 (gamma_ival_in_singleton off off) eq_refl)))
                  Hlive_new Hva_d) as Hpaste.
    eapply LmapModel.gamma_model_ext; [| | exact Hpaste]; [intro b'; reflexivity |].
    intros b' p. unfold cs_set_mem; cbn [cs_mem].
    destruct (Z.eqb_spec b' new_base) as [-> | Hne]; [| reflexivity].
    try rewrite Z.eqb_refl.
    unfold mem_write_slice, mem_read_slice.
    destruct ((off <=? p) && (p <? off + rest_len)) eqn:Ein.
    + unfold M_new. f_equal. lia.
    + unfold M1, M_new, mem_realloc_copy.
      destruct (Z.leb_spec 0 p) as [Hp0 | Hp0]; cbn [andb]; [| reflexivity].
      destruct (Z.ltb_spec p off) as [Hpo | Hpo].
      * replace (p <? 8 * Z.min old_sz new_sz) with true by (symmetry; apply Z.ltb_lt; lia).
        reflexivity.
      * replace (off <=? p) with true in Ein by (symmetry; apply Z.leb_le; lia). cbn [andb] in Ein.
        apply Z.ltb_ge in Ein.
        replace (p <? 8 * Z.min old_sz new_sz) with false by (symmetry; apply Z.ltb_ge; unfold rest_len in *; lia).
        reflexivity.
Qed.

(** Reallocate and copy across ALL four modes ([AM_Fresh], [AM_FreshWeak],
    [AM_ByStack], and FIXED [AM_Imprecise] which copies from [bases] instead
    of ignoring [_bases] like upstream [builtins_malloc.ml:806-810]). *)
Definition realloc_alloc_copy (le : bool) (mode : alloc_mode) (stack_id : Z)
  (bases : list base_id) (null_in_arg : bool) (sizev : addr_bytes)
  (st : alloc_state) : base_id * alloc_state :=
  let '(smin, smax) := extract_size (he_max_byte_size (as_heap st)) sizev in
  let '(new_base, max_v, st1) := choose_base_allocation mode AR_Malloc stack_id sizev st in
  let st2 := add_uninitialized st1 new_base max_v in
  let st3 :=
    match mode, bases, null_in_arg with
    | AM_Fresh, [b_old], false =>
        realloc_copy_exact_single le smin smax st st2 new_base b_old
    | _, _, _ =>
        fold_left (fun acc b => realloc_copy_one le smax st acc new_base b) bases st2
    end in
  (new_base, st3).

Definition builtin_realloc (le : bool) (mode : alloc_mode) (stack_id : Z)
  (ptr sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  match as_model st with
  | MBottom => mk_alloc_res [] false
  | _ =>
      let he := as_heap st in
      let rf := resolve_bases_to_free he ptr in
      if Z.leb (rf_card rf) 0 then
        mk_alloc_res [] true
      else
        let '(new_base, st_copied) :=
          realloc_alloc_copy le mode stack_id (rf_bases rf) (rf_has_null rf) sizev st in
        let he' := as_heap st_copied in
        let strong := Z.leb (rf_card rf) 1 &&
                      forallb (fun b => negb (is_weak_base he' b) && negb (Z.eqb b new_base))
                              (rf_bases rf) in
        let st_final := free_bases strong (rf_bases rf) st_copied in
        let ret := LocationsSpec.ab_inject new_base ii_zero in
        let outcomes := wrap_fallible_alloc None ret st st_final in
        let is_pure_null :=
          match ptr with
          | ABMap [(b, iv)] => Z.eqb b base_null && ii_is_zero iv
          | _ => false
          end in
        let alarm :=
          match freeable he ptr with
          | FT_True => false
          | _ => negb is_pure_null
          end in
        mk_alloc_res outcomes alarm
  end.

Lemma realloc_fold_copy_heap : forall le smax src_st new_base bs dst_st,
  as_heap (fold_left (fun acc b => realloc_copy_one le smax src_st acc new_base b) bs dst_st) =
  as_heap dst_st.
Proof.
  intros le smax src_st new_base bs. induction bs as [| b tl IH]; intro dst_st; simpl;
    [reflexivity | rewrite IH, realloc_copy_one_heap; reflexivity].
Qed.

Lemma realloc_fold_copy_wf : forall le smax src_st new_base bs dst_st,
  0 <= new_base -> wf_alloc_state src_st -> wf_alloc_state dst_st ->
  wf_alloc_state (fold_left (fun acc b => realloc_copy_one le smax src_st acc new_base b) bs dst_st).
Proof.
  intros le smax src_st new_base bs. induction bs as [| b tl IH]; intros dst_st Hnb Hws Hwd; simpl;
    [exact Hwd | apply IH; [exact Hnb | exact Hws | apply realloc_copy_one_wf; assumption]].
Qed.

Lemma realloc_fold_copy_unchanged : forall le smax src_st new_base m_new bs dst_st cs,
  0 <= new_base -> wf_alloc_state src_st -> wf_alloc_state dst_st ->
  am_find new_base (he_dyn (as_heap dst_st)) = Some m_new ->
  gamma_model (heap_model_env (as_heap dst_st)) le (as_model dst_st) cs ->
  gamma_model (heap_model_env (as_heap dst_st)) le
    (as_model (fold_left (fun acc b => realloc_copy_one le smax src_st acc new_base b) bs dst_st)) cs.
Proof.
  intros le smax src_st new_base m_new bs.
  induction bs as [| b tl IH]; intros dst_st cs Hnb Hws Hwd Ef Hg; simpl; [exact Hg |].
  pose proof (realloc_copy_one_heap le smax src_st dst_st new_base b) as Hh.
  rewrite <- Hh. apply IH; [exact Hnb | exact Hws | apply realloc_copy_one_wf; assumption
                            | rewrite Hh; exact Ef | rewrite Hh; eapply realloc_copy_one_weak_unchanged; eassumption].
Qed.

Lemma realloc_fold_copy_hit : forall le smax src_st new_base b_old m_old m_new bs dst_st
  cs_src cs_dst old_sz new_sz,
  0 <= new_base -> wf_alloc_state src_st -> wf_alloc_state dst_st ->
  In b_old bs ->
  am_find b_old (he_dyn (as_heap src_st)) = Some m_old ->
  am_find new_base (he_dyn (as_heap dst_st)) = Some m_new ->
  0 <= old_sz -> 0 <= new_sz -> new_sz <= smax ->
  8 * old_sz - 1 <= am_max_alloc m_old ->
  8 * new_sz - 1 <= am_max_alloc m_new ->
  gamma_model (heap_model_env (as_heap src_st)) le (as_model src_st) cs_src ->
  cs_live cs_src b_old = true ->
  gamma_model (heap_model_env (as_heap dst_st)) le (as_model dst_st) cs_dst ->
  cs_live cs_dst new_base = true ->
  cs_mem cs_dst new_base = (fun _ => CB_uninit) ->
  gamma_model (heap_model_env (as_heap dst_st)) le
    (as_model (fold_left (fun acc b => realloc_copy_one le smax src_st acc new_base b) bs dst_st))
    (cs_set_mem cs_dst new_base (mem_realloc_copy (cs_mem cs_src b_old) old_sz new_sz)).
Proof.
  intros le smax src_st new_base b_old m_old m_new bs.
  induction bs as [| b tl IH]; intros dst_st cs_src cs_dst old_sz new_sz
    Hnb Hws Hwd Hin Ef_old Ef_new Hoz Hnz Hnmax Holdmx Hnewmx Hg_src Hlo Hg_dst Hln Hmu;
    simpl in *; [contradiction |].
  pose proof (realloc_copy_one_heap le smax src_st dst_st new_base b) as Hh.
  destruct Hin as [Eb | Hin].
  - subst b. rewrite <- Hh.
    eapply realloc_fold_copy_unchanged; [exact Hnb | exact Hws | apply realloc_copy_one_wf; assumption
                                         | rewrite Hh; exact Ef_new | rewrite Hh].
    eapply realloc_copy_one_sound; eassumption.
  - rewrite <- Hh.
    eapply IH; [exact Hnb | exact Hws | apply realloc_copy_one_wf; assumption
                | exact Hin | exact Ef_old | rewrite Hh; exact Ef_new
                | exact Hoz | exact Hnz | exact Hnmax | exact Holdmx | exact Hnewmx
                | exact Hg_src | exact Hlo | rewrite Hh; eapply realloc_copy_one_weak_unchanged; eassumption
                | exact Hln | exact Hmu].
Qed.

Theorem builtin_realloc_wf : forall le mode stack_id ptr sizev st,
  wf_alloc_state st ->
  Forall (fun o => wf_alloc_state (ao_state o) /\
                   match ao_ret o with Some r => wf_addr r | None => True end)
         (abr_outcomes (builtin_realloc le mode stack_id ptr sizev st)).
Proof.
  intros le mode stack_id ptr sizev st Hwf.
  unfold builtin_realloc.
  destruct (as_model st); [simpl; constructor | |].
  all: destruct (Z.leb (rf_card (resolve_bases_to_free (as_heap st) ptr)) 0); [simpl; constructor |].
  all: destruct (realloc_alloc_copy le mode stack_id _ _ sizev st) as [new_base st_copied] eqn:Er.
  all: assert (Hrc : 0 <= new_base /\ wf_alloc_state st_copied).
  1,3: (unfold realloc_alloc_copy in Er;
        destruct (extract_size (he_max_byte_size (as_heap st)) sizev) as [smin smax];
        destruct (choose_base_allocation mode AR_Malloc stack_id sizev st) as [[b mv] st1] eqn:Ec;
        destruct (choose_base_allocation_spec mode AR_Malloc stack_id sizev st b mv st1 Hwf Ec)
          as (Hwf1 & Hbpos & _);
        inversion Er; subst new_base st_copied;
        assert (Hwf2 : wf_alloc_state (add_uninitialized st1 b mv))
          by (apply add_v_wf; [exact vou_uninitialized_wf | lia | exact Hwf1]);
        split; [lia |];
        destruct mode; try (apply realloc_fold_copy_wf; [lia | exact Hwf | exact Hwf2]);
        destruct (rf_bases _); try (apply realloc_fold_copy_wf; [lia | exact Hwf | exact Hwf2]);
        destruct l; try (apply realloc_fold_copy_wf; [lia | exact Hwf | exact Hwf2]);
        destruct (rf_has_null _);
        [apply realloc_fold_copy_wf; [lia | exact Hwf | exact Hwf2]
         | apply realloc_copy_exact_single_wf; [lia | exact Hwf | exact Hwf2]]).
  all: destruct Hrc as [Hnbpos Hwf_cp];
       cbn [abr_outcomes]; apply wrap_fallible_alloc_wf;
       [apply LocationsSpec.ab_inject_wf; [exact Hnbpos | exact ii_zero_wf]
        | exact Hwf
        | apply free_bases_wf; exact Hwf_cp].
Qed.

Theorem builtin_realloc_sound_null : forall le mode stack_id ptr sizev st chs new_sz,
  wf_alloc_state st -> wf_addr ptr ->
  gamma_alloc_state le st chs ->
  gamma_addr ptr base_null 0 ->
  0 <= new_sz <= he_max_byte_size (as_heap st) ->
  gamma_addr sizev base_null new_sz ->
  exists o b_new,
    In o (abr_outcomes (builtin_realloc le mode stack_id ptr sizev st)) /\
    (exists ret, ao_ret o = Some ret /\ gamma_addr ret b_new 0) /\
    gamma_alloc_state le (ao_state o) (chs_alloc chs b_new AR_Malloc new_sz (fun _ => CB_uninit)).
Proof.
  intros le mode stack_id ptr sizev st chs new_sz Hwf Hwa Hg Hgn Hsz Hgsz.
  pose proof Hwf as [Hhe _].
  pose proof (resolve_bases_to_free_null (as_heap st) ptr Hhe Hwa Hgn) as [Hn Hc].
  unfold builtin_realloc.
  destruct (as_model st) eqn:Emod;
    [exfalso; destruct Hg as [Hgm _]; rewrite Emod in Hgm; exact Hgm | |].
  all: replace (Z.leb (rf_card (resolve_bases_to_free (as_heap st) ptr)) 0) with false
         by (symmetry; apply Z.leb_gt; lia);
       set (rf := resolve_bases_to_free (as_heap st) ptr);
       unfold realloc_alloc_copy;
       destruct (extract_size (he_max_byte_size (as_heap st)) sizev) as [smin smax] eqn:Eext;
       destruct (choose_base_allocation mode AR_Malloc stack_id sizev st) as [[b_new mv] st1] eqn:Ec;
       destruct (choose_base_allocation_spec mode AR_Malloc stack_id sizev st b_new mv st1 Hwf Ec)
         as (Hwf1 & Hbpos & Hblt & _ & _ & [m_new (Ef_new & Er_new & Hwfm_new & Hszm_new)] & Hfo & Heo & Hoth);
       destruct (alloc_and_init_sound le mode AR_Malloc stack_id sizev vou_uninitialized
                   st b_new mv st1 chs new_sz (fun _ => CB_uninit)
                   vou_uninitialized_wf eq_refl Hwf Hg Hsz Hgsz (fun _ => eq_refl) Ec)
         as [Hwf2 Hg2];
       set (st2 := add_uninitialized st1 b_new mv);
       set (st3 := match mode, rf_bases rf, rf_has_null rf with
                   | AM_Fresh, [b_old], false => realloc_copy_exact_single le smin smax st st2 b_new b_old
                   | _, _, _ => fold_left (fun acc b => realloc_copy_one le smax st acc b_new b) (rf_bases rf) st2
                   end);
       assert (Hst3 : as_heap st3 = as_heap st2 /\ wf_alloc_state st3 /\
                      gamma_alloc_state le st3 (chs_alloc chs b_new AR_Malloc new_sz (fun _ => CB_uninit))).
  1,3: (unfold st3;
        change (resolve_bases_to_free (as_heap st) ptr) with rf in Hn;
        rewrite Hn;
        assert (Hmatch :
          match mode, rf_bases rf, true with
          | AM_Fresh, [b_old], false => realloc_copy_exact_single le smin smax st st2 b_new b_old
          | _, _, _ => fold_left (fun acc b => realloc_copy_one le smax st acc b_new b) (rf_bases rf) st2
          end = fold_left (fun acc b => realloc_copy_one le smax st acc b_new b) (rf_bases rf) st2)
          by (destruct mode, (rf_bases rf) as [| x [| y z]]; reflexivity);
        rewrite Hmatch;
        split; [apply realloc_fold_copy_heap |];
        split; [apply realloc_fold_copy_wf; [lia | exact Hwf | exact Hwf2] |];
        destruct Hg2 as [Hgm2 [Hd1 Hd2]];
        unfold gamma_alloc_state; rewrite realloc_fold_copy_heap;
        split; [eapply realloc_fold_copy_unchanged; [lia | exact Hwf | exact Hwf2
                                                     | unfold st2, add_uninitialized; rewrite add_v_heap; exact Ef_new | exact Hgm2]
               | split; assumption]).
  all: destruct Hst3 as (Hh3 & Hwf3 & Hg3);
       set (strong := Z.leb (rf_card rf) 1 &&
                      forallb (fun b => negb (is_weak_base (as_heap st3) b) && negb (Z.eqb b b_new)) (rf_bases rf));
       exists (mk_alloc_outcome (Some (LocationsSpec.ab_inject b_new ii_zero))
                 (free_bases strong (rf_bases rf) st3)), b_new;
       cbn [abr_outcomes ao_ret ao_state]; unfold wrap_fallible_alloc;
       (split; [destruct (he_alloc_returns_null (as_heap st)); left; reflexivity |]);
       (split; [eexists; split; [reflexivity | apply LocationsSpec.ab_inject_iff; split; [reflexivity | apply ii_zero_gamma; reflexivity]] |]);
       eapply free_bases_sound;
       [exact Hwf3 | exact Hg3
        | intros Hex Hall b Hin; exfalso;
          unfold strong in Hex; rewrite andb_true_iff in Hex; destruct Hex as [Hc1 _];
          apply Z.leb_le in Hc1;
          destruct (resolve_bases_to_free_strong_spec (as_heap st) ptr Hc1) as [_ Hlen];
          change (resolve_bases_to_free (as_heap st) ptr) with rf in Hlen, Hn;
          rewrite Hn in Hlen;
          destruct (rf_bases rf) as [| b0 bs]; [contradiction | simpl length in Hlen; rewrite Nat2Z.inj_succ in Hlen; lia]
        | intros b Hb Hlb; split; [exact Hlb | apply mem_escape_refl]
        | intros b Hb Hnk; reflexivity
        | intros b reg sz Hch; split; [exact Hch | destruct Hg3 as [_ [Hd1 _]]; exact (proj1 (proj2 (proj2 (Hd1 b reg sz Hch))))]
        | intros b Hnone Hfd; destruct Hg3 as [_ [_ Hd2]]; apply Hd2; assumption
        | intros _; reflexivity].
Qed.

Theorem builtin_realloc_sound_dyn : forall le mode stack_id ptr sizev st chs b_old old_sz new_sz,
  wf_alloc_state st -> wf_addr ptr ->
  gamma_alloc_state le st chs ->
  gamma_addr ptr b_old 0 ->
  chs_dyn chs b_old = Some (AR_Malloc, old_sz) ->
  0 <= new_sz <= he_max_byte_size (as_heap st) ->
  gamma_addr sizev base_null new_sz ->
  exists o b_new,
    In o (abr_outcomes (builtin_realloc le mode stack_id ptr sizev st)) /\
    (exists ret, ao_ret o = Some ret /\ gamma_addr ret b_new 0) /\
    forall chs', chs_realloc chs b_old b_new old_sz new_sz chs' ->
      gamma_alloc_state le (ao_state o) chs'.
Proof.
  intros le mode stack_id ptr sizev st chs b_old old_sz new_sz
    Hwf Hwa Hg Hgb Hdyn Hsz Hgsz.
  pose proof Hwf as [Hhe _].
  pose proof Hg as [Hgm [Hdyn1 Hdyn2]].
  destruct (Hdyn1 b_old AR_Malloc old_sz Hdyn) as (Hbopos & Hoz & Hlive_old & m_old & Em_old & Er_old & Holdmn & Holdmx).
  pose proof (resolve_bases_to_free_dyn (as_heap st) ptr b_old m_old Hhe Hwa Hgb Em_old) as [Hin Hc].
  unfold builtin_realloc.
  destruct (as_model st) eqn:Emod;
    [exfalso; destruct Hg as [Hgm0 _]; rewrite Emod in Hgm0; exact Hgm0 | |].
  all: replace (Z.leb (rf_card (resolve_bases_to_free (as_heap st) ptr)) 0) with false
         by (symmetry; apply Z.leb_gt; destruct (am_weak m_old); lia);
       set (rf := resolve_bases_to_free (as_heap st) ptr);
       unfold realloc_alloc_copy;
       destruct (extract_size (he_max_byte_size (as_heap st)) sizev) as [smin smax] eqn:Eext;
       destruct (extract_size_sound (he_max_byte_size (as_heap st)) sizev smin smax new_sz Hsz Hgsz Eext)
         as [Hnmin Hnmax];
       destruct (choose_base_allocation mode AR_Malloc stack_id sizev st) as [[b_new mv] st1] eqn:Ec;
       destruct (choose_base_allocation_spec mode AR_Malloc stack_id sizev st b_new mv st1 Hwf Ec)
         as (Hwf1 & Hnbpos & Hnblt & _ & _ & [m_new (Ef_new & Er_new & Hwfm_new & Hszm_new)] & Hfo & Heo & Hoth);
       destruct (alloc_and_init_sound le mode AR_Malloc stack_id sizev vou_uninitialized
                   st b_new mv st1 chs new_sz (fun _ => CB_uninit)
                   vou_uninitialized_wf eq_refl Hwf Hg Hsz Hgsz (fun _ => eq_refl) Ec)
         as [Hwf2 Hg2];
       set (st2 := add_uninitialized st1 b_new mv);
       set (st3 := match mode, rf_bases rf, rf_has_null rf with
                   | AM_Fresh, [b0], false => realloc_copy_exact_single le smin smax st st2 b_new b0
                   | _, _, _ => fold_left (fun acc b => realloc_copy_one le smax st acc b_new b) (rf_bases rf) st2
                   end);
       set (chs_mid := cs_set_mem (chs_cstate (chs_alloc chs b_new AR_Malloc new_sz (fun _ => CB_uninit)))
                         b_new (mem_realloc_copy (cs_mem (chs_cstate chs) b_old) old_sz new_sz));
       set (chs_mid_h := mk_cheap_state chs_mid (chs_dyn (chs_alloc chs b_new AR_Malloc new_sz (fun _ => CB_uninit))));
       assert (Hst3_ok : as_heap st3 = as_heap st1 /\ wf_alloc_state st3 /\
                         gamma_alloc_state le st3 chs_mid_h).
  1,3: (destruct (Hszm_new new_sz Hsz Hgsz) as [Hnewmn Hnewmx];
        destruct Hg2 as [Hgm2 [Hd21 Hd22]];
        assert (Hst2_he : as_heap st2 = as_heap st1) by (unfold st2, add_uninitialized; apply add_v_heap);
        assert (Hlive_mid : cs_live (chs_cstate (chs_alloc chs b_new AR_Malloc new_sz (fun _ => CB_uninit))) b_new = true)
          by (unfold chs_alloc; simpl; rewrite Z.eqb_refl; reflexivity);
        assert (Hmem_mid : cs_mem (chs_cstate (chs_alloc chs b_new AR_Malloc new_sz (fun _ => CB_uninit))) b_new = (fun _ => CB_uninit))
          by (unfold chs_alloc; simpl; rewrite Z.eqb_refl; reflexivity);
        assert (Hgm3 : as_heap st3 = as_heap st1 /\ wf_alloc_state st3 /\
                       gamma_model (heap_model_env (as_heap st3)) le (as_model st3) chs_mid);
        [unfold st3;
         change (resolve_bases_to_free (as_heap st) ptr) with rf in Hin;
         destruct mode, (rf_bases rf) as [| b0 [| b1 bs]] eqn:Ebs, (rf_has_null rf);
         try (split; [rewrite realloc_fold_copy_heap; exact Hst2_he |];
              split; [apply realloc_fold_copy_wf; [lia | exact Hwf | exact Hwf2] |];
              rewrite realloc_fold_copy_heap;
              eapply realloc_fold_copy_hit;
              [lia | exact Hwf | exact Hwf2 | exact Hin
               | exact Em_old | rewrite Hst2_he; exact Ef_new
               | exact Hoz | lia | exact Hnmax | exact Holdmx | exact Hnewmx
               | exact (proj1 Hg) | exact Hlive_old | exact Hgm2 | exact Hlive_mid | exact Hmem_mid]);
         destruct Hin as [Eb0 | []]; subst b0;
         split; [rewrite realloc_copy_exact_single_heap; exact Hst2_he |];
         split; [apply realloc_copy_exact_single_wf; [lia | exact Hwf | exact Hwf2] |];
         rewrite realloc_copy_exact_single_heap;
         eapply realloc_copy_exact_single_sound;
         [exact Hwf | exact Hwf2 | exact Em_old | rewrite Hst2_he; exact Ef_new
          | exact Hoz | lia | split; assumption | exact Holdmn | exact Holdmx | exact Hnewmx
          | exact (proj1 Hg) | exact Hlive_old | exact Hgm2 | exact Hlive_mid | exact Hmem_mid]
         | destruct Hgm3 as (Hh3 & Hwf3 & Hgm3);
           split; [exact Hh3 | split; [exact Hwf3 |]];
           unfold gamma_alloc_state; split; [exact Hgm3 |];
           rewrite Hh3; rewrite <- Hst2_he;
           split; [exact Hd21 | exact Hd22]]).
  all: destruct Hst3_ok as (Hh3 & Hwf3 & Hg3);
       set (strong := Z.leb (rf_card rf) 1 &&
                      forallb (fun b => negb (is_weak_base (as_heap st3) b) && negb (Z.eqb b b_new)) (rf_bases rf));
       exists (mk_alloc_outcome (Some (LocationsSpec.ab_inject b_new ii_zero))
                 (free_bases strong (rf_bases rf) st3)), b_new;
       cbn [abr_outcomes ao_ret ao_state]; unfold wrap_fallible_alloc;
       (split; [destruct (he_alloc_returns_null (as_heap st)); left; reflexivity |]);
       (split; [eexists; split; [reflexivity | apply LocationsSpec.ab_inject_iff; split; [reflexivity | apply ii_zero_gamma; reflexivity]] |]);
       intros chs' (Hln' & Hdn' & Hmn' & Hold_dead & Hoth');
       eapply free_bases_sound;
       [exact Hwf3 | exact Hg3
        | intros Hex Hall b' Hin';
          unfold strong in Hex; rewrite andb_true_iff in Hex; destruct Hex as [Hc1 Hall2];
          apply Z.leb_le in Hc1;
          destruct (resolve_bases_to_free_strong_spec (as_heap st) ptr Hc1) as [_ Hlen];
          change (resolve_bases_to_free (as_heap st) ptr) with rf in Hlen, Hin;
          destruct (rf_bases rf) as [| b0 [| b1 bs]];
            [contradiction | | simpl length in Hlen; destruct (rf_has_null rf); lia];
          destruct Hin as [Eb | []]; destruct Hin' as [Eb' | []]; subst b0 b';
          rewrite forallb_forall in Hall2;
          pose proof (Hall2 b_old (or_introl eq_refl)) as Hne;
          rewrite andb_true_iff in Hne; destruct Hne as [_ Hne];
          apply negb_true_iff, Z.eqb_neq in Hne;
          apply Hold_dead; exact Hne
        | intros b' Hb' Hlb';
          destruct (Z.eqb_spec b' b_new) as [-> | Hne_new];
          [unfold chs_mid_h, chs_mid, cs_set_mem, chs_alloc; simpl; rewrite Z.eqb_refl;
           split; [reflexivity | rewrite Hmn'; apply mem_escape_refl]
           | destruct (Z.eqb_spec b' b_old) as [-> | Hne_old];
             [destruct (Hold_dead Hne_new) as [Hd _]; congruence
              | destruct (Hoth' b' Hne_old Hne_new) as [Hl [_ He]];
                unfold chs_mid_h, chs_mid, cs_set_mem, chs_alloc; simpl;
                replace (Z.eqb b' b_new) with false by (symmetry; apply Z.eqb_neq; exact Hne_new);
                split; [congruence | apply He; exact Hlb']]]
        | intros b' Hb' Hnk;
          destruct (Z.eqb_spec b' b_new) as [-> | Hne_new];
          [exfalso; apply Hnk; unfold heap_model_env; rewrite Hh3, Ef_new; reflexivity
           | destruct (Z.eqb_spec b' b_old) as [-> | Hne_old];
             [exfalso; apply Hnk; unfold heap_model_env; rewrite Hh3, Hfo, Em_old by exact Hne_new; reflexivity
              | unfold chs_mid_h, chs_mid, cs_set_mem, chs_alloc; simpl;
                replace (Z.eqb b' b_new) with false by (symmetry; apply Z.eqb_neq; exact Hne_new);
                exact (proj1 (Hoth' b' Hne_old Hne_new))]]
        | intros b' reg' sz' Hch';
          destruct (Z.eqb_spec b' b_new) as [-> | Hne_new];
          [unfold chs_mid_h, chs_alloc; simpl; rewrite Z.eqb_refl; rewrite Hdn' in Hch';
           split; [exact Hch' | exact Hln']
           | destruct (Z.eqb_spec b' b_old) as [-> | Hne_old];
             [destruct (Hold_dead Hne_new) as [_ Hdn]; congruence
              | destruct (Hoth' b' Hne_old Hne_new) as [Hl [Hd _]];
                unfold chs_mid_h, chs_alloc; simpl;
                replace (Z.eqb b' b_new) with false by (symmetry; apply Z.eqb_neq; exact Hne_new);
                rewrite Hd in Hch';
                split; [exact Hch' | rewrite Hl; exact (proj1 (proj2 (proj2 (Hdyn1 b' reg' sz' Hch'))))]]]
        | intros b' Hn' Hfd;
          destruct (Z.eqb_spec b' b_new) as [-> | Hne_new];
          [congruence
           | destruct (Z.eqb_spec b' b_old) as [-> | Hne_old];
             [exact (proj1 (Hold_dead Hne_new))
              | destruct (Hoth' b' Hne_old Hne_new) as [Hl [Hd _]];
                rewrite Hl; apply Hdyn2; [congruence | rewrite Hh3, Hfo in Hfd by exact Hne_new; exact Hfd]]]
        | intro Hnil; change (resolve_bases_to_free (as_heap st) ptr) with rf in Hin;
          rewrite Hnil in Hin; contradiction].
Qed.

Theorem builtin_realloc_sound_fail : forall le mode stack_id ptr sizev st chs b o,
  wf_alloc_state st -> wf_addr ptr ->
  gamma_alloc_state le st chs ->
  gamma_addr ptr b o ->
  o = 0 ->
  (b = base_null \/ exists m, am_find b (he_dyn (as_heap st)) = Some m) ->
  he_alloc_returns_null (as_heap st) = true ->
  exists o_res,
    In o_res (abr_outcomes (builtin_realloc le mode stack_id ptr sizev st)) /\
    (exists ret, ao_ret o_res = Some ret /\ gamma_addr ret base_null 0) /\
    gamma_alloc_state le (ao_state o_res) chs.
Proof.
  intros le mode stack_id ptr sizev st chs b o Hwf Hwa Hg Hgb Ho Hkind Hfail.
  pose proof Hwf as [Hhe _].
  subst o.
  assert (Hc : 1 <= rf_card (resolve_bases_to_free (as_heap st) ptr)).
  { destruct Hkind as [-> | [m Em]].
    - exact (proj2 (resolve_bases_to_free_null _ _ Hhe Hwa Hgb)).
    - pose proof (proj2 (resolve_bases_to_free_dyn _ _ _ _ Hhe Hwa Hgb Em)).
      destruct (am_weak m); lia. }
  unfold builtin_realloc.
  destruct (as_model st) eqn:Emod;
    [exfalso; destruct Hg as [Hgm0 _]; rewrite Emod in Hgm0; exact Hgm0 | |].
  all: replace (Z.leb (rf_card (resolve_bases_to_free (as_heap st) ptr)) 0) with false
         by (symmetry; apply Z.leb_gt; lia);
       destruct (realloc_alloc_copy le mode stack_id _ _ sizev st) as [b_new st_cp];
       cbn [abr_outcomes ao_ret ao_state]; unfold wrap_fallible_alloc; rewrite Hfail;
       exists (mk_alloc_outcome (Some ab_singleton_zero) st);
       (split; [right; left; reflexivity | split; [eexists; split; [reflexivity | exact ab_singleton_zero_sound] | exact Hg]]).
Qed.

(** [reallocarray(ptr, nmemb, size)]: exact [Z] overflow check against
    [he_max_byte_size] ([SIZE_MAX] inclusive, fixing BMEM-08 / #56) plus
    narrowing and fallible [NULL]. *)
Definition builtin_reallocarray (le : bool) (mode : alloc_mode) (stack_id : Z)
  (ptr nmemb sizev : addr_bytes) (st : alloc_state) : alloc_builtin_res :=
  match as_model st with
  | MBottom => mk_alloc_res [] false
  | _ =>
      let max_sz := he_max_byte_size (as_heap st) in
      let total_size := ab_mul_nonneg nmemb sizev in
      let size_ok := alloc_size_ok max_sz total_size in
      match size_ok with
      | FT_False =>
          mk_alloc_res [mk_alloc_outcome (Some ab_singleton_zero) st] true
      | FT_True =>
          let valid_size := ab_narrow_ok_size max_sz total_size in
          builtin_realloc le mode stack_id ptr valid_size st
      | FT_Unknown =>
          let valid_size := ab_narrow_ok_size max_sz total_size in
          let res := builtin_realloc le mode stack_id ptr valid_size st in
          let failure := mk_alloc_outcome (Some ab_singleton_zero) st in
          mk_alloc_res (failure :: abr_outcomes res) true
      end
  end.

Theorem builtin_reallocarray_wf : forall le mode stack_id ptr nmemb sizev st,
  wf_alloc_state st ->
  Forall (fun o => wf_alloc_state (ao_state o) /\
                   match ao_ret o with Some r => wf_addr r | None => True end)
         (abr_outcomes (builtin_reallocarray le mode stack_id ptr nmemb sizev st)).
Proof.
  intros le mode stack_id ptr nmemb sizev st Hwf.
  unfold builtin_reallocarray.
  destruct (as_model st); [simpl; constructor | |].
  all: destruct (alloc_size_ok (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev));
       [simpl; apply builtin_realloc_wf; exact Hwf
        | simpl; constructor; [simpl; split; [exact Hwf | exact ab_singleton_zero_wf] | constructor]
        | simpl; constructor; [simpl; split; [exact Hwf | exact ab_singleton_zero_wf] | apply builtin_realloc_wf; exact Hwf]].
Qed.

Theorem builtin_reallocarray_sound_ok_null : forall le mode stack_id ptr nmemb sizev st chs n s,
  wf_alloc_state st -> wf_addr ptr ->
  gamma_alloc_state le st chs ->
  gamma_addr ptr base_null 0 ->
  0 <= n -> 0 <= s -> n * s <= he_max_byte_size (as_heap st) ->
  gamma_addr nmemb base_null n -> gamma_addr sizev base_null s ->
  exists o b_new,
    In o (abr_outcomes (builtin_reallocarray le mode stack_id ptr nmemb sizev st)) /\
    (exists ret, ao_ret o = Some ret /\ gamma_addr ret b_new 0) /\
    gamma_alloc_state le (ao_state o) (chs_alloc chs b_new AR_Malloc (n * s) (fun _ => CB_uninit)).
Proof.
  intros le mode stack_id ptr nmemb sizev st chs n s Hwf Hwa Hg Hgn Hn Hs Hbd Hgnm Hgs.
  pose proof (ab_mul_nonneg_sound nmemb sizev n s Hn Hs Hgnm Hgs) as Hmul.
  assert (Hns : 0 <= n * s <= he_max_byte_size (as_heap st)) by nia.
  assert (Hmx : 0 <= he_max_byte_size (as_heap st)) by lia.
  pose proof (ab_narrow_ok_size_sound (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev)
                (n * s) Hns (ab_mul_nonneg_wf nmemb sizev) Hmul) as Hnar.
  unfold builtin_reallocarray.
  destruct (as_model st) eqn:Emod;
    [exfalso; destruct Hg as [Hgm _]; rewrite Emod in Hgm; exact Hgm | |];
    destruct (alloc_size_ok (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev)) eqn:Hok.
  - eapply builtin_realloc_sound_null; eassumption.
  - exfalso. eapply alloc_size_ok_sound_false;
      [exact Hmx | apply ab_mul_nonneg_wf | exact Hok | exact Hmul | exact Hns].
  - destruct (builtin_realloc_sound_null le mode stack_id ptr _ st chs (n * s) Hwf Hwa Hg Hgn Hns Hnar)
      as [o [b_new (Hin & Hret & Hgo)]].
    exists o, b_new. simpl. split; [right; exact Hin | split; assumption].
  - eapply builtin_realloc_sound_null; eassumption.
  - exfalso. eapply alloc_size_ok_sound_false;
      [exact Hmx | apply ab_mul_nonneg_wf | exact Hok | exact Hmul | exact Hns].
  - destruct (builtin_realloc_sound_null le mode stack_id ptr _ st chs (n * s) Hwf Hwa Hg Hgn Hns Hnar)
      as [o [b_new (Hin & Hret & Hgo)]].
    exists o, b_new. simpl. split; [right; exact Hin | split; assumption].
Qed.

Theorem builtin_reallocarray_sound_ok_dyn : forall le mode stack_id ptr nmemb sizev st chs b_old old_sz n s,
  wf_alloc_state st -> wf_addr ptr ->
  gamma_alloc_state le st chs ->
  gamma_addr ptr b_old 0 ->
  chs_dyn chs b_old = Some (AR_Malloc, old_sz) ->
  0 <= n -> 0 <= s -> n * s <= he_max_byte_size (as_heap st) ->
  gamma_addr nmemb base_null n -> gamma_addr sizev base_null s ->
  exists o b_new,
    In o (abr_outcomes (builtin_reallocarray le mode stack_id ptr nmemb sizev st)) /\
    (exists ret, ao_ret o = Some ret /\ gamma_addr ret b_new 0) /\
    forall chs', chs_realloc chs b_old b_new old_sz (n * s) chs' ->
      gamma_alloc_state le (ao_state o) chs'.
Proof.
  intros le mode stack_id ptr nmemb sizev st chs b_old old_sz n s Hwf Hwa Hg Hgb Hdyn Hn Hs Hbd Hgnm Hgs.
  pose proof (ab_mul_nonneg_sound nmemb sizev n s Hn Hs Hgnm Hgs) as Hmul.
  assert (Hns : 0 <= n * s <= he_max_byte_size (as_heap st)) by nia.
  assert (Hmx : 0 <= he_max_byte_size (as_heap st)) by lia.
  pose proof (ab_narrow_ok_size_sound (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev)
                (n * s) Hns (ab_mul_nonneg_wf nmemb sizev) Hmul) as Hnar.
  unfold builtin_reallocarray.
  destruct (as_model st) eqn:Emod;
    [exfalso; destruct Hg as [Hgm _]; rewrite Emod in Hgm; exact Hgm | |];
    destruct (alloc_size_ok (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev)) eqn:Hok.
  - eapply builtin_realloc_sound_dyn; eassumption.
  - exfalso. eapply alloc_size_ok_sound_false;
      [exact Hmx | apply ab_mul_nonneg_wf | exact Hok | exact Hmul | exact Hns].
  - destruct (builtin_realloc_sound_dyn le mode stack_id ptr _ st chs b_old old_sz (n * s)
                Hwf Hwa Hg Hgb Hdyn Hns Hnar)
      as [o [b_new (Hin & Hret & Hgo)]].
    exists o, b_new. simpl. split; [right; exact Hin | split; assumption].
  - eapply builtin_realloc_sound_dyn; eassumption.
  - exfalso. eapply alloc_size_ok_sound_false;
      [exact Hmx | apply ab_mul_nonneg_wf | exact Hok | exact Hmul | exact Hns].
  - destruct (builtin_realloc_sound_dyn le mode stack_id ptr _ st chs b_old old_sz (n * s)
                Hwf Hwa Hg Hgb Hdyn Hns Hnar)
      as [o [b_new (Hin & Hret & Hgo)]].
    exists o, b_new. simpl. split; [right; exact Hin | split; assumption].
Qed.

Theorem builtin_reallocarray_sound_overflow : forall le mode stack_id ptr nmemb sizev st chs n s,
  wf_alloc_state st -> gamma_alloc_state le st chs ->
  0 <= n -> 0 <= s -> he_max_byte_size (as_heap st) < n * s ->
  gamma_addr nmemb base_null n -> gamma_addr sizev base_null s ->
  abr_alarm (builtin_reallocarray le mode stack_id ptr nmemb sizev st) = true /\
  exists o,
    In o (abr_outcomes (builtin_reallocarray le mode stack_id ptr nmemb sizev st)) /\
    (exists ret, ao_ret o = Some ret /\ gamma_addr ret base_null 0) /\
    gamma_alloc_state le (ao_state o) chs.
Proof.
  intros le mode stack_id ptr nmemb sizev st chs n s Hwf Hg Hn Hs Hovf Hgn Hgs.
  pose proof (ab_mul_nonneg_sound nmemb sizev n s Hn Hs Hgn Hgs) as Hmul.
  assert (Hmx : 0 <= he_max_byte_size (as_heap st)) by (destruct Hwf as [[_ [_ [_ [H ?]]]] _]; lia).
  unfold builtin_reallocarray.
  destruct (as_model st) eqn:Emod;
    [exfalso; destruct Hg as [Hgm _]; rewrite Emod in Hgm; exact Hgm | |];
    destruct (alloc_size_ok (he_max_byte_size (as_heap st)) (ab_mul_nonneg nmemb sizev)) eqn:Hok.
  - exfalso. pose proof (alloc_size_ok_sound_true _ _ _ Hmx (ab_mul_nonneg_wf nmemb sizev) Hok Hmul). lia.
  - split; [reflexivity |].
    exists (mk_alloc_outcome (Some ab_singleton_zero) st).
    split; [left; reflexivity | split; [eexists; split; [reflexivity | exact ab_singleton_zero_sound] | exact Hg]].
  - split; [reflexivity |].
    exists (mk_alloc_outcome (Some ab_singleton_zero) st).
    split; [left; reflexivity | split; [eexists; split; [reflexivity | exact ab_singleton_zero_sound] | exact Hg]].
  - exfalso. pose proof (alloc_size_ok_sound_true _ _ _ Hmx (ab_mul_nonneg_wf nmemb sizev) Hok Hmul). lia.
  - split; [reflexivity |].
    exists (mk_alloc_outcome (Some ab_singleton_zero) st).
    split; [left; reflexivity | split; [eexists; split; [reflexivity | exact ab_singleton_zero_sound] | exact Hg]].
  - split; [reflexivity |].
    exists (mk_alloc_outcome (Some ab_singleton_zero) st).
    split; [left; reflexivity | split; [eexists; split; [reflexivity | exact ab_singleton_zero_sound] | exact Hg]].
Qed.

(** ------------------------------------------------------------------------- *)
(** [builtin_check_leak]: conservative leak detection over live offsetmaps    *)
(** ------------------------------------------------------------------------- *)

Definition vou_may_contain_ptr (v : v_or_uninit) : bool :=
  match vou_val v with
  | VBot | VZero => false
  | VInt _ _ _ _ | VTop => true
  end.

Definition om_may_contain_ptr (om : offsetmap) : bool :=
  existsb (fun s => vou_may_contain_ptr (sl_val s)) om.

Definition check_if_base_is_leaked (b : base_id) (m : model) : bool :=
  match m with
  | MBottom => false
  | MTop => true
  | MMap mm =>
      match am_find b mm with
      | None => false
      | Some _ =>
          forallb (fun kv => Z.eqb (fst kv) b || negb (om_may_contain_ptr (snd kv))) mm
      end
  end.

Definition builtin_check_leak (st : alloc_state) : list base_id * alloc_state :=
  let he := as_heap st in
  let leaked :=
    map fst (am_filter (fun b m => negb (is_auto_region (am_region m)) &&
                                   check_if_base_is_leaked b (as_model st))
                       (he_dyn he)) in
  (leaked, st).

Theorem builtin_check_leak_wf : forall st,
  wf_alloc_state st -> wf_alloc_state (snd (builtin_check_leak st)).
Proof. intros st Hwf. exact Hwf. Qed.

Theorem builtin_check_leak_sound_state : forall le st chs,
  gamma_alloc_state le st chs ->
  gamma_alloc_state le (snd (builtin_check_leak st)) chs.
Proof. intros le st chs Hg. exact Hg. Qed.

Lemma wf_slices_from_in_wf : forall start om s,
  wf_slices_from start om -> In s om -> wf_slice s.
Proof.
  intros start om s. revert start.
  induction om as [| s0 tl IH]; intros start Hwf Hin; simpl in *; [contradiction |].
  destruct Hwf as (Hws & _ & _ & Htl).
  destruct Hin as [-> | Hin]; [exact Hws | eapply IH; eassumption].
Qed.

Lemma om_no_ptr_bits_zero_or_indet : forall le om M s,
  wf_offsetmap om ->
  om_may_contain_ptr om = false ->
  gamma_offsetmap le om M ->
  In s om ->
  forall p, sl_lo s <= p <= sl_hi s ->
    M p = CB_bit false \/ M p = CB_uninit \/ M p = CB_esc.
Proof.
  intros le om M s Hwf Hnp Hg Hin p Hp.
  pose proof (wf_slices_from_in_wf 0 om s Hwf Hin) as (Hlh & Hm & Hr & _ & Hiso).
  unfold om_may_contain_ptr in Hnp.
  assert (Hval : vou_may_contain_ptr (sl_val s) = false).
  { destruct (vou_may_contain_ptr (sl_val s)) eqn:Ev; [| reflexivity].
    exfalso.
    assert (Hex : existsb (fun s0 => vou_may_contain_ptr (sl_val s0)) om = true)
      by (apply existsb_exists; exists s; auto).
    congruence. }
  assert (His : vou_is_isotropic (sl_val s) = true).
  { unfold vou_may_contain_ptr, vou_is_isotropic in *.
    destruct (vou_val (sl_val s)); auto; discriminate. }
  destruct (Hiso His) as [Hr0 Hm1].
  unfold gamma_offsetmap in Hg. rewrite Forall_forall in Hg. specialize (Hg s Hin).
  assert (Habs : abs_rem s = 0) by (unfold abs_rem; rewrite Hm1, Z.mod_1_r; reflexivity).
  destruct (Hg p (ltac:(rewrite Hm1, Z.mod_1_r, Habs; reflexivity))
               (proj2 Hp) (ltac:(lia))) as [cw [Hgcw Hmp]].
  assert (Hmp0 : M p = cw 0).
  { rewrite Hmp by lia. f_equal. lia. }
  rewrite Hmp0.
  unfold vou_may_contain_ptr in Hval.
  destruct (sl_val s) as [fl [| | lo hi r m |]] eqn:Ev; simpl in *; try discriminate;
    specialize (Hgcw 0 ltac:(lia)); destruct (cw 0) as [[] | |]; simpl in Hgcw;
    try contradiction; try discriminate; auto.
Qed.

Theorem check_if_base_is_leaked_sound : forall le st chs b mm b' om' s p,
  wf_alloc_state st ->
  as_model st = MMap mm ->
  gamma_alloc_state le st chs ->
  check_if_base_is_leaked b (MMap mm) = true ->
  b' <> b ->
  am_find b' mm = Some om' ->
  cs_live (chs_cstate chs) b' = true ->
  In s om' ->
  sl_lo s <= p <= sl_hi s ->
  cs_mem (chs_cstate chs) b' p = CB_bit false \/
  cs_mem (chs_cstate chs) b' p = CB_uninit \/
  cs_mem (chs_cstate chs) b' p = CB_esc.
Proof.
  intros le st chs b mm b' om' s p [Hhe Hmod] Emod [Hgm _] Hlk Hne Ef Hlive Hin Hp.
  rewrite Emod in Hmod, Hgm.
  unfold check_if_base_is_leaked in Hlk.
  destruct (am_find b mm) as [omb |] eqn:Eb; [| discriminate].
  rewrite forallb_forall in Hlk.
  pose proof (LmapModel.wf_mmap_sorted _ _ Hmod) as Hsmm.
  pose proof (proj1 (am_find_In _ _ _ _ Hsmm) Ef) as Hin_mm.
  pose proof (Hlk (b', om') Hin_mm) as Hb'. simpl in Hb'.
  replace (Z.eqb b' b) with false in Hb' by (symmetry; apply Z.eqb_neq; exact Hne).
  simpl in Hb'. apply negb_true_iff in Hb'.
  destruct (LmapModel.wf_mmap_find _ _ _ _ Hmod Ef) as (Hb'0 & Hwom' & Hszom').
  specialize (Hgm b' Hb'0). unfold find_or_default in Hgm. rewrite Ef in Hgm.
  unfold gamma_base in Hgm.
  destruct (bi_validity (heap_model_env (as_heap st) b')) eqn:Ev;
    [simpl in Hszom'; discriminate | | | |];
    destruct Hgm as [_ Hlv]; destruct (Hlv Hlive) as [om0 [Eom0 Hgom0]];
    inversion Eom0; subst om0;
    eapply om_no_ptr_bits_zero_or_indet; eassumption.
Qed.

