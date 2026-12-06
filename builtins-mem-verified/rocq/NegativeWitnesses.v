(** * NegativeWitnesses: machine-checked refutations of all 8 confirmed live
    Frama-C 34.0~beta defects in Eva Cvalue memory, string, and dynamic
    allocation builtins, paired with verified-fix theorems.

    Every confirmed upstream defect is tracked on Harvester57/Frama-C-verification:
    WITNESS bug_memset_imprecise_extra_oob_bottom issue=#49
    WITNESS bug_is_base_aligned_div_by_zero issue=#50
    WITNESS bug_string_read_exact_char_truncate issue=#51
    WITNESS bug_string_return_pointer_null_overwrite issue=#52
    WITNESS bug_string_return_top_crash issue=#53
    WITNESS bug_vla_free_strong_on_weak_base issue=#54
    WITNESS bug_realloc_imprecise_loses_data issue=#55
    WITNESS bug_calloc_reallocarray_off_by_one_max_bytes issue=#56

    Every theorem below is closed under the global context (zero axioms). *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit OffsetmapSpec.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.
From ModelVerified Require MemoryZone LocationsSpec LmapModel.
From BuiltinsMemVerified Require Import BuiltinsMemTypes.
From BuiltinsMemVerified Require BuiltinsMemory BuiltinsString BuiltinsMalloc.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Shared concrete witnesses and environments                                *)
(** ========================================================================= *)

Definition nw_null_info : base_info := mk_base_info BKNull VInvalid false.
Definition nw_invalid_alloc : base_info := mk_base_info BKAllocated VInvalid false.

(** Environment where base 1 is a 2-byte global buffer [0..15] bits. *)
Definition nw_env_2b : model_env :=
  fun b =>
    if Z.eqb b 0 then nw_null_info
    else if Z.eqb b 1 then mk_base_info BKGlobal (VKnown 0 15) false
    else nw_invalid_alloc.

Lemma nw_env_2b_wf : wf_env nw_env_2b.
Proof.
  intros b Hb. unfold nw_env_2b, wf_base_info, base_null, CvalTypes.base_null.
  destruct (Z.eqb_spec b 0) as [-> | H0].
  - simpl. repeat split; try reflexivity; discriminate.
  - destruct (Z.eqb_spec b 1) as [-> | H1]; simpl;
      repeat split; try lia; try discriminate; intro H; exfalso; lia.
Qed.

(** Base environment with static NULL and everything >= 1 dynamic/invalid. *)
Definition nw_heap_base : model_env :=
  fun b => if Z.eqb b 0 then nw_null_info else nw_invalid_alloc.

Lemma nw_heap_base_wf : wf_env nw_heap_base.
Proof.
  intros b Hb. unfold nw_heap_base, wf_base_info, base_null, CvalTypes.base_null.
  destruct (Z.eqb_spec b 0) as [-> | H0]; simpl;
    repeat split; try reflexivity; try discriminate; intro H; exfalso; lia.
Qed.

(** ========================================================================= *)
(** 1. BMEM-01 (#49): frama_c_memset_imprecise drops is_reachable guard       *)
(**    Upstream: builtins_memory.ml:290-296                                   *)
(** ========================================================================= *)

(** Faithful model of upstream [frama_c_memset_imprecise] without the
    [Model.is_reachable] guard on the [size_min..size_max-1] tail write. *)
Definition buggy_compute_memset (env : model_env) (le : bool) (max_bit_size : Z)
  (dst : addr_bits) (byte_v : v_or_uninit) (size_bits : ival_in) (st : model)
  : model :=
  let '(size_min, size_max) := BuiltinsMemory.min_max_size max_bit_size size_bits in
  let exact := LocationsSpec.ab_cardinal_zero_or_one env dst in
  let byte_init := LmapModel.vou_make_initialized byte_v in
  let st1 :=
    if 0 <? size_min then
      let from := om_create size_min byte_init 8 in
      LmapModel.m_paste_offsetmap env le exact st from dst size_min
    else st in
  if size_min <? size_max then
    let tail_loc := BuiltinsMemory.char_location dst size_min size_max in
    LmapModel.m_add_binding env le false st1 tail_loc byte_init
  else st1.

Definition nw_bmem01_dst : addr_bytes := LocationsSpec.ab_inject 1 ii_zero.
Definition nw_bmem01_val : addr_bytes := ab_singleton_zero.
Definition nw_bmem01_size : addr_bytes := ab_inject_ival (IRange (Some 2) (Some 4) 0 1).
Definition nw_bmem01_st : model :=
  MMap [(1, om_create_isotropic 16 vou_uninitialized)].
Definition nw_bmem01_cs : cstate :=
  mk_cstate (fun b => Z.eqb b 1) (fun _ _ => CB_uninit).

Theorem refute_buggy_memset_imprecise_extra_oob_bottom :
  buggy_compute_memset nw_env_2b true 1024
    (LocationsSpec.ab_of_bytes nw_bmem01_dst)
    (BuiltinsMemory.memset_byte_val nw_bmem01_val)
    (ii_scale 8 (IRange (Some 2) (Some 4) 0 1))
    nw_bmem01_st = MBottom /\
  ~ gamma_model nw_env_2b true
      (buggy_compute_memset nw_env_2b true 1024
        (LocationsSpec.ab_of_bytes nw_bmem01_dst)
        (BuiltinsMemory.memset_byte_val nw_bmem01_val)
        (ii_scale 8 (IRange (Some 2) (Some 4) 0 1))
        nw_bmem01_st)
      (cs_memset_bytes true nw_bmem01_cs 1 0 0 2).
Proof.
  assert (Hbot :
    buggy_compute_memset nw_env_2b true 1024
      (LocationsSpec.ab_of_bytes nw_bmem01_dst)
      (BuiltinsMemory.memset_byte_val nw_bmem01_val)
      (ii_scale 8 (IRange (Some 2) (Some 4) 0 1))
      nw_bmem01_st = MBottom).
  { vm_compute. reflexivity. }
  split; [exact Hbot | rewrite Hbot; exact (fun H => H)].
Qed.

Theorem fixed_memset_imprecise_extra_oob_bottom_satisfies_spec :
  LmapModel.m_is_reachable
    (mbr_state (BuiltinsMemory.builtin_memset nw_env_2b true 1024
                  nw_bmem01_st nw_bmem01_dst nw_bmem01_val nw_bmem01_size)) = true /\
  gamma_model nw_env_2b true
    (mbr_state (BuiltinsMemory.builtin_memset nw_env_2b true 1024
                  nw_bmem01_st nw_bmem01_dst nw_bmem01_val nw_bmem01_size))
    (cs_memset_bytes true nw_bmem01_cs 1 0 0 2).
Proof.
  assert (Hwf_st : wf_model nw_env_2b nw_bmem01_st).
  { split; [exact I |]. constructor; [| constructor].
    unfold wf_binding. simpl. split; [lia | split; [apply om_create_isotropic_wf; exact vou_uninitialized_wf | reflexivity]]. }
  assert (Hg_st : gamma_model nw_env_2b true nw_bmem01_st nw_bmem01_cs).
  { intros b Hb. unfold nw_env_2b, nw_bmem01_st, nw_bmem01_cs, find_or_default.
    destruct (Z.eqb_spec b 0) as [-> | H0]; [exact I |].
    destruct (Z.eqb_spec b 1) as [-> | H1]; [| exact I].
    simpl. split; [intros _; reflexivity |].
    intros _. exists (om_create_isotropic 16 vou_uninitialized).
    split; [reflexivity |].
    apply om_create_isotropic_sound; [exact vou_uninitialized_wf | lia | intros p _; reflexivity]. }
  assert (Hg_post :
    gamma_model nw_env_2b true
      (mbr_state (BuiltinsMemory.builtin_memset nw_env_2b true 1024
                    nw_bmem01_st nw_bmem01_dst nw_bmem01_val nw_bmem01_size))
      (cs_memset_bytes true nw_bmem01_cs 1 0 0 2)).
  { assert (Hwsz : wf_ival_in (IRange (Some 2) (Some 4) 0 1)) by (simpl; repeat split; lia || reflexivity).
    assert (Hgsz : gamma_ival_in (IRange (Some 2) (Some 4) 0 1) 2) by (simpl; repeat split; lia || reflexivity).
    assert (Hva : valid_access (env_validity nw_env_2b 1) (8 * 0) (8 * 2)) by (unfold valid_access; simpl; lia).
    apply (proj1 (BuiltinsMemory.builtin_memset_sound nw_env_2b true 1024
              nw_bmem01_st nw_bmem01_dst nw_bmem01_val nw_bmem01_size
              nw_bmem01_cs 1 0 0 2
              nw_env_2b_wf Hwf_st
              (LocationsSpec.ab_inject_wf 1 ii_zero ltac:(lia) ii_zero_wf)
              (ab_inject_ival_wf ii_zero ii_zero_wf)
              (ab_inject_ival_wf _ Hwsz)
              Hg_st
              (proj2 (LocationsSpec.ab_inject_iff 1 ii_zero 1 0) (conj eq_refl (proj2 (ii_zero_gamma 0) eq_refl)))
              (proj2 (ab_inject_ival_iff ii_zero base_null 0) (conj eq_refl (proj2 (ii_zero_gamma 0) eq_refl)))
              (proj2 (ab_inject_ival_iff _ base_null 2) (conj eq_refl Hgsz))
              ltac:(lia) ltac:(lia) eq_refl
              (fun _ => conj eq_refl (conj Hva eq_refl)))). }
  split; [| exact Hg_post].
  destruct (mbr_state (BuiltinsMemory.builtin_memset nw_env_2b true 1024
                         nw_bmem01_st nw_bmem01_dst nw_bmem01_val nw_bmem01_size));
    [exfalso; exact Hg_post | reflexivity | reflexivity].
Qed.

(** ========================================================================= *)
(** 2. BMEM-02 (#50): Frama_C_is_base_aligned Division_by_zero on alignment=0 *)
(**    Upstream: builtins_memory.ml:584-585                                   *)
(** ========================================================================= *)

(** Faithful model of upstream [is_aligned_by]: [None] represents uncaught
    [Division_by_zero] from [Z.erem (alignof b) alignment] when [alignment = 0]. *)
Definition buggy_is_aligned_by (alignof : base_id -> Z) (b : base_id) (alignment : Z)
  : option bool :=
  if Z.eqb alignment 0 then None
  else Some (Z.eqb (alignof b mod alignment) 0).

Definition buggy_is_base_aligned_list (alignof : base_id -> Z) (b : base_id)
  (alignments : list Z) : option addr_bytes :=
  let fix go (l : list Z) : option bool :=
    match l with
    | [] => Some true
    | a :: r =>
        match buggy_is_aligned_by alignof b a, go r with
        | Some x, Some y => Some (x && y)
        | _, _ => None
        end
    end in
  match go alignments with
  | None => None
  | Some true => Some ab_singleton_one
  | Some false => Some ab_zero_or_one
  end.

Definition nw_align4 : base_id -> Z := fun _ => 4.

Theorem refute_buggy_is_base_aligned_div_by_zero :
  buggy_is_base_aligned_list nw_align4 1 [0] = None /\
  buggy_is_base_aligned_list nw_align4 1 [0; 4] = None.
Proof. split; reflexivity. Qed.

Theorem fixed_is_base_aligned_div_by_zero_satisfies_spec :
  BuiltinsMemory.builtin_is_base_aligned nw_align4
    (LocationsSpec.ab_inject 1 ii_zero) ab_singleton_zero = ab_zero_or_one /\
  BuiltinsMemory.builtin_is_base_aligned nw_align4
    (LocationsSpec.ab_inject 1 ii_zero)
    (ab_inject_ival (IRange (Some 0) (Some 4) 0 1)) = ab_zero_or_one /\
  forall a, 0 < a <= 4 ->
    gamma_addr
      (BuiltinsMemory.builtin_is_base_aligned nw_align4
         (LocationsSpec.ab_inject 1 ii_zero)
         (ab_inject_ival (IRange (Some 0) (Some 4) 0 1)))
      base_null (if Z.eqb (nw_align4 1 mod a) 0 then 1 else 0).
Proof.
  split; [reflexivity |].
  split; [reflexivity |].
  intros a Ha.
  eapply (BuiltinsMemory.builtin_is_base_aligned_sound nw_align4
            (LocationsSpec.ab_inject 1 ii_zero)
            (ab_inject_ival (IRange (Some 0) (Some 4) 0 1)) 1 0 a).
  - apply LocationsSpec.ab_inject_wf; [lia | exact ii_zero_wf].
  - apply ab_inject_ival_wf. simpl. repeat split; try lia; rewrite Z.mod_1_r; reflexivity.
  - apply LocationsSpec.ab_inject_iff. split; [reflexivity | apply ii_zero_gamma; reflexivity].
  - apply ab_inject_ival_iff. split; [reflexivity | simpl; rewrite Z.mod_1_r; lia].
  - lia.
Qed.

(** ========================================================================= *)
(** 3. BMEM-03 (#51): read_exact_char truncates offset <= max(from)           *)
(**    Upstream: builtins_string.ml:66-68                                     *)
(** ========================================================================= *)

(** Faithful model of upstream [Builtins_string.read_exact_char] using [Rle]
    (rounding down) instead of rounding up via [round_up_mod]. *)
Definition buggy_read_exact_char (offset from : ival_in) : ival_in * ival_in :=
  match ii_max from with
  | None => (offset, ii_sub offset from)
  | Some max_from =>
      let mn := Z.max max_from (BuiltinsString.pos_min_int offset) in
      let offset' := ii_backward_le offset mn in
      let length := ii_sub offset' from in
      (offset', length)
  end.

(** Concrete witness: [int a[5]] with NUL at byte 0 of every 4-byte word
    (bit offsets [{64, 96}], [modu = 32]), starting at bytes [8..11]
    (bit offsets [from = [64..88]] step 8).
    For concrete start [from = 72] (byte 9), first NUL is at bit [96] (byte 12)
    with length [96 - 72 = 24] bits (3 bytes). *)
Definition nw_bmem03_offset : ival_in := IRange (Some 64) (Some 96) 0 32.
Definition nw_bmem03_from : ival_in := IRange (Some 64) (Some 88) 0 8.

Theorem refute_buggy_string_read_exact_char_truncate :
  fst (buggy_read_exact_char nw_bmem03_offset nw_bmem03_from) = IRange (Some 64) (Some 64) 0 32 /\
  ~ gamma_ival_in (fst (buggy_read_exact_char nw_bmem03_offset nw_bmem03_from)) 96 /\
  ~ gamma_ival_in (snd (buggy_read_exact_char nw_bmem03_offset nw_bmem03_from)) 24.
Proof.
  assert (Heq : buggy_read_exact_char nw_bmem03_offset nw_bmem03_from =
                (IRange (Some 64) (Some 64) 0 32, IRange (Some (-24)) (Some 0) 0 1))
    by (vm_compute; reflexivity).
  rewrite Heq. simpl. split; [reflexivity | split; lia].
Qed.

Theorem fixed_string_read_exact_char_truncate_satisfies_spec :
  gamma_ival_in (fst (BuiltinsString.read_exact_char nw_bmem03_offset nw_bmem03_from)) 96 /\
  gamma_ival_in (snd (BuiltinsString.read_exact_char nw_bmem03_offset nw_bmem03_from)) 24.
Proof.
  unfold nw_bmem03_offset, nw_bmem03_from.
  pose proof (BuiltinsString.read_exact_char_periodic_sound
                (IRange (Some 64) (Some 96) 0 32)
                (IRange (Some 64) (Some 88) 0 8)
                72 96) as H.
  replace 24 with (96 - 72) by lia.
  apply H.
  - simpl. repeat split; lia || reflexivity.
  - simpl. repeat split; lia || reflexivity.
  - lia.
  - lia.
  - simpl. repeat split; lia || reflexivity.
  - simpl. repeat split; lia || reflexivity.
  - intros o' Ho' Hge. simpl in Ho'. destruct Ho' as (H1 & H2 & Hmod).
    assert (Hq : o' = 32 * (o' / 32) + o' mod 32) by (apply Z.div_mod; lia).
    rewrite Hmod in Hq. lia.
Qed.

(** ========================================================================= *)
(** 4. BMEM-04 (#52): return_pointer overwrites Base.null via V.add           *)
(**    Upstream: builtins_string.ml:298                                       *)
(** ========================================================================= *)

(** Faithful model of upstream [Builtins_string.return_pointer]: strongly
    replaces [Base.null] with [{0}] via [am_add] instead of joining via [ab_add]. *)
Definition buggy_return_pointer (zero : bool) (basemap : list (base_id * str_search_res))
  : addr_bytes :=
  let loc_bits :=
    fold_left (fun acc kv => LocationsSpec.ab_add (fst kv) (sr_offset (snd kv)) acc)
      basemap LocationsSpec.ab_bottom in
  let cval := LocationsSpec.ab_to_bytes loc_bits in
  let has_null := zero || existsb (fun kv => sr_null (snd kv)) basemap in
  if has_null then
    match cval with
    | ABTop _ _ => cval
    | ABMap m => ABMap (am_add base_null ii_zero m)
    end
  else cval.

(** [-absolute-valid-range 0x100-0x2ff]: found byte at bit [2048] (byte [256]),
    with [sr_null = true] because byte 0 may also be ['b']. *)
Definition nw_bmem04_bm : list (base_id * str_search_res) :=
  [(base_null, mk_str_res true (ival_in_singleton 2048) ii_zero false)].

Theorem refute_buggy_string_return_pointer_null_overwrite :
  buggy_return_pointer false nw_bmem04_bm = ab_singleton_zero /\
  ~ gamma_addr (buggy_return_pointer false nw_bmem04_bm) base_null 256.
Proof.
  split; [vm_compute; reflexivity |].
  change (buggy_return_pointer false nw_bmem04_bm) with ab_singleton_zero.
  intro H. apply ab_inject_ival_iff in H. destruct H as [_ H0].
  apply ii_zero_gamma in H0. lia.
Qed.

Theorem fixed_string_return_pointer_null_overwrite_satisfies_spec :
  gamma_addr (BuiltinsString.return_pointer false nw_bmem04_bm) base_null 0 /\
  gamma_addr (BuiltinsString.return_pointer false nw_bmem04_bm) base_null 256.
Proof.
  pose proof (BuiltinsString.return_pointer_preserves_abs_null
                false nw_bmem04_bm (mk_str_res true (ival_in_singleton 2048) ii_zero false) 2048) as H.
  destruct H as [H256 H0].
  - constructor; [| constructor]. unfold BuiltinsString.wf_str_res, base_null, CvalTypes.base_null.
    simpl. repeat split; try lia; try exact (wf_ival_in_singleton 2048); exact ii_zero_wf.
  - left. reflexivity.
  - apply gamma_ival_in_singleton. reflexivity.
  - right. reflexivity.
  - split; [exact H0 | exact H256].
Qed.

(** ========================================================================= *)
(** 5. BMEM-05 (#53): return_top crashes with Error_Top on Cvalue.V.top       *)
(**    Upstream: builtins_string.ml:302-305, 382-383                          *)
(** ========================================================================= *)

(** Faithful model of upstream [Builtins_string.return_top]: [None] represents
    uncaught [Abstract_interp.Error_Top] raised by [Cvalue.V.fold_bases] when
    [str = ABTop BSTop _] and [length = false]. *)
Definition buggy_return_top (length : bool) (str : addr_bytes) : option addr_bytes :=
  if length then Some ab_top_int
  else
    match str with
    | ABTop CvalTypes.BSTop _ => None
    | ABTop (CvalTypes.BSFin bs) org => Some (ABTop (CvalTypes.BSFin bs) org)
    | ABMap m =>
        Some (fold_left (fun acc kv => LocationsSpec.ab_add (fst kv) LocationsSpec.ii_top acc)
                m ab_singleton_zero)
    end.

Theorem refute_buggy_string_return_top_crash :
  buggy_return_top false LocationsSpec.ab_top = None.
Proof. reflexivity. Qed.

Theorem fixed_string_return_top_crash_satisfies_spec :
  BuiltinsString.return_top false LocationsSpec.ab_top = LocationsSpec.ab_top /\
  gamma_addr (BuiltinsString.return_top false LocationsSpec.ab_top) base_null 0 /\
  forall b o, 0 <= b -> gamma_addr (BuiltinsString.return_top false LocationsSpec.ab_top) b o.
Proof.
  split; [reflexivity |].
  split; [apply BuiltinsString.return_top_sound_null; exact LocationsSpec.ab_top_wf |].
  intros b o Hb.
  apply BuiltinsString.return_top_sound_ptr with (o := o);
    [exact LocationsSpec.ab_top_wf | apply LocationsSpec.ab_top_full; exact Hb].
Qed.

(** ========================================================================= *)
(** 6. BMEM-06 (#54): frama_c_vla_free strongly frees weak VLA bases          *)
(**    Upstream: builtins_malloc.ml:665                                       *)
(** ========================================================================= *)

(** Faithful model of upstream [frama_c_vla_free] + [free ~exact:true]
    ([builtins_malloc.ml:565-567,665]): unconditionally removes [bases] from
    the model without checking [Base.is_weak], destroying still-live outer VLAs
    sharing the same weak base. *)
Definition buggy_vla_free (arg : addr_bytes) (st : alloc_state) : alloc_state :=
  let rf := BuiltinsMalloc.resolve_bases_to_free (as_heap st) arg in
  let m1 := fold_left (fun m b => LmapModel.m_remove_base b m)
              (BuiltinsMalloc.rf_bases rf) (as_model st) in
  mk_alloc_state (as_heap st) (BuiltinsMalloc.make_escaping_model m1).

Definition nw_weak_vla_meta : alloc_meta := mk_alloc_meta AR_VLA true (-1) 255 0.

Definition nw_bmem06_he : heap_env :=
  mk_heap_env nw_heap_base [(1, nw_weak_vla_meta)] 2 None (Some 1) None 65535 0 false (fun _ => 1).

Definition nw_bmem06_st : alloc_state :=
  mk_alloc_state nw_bmem06_he (MMap [(1, om_create_isotropic 256 vou_uninitialized)]).

(** Concrete state where outer caller's VLA in weak base 1 is STILL LIVE
    after inner helper frees its own VLA sharing base 1. *)
Definition nw_bmem06_chs_after : cheap_state :=
  mk_cheap_state
    (mk_cstate (fun b => Z.eqb b 1) (fun _ _ => CB_uninit))
    (fun b => if Z.eqb b 1 then Some (AR_VLA, 16) else None).

Lemma nw_bmem06_st_wf : wf_alloc_state nw_bmem06_st.
Proof.
  split.
  - unfold nw_bmem06_st, nw_bmem06_he, wf_heap_env, opt_weakest_wf. simpl.
    split; [exact nw_heap_base_wf |].
    split; [exact I |].
    split; [lia |].
    split; [lia |].
    split; [lia |].
    split; [constructor; [simpl; unfold nw_weak_vla_meta, wf_alloc_meta; simpl; lia | constructor] |].
    split.
    + intros b Hb. unfold nw_heap_base.
      replace (Z.eqb b 0) with false by (symmetry; apply Z.eqb_neq; lia).
      simpl. auto.
    + split; [exact I |]. split; [| exact I].
      split; [lia | split; [lia | exists nw_weak_vla_meta; simpl; auto]].
  - unfold nw_bmem06_st, wf_model. simpl. split; [exact I |].
    constructor; [| constructor].
    unfold wf_binding. simpl. split; [lia | split; [apply om_create_isotropic_wf; exact vou_uninitialized_wf | reflexivity]].
Qed.

Lemma nw_bmem06_chs_gamma : gamma_alloc_state true nw_bmem06_st nw_bmem06_chs_after.
Proof.
  split.
  - intros b Hb. unfold heap_model_env, nw_bmem06_st, nw_bmem06_he, nw_bmem06_chs_after, find_or_default.
    cbn [as_heap as_model he_dyn he_base chs_cstate cs_live cs_mem am_find].
    destruct (Z.eqb_spec 1 b) as [<- | H1].
    + simpl. split; [intros H; exfalso; apply H; reflexivity |].
      intros _. exists (om_create_isotropic 256 vou_uninitialized).
      split; [reflexivity |].
      apply om_create_isotropic_sound; [exact vou_uninitialized_wf | lia | intros p _; reflexivity].
    + replace (if b <? 1 then @None alloc_meta else None) with (@None alloc_meta) by (destruct (b <? 1); reflexivity).
      unfold nw_heap_base. destruct (Z.eqb_spec b 0) as [-> | H0]; exact I.
  - split.
    + intros b reg sz Hdyn. unfold nw_bmem06_chs_after in Hdyn. cbn [chs_dyn] in Hdyn.
      destruct (Z.eqb_spec b 1) as [-> | H1]; [| discriminate].
      inversion Hdyn; subst. repeat split; try lia; try reflexivity.
      exists nw_weak_vla_meta. simpl. repeat split; lia || reflexivity.
    + intros b Hnone Hfd. unfold nw_bmem06_chs_after in Hnone. cbn [chs_dyn] in Hnone.
      destruct (Z.eqb_spec b 1) as [Eb | H1]; [discriminate |].
      unfold nw_bmem06_chs_after. cbn [chs_cstate cs_live]. apply Z.eqb_neq. exact H1.
Qed.

Theorem refute_buggy_vla_free_strong_on_weak_base :
  as_model (buggy_vla_free (LocationsSpec.ab_inject 1 ii_zero) nw_bmem06_st) = MMap [] /\
  ~ gamma_alloc_state true
      (buggy_vla_free (LocationsSpec.ab_inject 1 ii_zero) nw_bmem06_st)
      nw_bmem06_chs_after.
Proof.
  assert (Hemp : as_model (buggy_vla_free (LocationsSpec.ab_inject 1 ii_zero) nw_bmem06_st) = MMap []).
  { vm_compute. reflexivity. }
  split; [exact Hemp |].
  intros [Hgm _].
  rewrite Hemp in Hgm.
  specialize (Hgm 1 ltac:(lia)).
  unfold heap_model_env, buggy_vla_free, nw_bmem06_st, nw_bmem06_he,
         nw_bmem06_chs_after, find_or_default in Hgm.
  simpl in Hgm.
  destruct Hgm as [_ Hlive].
  destruct (Hlive eq_refl) as [om [Eom Gom]].
  inversion Eom; subst om.
  unfold om_create_isotropic, gamma_offsetmap in Gom. simpl in Gom.
  inversion Gom as [| ? ? Hs _].
  assert (Hwf_s : wf_slice (mk_slice 0 255 0 1 vou_bottom))
    by (unfold wf_slice; simpl; repeat split; try lia; try reflexivity; exact vou_bottom_wf).
  pose proof (proj1 (gamma_slice_isotropic_iff true _ _ Hwf_s eq_refl) Hs 0 ltac:(simpl; lia)) as Hb0.
  simpl in Hb0. discriminate.
Qed.

Theorem fixed_vla_free_strong_on_weak_base_satisfies_spec :
  exists o,
    In o (abr_outcomes (BuiltinsMalloc.builtin_vla_free
                          (LocationsSpec.ab_inject 1 ii_zero) nw_bmem06_st)) /\
    ao_ret o = None /\
    gamma_alloc_state true (ao_state o) nw_bmem06_chs_after.
Proof.
  apply (BuiltinsMalloc.builtin_vla_free_sound true
           (LocationsSpec.ab_inject 1 ii_zero) nw_bmem06_st
           nw_bmem06_chs_after nw_bmem06_chs_after 1 AR_VLA 16).
  - exact nw_bmem06_st_wf.
  - apply LocationsSpec.ab_inject_wf; [lia | exact ii_zero_wf].
  - exact nw_bmem06_chs_gamma.
  - apply LocationsSpec.ab_inject_iff. split; [reflexivity | apply ii_zero_gamma; reflexivity].
  - reflexivity.
  - right. split; [reflexivity |].
    intro b'. repeat split; try reflexivity.
    intro. apply BuiltinsMalloc.mem_escape_refl.
Qed.

(** ========================================================================= *)
(** 7. BMEM-07 (#55): realloc_imprecise_weakest ignores old bases & drops data*)
(**    Upstream: builtins_malloc.ml:806-810                                   *)
(** ========================================================================= *)

(** Faithful model of upstream [realloc_imprecise_weakest]: allocates the
    weakest base with ONLY [vou_uninitialized] and never copies bytes from old bases. *)
Definition buggy_realloc_imprecise (sizev : addr_bytes) (st : alloc_state)
  : base_id * alloc_state :=
  let '(b, mv, st1) := BuiltinsMalloc.alloc_weakest_base AR_Malloc st in
  (b, BuiltinsMalloc.add_uninitialized st1 b mv).

Definition nw_strong_1b_meta : alloc_meta := mk_alloc_meta AR_Malloc false 7 7 0.

Definition nw_bmem07_he : heap_env :=
  mk_heap_env nw_heap_base [(1, nw_strong_1b_meta)] 2 None None None 16 0 false (fun _ => 1).

Definition nw_byte42_om : offsetmap :=
  [mk_slice 0 7 0 8 (vou_singleton 42)].

Definition nw_bmem07_st : alloc_state :=
  mk_alloc_state nw_bmem07_he (MMap [(1, nw_byte42_om)]).

Definition nw_bmem07_chs : cheap_state :=
  mk_cheap_state
    (mk_cstate (fun b => Z.eqb b 1) (fun _ => cword_of_Z true 8 42))
    (fun b => if Z.eqb b 1 then Some (AR_Malloc, 1) else None).

Definition nw_bmem07_chs_after : cheap_state :=
  mk_cheap_state
    (mk_cstate (fun b => Z.eqb b 2)
       (fun b => if Z.eqb b 2 then BuiltinsMalloc.mem_realloc_copy (cword_of_Z true 8 42) 1 2
                 else cword_of_Z true 8 42))
    (fun b => if Z.eqb b 2 then Some (AR_Malloc, 2) else None).

Lemma nw_bmem07_st_wf : wf_alloc_state nw_bmem07_st.
Proof.
  split.
  - unfold nw_bmem07_st, nw_bmem07_he, wf_heap_env, opt_weakest_wf. simpl.
    split; [exact nw_heap_base_wf |].
    split; [exact I |].
    split; [lia |].
    split; [lia |].
    split; [lia |].
    split; [constructor; [simpl; unfold nw_strong_1b_meta, wf_alloc_meta; simpl; lia | constructor] |].
    split.
    + intros b Hb. unfold nw_heap_base.
      replace (Z.eqb b 0) with false by (symmetry; apply Z.eqb_neq; lia).
      simpl. auto.
    + repeat split; exact I.
  - unfold nw_bmem07_st, wf_model. simpl. split; [exact I |].
    constructor; [| constructor].
    unfold wf_binding. simpl. split; [lia | split; [| reflexivity]].
    unfold nw_byte42_om, wf_offsetmap, wf_slice. simpl.
    repeat split; try lia; try reflexivity; try exact I; try discriminate.
Qed.

Lemma nw_bmem07_chs_gamma : gamma_alloc_state true nw_bmem07_st nw_bmem07_chs.
Proof.
  split.
  - intros b Hb. unfold heap_model_env, nw_bmem07_st, nw_bmem07_he, nw_bmem07_chs, find_or_default.
    cbn [as_heap as_model he_dyn he_base chs_cstate cs_live cs_mem am_find].
    destruct (Z.eqb_spec 1 b) as [<- | H1].
    + simpl. split; [intros H; exfalso; apply H; reflexivity |].
      intros _. exists nw_byte42_om. split; [reflexivity |].
      unfold nw_byte42_om, gamma_offsetmap. simpl.
      constructor; [| constructor].
      unfold gamma_slice. simpl. intros p Hpm Hple Hpgt.
      replace (abs_rem (mk_slice 0 7 0 8 (vou_singleton 42))) with 0 in Hpm by reflexivity.
      pose proof (Z.div_mod p 8 ltac:(lia)) as Hdm.
      simpl in Hpm, Hple, Hpgt. rewrite Hpm in Hdm. assert (Hp0 : p = 0) by lia. subst p.
      exists (cword_of_Z true 8 42). split.
      * unfold gamma_v, vou_singleton. simpl.
        exists 42. split; [simpl; repeat split; lia || reflexivity | intros k _; reflexivity].
      * intros p0 Hp0. f_equal. lia.
    + replace (if b <? 1 then @None alloc_meta else None) with (@None alloc_meta) by (destruct (b <? 1); reflexivity).
      unfold nw_heap_base. destruct (Z.eqb_spec b 0) as [-> | H0]; exact I.
  - split.
    + intros b reg sz Hdyn. unfold nw_bmem07_chs in Hdyn. cbn [chs_dyn] in Hdyn.
      destruct (Z.eqb_spec b 1) as [-> | H1]; [| discriminate].
      inversion Hdyn; subst. repeat split; try lia; try reflexivity.
      exists nw_strong_1b_meta. simpl. repeat split; lia || reflexivity.
    + intros b Hnone Hfd. unfold nw_bmem07_chs in Hnone. cbn [chs_dyn] in Hnone.
      destruct (Z.eqb_spec b 1) as [Eb | H1]; [discriminate |].
      unfold nw_bmem07_chs. cbn [chs_cstate cs_live]. apply Z.eqb_neq. exact H1.
Qed.

Theorem refute_buggy_realloc_imprecise_loses_data :
  ~ gamma_alloc_state true
      (snd (buggy_realloc_imprecise (ab_inject_ival (ival_in_singleton 2)) nw_bmem07_st))
      nw_bmem07_chs_after.
Proof.
  assert (Hm : as_model (snd (buggy_realloc_imprecise (ab_inject_ival (ival_in_singleton 2)) nw_bmem07_st)) =
               MMap [(1, nw_byte42_om); (2, [mk_slice 0 127 0 1 vou_uninitialized])])
    by (vm_compute; reflexivity).
  assert (Hh : heap_model_env (as_heap (snd (buggy_realloc_imprecise (ab_inject_ival (ival_in_singleton 2)) nw_bmem07_st))) 2 =
               mk_base_info BKAllocated (VVariable true (-1) 127) false)
    by (vm_compute; reflexivity).
  intros [Hgm _].
  rewrite Hm in Hgm.
  specialize (Hgm 2 ltac:(lia)).
  rewrite Hh in Hgm.
  simpl in Hgm.
  destruct Hgm as [_ Hlive].
  destruct (Hlive eq_refl) as [om [Eom Gom]].
  inversion Eom; subst om.
  unfold gamma_offsetmap in Gom. simpl in Gom.
  inversion Gom as [| ? ? Hs _].
  assert (Hwf_s : wf_slice (mk_slice 0 127 0 1 vou_uninitialized))
    by (unfold wf_slice; simpl; repeat split; try lia; try reflexivity; exact vou_uninitialized_wf).
  pose proof (proj1 (gamma_slice_isotropic_iff true _ _ Hwf_s eq_refl) Hs 0 ltac:(simpl; lia)) as Hb0.
  unfold BuiltinsMalloc.mem_realloc_copy, cword_of_Z, gamma_bit in Hb0.
  simpl in Hb0. exact Hb0.
Qed.

Theorem fixed_realloc_imprecise_loses_data_satisfies_spec :
  exists o b_new,
    In o (abr_outcomes (BuiltinsMalloc.builtin_realloc true AM_Imprecise 0
                          (LocationsSpec.ab_inject 1 ii_zero)
                          (ab_inject_ival (ival_in_singleton 2))
                          nw_bmem07_st)) /\
    (exists ret, ao_ret o = Some ret /\ gamma_addr ret b_new 0) /\
    gamma_alloc_state true (ao_state o) nw_bmem07_chs_after.
Proof.
  destruct (BuiltinsMalloc.builtin_realloc_sound_dyn true AM_Imprecise 0
              (LocationsSpec.ab_inject 1 ii_zero)
              (ab_inject_ival (ival_in_singleton 2))
              nw_bmem07_st nw_bmem07_chs 1 1 2
              nw_bmem07_st_wf
              (LocationsSpec.ab_inject_wf 1 ii_zero ltac:(lia) ii_zero_wf)
              nw_bmem07_chs_gamma
              (proj2 (LocationsSpec.ab_inject_iff 1 ii_zero 1 0)
                 (conj eq_refl (proj2 (ii_zero_gamma 0) eq_refl)))
              eq_refl
              ltac:(simpl; lia)
              (proj2 (ab_inject_ival_iff (ival_in_singleton 2) base_null 2)
                 (conj eq_refl (proj2 (gamma_ival_in_singleton 2 2) eq_refl))))
    as (o & b_new & Hin & Hret & Hsound).
  assert (Hbnew : b_new = 2).
  { destruct Hret as [ret [Eret Hgr]].
    unfold BuiltinsMalloc.builtin_realloc, nw_bmem07_st, nw_bmem07_he in Hin.
    simpl in Hin. destruct Hin as [Eo | []]. subst o.
    simpl in Eret. inversion Eret; subst ret.
    destruct Hgr as [iv [Eiv _]]. cbn [am_find] in Eiv.
    destruct (Z.eqb_spec 2 b_new) as [<- | Hne]; [reflexivity | destruct (b_new <? 2); discriminate]. }
  subst b_new.
  exists o, 2. split; [exact Hin | split; [exact Hret |]].
  apply Hsound.
  unfold BuiltinsMalloc.chs_realloc, nw_bmem07_chs, nw_bmem07_chs_after.
  cbn [chs_cstate cs_live cs_mem chs_dyn].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [reflexivity |].
  split; [intros _; split; reflexivity |].
  intros b Hne1 Hne2.
  replace (Z.eqb b 1) with false by (symmetry; apply Z.eqb_neq; exact Hne1).
  replace (Z.eqb b 2) with false by (symmetry; apply Z.eqb_neq; exact Hne2).
  split; [reflexivity | split; [reflexivity | intro; discriminate]].
Qed.

(** ========================================================================= *)
(** 8. BMEM-08 (#56): calloc/reallocarray off-by-one max_byte_size (SIZE_MAX+1)*)
(**    Upstream: builtins_malloc.ml:502-503                                   *)
(** ========================================================================= *)

(** Faithful model of upstream [zero_to_max_bytes] / [alloc_size_ok]: uses
    [SIZE_MAX + 1] ([Bit_utils.max_byte_size ()]) instead of [SIZE_MAX]
    ([Bit_utils.max_byte_address ()]). *)
Definition buggy_alloc_size_ok (size_max : Z) (intended_size : addr_bytes)
  : freeable_truth :=
  BuiltinsMalloc.alloc_size_ok (size_max + 1) intended_size.

Definition nw_size_max_64 : Z := Z.pow 2 64 - 1.
Definition nw_half_plus_1 : Z := Z.pow 2 63.
Definition nw_overflow_prod : addr_bytes :=
  BuiltinsMalloc.ab_mul_nonneg
    (ab_inject_ival (ival_in_singleton nw_half_plus_1))
    (ab_inject_ival (ival_in_singleton 2)).

Definition nw_bmem08_he : heap_env :=
  mk_heap_env nw_heap_base [] 1 None None None nw_size_max_64 0 false (fun _ => 1).

Definition nw_bmem08_st : alloc_state := mk_alloc_state nw_bmem08_he (MMap []).

Theorem refute_buggy_calloc_reallocarray_off_by_one_max_bytes :
  nw_half_plus_1 * 2 > nw_size_max_64 /\
  buggy_alloc_size_ok nw_size_max_64 nw_overflow_prod = FT_True.
Proof.
  split; vm_compute; reflexivity.
Qed.

Theorem fixed_calloc_reallocarray_off_by_one_max_bytes_satisfies_spec :
  BuiltinsMalloc.alloc_size_ok nw_size_max_64 nw_overflow_prod = FT_False /\
  abr_alarm (BuiltinsMalloc.builtin_calloc AM_Fresh 0
               (ab_inject_ival (ival_in_singleton nw_half_plus_1))
               (ab_inject_ival (ival_in_singleton 2))
               nw_bmem08_st) = true /\
  abr_outcomes (BuiltinsMalloc.builtin_calloc AM_Fresh 0
                  (ab_inject_ival (ival_in_singleton nw_half_plus_1))
                  (ab_inject_ival (ival_in_singleton 2))
                  nw_bmem08_st) =
    [mk_alloc_outcome (Some ab_singleton_zero) nw_bmem08_st] /\
  abr_alarm (BuiltinsMalloc.builtin_reallocarray true AM_Fresh 0
               ab_singleton_zero
               (ab_inject_ival (ival_in_singleton nw_half_plus_1))
               (ab_inject_ival (ival_in_singleton 2))
               nw_bmem08_st) = true /\
  abr_outcomes (BuiltinsMalloc.builtin_reallocarray true AM_Fresh 0
                  ab_singleton_zero
                  (ab_inject_ival (ival_in_singleton nw_half_plus_1))
                  (ab_inject_ival (ival_in_singleton 2))
                  nw_bmem08_st) =
    [mk_alloc_outcome (Some ab_singleton_zero) nw_bmem08_st].
Proof.
  repeat split; vm_compute; reflexivity.
Qed.
