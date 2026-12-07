(** * NegativeWitnesses: live Frama-C 34.0~beta defect refutations and design traps.

    Every live Frama-C 34.0~beta Eva defect confirmed in [../diff/diff_report.json]
    has a matching [WITNESS] line below, a [refute_buggy_*] counterexample
    theorem refuting Frama-C's defective implementation, and a [fixed_*] theorem
    proving [InitScoping_core] handles the exact witness soundly.

    WITNESS bug_union_volatile_init diff=bug_union_volatile_init
    WITNESS bug_lib_entry_union_const_overwrite diff=bug_lib_entry_union_const_overwrite
    WITNESS bug_lib_entry_fc_mutable_strinit_crash diff=bug_lib_entry_fc_mutable_strinit_crash
    WITNESS bug_cvalue_init_float_ignores_special_float diff=bug_cvalue_init_float_ignores_special_float
    WITNESS bug_recursion_clob_base_rename diff=bug_recursion_clob_base_rename
    WITNESS bug_memset_drops_clobbered_locals diff=bug_memset_drops_clobbered_locals

    Design traps (machine-checked counterexamples documenting why
    [InitScoping_core] is structured the way it is):

    - [trap_union_padding]: initializing only a 1-byte active member of a
      4-byte union leaves trailing bytes 1..3 uninitialized under [PadUninit]
      and zeroed under [PadInit], so union trailing padding must be tracked
      explicitly.
    - [trap_const_volatile_fold]: folding a [const volatile] global initialized
      to [5] to constant [5] is unsound because volatile reads can observe any
      byte value (e.g. [42]).
    - [trap_weak_write_clob_miss]: omitting a weak-write target from [st_clob]
      leaves a dangling pointer unmarked after [top_addresses_of_locals].
    - [trap_recursive_frame_aliasing]: conflating outer and inner recursive
      frames into one [base_id] would mark a live outer pointer as escaping on
      inner frame exit.
    - [trap_be_le_byte_order]: byte 0 of [0x12345678] is [0x78] on Little-Endian
      versus [0x12] on Big-Endian, refuting endianness-agnostic initialization. *)

From Stdlib Require Import ZArith List Bool Lia.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat.
From FvalVerified Require FvalSpec.
From OffsetmapVerified Require Import VOrUninit.
From CvalueVerified Require CvalTypes CvalOffsetmapBridge.
From ModelVerified Require Import ModelTypes.
From InitScopingVerified Require Import
  InitScopingTypes GlobalInit LibEntryInit LocalsScoping InitScopingApi.

Import ListNotations.
Local Open Scope Z_scope.

(** ========================================================================= *)
(** Defect 1 (#62): [bug_union_volatile_init]                                 *)
(** Upstream: [plugins/eva/src/engine/initialization.ml:206-210]                *)
(** [Cil.makeZeroInit] only visits a union's first member, missing [volatile] *)
(** members in non-first positions (e.g. [union U { char c; volatile int i; }]).*)
(** ========================================================================= *)

Definition w_union_vol_ty : c_type :=
  CTUnion 4 (CMCons 1 (CTScalar 1 true)
            (CMCons 2 (CTQual false true (CTScalar 4 true)) CMNil)).

Definition w_union_vol_gd : glob_decl :=
  mk_glob_decl 1 4 w_union_vol_ty false false false false None false.

(** Buggy Frama-C model: only inspects the first union member for [volatile],
    zero-initializing the whole union when the first member is non-volatile. *)
Definition buggy_union_volatile_init_byte (gd : glob_decl) : abs_cell :=
  let first_vol :=
    match gd_type gd with
    | CTUnion _ (CMCons _ m1 _) => c_type_is_volatile m1
    | t => c_type_is_volatile t
    end in
  if gd_volatile gd || first_vol then cell_top_byte else cell_zero.

Theorem refute_buggy_union_volatile_init : forall live,
  ~ gamma_cell live (buggy_union_volatile_init_byte w_union_vol_gd) (CBVal 42).
Proof.
  intros live [_ Hg]. unfold buggy_union_volatile_init_byte, w_union_vol_gd, w_union_vol_ty in Hg.
  simpl in Hg. destruct Hg as [H | H]; [lia | contradiction].
Qed.

Theorem fixed_union_volatile_init : forall live q n,
  0 <= q < 4 -> 0 <= n < 256 ->
  gamma_cell live (block_raw_byte (init_global_block default_init_cfg w_union_vol_gd) q) (CBVal n).
Proof.
  intros live q n Hq Hn.
  pose proof (union_volatile_nonfirst_member_sound default_init_cfg w_union_vol_gd
                4 (CTScalar 1 true) (CTScalar 4 true) q n live
                eq_refl eq_refl ltac:(unfold wf_glob_decl, w_union_vol_gd; simpl; repeat split; try lia; exact I)
                ltac:(simpl; lia) ltac:(simpl; lia) Hn) as [_ Hg].
  exact Hg.
Qed.

(** ========================================================================= *)
(** Defect 2 (#63): [bug_lib_entry_union_const_overwrite]                     *)
(** Upstream: [plugins/eva/src/engine/initialization.ml:296-308]                *)
(** Under [-lib-entry], Frama-C replays [apply_cil_const_initializer] on a    *)
(** non-[const] union [union U { const int a; int b; } u = { 42 };], pinning  *)
(** overlapping mutable member [u.b] to [42] even though [u.b = 99] is legal. *)
(** ========================================================================= *)

Definition w_union_const_ty : c_type :=
  CTUnion 4 (CMCons 1 (CTQual true false (CTScalar 4 true))
            (CMCons 2 (CTScalar 4 true) CMNil)).

Definition w_union_const_gd : glob_decl :=
  mk_glob_decl 1 4 w_union_const_ty false false false false (Some (CIInt 4 42)) true.

(** Buggy Frama-C model: overwrites the union with the [const] member's byte
    value [42] during [-lib-entry] initialization. *)
Definition buggy_lib_entry_union_const_byte : abs_cell := cell_byte 42.

Theorem refute_buggy_lib_entry_union_const_overwrite : forall live,
  ~ gamma_cell live buggy_lib_entry_union_const_byte (CBVal 99).
Proof.
  intros live [_ Hg]. unfold buggy_lib_entry_union_const_byte, cell_byte in Hg; simpl in Hg.
  destruct Hg as [H | H]; [cbv in H; discriminate | contradiction].
Qed.

Theorem fixed_lib_entry_union_const_overwrite : forall live q n,
  0 <= q < 4 -> 0 <= n < 256 ->
  gamma_cell live
    (state_read_byte (lib_entry_init_global default_init_cfg w_union_const_gd empty_init_state) 1 q)
    (CBVal n).
Proof.
  intros live q n Hq Hn.
  exact (proj2 (lib_entry_union_const_member_sound default_init_cfg 1 4 (Some (CIInt 4 42)) q n live
                  ltac:(lia) ltac:(lia) Hq Hn)).
Qed.

(** ========================================================================= *)
(** Defect 3 (#64): [bug_lib_entry_fc_mutable_strinit_crash]                  *)
(** Upstream: [plugins/eva/src/engine/initialization.ml:301-305]                *)
(** [const __attribute__((fc_mutable)) char s[4] = "abc";] has                *)
(** [is_fully_const = false] yet [is_const = true] and [Some (StrInit _)],    *)
(** triggering [Self.fatal] (exit code 4).                                    *)
(** ========================================================================= *)

Definition w_fc_mutable_gd : glob_decl :=
  mk_glob_decl 1 4 (CTArray (CTScalar 1 true) 4)
    true false false true (Some (CIString [97; 98; 99; 0] 4)) true.

(** Buggy Frama-C model: aborts ([None]) whenever [gd_readonly && gd_fc_mutable]
    meets a [CIString] initializer under [-lib-entry]. *)
Definition buggy_lib_entry_fc_mutable_strinit (gd : glob_decl) : option init_state :=
  if negb (is_fully_const gd) && gd_readonly gd then
    match gd_init gd with
    | Some (CIString _ _) => None
    | _ => Some empty_init_state
    end
  else Some empty_init_state.

Theorem refute_buggy_lib_entry_fc_mutable_strinit_crash :
  buggy_lib_entry_fc_mutable_strinit w_fc_mutable_gd = None.
Proof. reflexivity. Qed.

Theorem fixed_lib_entry_fc_mutable_strinit_crash : forall live q n,
  0 <= q < 4 -> 0 <= n < 256 ->
  let st := lib_entry_init_global default_init_cfg w_fc_mutable_gd empty_init_state in
  st_bottom st = false /\
  api_block_is_live st 1 = true /\
  api_block_is_readonly st 1 = false /\
  gamma_cell live (state_read_byte st 1 q) (CBVal n).
Proof.
  intros live q n Hq Hn. cbv zeta. unfold w_fc_mutable_gd.
  pose proof (lib_entry_fc_mutable_strinit_sound default_init_cfg 1 4 [97; 98; 99; 0] q n live
                ltac:(lia) ltac:(lia) Hq Hn) as (Hbot & [bm [Hfind [Hro Hlive]]] & Hgam).
  cbv zeta in Hbot, Hfind, Hgam.
  split; [exact Hbot | split; [unfold api_block_is_live; rewrite Hfind; exact Hlive |
  split; [unfold api_block_is_readonly; rewrite Hfind; exact Hro | exact Hgam]]].
Qed.

(** ========================================================================= *)
(** Defect 4 (#65): [bug_cvalue_init_float_ignores_special_float]             *)
(** Upstream: [plugins/eva/src/domains/cvalue/cvalue_init.ml:108-112]         *)
(** Hardcodes [Fval.top_finite], ignoring [-warn-special-float none|nan] so   *)
(** [NaN] and [+/-Inf] are unsoundly excluded from [-lib-entry] floats and    *)
(** [main] float formals.                                                     *)
(** ========================================================================= *)

Definition buggy_cvalue_init_float64 (_sf : special_float_mode) : FvalSpec.fval 53 1024 :=
  FvalSpec.top_finite 53 1024 init_f64_prec init_f64_emax.

Theorem refute_buggy_cvalue_init_float_ignores_special_float :
  ~ FvalSpec.gamma (buggy_cvalue_init_float64 SFAll) (flt_nan 53 1024) /\
  ~ FvalSpec.gamma (buggy_cvalue_init_float64 SFNoNan) (flt_pos_inf 53 1024).
Proof.
  split.
  - unfold buggy_cvalue_init_float64, FvalSpec.top_finite, FvalSpec.gamma, flt_nan, flt_is_nan; simpl.
    discriminate.
  - unfold buggy_cvalue_init_float64, FvalSpec.top_finite, FvalSpec.gamma, flt_pos_inf,
      flt_is_nan, flt_le, flt_total_compare; simpl.
    intros [_ [_ [_ Hgt]]]. exact (Hgt eq_refl).
Qed.

Theorem fixed_cvalue_init_float_ignores_special_float :
  FvalSpec.gamma (lib_entry_fval64 SFAll) (flt_nan 53 1024) /\
  FvalSpec.gamma (lib_entry_fval64 SFAll) (flt_pos_inf 53 1024) /\
  FvalSpec.gamma (lib_entry_fval64 SFNoNan) (flt_pos_inf 53 1024) /\
  FvalSpec.gamma (lib_entry_fval64 SFNoNan) (flt_neg_inf 53 1024).
Proof.
  split; [apply lib_entry_fval64_all_sound |
  split; [apply lib_entry_fval64_all_sound |
  split; [apply (lib_entry_fval64_nonan_inf_sound false) |
          apply (lib_entry_fval64_nonan_inf_sound true)]]].
Qed.

(** ========================================================================= *)
(** Defect 5 (#66): [bug_recursion_clob_base_rename]                          *)
(** Upstream: [plugins/eva/src/domains/cvalue/cvalue_domain.ml:179-196]       *)
(** On recursive return, Frama-C merges un-reverted [post_clob] (containing   *)
(** [\copy<p>[1]] instead of [p]) into caller [clob], and runs [replace_base] *)
(** before [substitute], leaving [p] missing from caller [clob] (or pointing  *)
(** to stale [&\copy<x>[1]]).                                                 *)
(** ========================================================================= *)

(** Buggy Frama-C model: merges raw [post_clob] without reverting copy bases. *)
Definition buggy_finalize_recursive_clob (caller_clob post_clob : base_set) : base_set :=
  bs_union caller_clob post_clob.

Theorem refute_buggy_recursion_clob_base_rename :
  (* orig_x = 1, copy_x = 3, orig_p = 2, copy_p = 4 *)
  ~ CvalTypes.base_set_mem 2 (buggy_finalize_recursive_clob bs_empty (bs_singleton 4)).
Proof.
  unfold buggy_finalize_recursive_clob, bs_empty, bs_singleton; simpl.
  intros [H | H]; [lia | contradiction].
Qed.

Theorem fixed_recursion_clob_base_rename :
  let subst := [(1, 3); (2, 4)] in
  let bm_p := block_fill_cells 0 8 (cell_ptr 3 0)
                (mk_block_mem 8 cell_uninit [] false false (BKLocal 1) true) in
  let st_post := mk_init_state 5 (ModelTypes.am_add 4 bm_p []) [] (bs_singleton 4) false in
  let st_ret := finalize_recursive_call subst bs_empty st_post in
  CvalTypes.base_set_mem 2 (st_clob st_ret) /\
  state_read_raw st_ret 2 0 = cell_ptr 1 0.
Proof.
  apply (finalize_recursive_call_reverts_clob_and_ptr 1 3 2 4 8 0); lia.
Qed.

(** ========================================================================= *)
(** Defect 6 (#67): [bug_memset_drops_clobbered_locals]                       *)
(** Upstream: [plugins/eva/src/domains/cvalue/builtins_memory.ml:572]         *)
(** [frama_c_memset] hardcodes [c_clobbered = Base.SetLattice.bottom], so     *)
(** writing [(int)(uintptr_t)&x] (garbled mix of [&x]) into [global_buf] does *)
(** not add [global_buf] to [st_clob] and [leave_scope] misses [ESCAPINGADDR].*)
(** ========================================================================= *)

Definition buggy_memset_bytes (b_dst : base_id) (ofs sz : Z) (fill_cell : abs_cell)
  (st : init_state) : init_state :=
  match state_find_block b_dst st with
  | Some bm =>
      mk_init_state (st_next_base st)
        (ModelTypes.am_add b_dst (block_fill_cells ofs sz fill_cell bm) (st_blocks st))
        (st_frames st) (st_clob st) false (* BUG: drops clobbered_set update! *)
  | None => st
  end.

Theorem refute_buggy_memset_drops_clobbered_locals :
  let gd := mk_glob_decl 1 8 (CTArray (CTScalar 1 false) 8) false false false false None false in
  let st0 := init_global default_init_cfg gd empty_init_state in
  let '(locs, st1) := enter_block_scope default_init_cfg [4] st0 in
  let st2 := buggy_memset_bytes 1 0 8 (cell_garbled (bs_singleton 2)) st1 in
  let st3 := leave_block_scope st2 in
  v_esc (CvalOffsetmapBridge.cvou_flags (state_read_raw st3 1 0)) = false.
Proof. reflexivity. Qed.

Theorem fixed_memset_drops_clobbered_locals :
  let gd := mk_glob_decl 1 8 (CTArray (CTScalar 1 false) 8) false false false false None false in
  let st0 := init_global default_init_cfg gd empty_init_state in
  let '(locs, st1) := enter_block_scope default_init_cfg [4] st0 in
  let st2 := memset_bytes (bs_singleton 1) 0 8 (cell_garbled (bs_singleton 2)) true st1 in
  let st3 := leave_block_scope st2 in
  v_esc (CvalOffsetmapBridge.cvou_flags (state_read_raw st3 1 0)) = true.
Proof.
  pose proof (memset_garbled_local_marks_escaping default_init_cfg 1 8 4 0
                ltac:(lia) ltac:(lia) ltac:(lia)) as H.
  exact H.
Qed.

(** ========================================================================= *)
(** Design traps (documented in module header)                                *)
(** ========================================================================= *)

Theorem trap_union_padding :
  let cfg_uninit := mk_init_cfg true 8 2 2 false true PadUninit SFFinite false in
  let gd := mk_glob_decl 1 4 (CTUnion 4 (CMCons 1 (CTScalar 1 true) (CMCons 2 (CTScalar 4 true) CMNil)))
              false false false false (Some (CIUnion 4 1 (CIInt 1 7) false)) true in
  block_raw_byte (init_global_block cfg_uninit gd) 2 = cell_uninit /\
  block_raw_byte (init_global_block default_init_cfg gd) 2 = cell_zero.
Proof. split; reflexivity. Qed.

Theorem trap_const_volatile_fold : forall live,
  let gd := mk_glob_decl 1 4 (CTQual true true (CTScalar 4 true))
              true true false false (Some (CIInt 4 5)) true in
  ~ gamma_cell live (cell_byte 5) (CBVal 42) /\
  gamma_cell live (block_read_byte (init_global_block default_init_cfg gd) 0) (CBVal 42).
Proof.
  intro live. split.
  - intros [_ Hg]. simpl in Hg. destruct Hg as [H | H]; [cbv in H; discriminate | contradiction].
  - exact (proj2 (volatile_global_read_sound default_init_cfg
                    (mk_glob_decl 1 4 (CTQual true true (CTScalar 4 true))
                       true true false false (Some (CIInt 4 5)) true)
                    0 42 live (or_introl eq_refl) ltac:(lia))).
Qed.

Theorem trap_weak_write_clob_miss :
  (* Weak write to {1, 3} with pointer to local 2 MUST add both 1 and 3 to st_clob;
     if 3 is omitted, top_addresses_of_locals [2] leaves 3 non-escaping. *)
  let bm_g := mk_block_mem 8 cell_zero [] false false BKGlobal true in
  let bm_l := mk_block_mem 4 cell_uninit [] false false (BKLocal 0) true in
  let st_bad := mk_init_state 4
                  (ModelTypes.am_add 1 (block_write_byte_weak 0 (cell_ptr 2 0) bm_g)
                  (ModelTypes.am_add 2 bm_l
                  (ModelTypes.am_add 3 (block_write_byte_weak 0 (cell_ptr 2 0) bm_g) [])))
                  [mk_call_frame 0 [] [[(2, 4)]]]
                  (bs_singleton 1) (* 3 missing! *)
                  false in
  v_esc (CvalOffsetmapBridge.cvou_flags
           (state_read_raw (top_addresses_of_locals [2] st_bad) 3 0)) = false.
Proof. reflexivity. Qed.

Theorem trap_recursive_frame_aliasing :
  (* Distinct base IDs for outer (2) vs inner (3) recursive frames ensure
     exiting inner frame [3] keeps pointer to outer frame [2] non-escaping. *)
  let st_rec := mk_init_state 4
                  (ModelTypes.am_add 1 (block_write_byte_strong 0 (cell_ptr 2 0)
                    (mk_block_mem 8 cell_zero [] false false BKGlobal true))
                  (ModelTypes.am_add 2 (mk_block_mem 4 cell_uninit [] false false (BKLocal 0) true)
                  (ModelTypes.am_add 3 (mk_block_mem 4 cell_uninit [] false false (BKLocal 1) true) [])))
                  [mk_call_frame 1 [] [[(3, 4)]]; mk_call_frame 0 [] [[(2, 4)]]]
                  (bs_singleton 1) false in
  v_esc (CvalOffsetmapBridge.cvou_flags
           (state_read_raw (top_addresses_of_locals [3] st_rec) 1 0)) = false /\
  v_esc (CvalOffsetmapBridge.cvou_flags
           (state_read_raw (top_addresses_of_locals [2] st_rec) 1 0)) = true.
Proof. split; reflexivity. Qed.

Theorem trap_be_le_byte_order :
  nth 0 (encode_int_bytes true 4 305419896) 0 = 120 /\
  nth 0 (encode_int_bytes false 4 305419896) 0 = 18 /\
  encode_int_bytes true 4 305419896 <> encode_int_bytes false 4 305419896.
Proof.
  repeat split; try reflexivity.
  intro H. discriminate.
Qed.
