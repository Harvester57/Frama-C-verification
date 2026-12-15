(** Values for the positive-witness search of offsetmap-verified (alignment plan, Phase 5, step 3).

    The values are those the stage's differential harness builds,
    offsetmap-verified/diff/diff_probe.ml, and its C99 oracle
    offsetmap-verified/diff/c99_mem_oracle.c:
    - offsetmaps: [om_create_isotropic 64 vou_top] (the create_isotropic case (64, vtop),
      diff_probe.ml:2084), then the sample offsetmaps of diff_probe.ml:2088
      ([om_create_isotropic 32 vou_zero], [om_create 8 (vou_singleton 1) 8],
      [om_create_isotropic 16 vou_uninitialized], [om_empty]);
    - values: vtop, v0, vun, v1 of run_offsetmap_suite (diff_probe.ml:2050-2054) and
      [vou_bottom] (diff_probe.ml:2084); flags: the four flag pairs of canonical_vous
      (diff_probe.ml:1713-1716);
    - validities: VKnown (0, 63), VKnown (0, 7), VUnknown (0, 15, 63), VVariable (true, -1, 63),
      VInvalid of run_tr_offset_suite (diff_probe.ml:1639-1652); VKnown (0, 63) is also the
      validity om_of_bytes gives an 8-byte buffer (diff_probe.ml:2447);
    - offsets: the singleton offset [IRange (Some 0) (Some 0) 0 1] (om_paste_slice,
      diff_probe.ml:1296; byte 0 of om_of_bytes, diff_probe.ml:2452); IRange (Some 0) (Some 64) 0 4
      (diff_probe.ml:1315); the singleton 4 (diff_probe.ml:1376); IBot (rand_ival, diff_probe.ml:1447);
    - interval sets: canonical_itvs (diff_probe.ml:1433-1445);
    - bit memories and words: the all-zero base memory (base_mem, diff_probe.ml:2271) and the
      all-uninitialized and all-escaping words built from the bit cases of mk_conc_mem_and_om
      (diff_probe.ml:2014-2015, 2025-2026);
    - bit offsets and sizes: 0 and 8 (om_of_bytes writes byte i at bit offset 8 * i with width 8,
      diff_probe.ml:2452-2453), 64 (sz_bits, diff_probe.ml:2174), 1 and 7;
    - functions: [vou_topify] (diff_probe.ml:1835) and [vou_remove_indeterminateness], the function
      the harness maps over offsetmaps (diff_probe.ml:2143); [vou_join] and [vou_widen] as merge
      functions (diff_probe.ml:1948, 1976; the bridge passes [fun _ a b => vou_join a b],
      OffsetmapCompCertBridge.v:1431);
    - CompCert memories: a 16-byte block (the oracle's buffer, c99_mem_oracle.c:272-273) whose
      bytes 0..7 hold 0 (the zero fill, c99_mem_oracle.c:215, written as one 64-bit store of the
      first u_edges value 0, c99_mem_oracle.c:238, at the aligned store offset 0,
      c99_mem_oracle.c:291); then that memory after a store of 0 at offset 0 with each integer
      chunk, and after a storebytes of the same 8 bytes.
    Where the harness has no value of a type, the values are the simplest the stage's own sources
    build, each cited: [ival_in_ext], [cval], [v_ops], [v_sem], span lists, CompCert values,
    quantities, block contents maps and byte lists.

    The file has three parts. Part A is data only. Part B registers lemmas of the stage. Part C
    proves lemmas of this file, each followed by its own hint line; the lemmas over CompCert
    memories come last, so that one that does not compile can be deleted with its hint line
    without touching the rest. *)

From Stdlib Require Import ZArith List Bool Lia.
From compcert.lib Require Import Maps Integers.
From compcert.common Require Import AST Values Memdata Memory.
From OffsetmapVerified Require Import
  BitVal IntIntervals TrOffset VOrUninit VOrUninitFlags IntIntervalsExt
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice
  OffsetmapParam OffsetmapParamOps OffsetmapParamInst OffsetmapCompCertBridge.
From SpecGrid Require Import SpecSat.
Import ListNotations.
Open Scope Z_scope.

(** * Part A: values *)

(** Bit offsets and sizes: 0 first (offsets), then 8 (one byte, the first size every
    [0 < size] premise accepts), 1, 64 (the size of the first offsetmap) and 7. *)
#[export] Instance om_pool_Z : Pool Z | 5 := {| pool := [0; 8; 1; 64; 7] |}.

(** The type the parametric node algebra is instantiated with (OffsetmapParamInst.v:17, 282). *)
#[export] Instance om_pool_type : Pool Type | 5 := {| pool := [(v_or_uninit : Type)] |}.

(** Concrete bits (the cbit cases of mk_conc_mem_and_om, diff_probe.ml:2010-2016). *)
#[export] Instance om_pool_cbit : Pool cbit :=
  {| pool := [CB_bit false; CB_bit true; CB_uninit; CB_esc] |}.

(** Bit memories and words, one list for the three convertible types [BitVal.mem], [cword] and
    [Z -> cbit] (BitVal.v:41-42): all-zero (base_mem, diff_probe.ml:2271; [cword_zero],
    BitVal.v:247), all-uninitialized and all-escaping (the bit cases of diff_probe.ml:2014-2015,
    as whole words at diff_probe.ml:2025-2026). *)
Definition om_pool_words : list cword :=
  [cword_zero; (fun _ : Z => CB_uninit); (fun _ : Z => CB_esc)].
#[export] Instance om_pool_bitmem : Pool BitVal.mem := {| pool := om_pool_words |}.
#[export] Instance om_pool_cword : Pool cword := {| pool := om_pool_words |}.
#[export] Instance om_pool_bitfun : Pool (Z -> cbit) := {| pool := om_pool_words |}.

(** Bit masks of [gamma_v_masked] (VOrUninit.v:623): the harness has none; the two constant masks. *)
#[export] Instance om_pool_mask : Pool (Z -> bool) | 5 :=
  {| pool := [(fun _ : Z => false); (fun _ : Z => true)] |}.

(** Offsets: singleton 0 (diff_probe.ml:1296, 2452), [IRange (Some 0) (Some 64) 0 4]
    (diff_probe.ml:1315), singleton 4 (diff_probe.ml:1376), IBot (diff_probe.ml:1447). *)
#[export] Instance om_pool_ival : Pool ival_in :=
  {| pool := [IRange (Some 0) (Some 0) 0 1; IRange (Some 0) (Some 64) 0 4;
              IRange (Some 4) (Some 4) 0 1; IBot] |}.

(** Extended offsets: the harness has none; the singleton 0 as an interval, as a set, and bottom
    (IntIntervalsExt.v:17-20). *)
#[export] Instance om_pool_ival_ext : Pool ival_in_ext :=
  {| pool := [IExtItv (Some 0) (Some 0) 0 1; IExtSet [0; 8]; IExtBot] |}.

(** Interval sets of canonical_itvs (diff_probe.ml:1433-1445). *)
#[export] Instance om_pool_itvs : Pool int_intervals :=
  {| pool := [IItvTop; IItvBot; IItvList [(0, 7)]; IItvList [(0, 3); (6, 9)]] |}.

(** Validities of run_tr_offset_suite (diff_probe.ml:1645, 1643, 1648, 1651, 1640). *)
#[export] Instance om_pool_validity : Pool base_validity :=
  {| pool := [VKnown 0 63; VKnown 0 7; VUnknown 0 15 63; VVariable true (-1) 63; VInvalid] |}.

(** Flags of canonical_vous (diff_probe.ml:1713-1716). *)
#[export] Instance om_pool_flags : Pool v_flags :=
  {| pool := [mk_v_flags true false; mk_v_flags false true; mk_v_flags false false;
              mk_v_flags true true] |}.

(** Values: vtop, v0, vun, v1 (diff_probe.ml:2050-2054), vou_bottom (diff_probe.ml:2084). *)
#[export] Instance om_pool_vou : Pool v_or_uninit :=
  {| pool := [vou_top; vou_zero; vou_uninitialized; vou_singleton 1; vou_bottom] |}.

(** Value-level concrete values: the harness has none; the three constructors (VOrUninit.v:133). *)
#[export] Instance om_pool_cval : Pool cval := {| pool := [CV_int 0; CV_uninit; CV_esc] |}.

(** Offsetmaps: diff_probe.ml:2084 (64, vtop), then sample_oms of diff_probe.ml:2088. *)
#[export] Instance om_pool_om : Pool offsetmap :=
  {| pool := [om_create_isotropic 64 vou_top; om_create_isotropic 32 vou_zero;
              om_create 8 (vou_singleton 1) 8; om_create_isotropic 16 vou_uninitialized;
              om_empty] |}.

(** Functions on values: [vou_topify] (diff_probe.ml:1835), [vou_remove_indeterminateness]
    (diff_probe.ml:2143). *)
#[export] Instance om_pool_vou_map : Pool (v_or_uninit -> v_or_uninit) :=
  {| pool := [vou_topify; vou_remove_indeterminateness] |}.

(** Merge functions: join (diff_probe.ml:1948; OffsetmapCompCertBridge.v:1431) and widen
    (diff_probe.ml:1976; OffsetmapCompCertBridge.v:1452). *)
#[export] Instance om_pool_merge : Pool (Z -> v_or_uninit -> v_or_uninit -> v_or_uninit) :=
  {| pool := [(fun _ a b => vou_join a b); (fun _ a b => vou_widen a b)] |}.

(** The stage's own operations and semantics over [v_or_uninit] (OffsetmapParamInst.v:17, 282). *)
#[export] Instance om_pool_vops : Pool (v_ops v_or_uninit) := {| pool := [vou_v_ops] |}.
#[export] Instance om_pool_vsem : Pool (v_sem v_or_uninit) := {| pool := [vou_v_sem_canon] |}.

(** Span lists of [om_find_slice_fold] (OffsetmapParam.v:1113-1134): the harness has none; one
    node covering bits 0..7 with the value vtop, and the empty list. *)
#[export] Instance om_pool_spans : Pool (list (Z * Z * Z * Z * v_or_uninit)) :=
  {| pool := [[(0, 7, 0, 8, vou_top)]; []] |}.

(** CompCert values, as the C99 oracle stores them: 0 first (u_edges, c99_mem_oracle.c:238-242). *)
#[export] Instance om_pool_chunk : Pool memory_chunk | 5 :=
  {| pool := [Mint64; Mint8unsigned; Mbool; Mint16unsigned; Mint32] |}.
#[export] Instance om_pool_int : Pool Int.int | 5 :=
  {| pool := [Int.repr 0; Int.repr 1; Int.repr 255] |}.
#[export] Instance om_pool_int64 : Pool Int64.int | 5 :=
  {| pool := [Int64.repr 0; Int64.repr 1] |}.
#[export] Instance om_pool_val : Pool val | 5 := {| pool := [Vint (Int.repr 0); Vundef] |}.
#[export] Instance om_pool_quantity : Pool quantity | 5 := {| pool := [Q32; Q64] |}.
#[export] Instance om_pool_byte_list : Pool (list Byte.int) | 5 :=
  {| pool := [[Byte.repr 0]; []] |}.

(** Block contents maps: the harness builds none (it never uses CompCert memories); an
    undefined byte at 0 and a pointer fragment at 1, the zero-filled buffer of the oracle
    (c99_mem_oracle.c:215), and a fresh block ([Mem.alloc], OffsetmapCompCertBridge.v:593-598). *)
Definition om_pool_c_mixed : ZMap.t memval :=
  ZMap.set 1 (Fragment Vundef Q32 0%nat) (ZMap.init Undef).
#[export] Instance om_pool_contents : Pool (ZMap.t memval) | 5 :=
  {| pool := [om_pool_c_mixed; ZMap.init (Byte (Byte.repr 0)); ZMap.init Undef] |}.

(** CompCert memories. The oracle's 16-byte buffer (c99_mem_oracle.c:272-273) allocated twice:
    [om_pool_M1] holds block 1, [om_pool_M2] blocks 1 and 2 (a second block, so that a store
    into another block than the one a statement observes is possible). [om_pool_Z8]: bytes 0..7
    of block 1 set to 0 by a 64-bit store of 0 at offset 0; block 2 stays undefined. The others:
    a store of 0 at offset 0 of [om_pool_Z8] with each integer chunk into block 1, a store of an
    8-bit 0 into block 2, and a storebytes of the same 8 bytes into block 1. A store that the
    lemmas of Part C do not prove possible leaves the memory unchanged. *)
Definition om_pool_M1 : Mem.mem := fst (Mem.alloc Mem.empty 0 16).
Definition om_pool_M2 : Mem.mem := fst (Mem.alloc om_pool_M1 0 16).

Definition om_pool_store (chunk : memory_chunk) (m : Mem.mem) (b : Values.block) (v : val)
  : Mem.mem :=
  match Mem.store chunk m b 0 v with Some m' => m' | None => m end.

Definition om_pool_Z8 : Mem.mem :=
  om_pool_store Mint64 om_pool_M2 1%positive (Vlong (Int64.repr 0)).
Definition om_pool_S_u8 : Mem.mem :=
  om_pool_store Mint8unsigned om_pool_Z8 1%positive (Vint (Int.repr 0)).
Definition om_pool_S_bool : Mem.mem :=
  om_pool_store Mbool om_pool_Z8 1%positive (Vint (Int.repr 0)).
Definition om_pool_S_u16 : Mem.mem :=
  om_pool_store Mint16unsigned om_pool_Z8 1%positive (Vint (Int.repr 0)).
Definition om_pool_S_i32 : Mem.mem :=
  om_pool_store Mint32 om_pool_Z8 1%positive (Vint (Int.repr 0)).
Definition om_pool_S_i64 : Mem.mem :=
  om_pool_store Mint64 om_pool_Z8 1%positive (Vlong (Int64.repr 0)).
Definition om_pool_S2_u8 : Mem.mem :=
  om_pool_store Mint8unsigned om_pool_Z8 2%positive (Vint (Int.repr 0)).

(** The 8 bytes of a 64-bit 0, as [Mem.loadbytes] reads them back from [om_pool_Z8], and 8
    undefined bytes, as [Mem.loadbytes] reads them back from block 2 of [om_pool_Z8]. *)
Definition om_pool_bytes8 : list memval := encode_val Mint64 (Vlong (Int64.repr 0)).
Definition om_pool_undef8 : list memval := repeat Undef 8%nat.

Definition om_pool_SB : Mem.mem :=
  match Mem.storebytes om_pool_Z8 1%positive 0 om_pool_bytes8 with
  | Some m => m
  | None => om_pool_Z8
  end.

Definition om_pool_SB_u8 : Mem.mem :=
  match Mem.storebytes om_pool_Z8 1%positive 0 om_pool_undef8 with
  | Some m => m
  | None => om_pool_Z8
  end.

#[export] Instance om_pool_memvals : Pool (list memval) | 5 :=
  {| pool := [om_pool_bytes8; om_pool_undef8; []] |}.

(** One list for [Mem.mem] and [Mem.mem'], in the same order. *)
Definition om_pool_mems : list Mem.mem :=
  [om_pool_Z8; om_pool_S_u8; om_pool_S_bool; om_pool_S_u16; om_pool_S_i32; om_pool_S_i64;
   om_pool_SB; om_pool_SB_u8; om_pool_S2_u8].
#[export] Instance om_pool_cc_mem : Pool Mem.mem | 5 := {| pool := om_pool_mems |}.

(** [Mem.store], [Mem.storebytes], [Mem.loadbytes] and [Mem.mem_contents] do not reduce under
    [vm_compute] on memories built with [Mem.store] (see Part C): normalizing a premise that holds
    one leaves the memory's proofs in a stuck term, which the closing tactics then take apart
    without bound. Such a premise is closed by the lemmas of Part C, never by computation. *)
Ltac sat_computable t ::=
  lazymatch t with
  | context [Mem.store] => fail
  | context [Mem.storebytes] => fail
  | context [Mem.loadbytes] => fail
  | context [Mem.mem_contents] => fail
  | _ => idtac
  end.
#[export] Instance om_pool_cc_mem_prime : Pool Mem.mem' | 5 := {| pool := om_pool_mems |}.

(** * Part B: lemmas of the stage *)

#[export] Hint Resolve vou_top_wf vou_zero_wf vou_bottom_wf vou_uninitialized_wf
  vou_singleton_wf : specreview_sat.
#[export] Hint Resolve om_empty_wf om_create_wf om_create_isotropic_wf om_empty_sound
  : specreview_sat.
#[export] Hint Resolve vou_is_included_refl om_is_included_refl : specreview_sat.
#[export] Hint Resolve vou_topify_wf vou_topify_sound vou_remove_indeterminateness_wf
  : specreview_sat.
#[export] Hint Resolve vou_v_sem_canon_laws : specreview_sat.
#[export] Hint Constructors Forall : specreview_sat.

(** * Part C: lemmas of this file *)

(** ** Bits, words and offsetmaps *)

Lemma om_sat_gamma_bit_top : forall c, gamma_bit vou_top c.
Proof. intros c. destruct c; cbv; first [exact I | reflexivity]. Qed.
#[export] Hint Resolve om_sat_gamma_bit_top : specreview_sat.

Lemma om_sat_gamma_v_top : forall le w (cw : cword), gamma_v le w vou_top cw.
Proof.
  intros le w cw. unfold gamma_v, vou_top. cbn. intros k _.
  destruct (cw k); cbv; first [exact I | reflexivity].
Qed.
#[export] Hint Resolve om_sat_gamma_v_top : specreview_sat.

Lemma om_sat_gamma_v_conflated_top : forall le w (cw : cword), gamma_v_conflated le w vou_top cw.
Proof. intros le w cw. right. right. apply om_sat_gamma_v_top. Qed.
#[export] Hint Resolve om_sat_gamma_v_conflated_top : specreview_sat.

Lemma om_sat_gamma_v_masked_top_zero : forall le w (P : Z -> bool),
  gamma_v_masked le w P vou_top cword_zero.
Proof.
  intros le w P. unfold gamma_v_masked, vou_top, cword_zero. cbn.
  split; intros k _ _; cbv; first [exact I | reflexivity].
Qed.
#[export] Hint Resolve om_sat_gamma_v_masked_top_zero : specreview_sat.

Lemma om_sat_gamma_v_masked_conflated_top_zero : forall le w (P : Z -> bool),
  gamma_v_masked_conflated le w P vou_top cword_zero.
Proof.
  intros le w P. split.
  - intros k _ _. reflexivity.
  - right. right. apply om_sat_gamma_v_masked_top_zero.
Qed.
#[export] Hint Resolve om_sat_gamma_v_masked_conflated_top_zero : specreview_sat.

Lemma om_sat_cword_zero_all_bits : forall w, cword_all_bits w cword_zero.
Proof. intros w k _. exists false. reflexivity. Qed.
#[export] Hint Resolve om_sat_cword_zero_all_bits : specreview_sat.

Lemma om_sat_cword_zero_no_uninit : forall w, ~ cword_has_uninit w cword_zero.
Proof. intros w [k [_ H]]. cbv in H. discriminate H. Qed.
#[export] Hint Resolve om_sat_cword_zero_no_uninit : specreview_sat.

Lemma om_sat_cword_zero_no_esc : forall w, ~ cword_has_esc w cword_zero.
Proof. intros w [k [_ H]]. cbv in H. discriminate H. Qed.
#[export] Hint Resolve om_sat_cword_zero_no_esc : specreview_sat.

(** The first offsetmap holds of every memory. *)
Lemma om_sat_gamma_offsetmap_top : forall le (M : BitVal.mem),
  gamma_offsetmap le (om_create_isotropic 64 vou_top) M.
Proof.
  intros le M. apply om_create_isotropic_sound.
  - exact vou_top_wf.
  - lia.
  - intros p _. apply om_sat_gamma_bit_top.
Qed.
#[export] Hint Resolve om_sat_gamma_offsetmap_top : specreview_sat.

Lemma om_sat_gamma_offsetmap_zero32 : forall le,
  gamma_offsetmap le (om_create_isotropic 32 vou_zero) cword_zero.
Proof.
  intros le. apply om_create_isotropic_sound.
  - exact vou_zero_wf.
  - lia.
  - intros p _. cbv. reflexivity.
Qed.
#[export] Hint Resolve om_sat_gamma_offsetmap_zero32 : specreview_sat.

Lemma om_sat_gamma_offsetmap_uninit16 : forall le,
  gamma_offsetmap le (om_create_isotropic 16 vou_uninitialized) (fun _ : Z => CB_uninit).
Proof.
  intros le. apply om_create_isotropic_sound.
  - exact vou_uninitialized_wf.
  - lia.
  - intros p _. cbv. reflexivity.
Qed.
#[export] Hint Resolve om_sat_gamma_offsetmap_uninit16 : specreview_sat.

Lemma om_sat_gamma_om_contents_top : forall le (c : ZMap.t memval),
  gamma_om_contents le (om_create_isotropic 64 vou_top) c.
Proof. intros le c. unfold gamma_om_contents. apply om_sat_gamma_offsetmap_top. Qed.
#[export] Hint Resolve om_sat_gamma_om_contents_top : specreview_sat.

Lemma om_sat_gamma_om_mem_top : forall (M : Mem.mem) (b : Values.block),
  gamma_om_mem (om_create_isotropic 64 vou_top) M b.
Proof.
  intros M b. unfold gamma_om_mem, gamma_om_contents. apply om_sat_gamma_offsetmap_top.
Qed.
#[export] Hint Resolve om_sat_gamma_om_mem_top : specreview_sat.

(** The covering premise of [om_create_sound] (OffsetmapSpec.v:718-720) for the value vtop. *)
Lemma om_sat_cover_top : forall le w (M : BitVal.mem) w0 (P : Z -> Prop),
  exists cw : cword, gamma_v le w vou_top cw /\ (forall p, P p -> M p = cw (p - w0)).
Proof.
  intros le w M w0 P. exists (fun k => M (k + w0)). split.
  - apply om_sat_gamma_v_top.
  - intros p _. cbv beta. f_equal. lia.
Qed.
#[export] Hint Resolve om_sat_cover_top : specreview_sat.

Lemma om_sat_gamma_itvs_top : forall p, gamma_itvs IItvTop p.
Proof. intros p. exact I. Qed.
#[export] Hint Resolve om_sat_gamma_itvs_top : specreview_sat.

(** ** The parametric algebra over [vou_v_sem_canon] *)

Lemma om_sat_out_false : forall le w v cw,
  vs_gamma vou_v_sem_canon le w v cw -> vs_gamma_out vou_v_sem_canon false le w v cw.
Proof. intros le w v cw H. exact H. Qed.
#[export] Hint Resolve om_sat_out_false : specreview_sat.

(** The premise [forall le w v cw, vs_gamma_out sem false le w v cw -> vs_gamma sem le w v cw]
    of the node-merge statements (OffsetmapParamOps.v:148, 255, 275, 321, 359). *)
Lemma om_sat_out_false_inv : forall le w v cw,
  vs_gamma_out vou_v_sem_canon false le w v cw -> vs_gamma vou_v_sem_canon le w v cw.
Proof. intros le w v cw H. exact H. Qed.
#[export] Hint Resolve om_sat_out_false_inv : specreview_sat.

Lemma om_sat_out_top : forall cb le w cw, vs_gamma_out vou_v_sem_canon cb le w vou_top cw.
Proof.
  intros [|] le w cw.
  - exact (om_sat_gamma_v_conflated_top le w cw).
  - exact (om_sat_gamma_v_top le w cw).
Qed.
#[export] Hint Resolve om_sat_out_top : specreview_sat.

Lemma om_sat_masked_top_zero : forall cb le w P,
  vs_gamma_masked vou_v_sem_canon cb le w P vou_top cword_zero.
Proof.
  intros cb le w P. split.
  - intros H. cbv in H. discriminate H.
  - destruct cb.
    + exact (om_sat_gamma_v_masked_conflated_top_zero le w P).
    + exact (om_sat_gamma_v_masked_top_zero le w P).
Qed.
#[export] Hint Resolve om_sat_masked_top_zero : specreview_sat.

Lemma om_sat_join_canon_wf : forall a b,
  vs_wf vou_v_sem_canon a -> vs_wf vou_v_sem_canon b -> vs_wf vou_v_sem_canon (vou_join a b).
Proof. exact vou_v_sem_canon_join_wf. Qed.
#[export] Hint Resolve om_sat_join_canon_wf : specreview_sat.

Lemma om_sat_join_gamma_l : forall le sz a b cw,
  vs_wf vou_v_sem_canon a -> vs_wf vou_v_sem_canon b -> 0 < sz ->
  vs_gamma vou_v_sem_canon le sz a cw -> vs_gamma vou_v_sem_canon le sz (vou_join a b) cw.
Proof.
  intros le sz a b cw [Ha _] [Hb _] Hsz H. exact (vou_join_sound_l le sz a b cw Ha Hb Hsz H).
Qed.
#[export] Hint Resolve om_sat_join_gamma_l : specreview_sat.

Lemma om_sat_join_gamma_r : forall le sz a b cw,
  vs_wf vou_v_sem_canon a -> vs_wf vou_v_sem_canon b -> 0 < sz ->
  vs_gamma vou_v_sem_canon le sz b cw -> vs_gamma vou_v_sem_canon le sz (vou_join a b) cw.
Proof.
  intros le sz a b cw [Ha _] [Hb _] Hsz H. exact (vou_join_sound_r le sz a b cw Ha Hb Hsz H).
Qed.
#[export] Hint Resolve om_sat_join_gamma_r : specreview_sat.

Lemma om_sat_join_gamma_or : forall le sz a b cw,
  vs_wf vou_v_sem_canon a -> vs_wf vou_v_sem_canon b -> 0 < sz ->
  (vs_gamma vou_v_sem_canon le sz a cw \/ vs_gamma vou_v_sem_canon le sz b cw) ->
  vs_gamma vou_v_sem_canon le sz (vou_join a b) cw.
Proof.
  intros le sz a b cw [Ha _] [Hb _] Hsz [H | H].
  - exact (vou_join_sound_l le sz a b cw Ha Hb Hsz H).
  - exact (vou_join_sound_r le sz a b cw Ha Hb Hsz H).
Qed.
#[export] Hint Resolve om_sat_join_gamma_or : specreview_sat.

Lemma om_sat_join_incl : forall a b,
  vs_wf vou_v_sem_canon a -> vs_wf vou_v_sem_canon b ->
  vop_is_included vou_v_ops a (vop_join vou_v_ops a b) = true.
Proof. intros a b [Ha _] [Hb _]. exact (vou_join_incl_l a b Ha Hb). Qed.
#[export] Hint Resolve om_sat_join_incl : specreview_sat.

(** The proof of the canonical part is the one of OffsetmapCompCertBridge.v:1465-1472. *)
Lemma om_sat_widen_canon_wf : forall a b,
  vs_wf vou_v_sem_canon a -> vs_wf vou_v_sem_canon b -> vs_wf vou_v_sem_canon (vou_widen a b).
Proof.
  intros [fa sa] [fb sb] Ha Hb.
  change (wf_vou_canon (vou_widen (mk_vou fa sa) (mk_vou fb sb))).
  change (wf_vou_canon (mk_vou fa sa)) in Ha.
  change (wf_vou_canon (mk_vou fb sb)) in Hb.
  destruct Ha as [Hwa Hca]. destruct Hb as [Hwb Hcb].
  unfold wf_vou_canon.
  split; [apply vou_widen_wf; assumption |].
  unfold vou_widen.
  destruct (vou_is_bottom (mk_vou fa sa)); [exact Hcb |].
  destruct (vou_is_bottom (mk_vou fb sb)); [exact Hca |].
  simpl.
  destruct sa as [| | lo1 hi1 r1 m1 |]; destruct sb as [| | lo2 hi2 r2 m2 |]; simpl;
    try exact I; try exact Hca; try exact Hcb; unfold v_int_widen; apply mk_v_int_canon_part.
Qed.
#[export] Hint Resolve om_sat_widen_canon_wf : specreview_sat.

Lemma om_sat_widen_gamma_l : forall le sz a b cw,
  vs_wf vou_v_sem_canon a -> vs_wf vou_v_sem_canon b -> 0 < sz ->
  vs_gamma vou_v_sem_canon le sz a cw -> vs_gamma vou_v_sem_canon le sz (vou_widen a b) cw.
Proof.
  intros le sz a b cw [Ha _] [Hb _] Hsz H. exact (vou_widen_sound_l le sz a b cw Ha Hb Hsz H).
Qed.
#[export] Hint Resolve om_sat_widen_gamma_l : specreview_sat.

Lemma om_sat_widen_gamma_r : forall le sz a b cw,
  vs_wf vou_v_sem_canon a -> vs_wf vou_v_sem_canon b -> 0 < sz ->
  vs_gamma vou_v_sem_canon le sz b cw -> vs_gamma vou_v_sem_canon le sz (vou_widen a b) cw.
Proof.
  intros le sz a b cw [Ha _] [Hb _] Hsz H. exact (vou_widen_sound_r le sz a b cw Ha Hb Hsz H).
Qed.
#[export] Hint Resolve om_sat_widen_gamma_r : specreview_sat.

Lemma om_sat_widen_gamma_or : forall le sz a b cw,
  vs_wf vou_v_sem_canon a -> vs_wf vou_v_sem_canon b -> 0 < sz ->
  (vs_gamma vou_v_sem_canon le sz a cw \/ vs_gamma vou_v_sem_canon le sz b cw) ->
  vs_gamma vou_v_sem_canon le sz (vou_widen a b) cw.
Proof.
  intros le sz a b cw [Ha _] [Hb _] Hsz [H | H].
  - exact (vou_widen_sound_l le sz a b cw Ha Hb Hsz H).
  - exact (vou_widen_sound_r le sz a b cw Ha Hb Hsz H).
Qed.
#[export] Hint Resolve om_sat_widen_gamma_or : specreview_sat.

(** The first span list holds of every memory. *)
Lemma om_sat_spans_top_ok : forall le (M : BitVal.mem),
  spans_wf_and_gamma vou_v_sem_canon le [(0, 7, 0, 8, vou_top)] M.
Proof.
  intros le M. cbn [spans_wf_and_gamma]. split; [| split; [| exact I]].
  - split; [lia | split; [lia | split; [lia | exact (conj I I)]]].
  - unfold gamma_param_span. cbv zeta. intros w0 _ _ _.
    exists (fun k => M (w0 + k)). split.
    + exact (om_sat_gamma_v_top le 8 _).
    + intros p _. cbv beta. f_equal. lia.
Qed.
#[export] Hint Resolve om_sat_spans_top_ok : specreview_sat.

(** ** CompCert memories

    [Mem.alloc] and [Mem.empty] compute under [vm_compute]; [Mem.store], [Mem.load],
    [Mem.loadbytes] and [Mem.storebytes] do not (their permission tests recurse on an opaque
    well-foundedness proof), so the equations the premises state about them are proved here
    and registered as hints. *)

Lemma om_sat_M1_alloc : Mem.alloc Mem.empty 0 16 = (om_pool_M1, 1%positive).
Proof.
  unfold om_pool_M1.
  destruct (Mem.alloc Mem.empty 0 16) as [m b] eqn:E. simpl. f_equal.
  rewrite (Mem.alloc_result _ _ _ _ _ E). apply Mem.nextblock_empty.
Qed.

Lemma om_sat_M2_alloc : Mem.alloc om_pool_M1 0 16 = (om_pool_M2, 2%positive).
Proof.
  unfold om_pool_M2.
  destruct (Mem.alloc om_pool_M1 0 16) as [m b] eqn:E. simpl. f_equal.
  rewrite (Mem.alloc_result _ _ _ _ _ E). vm_compute. reflexivity.
Qed.

Lemma om_sat_M2_va : forall chunk b p, (b = 1%positive \/ b = 2%positive) ->
  size_chunk chunk <= 16 -> Mem.valid_access om_pool_M2 chunk b 0 p.
Proof.
  intros chunk b p Hb Hsz. split.
  - intros q Hq. destruct Hb as [-> | ->].
    + eapply Mem.perm_implies;
        [ eapply Mem.perm_alloc_1;
          [ exact om_sat_M2_alloc
          | apply (Mem.perm_alloc_2 _ _ _ _ _ om_sat_M1_alloc); lia ]
        | constructor ].
    + eapply Mem.perm_implies;
        [ apply (Mem.perm_alloc_2 _ _ _ _ _ om_sat_M2_alloc); lia | constructor ].
  - exists 0. reflexivity.
Qed.

Lemma om_sat_store_eq : forall chunk m b v,
  Mem.valid_access m chunk b 0 Writable ->
  Mem.store chunk m b 0 v = Some (om_pool_store chunk m b v).
Proof.
  intros chunk m b v Hva. unfold om_pool_store.
  destruct (Mem.valid_access_store m chunk b 0 v Hva) as [m' E].
  rewrite E. reflexivity.
Qed.

Lemma om_sat_Z8_store :
  Mem.store Mint64 om_pool_M2 1%positive 0 (Vlong (Int64.repr 0)) = Some om_pool_Z8.
Proof. apply om_sat_store_eq. apply om_sat_M2_va; [left; reflexivity | simpl; lia]. Qed.

Lemma om_sat_Z8_va : forall chunk p, size_chunk chunk <= 16 ->
  Mem.valid_access om_pool_Z8 chunk 1%positive 0 p.
Proof.
  intros chunk p Hsz.
  eapply Mem.store_valid_access_1;
    [exact om_sat_Z8_store | apply om_sat_M2_va; [left; reflexivity | exact Hsz]].
Qed.

Lemma om_sat_Z8_va2 : forall chunk p, size_chunk chunk <= 16 ->
  Mem.valid_access om_pool_Z8 chunk 2%positive 0 p.
Proof.
  intros chunk p Hsz.
  eapply Mem.store_valid_access_1;
    [exact om_sat_Z8_store | apply om_sat_M2_va; [right; reflexivity | exact Hsz]].
Qed.

Lemma om_sat_S_u8_store :
  Mem.store Mint8unsigned om_pool_Z8 1%positive 0 (Vint (Int.repr 0)) = Some om_pool_S_u8.
Proof. apply om_sat_store_eq. apply om_sat_Z8_va. simpl. lia. Qed.
#[export] Hint Resolve om_sat_S_u8_store : specreview_sat.

Lemma om_sat_S_bool_store :
  Mem.store Mbool om_pool_Z8 1%positive 0 (Vint (Int.repr 0)) = Some om_pool_S_bool.
Proof. apply om_sat_store_eq. apply om_sat_Z8_va. simpl. lia. Qed.
#[export] Hint Resolve om_sat_S_bool_store : specreview_sat.

Lemma om_sat_S_u16_store :
  Mem.store Mint16unsigned om_pool_Z8 1%positive 0 (Vint (Int.repr 0)) = Some om_pool_S_u16.
Proof. apply om_sat_store_eq. apply om_sat_Z8_va. simpl. lia. Qed.
#[export] Hint Resolve om_sat_S_u16_store : specreview_sat.

Lemma om_sat_S_i32_store :
  Mem.store Mint32 om_pool_Z8 1%positive 0 (Vint (Int.repr 0)) = Some om_pool_S_i32.
Proof. apply om_sat_store_eq. apply om_sat_Z8_va. simpl. lia. Qed.
#[export] Hint Resolve om_sat_S_i32_store : specreview_sat.

Lemma om_sat_S_i64_store :
  Mem.store Mint64 om_pool_Z8 1%positive 0 (Vlong (Int64.repr 0)) = Some om_pool_S_i64.
Proof. apply om_sat_store_eq. apply om_sat_Z8_va. simpl. lia. Qed.
#[export] Hint Resolve om_sat_S_i64_store : specreview_sat.

Lemma om_sat_S2_u8_store :
  Mem.store Mint8unsigned om_pool_Z8 2%positive 0 (Vint (Int.repr 0)) = Some om_pool_S2_u8.
Proof. apply om_sat_store_eq. apply om_sat_Z8_va2. simpl. lia. Qed.
#[export] Hint Resolve om_sat_S2_u8_store : specreview_sat.

Lemma om_sat_Z8_contents :
  PMap.get 1%positive (Mem.mem_contents om_pool_Z8) =
  Mem.setN (encode_val Mint64 (Vlong (Int64.repr 0))) 0
    (PMap.get 1%positive (Mem.mem_contents om_pool_M2)).
Proof. rewrite (Mem.store_mem_contents _ _ _ _ _ _ om_sat_Z8_store). apply PMap.gss. Qed.

Lemma om_sat_load_gen : forall chunk m b ofs v,
  Mem.valid_access m chunk b ofs Readable ->
  decode_val chunk (Mem.getN (size_chunk_nat chunk) ofs (PMap.get b (Mem.mem_contents m))) = v ->
  Mem.load chunk m b ofs = Some v.
Proof.
  intros chunk m b ofs v Hva Hdec.
  destruct (Mem.valid_access_load m chunk b ofs Hva) as [v' E].
  rewrite E. f_equal. rewrite <- Hdec. exact (Mem.load_result _ _ _ _ _ E).
Qed.

Lemma om_sat_Z8_load_u8 :
  Mem.load Mint8unsigned om_pool_Z8 1%positive 0 = Some (Vint (Int.repr 0)).
Proof.
  apply om_sat_load_gen; [apply om_sat_Z8_va; simpl; lia |].
  rewrite om_sat_Z8_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve om_sat_Z8_load_u8 : specreview_sat.

Lemma om_sat_Z8_load_s8 :
  Mem.load Mint8signed om_pool_Z8 1%positive 0 = Some (Vint (Int.repr 0)).
Proof.
  apply om_sat_load_gen; [apply om_sat_Z8_va; simpl; lia |].
  rewrite om_sat_Z8_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve om_sat_Z8_load_s8 : specreview_sat.

Lemma om_sat_Z8_load_bool :
  Mem.load Mbool om_pool_Z8 1%positive 0 = Some (Vint (Int.repr 0)).
Proof.
  apply om_sat_load_gen; [apply om_sat_Z8_va; simpl; lia |].
  rewrite om_sat_Z8_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve om_sat_Z8_load_bool : specreview_sat.

Lemma om_sat_Z8_load_u16 :
  Mem.load Mint16unsigned om_pool_Z8 1%positive 0 = Some (Vint (Int.repr 0)).
Proof.
  apply om_sat_load_gen; [apply om_sat_Z8_va; simpl; lia |].
  rewrite om_sat_Z8_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve om_sat_Z8_load_u16 : specreview_sat.

Lemma om_sat_Z8_load_s16 :
  Mem.load Mint16signed om_pool_Z8 1%positive 0 = Some (Vint (Int.repr 0)).
Proof.
  apply om_sat_load_gen; [apply om_sat_Z8_va; simpl; lia |].
  rewrite om_sat_Z8_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve om_sat_Z8_load_s16 : specreview_sat.

Lemma om_sat_Z8_load_i32 :
  Mem.load Mint32 om_pool_Z8 1%positive 0 = Some (Vint (Int.repr 0)).
Proof.
  apply om_sat_load_gen; [apply om_sat_Z8_va; simpl; lia |].
  rewrite om_sat_Z8_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve om_sat_Z8_load_i32 : specreview_sat.

Lemma om_sat_Z8_load_i64 :
  Mem.load Mint64 om_pool_Z8 1%positive 0 = Some (Vlong (Int64.repr 0)).
Proof.
  apply om_sat_load_gen; [apply om_sat_Z8_va; simpl; lia |].
  rewrite om_sat_Z8_contents. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve om_sat_Z8_load_i64 : specreview_sat.

Lemma om_sat_Z8_no_fragments :
  no_fragments (Mem.getN 8%nat 0 (PMap.get 1%positive (Mem.mem_contents om_pool_Z8))).
Proof. rewrite om_sat_Z8_contents. vm_compute. repeat constructor. Qed.
#[export] Hint Resolve om_sat_Z8_no_fragments : specreview_sat.

(** Block 2 of [om_pool_Z8] is allocated and never written: every byte of it is [Undef]. *)
Lemma om_sat_Z8_block2_undef : forall q,
  ZMap.get q (PMap.get 2%positive (Mem.mem_contents om_pool_Z8)) = Undef.
Proof.
  intros q. rewrite (Mem.store_mem_contents _ _ _ _ _ _ om_sat_Z8_store).
  rewrite PMap.gso by discriminate. vm_compute. reflexivity.
Qed.
#[export] Hint Resolve om_sat_Z8_block2_undef : specreview_sat.

Lemma om_sat_Z8_loadbytes_chunk :
  Mem.loadbytes om_pool_Z8 1%positive 0 (size_chunk Mint64) = Some om_pool_bytes8.
Proof. unfold om_pool_bytes8. eapply Mem.loadbytes_store_same. exact om_sat_Z8_store. Qed.
#[export] Hint Resolve om_sat_Z8_loadbytes_chunk : specreview_sat.

Lemma om_sat_Z8_loadbytes8 : Mem.loadbytes om_pool_Z8 1%positive 0 8 = Some om_pool_bytes8.
Proof. exact om_sat_Z8_loadbytes_chunk. Qed.
#[export] Hint Resolve om_sat_Z8_loadbytes8 : specreview_sat.

Lemma om_sat_SB_storebytes :
  Mem.storebytes om_pool_Z8 1%positive 0 om_pool_bytes8 = Some om_pool_SB.
Proof.
  assert (Hrp : Mem.range_perm om_pool_Z8 1%positive 0 (0 + Z.of_nat (length om_pool_bytes8))
                  Cur Writable).
  { intros q Hq. change (Z.of_nat (length om_pool_bytes8)) with 8 in Hq.
    apply (proj1 (om_sat_Z8_va Mint64 Writable ltac:(simpl; lia))). simpl. lia. }
  unfold om_pool_SB.
  destruct (Mem.range_perm_storebytes om_pool_Z8 1%positive 0 om_pool_bytes8 Hrp) as [m' E].
  rewrite E. reflexivity.
Qed.
#[export] Hint Resolve om_sat_SB_storebytes : specreview_sat.

Local Transparent Mem.loadbytes.

Lemma om_sat_Z8_b2_loadbytes8 :
  Mem.loadbytes om_pool_Z8 2%positive 0 8 = Some om_pool_undef8.
Proof.
  assert (Hrp : Mem.range_perm om_pool_Z8 2%positive 0 (0 + 8) Cur Readable).
  { intros q Hq.
    apply (proj1 (om_sat_Z8_va2 Mint64 Readable ltac:(simpl; lia))). simpl. lia. }
  unfold Mem.loadbytes.
  match goal with
  | |- context [Mem.range_perm_dec ?a ?b ?c ?d ?e ?f] =>
      destruct (Mem.range_perm_dec a b c d e f) as [_ | Hn]
  end.
  - f_equal. change (Z.to_nat 8) with 8%nat.
    unfold om_pool_undef8. simpl Mem.getN.
    repeat rewrite om_sat_Z8_block2_undef. reflexivity.
  - exfalso. exact (Hn Hrp).
Qed.
#[export] Hint Resolve om_sat_Z8_b2_loadbytes8 : specreview_sat.

Lemma om_sat_SB_u8_storebytes :
  Mem.storebytes om_pool_Z8 1%positive 0 om_pool_undef8 = Some om_pool_SB_u8.
Proof.
  assert (Hrp : Mem.range_perm om_pool_Z8 1%positive 0 (0 + Z.of_nat (length om_pool_undef8))
                  Cur Writable).
  { intros q Hq. change (Z.of_nat (length om_pool_undef8)) with 8 in Hq.
    apply (proj1 (om_sat_Z8_va Mint64 Writable ltac:(simpl; lia))). simpl. lia. }
  unfold om_pool_SB_u8.
  destruct (Mem.range_perm_storebytes om_pool_Z8 1%positive 0 om_pool_undef8 Hrp) as [m' E].
  rewrite E. reflexivity.
Qed.
#[export] Hint Resolve om_sat_SB_u8_storebytes : specreview_sat.
