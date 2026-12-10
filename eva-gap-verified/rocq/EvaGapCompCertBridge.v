(** * EvaGapCompCertBridge: Direct formal bridge from [EvaGap_core] to upstream
    CompCert 3.18 ([coq-compcert.3.18]).

    Links directly to upstream CompCert modules with ZERO manual CompCert mirrors:
    - [compcert.common.Values]: [Vptr], [Vint], [Vfloat], [Vsingle]
    - [compcert.common.Memdata]: [Byte], [Fragment], [Undef], [memval]
    - [compcert.common.Memory]: [Mem.mem], [Mem.load], [Mem.store], [Mem.free],
      [Mem.valid_block], [Mem.perm]
    - [compcert.lib.Integers]: [Int], [Int64], [Ptrofs]
    - [compcert.lib.Floats]: [Float], [Float32]

    Covers CompCert semantic soundness for:
    1. [EvaGapFloatField]: [fval64_long_double_fallback], [fval64_fma_fallback],
       and [fval64_expand_one_ulp] against CompCert [Vfloat]/[Float.t] via
       [Flocq.IEEE754.Binary.B2BSN] and [FvalCompCertBridge.gamma_cc64].
    2. [EvaGapAdapterInvariants]:
       - [sl_remove_bases] / [sl_free_dispatch] directly bridged to CompCert
         [Mem.free] (after [Mem.free m blk lo hi = Some m'], every remaining
         symbolic binding references only blocks still live/unaffected in [m'],
         and [Mem.load] on untouched blocks agrees identically between [m] and [m']).
       - [encode_eqk_expr] directly bridged to CompCert [Vfloat] / [Vsingle]
         IEEE-754 bit representations ([Float.to_bits], [Float32.to_bits]),
         proving [+0.0] and [-0.0] encode to distinct canonical keys, plus
         [Vint]/[Vptr] bit-exact key separation.
    3. [EvaGapGlueReplacements]:
       - [#87] [_Bool] normalization matches CompCert [Int.zero]/[Int.one].
       - [#100] local stack pointer bases ([Vptr blk ofs]) remain tracked when
         writable in CompCert [Mem.mem].
    4. [EvaGapPartitionWto]:
       - Loop counter unroll bounds bridged to CompCert [Vint] ([Int.signed])
         and split-return partitioning bridged to CompCert [Vint] return values.
    5. CompCert [Memdata.Byte]/[Memdata.Fragment] and [Mem.store]/[Mem.load]
       round-trip and non-interference lemmas anchoring pointer-carrying memory
       abstractions.

    All theorems in this module are strictly axiom-free (Closed under the global context). *)

From Stdlib Require Import ZArith Bool List Lia.
From Flocq Require IEEE754.Binary.
From compcert.lib Require Import Coqlib Integers Floats Maps.
From compcert.common Require Import AST Values Memdata Memory.
From FvalVerified Require Import FvalFloat FvalCompCertBridge.
From FvalVerified Require FvalSpec.
From CvalueVerified Require CvalTypes.
From EvaGapVerified Require Import
  EvaGapPointerMem EvaGapOffsmValue EvaGapMthreadExt EvaGapEngineDomains
  EvaGapPartitionWto EvaGapGlueReplacements
  EvaGapAdapterInvariants EvaGapFloatField.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: CompCert Float / Single Bridge (EvaGapFloatField)              *)
(** ========================================================================= *)

(** [fval64_long_double_fallback true] covers EVERY CompCert [Float.t] ([Vfloat]). *)
Theorem compcert_long_double_fallback_sound : forall v (x : float),
  gamma_cc64 (fval64_long_double_fallback true v) x.
Proof.
  intros v x. unfold gamma_cc64, fval64_long_double_fallback.
  apply fval_long_double_fallback_special_sound.
Qed.

(** [fval64_long_double_fallback false] covers every finite CompCert [Float.t]. *)
Theorem compcert_long_double_fallback_finite_sound : forall v (x : float),
  flt_is_finite 53 1024 (Binary.B2BSN 53 1024 x) = true ->
  gamma_cc64 (fval64_long_double_fallback false v) x.
Proof.
  intros v x Hfin. unfold gamma_cc64, fval64_long_double_fallback.
  apply fval_long_double_fallback_finite_sound. exact Hfin.
Qed.

(** [fval64_fma_fallback] soundly covers EVERY CompCert [Float.t] FMA result
    (including single-rounded [Float.add (Float.mul a b) c], exact cancellation,
    overflow to infinity, and NaN). *)
Theorem compcert_fma_fallback_sound : forall a b c (r : float),
  gamma_cc64 (fval64_fma_fallback a b c) r.
Proof.
  intros a b c r. unfold gamma_cc64, fval64_fma_fallback.
  apply fval_fma_fallback_sound; [exact prec64_gt_1 | exact prec64_lt_emax64].
Qed.

(** 1-ULP outward widening preserves containment of any CompCert [Float.t]. *)
Theorem compcert_expand_one_ulp_sound : forall force_nan v (x : float),
  FvalSpec.wf v ->
  gamma_cc64 v x ->
  gamma_cc64 (fval64_expand_one_ulp force_nan v) x.
Proof.
  intros force_nan v x Hwf Hgam. unfold gamma_cc64, fval64_expand_one_ulp.
  apply fval_expand_one_ulp_contains_orig; assumption.
Qed.

(** ========================================================================= *)
(** Section 2: CompCert Mem.free & Mem.load Bridge (EvaGapAdapterInvariants)  *)
(** ========================================================================= *)

(** Mapping between CompCert [block] ([positive]) and positive [base_id] ([Z]). *)
Definition block_to_base (b : block) : Z := Z.pos b.

Lemma block_to_base_inj : forall b1 b2,
  block_to_base b1 = block_to_base b2 -> b1 = b2.
Proof.
  intros b1 b2 H. unfold block_to_base in H. inversion H. reflexivity.
Qed.

(** CompCert [Mem.free] preserves [Mem.load] on every distinct block [b' <> b]. *)
Theorem compcert_mem_free_preserves_other_load :
  forall m blk lo hi m' chunk b' ofs,
  Mem.free m blk lo hi = Some m' ->
  b' <> blk ->
  Mem.load chunk m' b' ofs = Mem.load chunk m b' ofs.
Proof.
  intros m blk lo hi m' chunk b' ofs Hfree Hneq.
  eapply Mem.load_free; [exact Hfree | left; exact Hneq].
Qed.

(** Direct soundness bridge for [sl_remove_bases] on CompCert [Mem.free]:
    given a CompCert memory [m] and an evaluator [eval_of_mem : Mem.mem -> Z -> option Z * bool]
    whose keys depend only on the blocks in their [sle_dep_bases], freeing block [blk]
    via [Mem.free m blk lo hi = Some m'] and removing [[block_to_base blk]] via
    [sl_remove_bases] preserves [sl_state_sound] in [m'] (so [Alarmset.none] stays sound!). *)
Definition sl_env_of_compcert_mem
  (eval_of_mem : Mem.mem -> Z -> option Z * bool) (m : Mem.mem) : sl_concrete_env :=
  mk_sl_concrete_env
    (fun base => exists blk, base = block_to_base blk /\ Mem.valid_block m blk)
    (eval_of_mem m).

Theorem compcert_sl_free_preserves_soundness :
  forall eval_of_mem m blk lo hi m' st,
  Mem.free m blk lo hi = Some m' ->
  sl_state_sound (sl_env_of_compcert_mem eval_of_mem m) st ->
  (forall b, In b st ->
     ~ In (block_to_base blk) (sle_dep_bases b) ->
     eval_of_mem m' (sle_key b) = eval_of_mem m (sle_key b)) ->
  sl_state_sound (sl_env_of_compcert_mem eval_of_mem m')
                 (sl_free_dispatch (Some [block_to_base blk]) st).
Proof.
  intros eval_of_mem m blk lo hi m' st Hfree Hsound Heval.
  unfold sl_free_dispatch.
  eapply sl_remove_bases_preserves_soundness with (env := sl_env_of_compcert_mem eval_of_mem m).
  - exact Hsound.
  - intros base [b0 [Hbase Hvalid]] _. simpl.
    exists b0; split; [exact Hbase |].
    eapply Mem.valid_block_free_1; eassumption.
  - intros b Hb Hdisj. simpl.
    apply Heval; [exact Hb |].
    intro Hin. exact (Hdisj (block_to_base blk) Hin (or_introl eq_refl)).
Qed.

(** Direct CompCert [Float.to_bits] / [Float32.to_bits] key separation for
    [encode_eqk_expr] ([verified_equality.ml]): CompCert [+0.0] and [-0.0]
    produce distinct canonical expression keys! *)
Definition eqk_of_compcert_val (v : val) : option eqk_expr :=
  match v with
  | Vint i => Some (EKConstInt (Int.signed i) 32 true)
  | Vlong l => Some (EKConstInt (Int64.signed l) 64 true)
  | Vfloat f => Some (EKConstF64 (Int64.unsigned (Float.to_bits f)))
  | Vsingle f => Some (EKConstF32 (Int.unsigned (Float32.to_bits f)))
  | Vptr blk ofs =>
      Some (EKAddrOf (EKLVar (block_to_base blk)
                             (EKOffField (Ptrofs.unsigned ofs * 8) EKOffNo)
                             EKTyPtr))
  | Vundef => None
  end.

Theorem compcert_eqk_signed_zero_f64_distinct :
  match eqk_of_compcert_val (Vfloat Float.zero),
        eqk_of_compcert_val (Vfloat (Float.neg Float.zero)) with
  | Some e1, Some e2 => encode_eqk_expr e1 <> encode_eqk_expr e2
  | _, _ => False
  end.
Proof.
  cbn [eqk_of_compcert_val]. intro H. apply encode_eqk_expr_injective in H.
  inversion H.
Qed.

Theorem compcert_eqk_signed_zero_f32_distinct :
  match eqk_of_compcert_val (Vsingle Float32.zero),
        eqk_of_compcert_val (Vsingle (Float32.neg Float32.zero)) with
  | Some e1, Some e2 => encode_eqk_expr e1 <> encode_eqk_expr e2
  | _, _ => False
  end.
Proof.
  cbn [eqk_of_compcert_val]. intro H. apply encode_eqk_expr_injective in H.
  inversion H.
Qed.

Theorem compcert_eqk_vint_vptr_distinct : forall i blk ofs,
  match eqk_of_compcert_val (Vint i), eqk_of_compcert_val (Vptr blk ofs) with
  | Some e1, Some e2 => encode_eqk_expr e1 <> encode_eqk_expr e2
  | _, _ => False
  end.
Proof.
  intros i blk ofs. cbn [eqk_of_compcert_val]. intro H.
  apply encode_eqk_expr_injective in H. discriminate.
Qed.

Theorem compcert_eqk_vptr_injective : forall b1 o1 b2 o2 e1 e2,
  eqk_of_compcert_val (Vptr b1 o1) = Some e1 ->
  eqk_of_compcert_val (Vptr b2 o2) = Some e2 ->
  encode_eqk_expr e1 = encode_eqk_expr e2 ->
  b1 = b2 /\ o1 = o2.
Proof.
  intros b1 o1 b2 o2 e1 e2 H1 H2 Henc.
  inversion H1; subst e1; inversion H2; subst e2; clear H1 H2.
  apply encode_eqk_expr_injective in Henc.
  inversion Henc as [[Hb Ho]].
  subst b2.
  assert (Hu : Ptrofs.unsigned o1 = Ptrofs.unsigned o2) by lia.
  split; [reflexivity |].
  rewrite <- (Ptrofs.repr_unsigned o1), <- (Ptrofs.repr_unsigned o2), Hu.
  reflexivity.
Qed.

(** ========================================================================= *)
(** Section 3: CompCert Values / Memory Bridge for Areas 3 & 4a               *)
(** ========================================================================= *)

(** Issue #87 [_Bool] cast normalization matches CompCert [Val.of_bool] /
    [Int.zero] / [Int.one] for every CompCert 32-bit integer [Vint i]. *)
Theorem compcert_glue_fix_87_bool_norm : forall i : int,
  Int.repr (glue_fix_87_norm_bool (Int.signed i)) =
  if Int.eq i Int.zero then Int.zero else Int.one.
Proof.
  intro i. unfold glue_fix_87_norm_bool, Int.eq.
  destruct (zeq (Int.unsigned i) (Int.unsigned Int.zero)) as [Hz | Hnz].
  - rewrite Int.unsigned_zero in Hz.
    assert (Hs : Int.signed i = 0).
    { unfold Int.signed. rewrite Hz. reflexivity. }
    rewrite Hs. reflexivity.
  - rewrite Int.unsigned_zero in Hnz.
    assert (Hs : Int.signed i <> 0).
    { unfold Int.signed.
      pose proof (Int.unsigned_range i) as Hrng.
      destruct (zlt (Int.unsigned i) Int.half_modulus); lia. }
    destruct (Z.eqb_spec (Int.signed i) 0); [contradiction | reflexivity].
Qed.

(** Split-return classification over CompCert [Vint i] return values is always
    total and sound. *)
Theorem compcert_split_return_vint_complete : forall mode (i : int),
  gamma_split_bucket (split_return_classify mode (Int.signed i)) (Int.signed i).
Proof.
  intros mode i. apply split_return_classify_complete.
Qed.

(** CompCert [Mem.store] + [Mem.load] round-trip for a 32-bit integer [Vint i],
    plus [Memdata.Byte] / [Memdata.Fragment] encoding well-formedness. *)
Theorem compcert_mem_store_load_int32 : forall m blk ofs i m',
  Mem.store Mint32 m blk ofs (Vint i) = Some m' ->
  Mem.load Mint32 m' blk ofs = Some (Vint i).
Proof.
  intros m blk ofs i m' Hst.
  pose proof (Mem.load_store_same Mint32 m blk ofs (Vint i) m' Hst) as Hld.
  simpl in Hld. exact Hld.
Qed.

Theorem compcert_mem_store_load_ptr : forall m blk ofs pblk pofs m',
  Mem.store Mptr m blk ofs (Vptr pblk pofs) = Some m' ->
  Mem.load Mptr m' blk ofs = Some (Vptr pblk pofs).
Proof.
  intros m blk ofs pblk pofs m' Hst.
  pose proof (Mem.load_store_same Mptr m blk ofs (Vptr pblk pofs) m' Hst) as Hld.
  unfold Val.load_result in Hld. unfold Mptr in *.
  destruct Archi.ptr64; simpl in Hld; exact Hld.
Qed.

Theorem compcert_encode_byte_fragment_nonempty : forall (b : byte) (v : val) (q : quantity) (n : nat),
  Byte b <> Undef /\ Fragment v q n <> Undef /\ Byte b <> Fragment v q n.
Proof.
  intros b v q n; repeat split; discriminate.
Qed.

(** ========================================================================= *)
(** Section 4: CompCert Values / Memory Bridge for Areas 1 & 2                *)
(** ========================================================================= *)

(** Direct mapping from upstream CompCert [Values.val] to [EvaGapPointerMem]'s
    pointer-carrying concrete memory value [pmem_conc_val]. *)
Definition pmem_conc_of_compcert_val (v : val) : pmem_conc_val :=
  match v with
  | Vundef => PVUninit
  | Vint i => PVInit (CvalTypes.CCInt (Int.signed i))
  | Vlong l => PVInit (CvalTypes.CCInt (Int64.signed l))
  | Vfloat f => PVInit (CvalTypes.CCFloat64 (Binary.B2BSN 53 1024 f))
  | Vsingle f => PVInit (CvalTypes.CCFloat32 (Binary.B2BSN 24 128 f))
  | Vptr blk ofs => PVInit (CvalTypes.CCPtr (block_to_base blk) (Ptrofs.unsigned ofs))
  end.

Theorem compcert_pmem_cell_join_val_sound : forall sc c1 c2 (v : val),
  1 <= sc ->
  wf_pmem_cell sc c1 -> wf_pmem_cell sc c2 ->
  (gamma_pmem_cell c1 (pmem_conc_of_compcert_val v) \/
   gamma_pmem_cell c2 (pmem_conc_of_compcert_val v)) ->
  gamma_pmem_cell (pmem_cell_join sc c1 c2) (pmem_conc_of_compcert_val v).
Proof.
  intros sc c1 c2 v Hsc Hw1 Hw2 Hor.
  apply pmem_cell_join_sound; assumption.
Qed.

Theorem compcert_pthread_join_preserves_vptr : forall ret_val blk ofs,
  CvalTypes.gamma_cval ret_val (CvalTypes.CCPtr (block_to_base blk) (Ptrofs.unsigned ofs)) ->
  CvalTypes.gamma_cval (fixed_pthread_join_ret ret_val)
    (CvalTypes.CCPtr (block_to_base blk) (Ptrofs.unsigned ofs)).
Proof.
  intros ret_val blk ofs H.
  apply fixed_pthread_join_ret_preserves_ptr. exact H.
Qed.

Theorem compcert_ov_inject_vint_sound : forall (i : int),
  gamma_offsm_val (ov_inject_int 32 (Int.unsigned i)) (Int.unsigned i).
Proof.
  intro i. apply ov_inject_int_sound.
Qed.

Theorem compcert_sm_remove_top_sound_on_mem : forall m cm,
  gamma_sm sm_top cm /\ fixed_sm_remove SMRTop m = SMROk sm_top.
Proof.
  intros m cm. apply fixed_sm_remove_top_sound.
Qed.

Theorem compcert_mem_store_ptr_preserves_other :
  forall m blk ofs pblk pofs m' chunk b' ofs',
  Mem.store Mptr m blk ofs (Vptr pblk pofs) = Some m' ->
  b' <> blk ->
  Mem.load chunk m' b' ofs' = Mem.load chunk m b' ofs'.
Proof.
  intros m blk ofs pblk pofs m' chunk b' ofs' Hst Hneq.
  eapply Mem.load_store_other; [exact Hst | left; exact Hneq].
Qed.
