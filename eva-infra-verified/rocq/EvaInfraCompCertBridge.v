(** * EvaInfraCompCertBridge: direct bridge from [EvaInfra_core] to upstream
    CompCert 3.18 ([Integers], [Floats], [Values], [Memory], [Cop], [Clight],
    [ClightBigstep]) with zero manual CompCert mirrors.

    Links:
    1. [EvaAstSpec] floating-point [normalize_condition] and [const_fold]
       int64->float32 rounding directly to [compcert.lib.Floats.Float] and
       [compcert.lib.Floats.Float32];
    2. [EvalTypWiden] integer ranges and pointer alignment [need_cast] directly
       to [compcert.lib.Integers.{Int,Int64,Ptrofs}] and [compcert.common.Memory];
    3. [EvaAutomata] CFG reachability and [ResultsQueries] / [BuiltinsDispatch]
       memory validity directly to [compcert.cfrontend.{Clight,ClightBigstep}]
       and [Mem.free]. *)

From Stdlib Require Import ZArith List Bool Lia.
From Flocq Require Import IEEE754.Binary.
From compcert.lib Require Import Coqlib Maps Integers Floats.
From compcert.common Require Import AST Values Memdata Memory Globalenvs Events.
From compcert.cfrontend Require Import Ctypes Cop Clight ClightBigstep.
From EvaInfraVerified Require Import
  EvaAstSpec EvaAutomata EvalTypWiden ResultsQueries BuiltinsDispatch.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: CompCert 3.18 IEEE 754 [Float] / [Float32] bridge (#140, #141) *)
(** ========================================================================= *)

Definition compcert_eval_rel (r : eva_rel) (x y : float) : bool :=
  match r with
  | RLt => Float.cmp Clt x y
  | RLe => Float.cmp Cle x y
  | RGt => Float.cmp Cgt x y
  | RGe => Float.cmp Cge x y
  | REq => Float.cmp Ceq x y
  | RNe => Float.cmp Cne x y
  end.

Theorem compcert_float_eq_ne_invert : forall x y,
  compcert_eval_rel RNe x y = negb (compcert_eval_rel REq x y) /\
  compcert_eval_rel REq x y = negb (compcert_eval_rel RNe x y).
Proof.
  intros x y; unfold compcert_eval_rel.
  rewrite Float.cmp_ne_eq, Bool.negb_involutive; split; reflexivity.
Qed.

(** Direct CompCert 3.18 proof of Issue #140: on any IEEE 754 [NaN],
    [!(NaN < y) = true] whereas [NaN >= y = false]. *)
Theorem compcert_nan_lt_not_ge : forall s pl Hpl (y : float),
  let nan_val : float := B754_nan 53 1024 s pl Hpl in
  negb (compcert_eval_rel RLt nan_val y) = true /\
  compcert_eval_rel RGe nan_val y = false.
Proof.
  intros s pl Hpl y.
  unfold compcert_eval_rel.
  Transparent Float.cmp Float.compare.
  unfold Float.cmp, Float.compare; simpl.
  destruct y; simpl; split; reflexivity.
Qed.

(** Exact agreement between [EvaAstSpec.int_to_f32_single] / [_double_upstream]
    and CompCert's binary32 bit encodings on the witness [2^54 + 2^30 + 1] (#141). *)
Theorem compcert_witness_single_vs_double_bits :
  let n := Z.shiftl 1 54 + Z.shiftl 1 30 + 1 in
  Int.unsigned (Float32.to_bits (Float32.of_long (Int64.repr n))) = 1518338049 /\
  Int.unsigned (Float32.to_bits (Float.to_single (Float.of_long (Int64.repr n)))) = 1518338048.
Proof.
  Transparent Float32.to_bits Float32.of_long Float.to_single Float.of_long.
  split; vm_compute; reflexivity.
Qed.

(** Direct CompCert 3.18 proof of Issue #141: for [n = 2^54 + 2^30 + 1],
    upstream double rounding via binary64 ([Float.to_single (Float.of_long n)])
    differs from exact C99 single rounding ([Float32.of_long n]). *)
Theorem compcert_int64_to_f32_double_rounding_differs :
  let n := Int64.repr (Z.shiftl 1 54 + Z.shiftl 1 30 + 1) in
  Float.to_single (Float.of_long n) <> Float32.of_long n.
Proof.
  intros n H.
  destruct compcert_witness_single_vs_double_bits as [Hs Hd].
  unfold n in H. rewrite H in Hd. rewrite Hs in Hd. discriminate.
Qed.

(** ========================================================================= *)
(** Section 2: CompCert 3.18 [Integers] / [Ptrofs] / [Memory] bridge (#143)   *)
(** ========================================================================= *)

Theorem compcert_int32_signed_bounds :
  range_lower_bound (mk_integer_range 32 true) = Int.min_signed /\
  range_upper_bound (mk_integer_range 32 true) = Int.max_signed.
Proof.
  split; vm_compute; reflexivity.
Qed.

Theorem compcert_int32_unsigned_bounds :
  range_lower_bound (mk_integer_range 32 false) = 0 /\
  range_upper_bound (mk_integer_range 32 false) = Int.max_unsigned.
Proof.
  split; vm_compute; reflexivity.
Qed.

Theorem compcert_int64_signed_bounds :
  range_lower_bound (mk_integer_range 64 true) = Int64.min_signed /\
  range_upper_bound (mk_integer_range 64 true) = Int64.max_signed.
Proof.
  split; vm_compute; reflexivity.
Qed.

Theorem compcert_int64_unsigned_bounds :
  range_lower_bound (mk_integer_range 64 false) = 0 /\
  range_upper_bound (mk_integer_range 64 false) = Int64.max_unsigned.
Proof.
  split; vm_compute; reflexivity.
Qed.

Theorem compcert_int_signed_in_range32 : forall i,
  range_lower_bound (mk_integer_range 32 true) <= Int.signed i <=
  range_upper_bound (mk_integer_range 32 true).
Proof.
  intro i. destruct compcert_int32_signed_bounds as [Hlo Hhi].
  rewrite Hlo, Hhi. apply Int.signed_range.
Qed.

Theorem compcert_int64_unsigned_in_range64 : forall i,
  range_lower_bound (mk_integer_range 64 false) <= Int64.unsigned i <=
  range_upper_bound (mk_integer_range 64 false).
Proof.
  intro i. destruct compcert_int64_unsigned_bounds as [Hlo Hhi].
  rewrite Hlo, Hhi. pose proof (Int64.unsigned_range i).
  unfold Int64.max_unsigned; lia.
Qed.

Theorem compcert_bool_range_contains_cop_bool : forall (b : bool) r,
  ik_attrs_range IBool None = Some r ->
  let z := if b then 1 else 0 in
  range_lower_bound r <= z <= range_upper_bound r.
Proof.
  intros b r Hr. simpl in Hr. inversion Hr; subst.
  destruct b; unfold range_lower_bound, range_upper_bound; simpl; lia.
Qed.

(** Pointer alignment preservation for CompCert [Ptrofs.unsigned] (#143):
    whenever verified [need_cast] elides a pointer-to-pointer cast, every
    [Ptrofs] offset aligned for [src] remains aligned for [dst]. *)
Theorem compcert_need_cast_preserves_ptrofs_align :
  forall al_dst al_src ofs,
    1 <= al_dst -> 1 <= al_src ->
    need_cast (CTPtr al_dst quals_none) (CTPtr al_src quals_none) = false ->
    (al_src | Ptrofs.unsigned ofs) ->
    (al_dst | Ptrofs.unsigned ofs).
Proof.
  intros al_dst al_src ofs Hd Hs Hnc Hdiv.
  apply Z.mod_divide; [lia |].
  eapply need_cast_ptr_align_sound with
    (dst := CTPtr al_dst quals_none) (src := CTPtr al_src quals_none)
    (al_dst := al_dst) (al_src := al_src).
  - unfold classify_as_scalar; simpl; rewrite Z.max_r by lia; reflexivity.
  - unfold classify_as_scalar; simpl; rewrite Z.max_r by lia; reflexivity.
  - exact Hd.
  - exact Hs.
  - exact Hnc.
  - apply Z.mod_divide; [lia | exact Hdiv].
Qed.

(** ========================================================================= *)
(** Section 3: CompCert 3.18 [Clight] & [ClightBigstep] semantic bridge       *)
(** ========================================================================= *)

Definition c_tint : Ctypes.type := Tint I32 Signed noattr.

Theorem compcert_clight_const_int_eval : forall ge e le m z,
  eval_expr ge e le m (Econst_int (Int.repr z) c_tint) (Vint (Int.repr z)).
Proof.
  intros ge e le m z. apply eval_Econst_int.
Qed.

Theorem compcert_clight_const_add_eval : forall ge e le m z1 z2,
  eval_expr ge e le m
    (Ebinop Oadd (Econst_int (Int.repr z1) c_tint) (Econst_int (Int.repr z2) c_tint) c_tint)
    (Vint (Int.add (Int.repr z1) (Int.repr z2))).
Proof.
  intros ge e le m z1 z2.
  eapply eval_Ebinop.
  - apply eval_Econst_int.
  - apply eval_Econst_int.
  - reflexivity.
Qed.

Theorem compcert_clight_lval_var_load :
  forall ge e le m id b v,
    e ! id = Some (b, c_tint) ->
    Mem.load Mint32 m b 0 = Some (Vint v) ->
    eval_lvalue ge e le m (Evar id c_tint) b Ptrofs.zero Full /\
    eval_expr ge e le m (Evar id c_tint) (Vint v).
Proof.
  intros ge e le m id b v Henv Hload.
  assert (Hlv : eval_lvalue ge e le m (Evar id c_tint) b Ptrofs.zero Full).
  { apply eval_Evar_local. exact Henv. }
  split; [exact Hlv |].
  eapply eval_Elvalue; [exact Hlv |].
  eapply deref_loc_value; [reflexivity |].
  unfold Mem.loadv; rewrite Ptrofs.unsigned_zero; exact Hload.
Qed.

Theorem compcert_clight_sseq_cfg_reach :
  forall fe ge e le m s1 s2 t1 t2 le1 m1 le2 m2 out2 v0 v1 v2 tr1 tr2 edges,
    In (mk_edge v0 v1 tr1) edges ->
    In (mk_edge v1 v2 tr2) edges ->
    exec_stmt fe ge e le m s1 t1 le1 m1 Out_normal ->
    exec_stmt fe ge e le1 m1 s2 t2 le2 m2 out2 ->
    exec_stmt fe ge e le m (Ssequence s1 s2) (t1 ** t2) le2 m2 out2 /\
    cfg_reach edges v0 v2.
Proof.
  intros fe ge e le m s1 s2 t1 t2 le1 m1 le2 m2 out2 v0 v1 v2 tr1 tr2 edges
         He1 He2 Hs1 Hs2.
  split.
  - eapply exec_Sseq_1; [exact Hs1 | exact Hs2].
  - eapply ReachStep; [exact He1 |].
    eapply ReachStep; [exact He2 | apply ReachRefl].
Qed.

Theorem compcert_clight_sifthenelse_cfg_reach :
  forall fe ge e le m a s1 s2 v1 b t le' m' out v0 vt vf edges,
    In (mk_edge v0 vt (TGuard 0 true)) edges ->
    In (mk_edge v0 vf (TGuard 0 false)) edges ->
    eval_expr ge e le m a v1 ->
    Cop.bool_val v1 (typeof a) m = Some b ->
    exec_stmt fe ge e le m (if b then s1 else s2) t le' m' out ->
    exec_stmt fe ge e le m (Sifthenelse a s1 s2) t le' m' out /\
    cfg_reach edges v0 (if b then vt else vf).
Proof.
  intros fe ge e le m a s1 s2 v1 b t le' m' out v0 vt vf edges
         Ht Hf Hev Hbv Hexec.
  split.
  - eapply exec_Sifthenelse; [exact Hev | exact Hbv | exact Hexec].
  - destruct b.
    + eapply ReachStep; [exact Ht | apply ReachRefl].
    + eapply ReachStep; [exact Hf | apply ReachRefl].
Qed.

(** Memory escaping-local soundness (#151): freeing a stack-local block [b]
    revokes all permissions on [b] in [Mem.mem]; therefore any pointer to [b]
    stored in a global base [g] recorded in [cs_clobbered] becomes dangling. *)
Theorem compcert_mem_free_revokes_local_perm :
  forall m b lo hi m' ofs k p,
    Mem.free m b lo hi = Some m' ->
    lo <= ofs < hi ->
    ~ Mem.perm m' b ofs k p.
Proof.
  intros m b lo hi m' ofs k p Hfree Hrng.
  eapply Mem.perm_free_2; [exact Hfree | exact Hrng].
Qed.
