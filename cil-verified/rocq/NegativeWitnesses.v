(** * NegativeWitnesses: refutations of the live Frama-C CIL defects

    For every defect confirmed live on Frama-C 35.0~~dev (Bromine, commit
    438c6df4c2) by [../diff/run_diff.sh], this file proves a pair:
    - [refute_buggy_<stem>]: the faithful upstream model violates the
      specification (stated as a negation);
    - [fixed_<stem>_satisfies_spec]: the verified model satisfies it;
    and, where useful, [companion_<stem>_*] theorems on the concrete witness.

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=constfold_overflow_wrap class=bug lines=src/kernel/services/ast_queries/cil.ml:3690-3693,src/kernel/services/ast_queries/cil.ml:3847-3853,src/kernel/services/ast_queries/cil.ml:3862-3880,src/kernel/services/ast_queries/cil.ml:3891-3893,src/kernel/services/ast_queries/cil.ml:2499 diff=bug_constfold_overflow_wrap
    WITNESS stem=constfold_absorb_ub class=bug lines=src/kernel/services/ast_queries/cil.ml:3854-3861,src/kernel/services/ast_queries/cil.ml:3881-3884,src/kernel/services/ast_queries/cil.ml:3894-3897,src/kernel/services/ast_queries/cil.ml:3904-3907 diff=bug_constfold_absorb_ub
    WITNESS stem=constfold_int_to_float_double_round class=bug lines=src/kernel/services/ast_queries/cil.ml:3766-3773 diff=bug_constfold_int_to_float_double_round
    WITNESS stem=hexfloat_single_double_round class=bug lines=src/lib/floating_point/typed_float.ml:424-437,src/kernel/internals/typing/cabs2cil.ml:5756-5760 diff=bug_hexfloat_single_double_round
    WITNESS stem=const_subst_zero_fallback class=bug lines=src/kernel/internals/typing/substitute_const_globals.ml:66-95,src/kernel/internals/typing/substitute_const_globals.ml:15-22 diff=bug_const_subst_zero_fallback
    WITNESS stem=const_subst_volatile class=bug lines=src/kernel/internals/typing/substitute_const_globals.ml:45-58 diff=bug_const_subst_volatile
    WITNESS stem=desig_brace_reinit_stale class=bug lines=src/kernel/internals/typing/cabs2cil.ml:8200-8222,src/kernel/internals/typing/cabs2cil.ml:8262-8278,src/kernel/internals/typing/cabs2cil.ml:2810-2928 diff=bug_desig_brace_reinit_stale
    WITNESS stem=union_multi_designator_rejected class=bug lines=src/kernel/internals/typing/cabs2cil.ml:3084-3105 diff=bug_union_multi_designator_rejected
    WITNESS stem=sizeof_vla_call_rejected class=bug lines=src/kernel/internals/typing/cabs2cil.ml:7062-7071 diff=bug_sizeof_vla_call_rejected
    WITNESS stem=constexpr_lnot_logic_rejected class=bug lines=src/kernel/internals/typing/cabs2cil.ml:7701-7709,src/kernel/internals/typing/cabs2cil.ml:7676-7691,src/kernel/internals/typing/cabs2cil.ml:5383-5388 diff=bug_constexpr_lnot_logic_rejected
    WITNESS stem=packed_zero_width_bitfield_layout class=bug lines=src/kernel/services/ast_queries/cil.ml:3352-3366,src/kernel/services/ast_queries/cil.ml:3367-3376,src/kernel/services/ast_queries/cil.ml:3244-3248 diff=bug_packed_zero_width_bitfield_layout
    WITNESS stem=constfold_logical_unnormalized class=bug lines=src/kernel/services/ast_queries/cil.ml:3940-3949,src/kernel/services/ast_queries/cil.ml:3741-3749,src/kernel/services/ast_queries/cil.ml:2443-2466 diff=bug_constfold_logical_unnormalized

    Paths are relative to the root of the Frama-C source tree
    (git 438c6df4c2).  Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From compcert.lib Require Import Integers Floats.
From CilVerified Require Import CilTypes CilConstFold CilFloatFold CilLayout CilInit.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Folded overflow / [MIN / -1] truncated by [kinteger64] (soundness)      *)
(* ========================================================================= *)

(** A folder is sound on constant operands when folding preserves the
    strict C99 meaning (value, or undefined behavior). *)
Definition const_operands_spec (F : expr -> expr) : Prop :=
  forall rho op a b ko k,
    eval x86_64 rho (F (EBin op (EConst a ko) (EConst b ko) ko k)) =
    eval x86_64 rho (EBin op (EConst a ko) (EConst b ko) ko k).

Theorem refute_buggy_constfold_overflow_wrap : ~ const_operands_spec (const_fold_upstream x86_64).
Proof.
  intro H. specialize (H (fun _ => 0) OAdd 2147483647 1 IInt IInt). vm_compute in H. discriminate.
Qed.

Theorem fixed_constfold_overflow_wrap_satisfies_spec : const_operands_spec (const_fold x86_64).
Proof. intros rho op a b ko k. apply const_fold_sound, x86_64_wf. Qed.

(** The four live shapes: [INT_MAX + 1], [INT_MIN / -1], [INT_MIN % -1],
    [1 << 31] and [-INT_MIN]: undefined in C99, folded by upstream to
    [INT_MIN], [INT_MIN], [0], [INT_MIN], [INT_MIN]; never folded by the
    verified folder. *)
Theorem companion_constfold_overflow_wrap_shapes :
  let rho := fun _ : nat => 0 in
  let add := EBin OAdd (EConst 2147483647 IInt) (EConst 1 IInt) IInt IInt in
  let dv := EBin ODiv (EConst (-2147483648) IInt) (EConst (-1) IInt) IInt IInt in
  let md := EBin OMod (EConst (-2147483648) IInt) (EConst (-1) IInt) IInt IInt in
  let sh := EBin OShl (EConst 1 IInt) (EConst 31 IInt) IInt IInt in
  let ng := EUn ONeg (EConst (-2147483648) IInt) IInt in
  eval x86_64 rho add = None /\ const_fold_upstream x86_64 add = EConst (-2147483648) IInt /\
  eval x86_64 rho dv = None /\ const_fold_upstream x86_64 dv = EConst (-2147483648) IInt /\
  eval x86_64 rho md = None /\ const_fold_upstream x86_64 md = EConst 0 IInt /\
  eval x86_64 rho sh = None /\ const_fold_upstream x86_64 sh = EConst (-2147483648) IInt /\
  eval x86_64 rho ng = None /\ const_fold_upstream x86_64 ng = EConst (-2147483648) IInt /\
  const_fold x86_64 add = add /\ const_fold x86_64 dv = dv /\ const_fold x86_64 md = md /\
  const_fold x86_64 sh = sh /\ const_fold x86_64 ng = ng.
Proof. vm_compute. repeat split. Qed.

(* ========================================================================= *)
(* 2. Absorbing rules drop an operand with undefined behavior (soundness)     *)
(* ========================================================================= *)

Definition absorb_spec (F : expr -> expr) : Prop :=
  forall rho op e, eval x86_64 rho (F (EBin op (EConst 0 IInt) e IInt IInt)) =
                   eval x86_64 rho (EBin op (EConst 0 IInt) e IInt IInt).

Definition x_div_0 : expr := EBin ODiv (EVar 0 IInt) (EConst 0 IInt) IInt IInt.

Theorem refute_buggy_constfold_absorb_ub : ~ absorb_spec (const_fold_upstream x86_64).
Proof.
  intro H. specialize (H (fun _ => 0) OMul x_div_0). vm_compute in H. discriminate.
Qed.

Theorem fixed_constfold_absorb_ub_satisfies_spec : absorb_spec (const_fold x86_64).
Proof. intros rho op e. apply const_fold_sound, x86_64_wf. Qed.

(** [0 << (y - 1)] with [y == 0], [0 & (x / 0)]: folded to [0] by upstream. *)
Theorem companion_constfold_absorb_ub_shapes :
  let rho := fun _ : nat => 0 in
  let shl := EBin OShl (EConst 0 IInt) (EBin OSub (EVar 0 IInt) (EConst 1 IInt) IInt IInt) IInt IInt in
  let band := EBin OBAnd (EConst 0 IInt) x_div_0 IInt IInt in
  eval x86_64 rho shl = None /\ const_fold_upstream x86_64 shl = EConst 0 IInt /\
  eval x86_64 rho band = None /\ const_fold_upstream x86_64 band = EConst 0 IInt /\
  const_fold x86_64 (EBin OMul (EConst 0 IInt) (EVar 3 IInt) IInt IInt) = EConst 0 IInt.
Proof. vm_compute. repeat split. Qed.

(* ========================================================================= *)
(* 3. Integer to [float] folded with two roundings (soundness)                *)
(* ========================================================================= *)

(** C99 6.3.1.4p2 / [Cop.sem_cast]: one rounding of the integer value. *)
Definition long_to_single_spec (F : Z -> float32) : Prop :=
  forall n, F n = Float32.of_long (Int64.repr n).

Theorem refute_buggy_constfold_int_to_float_double_round :
  ~ long_to_single_spec fold_long_to_single_upstream.
Proof.
  intro H. pose proof (H dr_witness) as E.
  pose proof long_to_single_witness as [_ [W1 W2]].
  unfold fold_long_to_single in W1. rewrite <- E in W1. rewrite W1 in W2. discriminate.
Qed.

Theorem fixed_constfold_int_to_float_double_round_satisfies_spec :
  long_to_single_spec fold_long_to_single.
Proof. intros n. reflexivity. Qed.

(** [(float)(2^54 + 2^30 + 1)]: binary32 bits [0x5A800001] (one rounding,
    gcc and clang) versus [0x5A800000] (upstream, through [binary64]). *)
Theorem companion_constfold_int_to_float_double_round_bits :
  dr_witness = 2 ^ 54 + 2 ^ 30 + 1 /\
  single_bits (fold_long_to_single dr_witness) = 1518338049 /\
  single_bits (fold_long_to_single_upstream dr_witness) = 1518338048.
Proof. exact long_to_single_witness. Qed.

(* ========================================================================= *)
(* 4. Hexadecimal [float] literal rounded through [binary64] (soundness)      *)
(* ========================================================================= *)

(** C99 6.4.4.2p3: the literal is the representable value nearest to the
    exact one ([Float32.from_parsed] = Flocq's correctly rounded parse). *)
Definition hex_single_spec (P : positive -> Z -> float32) : Prop :=
  forall m e, P m e = Float32.from_parsed 2 m e.

Theorem refute_buggy_hexfloat_single_double_round : ~ hex_single_spec parse_hex_single_upstream.
Proof.
  intro H. pose proof (H hex_witness_m hex_witness_e) as E.
  pose proof hex_single_witness as [_ [W1 W2]].
  unfold parse_hex_single in W1. rewrite <- E in W1. rewrite W1 in W2. discriminate.
Qed.

Theorem fixed_hexfloat_single_double_round_satisfies_spec : hex_single_spec parse_hex_single.
Proof. intros m e. reflexivity. Qed.

(** [0x1.0000010000000000000001p0f]: binary32 bits [0x3F800001] (gcc and
    clang) versus [0x3F800000] ([1.0f], upstream). *)
Theorem companion_hexfloat_single_double_round_bits :
  Zpos hex_witness_m = 2 ^ 88 + 2 ^ 64 + 1 /\
  single_bits (parse_hex_single hex_witness_m hex_witness_e) = 1065353217 /\
  single_bits (parse_hex_single_upstream hex_witness_m hex_witness_e) = 1065353216.
Proof. exact hex_single_witness. Qed.

(* ========================================================================= *)
(* 5. [const] substitution falls back to [0] (soundness, [-constfold])        *)
(* ========================================================================= *)

Definition subst_spec_nonvolatile (S : list cglobal -> rexp -> rexp) : Prop :=
  forall gs vol rho e, Forall (fun g => cg_volatile g = false) gs ->
    eval_r gs vol rho (S gs e) = eval_r gs vol rho e.

Definition gs_tab_nv : list cglobal := [mk_cglobal true false [10; 20; 30]].

Theorem refute_buggy_const_subst_zero_fallback : ~ subst_spec_nonvolatile subst_upstream.
Proof.
  intro H. specialize (H gs_tab_nv (fun _ => 0) (fun _ => 1) (RRead 0 (RVar 0))
                         ltac:(repeat constructor)).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_const_subst_zero_fallback_satisfies_spec : subst_spec_nonvolatile subst.
Proof. intros gs vol rho e _. apply subst_sound. Qed.

(** Out of bounds: [tab[5]] is undefined, upstream substitutes [0]. *)
Theorem companion_const_subst_zero_fallback_oob :
  eval_r gs_tab_nv (fun _ => 0) (fun _ => 0) (RRead 0 (RConst 5)) = None /\
  subst_upstream gs_tab_nv (RRead 0 (RConst 5)) = RConst 0 /\
  subst gs_tab_nv (RRead 0 (RConst 5)) = RRead 0 (RConst 5).
Proof. repeat split. Qed.

(* ========================================================================= *)
(* 6. [const volatile] globals substituted (soundness, [-constfold])          *)
(* ========================================================================= *)

Definition subst_spec (S : list cglobal -> rexp -> rexp) : Prop :=
  forall gs vol rho e, eval_r gs vol rho (S gs e) = eval_r gs vol rho e.

Definition gs_hw : list cglobal := [mk_cglobal true true [5]].

Theorem refute_buggy_const_subst_volatile : ~ subst_spec subst_upstream.
Proof.
  intro H. specialize (H gs_hw (fun _ => 7) (fun _ => 0) (RRead 0 (RConst 0))).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_const_subst_volatile_satisfies_spec : subst_spec subst.
Proof. intros gs vol rho e. apply subst_sound. Qed.

(** [const volatile int hw = 5;] read while the hardware holds [7]: upstream
    substitutes the initializer, the verified substitution keeps the read. *)
Theorem companion_const_subst_volatile_values :
  subst_upstream gs_hw (RRead 0 (RConst 0)) = RConst 5 /\
  subst gs_hw (RRead 0 (RConst 0)) = RRead 0 (RConst 0).
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* 7. Brace re-initialization keeps stale sub-initializers (soundness)        *)
(* ========================================================================= *)

(** C11 6.7.9p19 as implemented by gcc and clang: for any object type [t]
    and subobject path [p], after a brace initializer for [p], the subobject
    at [p] holds exactly what that brace list gives, whatever came before. *)
Definition reinit_spec (E : otype -> list (list nat * init) -> option oval) : Prop :=
  forall t p pre inner v v',
    E t (pre ++ [(p, IBrace inner)]) = Some v ->
    E t [(p, IBrace inner)] = Some v' ->
    get_at t v p = get_at t v' p.

Theorem refute_buggy_desig_brace_reinit_stale : ~ reinit_spec initialize_upstream.
Proof.
  intro H.
  specialize (H t_I [1]%nat [([1; 1]%nat, IExpr 5)] [([0]%nat, IExpr 7)] (v_I 0 7 5 0) (v_I 0 7 0 0)
                eq_refl eq_refl).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_desig_brace_reinit_stale_satisfies_spec : reinit_spec initialize.
Proof.
  intros t p pre inner v v' H H'. unfold initialize in H, H'. rewrite elab_brace_go in H, H'.
  rewrite go_items_app in H.
  destruct (go_items true false t (if true then zero t else zero t) pre) as [acc|] eqn:G;
    [|discriminate].
  rewrite go_items_single in H, H'.
  apply get_set_same_typed in H as [t1 [old1 [nw1 [Pt1 [F1 G1]]]]].
  apply get_set_same_typed in H' as [t2 [old2 [nw2 [Pt2 [F2 G2]]]]].
  rewrite Pt1 in Pt2. inversion Pt2; subst t2.
  rewrite (elab_brace_independent false t1 old1 old2 inner) in F1.
  rewrite F1 in F2. inversion F2; subst nw2. rewrite G1, G2. reflexivity.
Qed.

Theorem companion_desig_brace_reinit_stale_values :
  initialize t_I items_I = Some (v_I 0 7 0 0) /\ initialize_upstream t_I items_I = Some (v_I 0 7 5 0).
Proof. exact desig_reinit_example. Qed.

(* ========================================================================= *)
(* 8. Second designated union member rejected (front-end defect)              *)
(* ========================================================================= *)

(** C99 6.7.8p17-19: in any union, initializing a second designated scalar
    member succeeds and the last designator wins. *)
Definition union_spec (E : otype -> list (list nat * init) -> option oval) : Prop :=
  forall ts i j z1 z2,
    nth_error ts i = Some OScalar -> nth_error ts j = Some OScalar ->
    E (OUnion ts) [([i], IExpr z1); ([j], IExpr z2)] = Some (VUnion (Some j) (VScalar z2)).

Theorem refute_buggy_union_multi_designator_rejected : ~ union_spec initialize_upstream.
Proof.
  intro H. specialize (H [OScalar; OScalar] 1%nat 0%nat 1 9 eq_refl eq_refl).
  vm_compute in H. discriminate.
Qed.

Theorem fixed_union_multi_designator_rejected_satisfies_spec : union_spec initialize.
Proof.
  intros ts i j z1 z2 Hi Hj.
  unfold initialize, elab. simpl. rewrite Hi. simpl. rewrite Hj.
  destruct (Nat.eqb j i); reflexivity.
Qed.

Theorem companion_union_multi_designator_rejected_values :
  initialize t_U items_U = Some (VUnion (Some 0%nat) (VScalar 9)) /\
  initialize_upstream t_U items_U = None.
Proof. exact union_last_wins_example. Qed.

(* ========================================================================= *)
(* 9. [sizeof] of a VLA type with a call in its size rejected (front-end)     *)
(* ========================================================================= *)

Definition sizeof_spec (S : Z -> bool -> bool -> Z -> option (Z * nat)) : Prop :=
  forall elem has_call n, S elem true has_call n = Some (elem * n, 1%nat).

Definition sizeof_array_calls (elem : Z) (vla _has_call : bool) (n : Z) : option (Z * nat) :=
  sizeof_array elem vla n.

Theorem refute_buggy_sizeof_vla_call_rejected : ~ sizeof_spec sizeof_array_upstream.
Proof. intro H. specialize (H 4 true 3). vm_compute in H. discriminate. Qed.

Theorem fixed_sizeof_vla_call_rejected_satisfies_spec : sizeof_spec sizeof_array_calls.
Proof. intros elem hc n. reflexivity. Qed.

(** [sizeof(int[f()])] with [f() == 3]: 12 bytes and one call (gcc and
    clang); upstream rejects the expression. *)
Theorem companion_sizeof_vla_call_rejected_values :
  sizeof_array_calls 4 true true 3 = Some (12, 1%nat) /\ sizeof_array_upstream 4 true true 3 = None.
Proof. split; reflexivity. Qed.

(* ========================================================================= *)
(* 10. Logical negation left of && / || rejected in constant expressions     *)
(*     (front-end defect found by the Part C seeded campaign)                *)
(* ========================================================================= *)

Definition cond_spec (E : cexp -> option Z) : Prop := forall c, E c = Some (cval c).

Theorem refute_buggy_constexpr_lnot_logic_rejected : ~ cond_spec cond_const_upstream.
Proof. intro H. specialize (H (COr (CNot (CLit 1)) (CLit 0))). vm_compute in H. discriminate. Qed.

Theorem fixed_constexpr_lnot_logic_rejected_satisfies_spec : cond_spec cond_const.
Proof. intro c. reflexivity. Qed.

(** The live shapes: rejected with the negation on the left, folded with it
    on the right or alone. *)
Theorem companion_constexpr_lnot_logic_rejected_shapes :
  cond_const_upstream (COr (CNot (CLit 1)) (CLit 0)) = None /\
  cond_const_upstream (CAnd (CNot (CLit 0)) (CLit 1)) = None /\
  cond_const_upstream (COr (CLit 0) (CNot (CLit 1))) = Some 0 /\
  cond_const_upstream (CAnd (CLit 1) (CNot (CLit 0))) = Some 1 /\
  cond_const_upstream (CNot (CLit 1)) = Some 0 /\
  cond_const (COr (CNot (CLit 1)) (CLit 0)) = Some 0.
Proof. repeat split; reflexivity. Qed.

(* ========================================================================= *)
(* 11. Zero-width bit-field in a packed structure (layout defect found by    *)
(*     the Part C seeded campaign)                                           *)
(* ========================================================================= *)

(** [struct __attribute__((packed)) P1 { char a; int : 0; char b; }] and
    [struct __attribute__((packed)) P2 { char a : 3; long long : 0; char b; }]:
    gcc 14.2.0 and clang 19.1.7 give sizeof 5 / 9 and b at byte 4 / 8. *)
Definition zw_P1 : list fdesc := [c8; bit_fd md IInt 0; c8].
Definition zw_P2 : list fdesc := [bit_fd md IChar 3; bit_fd md ILongLong 0; c8].

(** Same root cause (packed member alignment 1 used for bit-fields), nonzero
    widths: [struct __attribute__((packed)) P3 { unsigned char a : 7;
    unsigned b : 31; unsigned char c : 2; }] and [P4 { _Bool a : 1;
    unsigned short b : 14; unsigned short c : 16; }]: gcc packs every
    bit-field at the next bit (size 5, c at bit 38; c at bit 15). *)
Definition zw_P3 : list fdesc := [bit_fd md IUChar 7; bit_fd md IUInt 31; bit_fd md IUChar 2].
Definition zw_P4 : list fdesc := [bit_fd md IBool 1; bit_fd md IUShort 14; bit_fd md IUShort 16].

(** General System V gcc packed bit-field rules (verified against gcc 14.2.0
    and clang 19.1.7 in Parts A and C):
    (1) a zero-width bit-field aligns its placement offset to [8 * fd_align f]
        even inside a packed struct;
    (2) a positive-width bit-field in a packed struct is placed contiguously
        at the end of the preceding member (no byte-boundary jump). *)
Definition packed_bitfield_spec (OF : bool -> list fdesc -> list (Z * Z)) : Prop :=
  (forall pre f post,
     Forall fd_wf pre -> fd_wf f -> fd_bits f = Some 0 ->
     fst (nth (length pre) (OF true (pre ++ f :: post)) (0, 0)) mod (8 * fd_align f) = 0) /\
  (forall pre f1 f2 post w2,
     Forall fd_wf pre -> fd_wf f1 -> fd_wf f2 ->
     fd_bits f2 = Some w2 -> 0 < w2 ->
     let l := OF true (pre ++ f1 :: f2 :: post) in
     fst (nth (S (length pre)) l (0, 0)) =
     fst (nth (length pre) l (0, 0)) + snd (nth (length pre) l (0, 0))).

Theorem refute_buggy_packed_zero_width_bitfield_layout :
  ~ packed_bitfield_spec field_offsets_upstream.
Proof.
  intros [Hzw _].
  specialize (Hzw [c8] (bit_fd md IInt 0) [c8]
                  ltac:(repeat constructor; simpl; lia)
                  ltac:(unfold fd_wf; simpl; lia)
                  eq_refl).
  vm_compute in Hzw. discriminate.
Qed.

Theorem fixed_packed_zero_width_bitfield_layout_satisfies_spec :
  packed_bitfield_spec field_offsets.
Proof.
  split.
  - intros pre f post _ Hf Hb.
    unfold field_offsets. rewrite (proj1 (layout_from_app true pre (f :: post) 0)).
    rewrite app_nth2 by (rewrite layout_length; lia).
    rewrite layout_length, Nat.sub_diag.
    set (cur := snd (layout_from true 0 pre)).
    cbn [layout_from]. unfold place. rewrite Hb. cbn [Z.eqb].
    destruct (layout_from true (align_up cur (8 * fd_align f) + 0) post) as [l e].
    cbn [fst nth]. apply align_up_mod. destruct Hf as [_ [Hal _]]. lia.
  - intros pre f1 f2 post w2 _ _ _ Hb2 Hw2 l.
    unfold l, field_offsets. rewrite (proj1 (layout_from_app true pre (f1 :: f2 :: post) 0)).
    rewrite !app_nth2 by (rewrite layout_length; lia).
    rewrite layout_length, Nat.sub_diag.
    replace (S (length pre) - length pre)%nat with 1%nat by lia.
    set (cur := snd (layout_from true 0 pre)). simpl.
    destruct (place true cur f1) as [o1 w1]. simpl.
    unfold place. rewrite Hb2.
    rewrite (proj2 (Z.eqb_neq w2 0) ltac:(lia)).
    destruct (layout_from true (o1 + w1 + w2) post). reflexivity.
Qed.

(** The four live packed-struct witnesses ([P1]..[P4]): gcc 14.2.0 and
    clang 19.1.7 agree with the verified layout and disagree with upstream. *)
Theorem companion_packed_zero_width_bitfield_layout_examples :
  struct_size true 0 zw_P1 = 5 /\ struct_size_upstream true 0 zw_P1 = 2 /\
  struct_size true 0 zw_P2 = 9 /\ struct_size_upstream true 0 zw_P2 = 2 /\
  nth 2 (field_offsets true zw_P1) (0, 0) = (32, 8) /\
  nth 2 (field_offsets true zw_P2) (0, 0) = (64, 8) /\
  struct_size true 0 zw_P3 = 5 /\ nth 2 (field_offsets true zw_P3) (0, 0) = (38, 2) /\
  nth 2 (field_offsets true zw_P4) (0, 0) = (15, 16).
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Without [packed], upstream already computes the verified layout. *)
Theorem companion_packed_zero_width_bitfield_layout_unpacked_agree : forall alignas fs,
  struct_size_upstream false alignas fs = struct_size false alignas fs /\
  field_offsets_upstream false fs = field_offsets false fs.
Proof. exact upstream_layout_unpacked_agree. Qed.

(* ========================================================================= *)
(* 12. [&&] / [||] with a constant operand folded to the other operand       *)
(*     (cil.ml:3940-3949; found by the Part D probe, live under              *)
(*     -keep-logical-operators -constfold)                                   *)
(* ========================================================================= *)

(** Folding must preserve the value of every expression without undefined
    behavior. *)
Definition defined_value_spec (F : expr -> expr) : Prop :=
  forall rho e, eval x86_64 rho e <> None -> eval x86_64 rho (F e) = eval x86_64 rho e.

Definition land_5_7 : expr := EBin OLAnd (EConst 5 IInt) (EConst 7 IInt) IInt IInt.

Theorem refute_buggy_constfold_logical_unnormalized :
  ~ defined_value_spec (const_fold_upstream x86_64).
Proof.
  intro H. specialize (H (fun _ => 0) land_5_7).
  vm_compute in H. specialize (H ltac:(discriminate)). discriminate H.
Qed.

Theorem fixed_constfold_logical_unnormalized_satisfies_spec :
  defined_value_spec (const_fold x86_64).
Proof. intros rho e _. apply const_fold_sound. apply x86_64_wf. Qed.

(** The live shapes: [(y * 0 + 5) && 7] folds to [7], [y * 0 || 80] to
    [80] (with its [unsigned long long] kind when the constant has one), and
    the upstream truncation of a cast to [_Bool] (API level: the C front end
    normalizes such casts before folding). *)
Theorem companion_constfold_logical_unnormalized_shapes :
  const_fold_upstream x86_64
    (EBin OLAnd (EBin OAdd (EBin OMul (EVar 0 IInt) (EConst 0 IInt) IInt IInt) (EConst 5 IInt) IInt IInt)
       (EConst 7 IInt) IInt IInt) = EConst 7 IInt /\
  const_fold_upstream x86_64 (EBin OLOr (EConst 0 IInt) (EConst 80 IULongLong) IInt IInt) = EConst 80 IULongLong /\
  eval x86_64 (fun _ => 0) (EBin OLOr (EConst 0 IInt) (EConst 80 IULongLong) IInt IInt) = Some 1 /\
  const_fold_upstream x86_64 (ECast IBool (EConst 256 IInt)) = EConst 0 IBool /\
  eval x86_64 (fun _ => 0) (ECast IBool (EConst 256 IInt)) = Some 1.
Proof. repeat split; reflexivity. Qed.
