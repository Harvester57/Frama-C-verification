(** * NegativeWitnesses: refutations of the live Frama-C E-ACSL defects

    For every defect confirmed live on Frama-C 35.0~~dev (Bromine, commit
    438c6df) by [../diff/run_diff.sh], this file proves a pair:
    - [refute_buggy_<stem>]: the faithful upstream model violates the
      specification (stated as a negation);
    - [fixed_<stem>_satisfies_spec]: the verified model satisfies it;
    and, where useful, [companion_<stem>_*] theorems on the concrete witness.

    Catalogue (one line per defect; parsed by verify.sh gate 6):

    WITNESS stem=float_literal_trunc class=bug lines=code_generator/translate_terms.ml:125-128,floating_point.ml:123-130,cil_printer.ml:640-648 diff=bug_float_literal_trunc
    WITNESS stem=initialized_empty_range class=bug lines=e_acsl_segment_observation_model.c:222-235,e_acsl_bittree_observation_model.c:176 diff=bug_initialized_empty_range
    WITNESS stem=tif_register_unguarded class=bug lines=code_generator/translate_terms.ml:829-850,code_generator/translate_terms.ml:464-468 diff=bug_tif_register_unguarded
    WITNESS stem=range_size_stale_n2 class=bug lines=code_generator/memory_translate.ml:219-227,code_generator/memory_translate.ml:262-280 diff=bug_range_size_stale_n2
    WITNESS stem=quantif_guard_stale_bound class=bug lines=code_generator/loops.ml:326-346,code_generator/translate_utils.ml:197 diff=bug_quantif_guard_stale_bound
    WITNESS stem=real_cast_arith_crash class=bug lines=code_generator/translate_terms.ml:541-559,analyses/typing.ml diff=bug_real_cast_arith_crash
    WITNESS stem=ull_bitfield_gmp_crash class=bug lines=code_generator/gmp.ml:100-112,code_generator/translate_terms.ml:963-971 diff=bug_ull_bitfield_gmp_crash
    WITNESS stem=rem_int_min_overflow class=bug lines=analyses/interval.ml:340 diff=bug_rem_int_min_overflow
    WITNESS stem=exists_conjunct_dropped class=bug lines=analyses/bound_variables.ml:578-604,analyses/bound_variables.ml:613-640 diff=bug_exists_conjunct_dropped
    WITNESS stem=runtime_shadow_misaligned class=bug lines=e_acsl_segment_tracking.c:288-291,e_acsl_segment_tracking.c:485,e_acsl_segment_tracking.c:507 diff=bug_runtime_shadow_misaligned
    WITNESS stem=real_const_notation class=bug lines=code_generator/gmp.ml:311-369 diff=dropin_real_const_notation
    WITNESS stem=rational_cast_double_rounding class=bug lines=code_generator/gmp.ml:392-430 diff=dropin_rational_cast_double_rounding

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Reals Lra Bool List Lia QArith.
From Flocq Require Import Core IEEE754.BinarySingleNaN.
From EacslVerified Require Import EacslTypes EacslTyping EacslMemory EacslTranslate EacslFloat.

Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* 1. Float literal printed with 12 significant digits (soundness)            *)
(* ========================================================================= *)

(** A literal translation is sound when the generated C comparison of a
    finite double with the literal is the ACSL real comparison. *)
Definition literal_spec (emit : f64 -> f64) : Prop :=
  forall x l, BinarySingleNaN.is_finite x = true -> BinarySingleNaN.is_finite l = true ->
    (c_feq x (emit l) = true <-> B2R x = B2R l).

Theorem refute_buggy_float_literal_trunc : ~ literal_spec emit_literal_upstream.
Proof.
  intros H. destruct (H f64_0_1f f64_0_1f eq_refl eq_refl) as [_ H2].
  specialize (H2 eq_refl). vm_compute in H2. discriminate.
Qed.

Theorem fixed_float_literal_trunc_satisfies_spec : literal_spec emit_literal.
Proof. intros x l Hx Hl. apply emit_literal_cmp_sound; assumption. Qed.

(** [float f = 0.1f; /*@ assert f != 0.1f; */] passes: the generated check
    [(double)f != 0.10000000149] is true although [f] equals the literal. *)
Theorem companion_float_literal_trunc_false_pass :
  negb (c_feq f64_0_1f (emit_literal_upstream f64_0_1f)) = true /\
  q_eq f64_0_1f f64_0_1f = Some true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem companion_float_literal_trunc_pi :
  negb (c_feq f64_pi (emit_literal_upstream f64_pi)) = true.
Proof. vm_compute. reflexivity. Qed.

(* ========================================================================= *)
(* 2. [\initialized] on an empty range outside a tracked block (soundness)    *)
(* ========================================================================= *)

Definition init_spec (q : mem -> Z -> Z -> bool) : Prop :=
  forall m a n, q m a n = sem_initialized m a n.

(** [int x;] stored at [1000], four bytes, nothing initialized. *)
Definition w_mem : mem := [mk_block 1000 4 true false false (fun _ => false)].

Theorem refute_buggy_initialized_empty_range : ~ init_spec rac_initialized_upstream.
Proof.
  intros H. specialize (H w_mem 1004 0). vm_compute in H. discriminate.
Qed.

Theorem fixed_initialized_empty_range_satisfies_spec : init_spec rac_initialized.
Proof. intros m a n; apply rac_initialized_correct. Qed.

Definition w_state_x : state := mk_state (fun _ => 0) (fun _ => 1000) (fun _ _ => 0) w_mem.

(** [/*@ assert !\initialized(&x + (1 .. 0)); */]: false in ACSL, passes. *)
Definition w_pred_not_init : pred := PNot (PInitialized 0%nat 4 (TInt 1) (TInt 0)).

Theorem companion_initialized_empty_range_false_pass :
  eval_pred w_state_x [] w_pred_not_init = Some false /\
  rac_exec_init_upstream w_state_x w_pred_not_init = ONormal /\
  rac_exec w_state_x w_pred_not_init = OAbort.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* 3. Value registration of conditional-term branches (UB, crash)            *)
(* ========================================================================= *)

Definition regs_spec (regs : pred -> list cexp) : Prop :=
  forall s p, run_regs s (regs p) = true.

(** [int *p = NULL; int c = 0;
     /*@ assert (c != 0 ? *p : 0) == 0; */] *)
Definition w_state_null : state := mk_state (fun _ => 0) (fun _ => 0) (fun _ _ => 0) [].

Definition w_pred_tif : pred :=
  PRel REq (TIf (PRel RNe (TVar 1%nat) (TInt 0)) (TDeref 0%nat 4) (TInt 0)) (TInt 0).

Theorem refute_buggy_tif_register_unguarded : ~ regs_spec regs_pred_upstream.
Proof.
  intros H. specialize (H w_state_null w_pred_tif). vm_compute in H. discriminate.
Qed.

Theorem fixed_tif_register_unguarded_satisfies_spec : regs_spec regs_pred.
Proof. intros s p; apply rac_regs_no_ub. Qed.

Theorem companion_tif_register_unguarded_true_assertion_ub :
  eval_pred w_state_null [] w_pred_tif = Some true /\
  rac_exec_regs_upstream w_state_null w_pred_tif = OUB /\
  rac_exec w_state_null w_pred_tif = ONormal.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* 4. Range size computed with a stale C type for [n2] (UB, crash)           *)
(* ========================================================================= *)

Definition mem_tr_spec (tr : memkind -> nat -> Z -> itv -> itv -> term -> term -> cexp) : Prop :=
  forall s k x esz n1i n2i lo hi, eval_cexp s [] (tr k x esz n1i n2i lo hi) <> RUB.

(** [int *p = malloc(8); int hi = 1;
     /*@ assert \valid(p + (-4611686018427387905 .. hi)); */] *)
Definition w_lo : Z := -4611686018427387905.

Theorem refute_buggy_range_size_stale_n2 : ~ mem_tr_spec tr_mem_upstream.
Proof.
  intros H. apply (H w_state_null MValid 0%nat 4 (mk_itv w_lo w_lo) (mk_itv 1 1) (TInt w_lo) (TInt 1)).
  vm_compute. reflexivity.
Qed.

Theorem fixed_range_size_stale_n2_satisfies_spec : mem_tr_spec tr_mem_typed.
Proof.
  intros s k x esz n1i n2i lo hi. unfold tr_mem_typed, range_size_types.
  rewrite operand_ok_refl. cbn [eval_cexp]. rewrite !tr_term_correct.
  destruct (eval_term s [] lo); simpl; [destruct (eval_term s [] hi); simpl|]; discriminate.
Qed.

Theorem companion_range_size_stale_n2_types :
  range_size_types_upstream 4 (mk_itv w_lo w_lo) (mk_itv 1 1) = (Gmpz, Gmpz, c_int).
Proof. vm_compute. reflexivity. Qed.

(** With the interval of an [int] variable [hi] (its type range), the bug
    still occurs, and the live control [\valid(p + (0 .. hi))] is not
    affected (size typed [long], [hi] typed [int]: a C conversion). *)
Definition w_int_range : itv := mk_itv (-2147483648) 2147483647.

Definition ub_of3 (t : cty * cty * cty) : bool := let '(c, _, b) := t in operand_ub c b.
Definition ub_of2 (t : cty * cty) : bool := let '(c, b) := t in operand_ub c b.

Theorem companion_range_size_stale_n2_int_variable :
  ub_of3 (range_size_types_upstream 4 (mk_itv w_lo w_lo) w_int_range) = true /\
  ub_of3 (range_size_types_upstream 4 (mk_itv 0 0) w_int_range) = false.
Proof. split; vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* 5. Quantifier guard compares a GMP counter with a C bound (UB, crash)     *)
(* ========================================================================= *)

Definition forall_tr_spec
  (tr : option (Z * bool) -> itv -> itv -> term -> term -> pred -> cexp) : Prop :=
  forall s b li hi_ lo hi body, eval_cexp s [] (tr b li hi_ lo hi body) <> RUB.

Definition w_llmax1 : Z := 9223372036854775806.

(** [/*@ assert \forall long long i;
       LLONG_MAX - 1 <= i <= LLONG_MAX - 1 ==> i > 0; */] *)
Definition w_body : pred := PRel RGt (TBound 0%nat) (TInt 0).

Theorem refute_buggy_quantif_guard_stale_bound : ~ forall_tr_spec tr_forall_upstream.
Proof.
  intros H. apply (H w_state_null (Some (64, true)) (mk_itv w_llmax1 w_llmax1)
                     (mk_itv w_llmax1 w_llmax1) (TInt w_llmax1) (TInt w_llmax1) w_body).
  vm_compute. reflexivity.
Qed.

Theorem fixed_quantif_guard_stale_bound_satisfies_spec : forall_tr_spec tr_forall_typed.
Proof.
  intros s b li hi_ lo hi body. rewrite tr_forall_typed_correct, tr_pred_correct.
  destruct (eval_pred s [] (PForall lo hi body)) as [[|]|]; discriminate.
Qed.

Theorem companion_quantif_guard_stale_bound_true_assertion :
  eval_pred w_state_null [] (PForall (TInt w_llmax1) (TInt w_llmax1) w_body) = Some true /\
  quantif_guard_types_upstream (Some (64, true)) (mk_itv w_llmax1 w_llmax1)
    (mk_itv w_llmax1 w_llmax1) = (Gmpz, c_long).
Proof. split; vm_compute; reflexivity. Qed.

(** The model agrees with the live controls: [long long] on [0 .. 10],
    [int] on [INT_MAX - 1 .. INT_MAX] and [unsigned long long] on
    [ULLONG_MAX - 1 .. ULLONG_MAX] are well typed. *)
Theorem companion_quantif_guard_stale_bound_controls :
  ub_of2 (quantif_guard_types_upstream (Some (64, true)) (mk_itv 0 0) (mk_itv 10 10)) = false /\
  ub_of2 (quantif_guard_types_upstream (Some (32, true))
            (mk_itv 2147483646 2147483646) (mk_itv 2147483647 2147483647)) = false /\
  ub_of2 (quantif_guard_types_upstream (Some (64, false))
            (mk_itv 18446744073709551614 18446744073709551614)
            (mk_itv 18446744073709551615 18446744073709551615)) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* 6. Arithmetic on a [(real)] cast reaches an integral-only assertion       *)
(* ========================================================================= *)

Definition arith_total_spec (typ : option itv -> ltype -> bool -> cty) : Prop :=
  forall i lt oi, translate_arith_dispatch (typ i lt oi) lt <> None.

(** [int a = 1, b = 2; /*@ assert (real)a / b == 0.5; */] *)
Theorem refute_buggy_real_cast_arith_crash : ~ arith_total_spec real_binop_type_upstream.
Proof.
  intros H. apply (H (Some (mk_itv 0 1)) LReal true). vm_compute. reflexivity.
Qed.

Theorem fixed_real_cast_arith_crash_satisfies_spec : arith_total_spec real_binop_type.
Proof. intros i lt oi; apply real_binop_translation_total. Qed.

(** Live control [a * 0.5]: a real operand, translated upstream. *)
Theorem companion_real_cast_arith_crash_real_operand :
  translate_arith_dispatch (real_binop_type_upstream (Some (mk_itv 0 1)) LReal false) LReal <> None.
Proof. vm_compute. discriminate. Qed.

(* ========================================================================= *)
(* 7. GMP import of an [unsigned long long] bit-field (crash)                *)
(* ========================================================================= *)

Definition gmp_init_spec (f : lval_kind -> cty -> option gmp_init_code) : Prop :=
  forall lk ty, f lk ty <> None.

(** [struct { unsigned long long a:40; } s; /*@ assert s.a + 1 == 6; */] *)
Theorem refute_buggy_ull_bitfield_gmp_crash : ~ gmp_init_spec gmp_init_upstream.
Proof. intros H. apply (H LvBitfield c_ulong). reflexivity. Qed.

Theorem fixed_ull_bitfield_gmp_crash_satisfies_spec : gmp_init_spec gmp_init_verified.
Proof. intros lk ty; apply gmp_init_verified_total. Qed.

(* ========================================================================= *)
(* 8. [INT_MIN % -1] computed in [int] (UB, SIGFPE)                          *)
(* ========================================================================= *)

Definition rem_type_spec (rt : itv -> itv -> cty) : Prop :=
  forall ia ib a b bits sg,
    in_itv ia a -> in_itv ib b -> rt ia ib = CInt bits sg -> c_div_overflow bits sg OMod a b = false.

Definition w_int_min : Z := -2147483648.

Theorem refute_buggy_rem_int_min_overflow : ~ rem_type_spec rem_type_upstream.
Proof.
  intros H.
  assert (Ha : in_itv (mk_itv w_int_min w_int_min) w_int_min) by (unfold in_itv; simpl; lia).
  assert (Hb : in_itv (mk_itv (-1) (-1)) (-1)) by (unfold in_itv; simpl; lia).
  pose proof (H _ _ _ _ 32 true Ha Hb eq_refl) as Hc. vm_compute in Hc. discriminate.
Qed.

Theorem fixed_rem_int_min_overflow_satisfies_spec : rem_type_spec rem_type.
Proof. intros ia ib a b bits sg Ha _ Hty. eapply rem_type_no_div_overflow; eauto. Qed.

(** [volatile int vx = INT_MIN, vy = -1; int x = vx, y = vy;
     /*@ assert x % y == 0; */]: true in ACSL; the [int] evaluation is
    undefined. *)
Definition w_state_rem : state :=
  mk_state (fun v => match v with O => w_int_min | _ => -1 end) (fun _ => 0) (fun _ _ => 0) [].

Theorem companion_rem_int_min_overflow_machine :
  eval_term w_state_rem [] (TBin OMod (TVar 0%nat) (TVar 1%nat)) = Some 0 /\
  machine_eval 32 true w_state_rem [] (TBin OMod (TVar 0%nat) (TVar 1%nat)) = None /\
  machine_eval 64 true w_state_rem [] (TBin OMod (TVar 0%nat) (TVar 1%nat)) = Some 0.
Proof. repeat split; vm_compute; reflexivity. Qed.

(* ========================================================================= *)
(* 9. Misaligned word accesses to the shadow memory (UB in the runtime)      *)
(* ========================================================================= *)

Definition shadow_spec (ok : Z -> Z -> bool) : Prop := forall off a, ok off a = true.

(** Shadow address [0x...9ad] (odd), as observed for an 8-aligned [long long]. *)
Theorem refute_buggy_runtime_shadow_misaligned : ~ shadow_spec shadow_word_access_ok_upstream.
Proof. intros H. specialize (H 0 2477). vm_compute in H. discriminate. Qed.

Theorem fixed_runtime_shadow_misaligned_satisfies_spec : shadow_spec shadow_word_access_ok.
Proof. intros off a; apply shadow_bytewise_always_defined. Qed.

(* ========================================================================= *)
(* 10. [\exists] conjuncts dropped by AST guard extraction (soundness)        *)
(* ========================================================================= *)

Definition exists_spec (tr : pred -> option cexp) : Prop :=
  forall s p e, tr p = Some e ->
    eval_cexp s [] e <> RUB /\
    (eval_cexp s [] e = RVal 1 -> exists i, eval_pred s [i] p = Some true) /\
    (eval_cexp s [] e = RVal 0 -> forall i, eval_pred s [i] p <> Some true).

(** [/*@ assert \exists integer i; 0 <= i <= 1 && i == 100 && i >= 0; */] *)
Definition w_exists_ast : pred :=
  PAnd (PAnd (PAnd (PRel RLe (TInt 0) (TBound 0%nat))
                   (PRel RLe (TBound 0%nat) (TInt 1)))
             (PRel REq (TBound 0%nat) (TInt 100)))
       (PRel RGe (TBound 0%nat) (TInt 0)).

(** [int x5 = 5; /*@ assert \exists integer i; 2 <= i <= 3 && (i == 100 && x5 >= i); */] *)
Definition w_exists_ast_paren : pred :=
  PAnd (PAnd (PRel RLe (TInt 2) (TBound 0%nat))
             (PRel RLe (TBound 0%nat) (TInt 3)))
       (PAnd (PRel REq (TBound 0%nat) (TInt 100))
             (PRel RGe (TVar 0%nat) (TBound 0%nat))).

Definition w_state_x5 : state := mk_state (fun _ => 5) (fun _ => 0) (fun _ _ => 0) [].

Theorem refute_buggy_exists_conjunct_dropped : ~ exists_spec tr_exists_ast_upstream.
Proof.
  intros H.
  destruct (tr_exists_ast_upstream w_exists_ast) as [e|] eqn:Htr; [|vm_compute in Htr; discriminate].
  destruct (H w_state_null w_exists_ast e Htr) as [_ [Hsnd _]].
  assert (Hv : eval_cexp w_state_null [] e = RVal 1).
  { vm_compute in Htr; inversion Htr; subst; vm_compute; reflexivity. }
  destruct (Hsnd Hv) as [i Hi].
  simpl in Hi.
  destruct (0 <=? i) eqn:H1; [|discriminate].
  destruct (i <=? 1) eqn:H2; [|discriminate].
  destruct (Z.eqb i 100) eqn:H3; [|discriminate].
  apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.eqb_eq in H3; lia.
Qed.

Theorem fixed_exists_conjunct_dropped_satisfies_spec : exists_spec tr_exists_ast.
Proof. intros s p e H. apply (tr_exists_ast_sound s [] p e H). Qed.

Theorem companion_exists_conjunct_dropped_false_pass :
  (forall i, eval_pred w_state_null [i] w_exists_ast <> Some true) /\
  option_map (eval_cexp w_state_null []) (tr_exists_ast w_exists_ast) = Some (RVal 0) /\
  option_map (eval_cexp w_state_null []) (tr_exists_ast_upstream w_exists_ast) = Some (RVal 1) /\
  option_map (eval_cexp w_state_x5 []) (tr_exists_ast w_exists_ast_paren) = Some (RVal 0) /\
  option_map (eval_cexp w_state_x5 []) (tr_exists_ast_upstream w_exists_ast_paren) = Some (RVal 1).
Proof.
  repeat split; try (vm_compute; reflexivity).
  intros i Hi; simpl in Hi.
  destruct (0 <=? i) eqn:H1; [|discriminate]; destruct (i <=? 1) eqn:H2; [|discriminate];
    destruct (Z.eqb i 100) eqn:H3; [|discriminate].
  apply Z.leb_le in H1; apply Z.leb_le in H2; apply Z.eqb_eq in H3; lia.
Qed.

(* ========================================================================= *)
(* 11. Real constant notation and suffixed constants (#43)                   *)
(* ========================================================================= *)

Definition parse_real_upstream (bs : list Z) : real_const_status :=
  match decimal_to_fractional_upstream bs with
  | Some bs' =>
      if existsb is_upstream_float_suffix_byte bs' then RCOk (0 # 1)%Q
      else parse_real_constant bs'
  | None => RCInvalid
  end.

Definition real_const_spec (p : list Z -> real_const_status) : Prop :=
  p [48; 46; 49; 76] = RCSuffixed /\
  p [49; 101; 45; 53] = RCOk (1 # 100000)%Q /\
  p [48; 120; 49; 46; 56; 112; 45; 49] = RCOk (3 # 4)%Q.

Theorem refute_buggy_real_const_notation : ~ real_const_spec parse_real_upstream.
Proof.
  intros [H _]. vm_compute in H. discriminate.
Qed.

Theorem fixed_real_const_notation_satisfies_spec : real_const_spec parse_real_constant.
Proof.
  repeat split; vm_compute; reflexivity.
Qed.

(* ========================================================================= *)
(* 12. Rational cast to float single nearest-even rounding (#52)             *)
(* ========================================================================= *)

Definition rational_cast_f32_spec (conv : Q -> f32) : Prop :=
  forall q,
    let r := round radix2 (SpecFloat.fexp 24 128) ZnearestE (Q2R q) in
    Rlt_bool (Rabs r) (bpow radix2 128) = true -> B2R (conv q) = r.

Theorem refute_buggy_rational_cast_double_rounding :
  ~ rational_cast_f32_spec q_to_f32_double_round_upstream.
Proof.
  intros H.
  assert (Hfin : Rlt_bool (Rabs (round radix2 (SpecFloat.fexp 24 128) ZnearestE (Q2R q_double_round_witness))) (bpow radix2 128) = true).
  { pose proof (q_to_f32_correct q_double_round_witness) as Hc.
    cbv zeta in Hc.
    assert (Hf : BinarySingleNaN.is_finite (q_to_f32 q_double_round_witness) = true) by (vm_compute; reflexivity).
    revert Hc.
    destruct (Rlt_bool (Rabs (round radix2 (SpecFloat.fexp 24 128) ZnearestE (Q2R q_double_round_witness))) (bpow radix2 128));
      [reflexivity | rewrite Hf; intros Hc; discriminate]. }
  pose proof (H q_double_round_witness Hfin) as Hup.
  pose proof (q_to_f32_correct q_double_round_witness) as Hfix.
  cbv zeta in Hfix. rewrite Hfin in Hfix. destruct Hfix as [Hfix _].
  assert (Heq : B2R (q_to_f32_double_round_upstream q_double_round_witness) = B2R (q_to_f32 q_double_round_witness))
    by (rewrite Hup, Hfix; reflexivity).
  assert (H1 : bf_sme (q_to_f32_double_round_upstream q_double_round_witness) = Some (false, 8388610%positive, 1%Z))
    by (vm_compute; reflexivity).
  assert (H2 : bf_sme (q_to_f32 q_double_round_witness) = Some (false, 8388609%positive, 1%Z))
    by (vm_compute; reflexivity).
  rewrite (bf_sme_B2R _ _ _ _ _ _ H1), (bf_sme_B2R _ _ _ _ _ _ H2) in Heq.
  unfold F2R in Heq; simpl in Heq. lra.
Qed.

Theorem fixed_rational_cast_double_rounding_satisfies_spec :
  rational_cast_f32_spec q_to_f32.
Proof.
  intros q r Hlt.
  pose proof (q_to_f32_correct q) as Hc.
  cbv zeta in Hc. fold r in Hc. rewrite Hlt in Hc. exact (proj1 Hc).
Qed.
