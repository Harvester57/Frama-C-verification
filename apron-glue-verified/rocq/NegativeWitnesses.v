(** * NegativeWitnesses: formal refutation witnesses for every confirmed
    upstream Frama-C Eva Apron glue defect (GitHub #118-#122) and key
    C99 / product design traps.

    Every witness carries a structured [WITNESS] header audited by Gate 6 of
    [verify.sh] and a matched pair of theorems:
    - [refute_<stem>]: proves the faithful upstream buggy behavior violates
      C99 soundness, crashes, or breaks a datatype contract on a concrete input.
    - [fixed_<stem>_satisfies_spec]: proves the verified [ApronGlue_core]
      implementation satisfies the exact specification on the same witness. *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec IvalLattice.
From ApronGlueVerified Require Import
  ApronTypes ApronTranslate ApronDomain ApronBoxManager LocationsContextProduct.

Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** 1. DEF-APRON-01 (#118): CastE omits coerce on operand type                *)
(** ------------------------------------------------------------------------- *)

(* WITNESS stem=cast_operand_uncoerced class=bug file=plugins/eva/src/domains/apron/apron_domain.ml lines=251-252 diff=DEF-APRON-01 *)

(** Faithful model of upstream [apron_domain.ml:251-252]:
    [| CastE (typ, e) -> coerce ~cast:true eval typ (translate_expr eval oracle e)]
    which omits coercing [e] to [e.typ] before coercing to [typ]. *)
Definition buggy_translate_cast (cfg : overflow_cfg) (vr : var_ranges_t)
    (eval_fn : eval_fn_t) (dst : int_range) (raw_inner : apron_texpr) : apron_texpr :=
  coerce_fixed cfg true vr eval_fn dst raw_inner.

Theorem refute_cast_operand_uncoerced :
  let rho := fun x : var_id => if Z.eqb x 1 then 4294967295 else 0 in
  let vr := fun x : var_id => if Z.eqb x 1 then Some range_u32 else None in
  let st := box_assign (box_top [1]) 1 (ATCst 4294967295) in
  let eval_fn := box_bound_texpr st in
  let raw_add := ATBinop ABAdd (ATVar 1) (ATCst 1) in
  let buggy_te := buggy_translate_cast default_overflow_cfg vr eval_fn range_u64 raw_add in
  let c99_val := c99_wrap range_u64 (c99_wrap range_u32 (rho 1 + 1)) in
  c99_val = 0 /\
  eval_texpr rho buggy_te 4294967296 /\
  ~ eval_texpr rho buggy_te c99_val.
Proof.
  cbv zeta.
  assert (Hbug :
    buggy_translate_cast default_overflow_cfg
      (fun x : var_id => if x =? 1 then Some range_u32 else None)
      (box_bound_texpr (box_assign (box_top [1]) 1 (ATCst 4294967295)))
      range_u64 (ATBinop ABAdd (ATVar 1) (ATCst 1))
    = ATBinop ABAdd (ATVar 1) (ATCst 1)) by reflexivity.
  rewrite Hbug.
  assert (Hc99 : c99_wrap range_u64 (c99_wrap range_u32 ((if 1 =? 1 then 4294967295 else 0) + 1)) = 0)
    by reflexivity.
  rewrite Hc99.
  split; [reflexivity |].
  split.
  - replace 4294967296 with ((if 1 =? 1 then 4294967295 else 0) + 1) by reflexivity.
    apply ET_Add; [apply ET_Var | apply ET_Cst].
  - intros H.
    repeat match goal with H0 : eval_texpr _ _ _ |- _ => inversion H0; clear H0 end; subst.
    simpl in *. lia.
Qed.

Theorem fixed_cast_operand_uncoerced_satisfies_spec :
  let rho := fun x : var_id => if Z.eqb x 1 then 4294967295 else 0 in
  let vr := fun x : var_id => if Z.eqb x 1 then Some range_u32 else None in
  let st := box_assign (box_top [1]) 1 (ATCst 4294967295) in
  let eval_fn := box_bound_texpr st in
  let e_cast := CECast (CTInt range_u64)
                  (CEBinop CBPlus (CELval (LVVar 1 range_u32))
                                  (CEConst 1 range_u32) range_u32) in
  let c99_val := c99_wrap range_u64 (c99_wrap range_u32 (rho 1 + 1)) in
  exists te,
    translate_expr_fixed default_overflow_cfg vr eval_fn (fun _ => None) e_cast = Some te /\
    eval_texpr rho te c99_val /\
    c99_val = 0.
Proof.
  cbv zeta.
  exists (ATBinop ABSub (ATBinop ABAdd (ATVar 1) (ATCst 1)) (ATCst 4294967296)).
  split; [reflexivity |].
  split; [| reflexivity].
  replace (c99_wrap range_u64 (c99_wrap range_u32 ((if 1 =? 1 then 4294967295 else 0) + 1)))
    with (((if 1 =? 1 then 4294967295 else 0) + 1) - 4294967296) by reflexivity.
  apply ET_Sub; [apply ET_Add; [apply ET_Var | apply ET_Cst] | apply ET_Cst].
Qed.

(** ------------------------------------------------------------------------- *)
(** 2. DEF-APRON-01b (#118): Unsigned unary negation across widening cast     *)
(** ------------------------------------------------------------------------- *)

(* WITNESS stem=cast_neg_unsigned_uncoerced class=bug file=plugins/eva/src/domains/apron/apron_domain.ml lines=238-252 diff=DEF-APRON-01 *)

Theorem refute_cast_neg_unsigned_uncoerced :
  let rho := fun x : var_id => if Z.eqb x 1 then 1 else 0 in
  let vr := fun x : var_id => if Z.eqb x 1 then Some range_u32 else None in
  let st := box_assign (box_top [1]) 1 (ATCst 1) in
  let eval_fn := box_bound_texpr st in
  let raw_neg := ATUnop AUNeg (ATVar 1) in
  let buggy_te := buggy_translate_cast default_overflow_cfg vr eval_fn range_s64 raw_neg in
  let c99_val := c99_wrap range_s64 (c99_wrap range_u32 (- rho 1)) in
  c99_val = 4294967295 /\
  eval_texpr rho buggy_te (-1) /\
  ~ eval_texpr rho buggy_te c99_val.
Proof.
  cbv zeta.
  assert (Hbug :
    buggy_translate_cast default_overflow_cfg
      (fun x : var_id => if x =? 1 then Some range_u32 else None)
      (box_bound_texpr (box_assign (box_top [1]) 1 (ATCst 1)))
      range_s64 (ATUnop AUNeg (ATVar 1))
    = ATUnop AUNeg (ATVar 1)) by reflexivity.
  rewrite Hbug.
  assert (Hc99 : c99_wrap range_s64 (c99_wrap range_u32 (- (if 1 =? 1 then 1 else 0))) = 4294967295)
    by reflexivity.
  rewrite Hc99.
  split; [reflexivity |].
  split.
  - replace (-1) with (- (if 1 =? 1 then 1 else 0)) by reflexivity.
    apply ET_Neg; apply ET_Var.
  - intros H.
    repeat match goal with H0 : eval_texpr _ _ _ |- _ => inversion H0; clear H0 end; subst.
    simpl in *. lia.
Qed.

Theorem fixed_cast_neg_unsigned_uncoerced_satisfies_spec :
  let rho := fun x : var_id => if Z.eqb x 1 then 1 else 0 in
  let vr := fun x : var_id => if Z.eqb x 1 then Some range_u32 else None in
  let st := box_assign (box_top [1]) 1 (ATCst 1) in
  let eval_fn := box_bound_texpr st in
  let e_cast := CECast (CTInt range_s64)
                  (CEUnop CUNeg (CELval (LVVar 1 range_u32)) range_u32) in
  let c99_val := c99_wrap range_s64 (c99_wrap range_u32 (- rho 1)) in
  exists te,
    translate_expr_fixed default_overflow_cfg vr eval_fn (fun _ => None) e_cast = Some te /\
    eval_texpr rho te c99_val /\
    c99_val = 4294967295.
Proof.
  cbv zeta.
  exists (ATBinop ABSub (ATUnop AUNeg (ATVar 1)) (ATCst (- 4294967296))).
  split; [reflexivity |].
  split; [| reflexivity].
  replace (c99_wrap range_s64 (c99_wrap range_u32 (- (if 1 =? 1 then 1 else 0))))
    with ((- (if 1 =? 1 then 1 else 0)) - (- 4294967296)) by reflexivity.
  apply ET_Sub; [apply ET_Neg; apply ET_Var | apply ET_Cst].
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. DEF-APRON-02 (#119): start_call omits coerce on call arguments         *)
(** ------------------------------------------------------------------------- *)

(* WITNESS stem=start_call_uncoerced_arg class=bug file=plugins/eva/src/domains/apron/apron_domain.ml lines=636-637 diff=DEF-APRON-02 *)

(** Faithful model of upstream [apron_domain.ml:636-654]: passes uncoerced
    translated argument expression directly to [assign_texpr_array]. *)
Definition buggy_start_call_single (cfg : overflow_cfg) (vr : var_ranges_t)
    (formal : var_id) (arg : c_exp) (s : box_state) : box_state :=
  let eval_fn := box_bound_texpr s in
  let eqs :=
    match translate_expr_fixed cfg vr eval_fn (fun _ => None) arg with
    | Some te => [(formal, te)]
    | None => []
    end in
  let s_ext := apron_enter_scope_fixed box_manager [formal] s in
  box_assign_array s_ext eqs.

Theorem refute_start_call_uncoerced_arg :
  let rho := fun x : var_id => if Z.eqb x 1 then 1 else 0 in
  let vr := fun x : var_id => if Z.eqb x 1 then Some range_u32 else None in
  let st := box_assign (box_top [1]) 1 (ATCst 1) in
  let arg_neg := CEUnop CUNeg (CELval (LVVar 1 range_u32)) range_u32 in
  let s_buggy := buggy_start_call_single default_overflow_cfg vr 2 arg_neg st in
  let c99_formal := c99_wrap range_u32 (- rho 1) in
  c99_formal = 4294967295 /\
  box_bound_texpr s_buggy (ATVar 2) = AItv (Some (-1)) (Some (-1)) /\
  ~ gamma_box s_buggy (rho_update rho 2 c99_formal).
Proof.
  cbv zeta beta.
  assert (Hval : c99_wrap range_u32 (- (if 1 =? 1 then 1 else 0)) = 4294967295) by reflexivity.
  assert (Hsb :
    buggy_start_call_single default_overflow_cfg
      (fun x : var_id => if x =? 1 then Some range_u32 else None) 2
      (CEUnop CUNeg (CELval (LVVar 1 range_u32)) range_u32)
      (box_assign (box_top [1]) 1 (ATCst 1))
    = BState [2; 1] [(2, AItv (Some (-1)) (Some (-1))); (1, AItv (Some 1) (Some 1))]) by reflexivity.
  rewrite Hval, Hsb.
  split; [reflexivity |].
  split; [reflexivity |].
  intros Hg.
  specialize (Hg 2 (or_introl eq_refl)).
  unfold rho_update in Hg; simpl in Hg. destruct Hg as [Hlo Hhi].
  unfold IvalSpec.bound_le, IvalSpec.bound_ge in Hlo, Hhi; lia.
Qed.

Theorem fixed_start_call_uncoerced_arg_satisfies_spec :
  let rho := fun x : var_id => if Z.eqb x 1 then 1 else 0 in
  let vr := fun x : var_id => if Z.eqb x 1 then Some range_u32 else None in
  let st := box_assign (box_top [1]) 1 (ATCst 1) in
  let arg_neg := CEUnop CUNeg (CELval (LVVar 1 range_u32)) range_u32 in
  let c99_formal := c99_wrap range_u32 (- rho 1) in
  exists s',
    apron_start_call_fixed box_manager default_overflow_cfg vr (fun _ => None)
      [mk_call_arg 2 range_u32 arg_neg] st = IvalSpec.Value s' /\
    box_bound_texpr s' (ATVar 2) = AItv (Some 4294967295) (Some 4294967295) /\
    gamma_box s' (rho_update rho 2 c99_formal).
Proof.
  cbv zeta beta.
  eexists. split; [reflexivity |].
  split; [reflexivity |].
  assert (Hval : c99_wrap range_u32 (- (if 1 =? 1 then 1 else 0)) = 4294967295) by reflexivity.
  rewrite Hval.
  intros x [Hx|[Hx|Hx]]; subst; try contradiction; unfold rho_update; simpl;
    unfold IvalSpec.bound_le, IvalSpec.bound_ge; split; lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** 4. DEF-APRON-03 (#120): truncate_interval has inverted overflow guards    *)
(** ------------------------------------------------------------------------- *)

(* WITNESS stem=truncate_interval_inverted_guard class=bug file=plugins/eva/src/domains/apron/apron_domain.ml lines=289-307 diff=DEF-APRON-03 *)

(** Faithful model of upstream [apron_domain.ml:289-307]: clamps when
    [negb (overflow_forbidden cfg r)] (inverted guard!). *)
Definition buggy_truncate_interval (cfg : overflow_cfg) (r : int_range)
    (iv : apron_itv) : apron_itv :=
  if negb (overflow_forbidden cfg r) then
    aitv_meet_bounds iv (range_inf r) (range_sup r)
  else
    iv.

Theorem refute_truncate_interval_inverted_guard :
  let iv_raw := AItv (Some 250) (Some 260) in
  let iv_bug := buggy_truncate_interval default_overflow_cfg range_u8 iv_raw in
  gamma_aitv iv_raw 258 /\
  c99_wrap range_u8 258 = 2 /\
  ~ gamma_aitv iv_bug (c99_wrap range_u8 258) /\
  buggy_truncate_interval default_overflow_cfg range_u32 (AItv (Some (-1)) (Some (-1))) = AItvBot.
Proof.
  cbv zeta.
  split; [split; unfold IvalSpec.bound_le, IvalSpec.bound_ge; lia |].
  split; [reflexivity |].
  split.
  - assert (Hb : buggy_truncate_interval default_overflow_cfg range_u8 (AItv (Some 250) (Some 260))
                 = AItv (Some 250) (Some 255)) by reflexivity.
    assert (Hw : c99_wrap range_u8 258 = 2) by reflexivity.
    rewrite Hb, Hw. intros [Hlo _]. unfold IvalSpec.bound_le in Hlo; lia.
  - reflexivity.
Qed.

Theorem fixed_truncate_interval_inverted_guard_satisfies_spec :
  let iv_raw := AItv (Some 250) (Some 260) in
  truncate_interval_fixed default_overflow_cfg range_u8 iv_raw = iv_raw /\
  gamma_aitv (truncate_interval_fixed default_overflow_cfg range_s32
                (AItv (Some 0) (Some 3000000000))) 2147483647 /\
  ~ gamma_aitv (truncate_interval_fixed default_overflow_cfg range_s32
                  (AItv (Some 0) (Some 3000000000))) 2147483648.
Proof.
  cbv zeta.
  assert (Hcl : truncate_interval_fixed default_overflow_cfg range_s32
                  (AItv (Some 0) (Some 3000000000))
                = AItv (Some 0) (Some 2147483647)) by reflexivity.
  rewrite Hcl.
  split; [reflexivity |].
  split; [split; unfold IvalSpec.bound_le, IvalSpec.bound_ge; lia |].
  intros [_ Hhi]; unfold IvalSpec.bound_ge in Hhi; lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** 5. DEF-APRON-04 (#121): reduce_apron_itv injects Ival.bottom -> crash     *)
(** ------------------------------------------------------------------------- *)

(* WITNESS stem=reduce_apron_itv_bottom_crash class=bug file=plugins/eva/src/domains/apron/apron_domain.ml lines=730-745 diff=DEF-APRON-04 *)

Inductive crash_or (A : Type) : Type :=
| OkVal : A -> crash_or A
| ErrorBottom : crash_or A.

Arguments OkVal {A} _.
Arguments ErrorBottom {A}.

(** Faithful model of upstream [reduce_apron_itv] + [ival_to_interval]
    ([apron_domain.ml:730-745, 321-326]): injects [Bottom] into [Some Bottom]
    which crashes [Ival.min_and_max] with [Error_Bottom]. *)
Definition buggy_reduce_and_convert (cval_itv apron_itv_in : IvalSpec.itv)
    : crash_or apron_itv :=
  match IvalLattice.narrow apron_itv_in cval_itv with
  | IvalSpec.Bottom => ErrorBottom
  | IvalSpec.Value red => OkVal (aitv_of_bounds red.(IvalSpec.min) red.(IvalSpec.max))
  end.

Lemma narrow_even_one_bottom :
  IvalLattice.narrow (IvalSpec.inject_singleton 1) (IvalSpec.mk_itv (Some 0) (Some 2) 0 2)
  = IvalSpec.Bottom.
Proof.
  destruct (IvalLattice.narrow (IvalSpec.inject_singleton 1)
              (IvalSpec.mk_itv (Some 0) (Some 2) 0 2)) as [|red] eqn:Hn; [reflexivity |].
  assert (Hw1 : IvalSpec.wf (IvalSpec.inject_singleton 1)).
  { unfold IvalSpec.wf, IvalSpec.inject_singleton; simpl; repeat split; try lia;
      intros ? Heq; inversion Heq; subst; lia. }
  assert (Hw2 : IvalSpec.wf (IvalSpec.mk_itv (Some 0) (Some 2) 0 2)).
  { unfold IvalSpec.wf; simpl; repeat split; try lia;
      intros ? Heq; inversion Heq; subst; lia. }
  pose proof (IvalLattice.narrow_wf _ _ _ Hw1 Hw2 Hn) as Hwr.
  destruct red as [mn mx r m].
  destruct Hwr as [Hm [Hrm [Hlo [Hhi Hord]]]]. simpl in *.
  assert (Hex : exists x, IvalSpec.gamma (IvalSpec.mk_itv mn mx r m) x).
  { destruct mn as [a|].
    - exists a. unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
      split; [lia |].
      split; [destruct mx as [b|]; [apply Hord; reflexivity | exact I] | apply Hlo; reflexivity].
    - destruct mx as [b|].
      + exists b. unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
        split; [exact I | split; [lia | apply Hhi; reflexivity]].
      + exists r. unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
        split; [exact I | split; [exact I | rewrite Z.mod_small by lia; reflexivity]]. }
  destruct Hex as [x Hgx].
  destruct (IvalLattice.narrow_complete _ _ _ Hw1 Hw2 Hn x Hgx) as [Hg1 Hg2].
  unfold IvalSpec.gamma, IvalSpec.inject_singleton, IvalSpec.bound_le, IvalSpec.bound_ge in Hg1, Hg2; simpl in *.
  destruct Hg1 as [Ha1 [Ha2 _]]. destruct Hg2 as [_ [_ Hmod]].
  assert (Hx1 : x = 1) by lia. subst x. discriminate Hmod.
Qed.

Theorem refute_reduce_apron_itv_bottom_crash :
  let cval := IvalSpec.mk_itv (Some 0) (Some 2) 0 2 in
  let apron := IvalSpec.inject_singleton 1 in
  buggy_reduce_and_convert cval apron = ErrorBottom.
Proof.
  unfold buggy_reduce_and_convert. rewrite narrow_even_one_bottom. reflexivity.
Qed.

Theorem fixed_reduce_apron_itv_bottom_crash_satisfies_spec :
  let cval := IvalSpec.mk_itv (Some 0) (Some 2) 0 2 in
  let apron := IvalSpec.inject_singleton 1 in
  reduce_apron_itv_fixed cval (Some apron) = IvalSpec.Bottom /\
  ival_to_apron_itv_fixed IvalSpec.Bottom = AItvBot.
Proof.
  unfold reduce_apron_itv_fixed. rewrite narrow_even_one_bottom. split; reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 6. DEF-APRON-05a (#122): Unchecked environment mismatch crash             *)
(** ------------------------------------------------------------------------- *)

(* WITNESS stem=env_mismatch_crash class=bug file=plugins/eva/src/domains/apron/apron_domain.ml lines=390-411 diff=DEF-APRON-05 *)

Definition env_exact_eqb (e1 e2 : env_t) : bool :=
  forallb (fun x => env_mem x e2) e1 && forallb (fun x => env_mem x e1) e2.

(** Faithful model of upstream [is_included] ([apron_domain.ml:390]):
    calls [Abstract1.is_leq] directly without reconciling differing
    environments, failing when [env s1 <> env s2]. *)
Definition buggy_is_included (s1 s2 : box_state) : option bool :=
  if env_exact_eqb (box_env s1) (box_env s2) then Some (box_is_leq s1 s2)
  else None.

Theorem refute_env_mismatch_crash :
  let s1 := box_assign (box_top [1]) 1 (ATCst 5) in
  let s2 := box_top [] in
  buggy_is_included s1 s2 = None.
Proof.
  reflexivity.
Qed.

Theorem fixed_env_mismatch_crash_satisfies_spec :
  let s1 := box_assign (box_top [1]) 1 (ATCst 5) in
  let s2 := box_top [] in
  apron_is_included_fixed box_manager s1 s2 = true /\
  forall rho, gamma_box s1 rho ->
    gamma_box (box_change_env s2 (env_lce (box_env s1) (box_env s2))) rho.
Proof.
  split; [reflexivity |].
  intros rho _ x Hx.
  simpl in Hx. destruct Hx as [Hx|Hx]; [subst; simpl; split; exact I | contradiction].
Qed.

(** ------------------------------------------------------------------------- *)
(** 7. DEF-APRON-05b (#122): Non-antisymmetric compare                        *)
(** ------------------------------------------------------------------------- *)

(* WITNESS stem=compare_not_antisymmetric class=bug file=plugins/eva/src/domains/apron/apron_domain.ml lines=375-380 diff=DEF-APRON-05 *)

(** Faithful model of upstream [compare] ([apron_domain.ml:375-380]) on two
    incomparable states with colliding hashes. *)
Definition buggy_compare (hash_fn : box_state -> Z) (a b : box_state) : Z :=
  if box_is_leq a b && box_is_leq b a then 0
  else
    let c := Z.compare (hash_fn a) (hash_fn b) in
    match c with
    | Lt => -1
    | Gt => 1
    | Eq => if box_is_leq a b then 1 else -1
    end.

Theorem refute_compare_not_antisymmetric :
  let a := box_assign (box_top [1]) 1 (ATCst 0) in
  let b := box_assign (box_top [1]) 1 (ATCst 1) in
  let h := fun _ : box_state => 42 in
  buggy_compare h a b = -1 /\ buggy_compare h b a = -1.
Proof.
  split; reflexivity.
Qed.

Theorem fixed_compare_not_antisymmetric_satisfies_spec :
  let a := box_assign (box_top [1]) 1 (ATCst 0) in
  let b := box_assign (box_top [1]) 1 (ATCst 1) in
  box_compare a b = CompOpp (box_compare b a) /\
  box_compare a b = Lt /\ box_compare b a = Gt.
Proof.
  repeat split; reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 8. DEF-APRON-05c (#122): enter_scope duplicate variable crash             *)
(** ------------------------------------------------------------------------- *)

(* WITNESS stem=enter_scope_duplicate_var class=bug file=plugins/eva/src/domains/apron/apron_domain.ml lines=529-536 diff=DEF-APRON-05 *)

(** Faithful model of upstream [Environment.add] inside [enter_scope]
    ([apron_domain.ml:535]): returns [None] (raises [Failure]) if any variable
    in [vars] is already present in [env]. *)
Definition buggy_enter_scope (vars : list var_id) (s : box_state) : option box_state :=
  if existsb (fun v => env_mem v (box_env s)) vars then None
  else Some (box_change_env s (vars ++ box_env s)).

Theorem refute_enter_scope_duplicate_var :
  let s := box_assign (box_top [1]) 1 (ATCst 7) in
  buggy_enter_scope [1] s = None.
Proof.
  reflexivity.
Qed.

Theorem fixed_enter_scope_duplicate_var_satisfies_spec :
  let s := box_assign (box_top [1]) 1 (ATCst 7) in
  let s' := apron_enter_scope_fixed box_manager [1] s in
  NoDup (box_env s') /\
  box_bound_texpr s' (ATVar 1) = AItv (Some 7) (Some 7).
Proof.
  split.
  - simpl. constructor; [simpl; tauto | constructor].
  - reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 9. DEF-APRON-05d (#122): reduce swapped (min - max) check & half-bounded  *)
(** ------------------------------------------------------------------------- *)

(* WITNESS stem=reduce_swapped_min_max class=bug file=plugins/eva/src/domains/apron/apron_domain.ml lines=137-161 diff=DEF-APRON-05 *)

(** Faithful model of upstream [reduce] line 146 check [min - max >= size]
    (swapped operands!) and uncaught [Out_of_Scope] on half-bounded intervals. *)
Definition buggy_reduce_width_check (mn mx sz : Z) : bool :=
  sz <=? (mn - mx).

Definition buggy_reduce_half_bounded (iv : apron_itv) : option apron_texpr :=
  if aitv_is_top iv then Some (range_top_texpr range_u8)
  else
    match iv with
    | AItv (Some _) (Some _) => Some (range_top_texpr range_u8)
    | _ => None (* raises uncaught Out_of_Scope in scalar_to_mpzf! *)
    end.

Theorem refute_reduce_swapped_min_max :
  buggy_reduce_width_check 0 1000 256 = false /\
  buggy_reduce_half_bounded (AItv (Some 0) None) = None.
Proof.
  split; reflexivity.
Qed.

Theorem fixed_reduce_swapped_min_max_satisfies_spec :
  let vr := fun _ : var_id => @None int_range in
  reduce_fixed vr (fun _ => AItv (Some 0) (Some 1000)) (ATVar 1) range_u8 = range_top_texpr range_u8 /\
  reduce_fixed vr (fun _ => AItv (Some 0) None) (ATVar 1) range_u8 = range_top_texpr range_u8.
Proof.
  split; reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 10. Design Trap 1: _Bool cast normalization vs modular wraparound         *)
(** ------------------------------------------------------------------------- *)

(* WITNESS stem=bool_cast_modulo class=trap file=plugins/eva/src/domains/apron/apron_domain.ml lines=167-180 diff=TRAP-BOOL *)

(** Naive modular reduction treating [_Bool] as 1-bit or 8-bit unsigned int. *)
Definition naive_bool_wrap_1bit (v : Z) : Z := Z.modulo v 2.

Theorem refute_bool_cast_modulo :
  naive_bool_wrap_1bit 2 = 0 /\ c99_wrap range_bool 2 = 1 /\
  naive_bool_wrap_1bit 2 <> c99_wrap range_bool 2.
Proof.
  split; [reflexivity | split; [reflexivity | discriminate]].
Qed.

Theorem fixed_bool_cast_modulo_satisfies_spec :
  let vr := fun _ : var_id => @None int_range in
  reduce_fixed vr (fun _ => AItv (Some 2) (Some 2)) (ATCst 2) range_bool = ATCst 1 /\
  c99_wrap range_bool 2 = 1.
Proof.
  split; reflexivity.
Qed.

(** ------------------------------------------------------------------------- *)
(** 11. Design Trap 2: C99 integer division truncation toward zero vs floor   *)
(** ------------------------------------------------------------------------- *)

(* WITNESS stem=div_floor_vs_c99_trunc class=trap file=plugins/eva/src/domains/apron/apron_domain.ml lines=188-194 diff=TRAP-DIV *)

Theorem refute_div_floor_vs_c99_trunc :
  Z.div (-7) 2 = -4 /\ Z.quot (-7) 2 = -3 /\ Z.div (-7) 2 <> Z.quot (-7) 2.
Proof.
  split; [reflexivity | split; [reflexivity | discriminate]].
Qed.

Theorem fixed_div_floor_vs_c99_trunc_satisfies_spec :
  forall rho,
    eval_texpr rho (ATBinop ABDiv (ATCst (-7)) (ATCst 2)) (Z.quot (-7) 2) /\
    eval_texpr rho (ATBinop ABMod (ATCst (-7)) (ATCst 2)) (Z.rem (-7) 2).
Proof.
  intros rho. split.
  - eapply ET_Div; [constructor | constructor | lia | left; reflexivity].
  - eapply ET_Mod; [constructor | constructor | lia | reflexivity].
Qed.

(** ------------------------------------------------------------------------- *)
(** 12. Design Trap 3: Locations_product.size on disjoint inconsistent sizes  *)
(** ------------------------------------------------------------------------- *)

(* WITNESS stem=locations_product_size_mismatch class=trap file=plugins/eva/src/locations/locations_product.ml lines=37-47 diff=TRAP-LOCSIZE *)

Definition buggy_loc_prod_size (s1 s2 : z_or_top) : option z_or_top :=
  match s1, s2 with
  | ZTop, s | s, ZTop => Some s
  | ZVal a, ZVal b => if Z.eqb a b then Some (ZVal a) else None (* Self.fatal! *)
  end.

Theorem refute_locations_product_size_mismatch :
  buggy_loc_prod_size (ZVal 32) (ZVal 64) = None.
Proof.
  reflexivity.
Qed.

Theorem fixed_locations_product_size_mismatch_satisfies_spec :
  let l1 := mk_simple_loc (Some 1) IvalSpec.top (ZVal 32) false in
  let l2 := mk_simple_loc (Some 1) IvalSpec.top (ZVal 64) false in
  loc_prod_size_checked simple_loc_abs simple_loc_abs (l1, l2) = IvalSpec.Bottom /\
  loc_prod_size_checked simple_loc_abs simple_loc_abs (l1, l1) = IvalSpec.Value (ZVal 32).
Proof.
  split; reflexivity.
Qed.
