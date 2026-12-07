(** * ApronTranslate: verified C-to-Apron translation, modular reduction,
    coercion, constraint lowering, interval truncation, and Cvalue/Interval
    reduction for [ApronGlue_core].

    Directly addresses and fixes:
    - DEF-APRON-01 (#118): [translate_expr_fixed] coerces the operand of
      [CECast] to its source type before coercing to the target type.
    - DEF-APRON-03 (#120): [truncate_interval_fixed] clamps intervals only
      when overflow is forbidden (UB), never under modular wraparound.
    - DEF-APRON-04 (#121): [reduce_apron_itv_fixed] returns explicit
      [or_bottom] and [ival_to_apron_itv_fixed] handles bottom safely.
    - DEF-APRON-05 (#122): [reduce_fixed] checks [max - min >= size] (fixing
      the swapped [min - max]) and returns [top] on half-bounded intervals. *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec IvalLattice.
From ApronGlueVerified Require Import ApronTypes.

Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** 1. Soundness contracts for the abstract bound evaluator and oracle        *)
(** ------------------------------------------------------------------------- *)

Definition var_ranges_t : Type := var_id -> option int_range.

Definition var_ranges_sound (vr : var_ranges_t) (rho : var_id -> Z) : Prop :=
  forall x r, vr x = Some r -> wf_range r /\ in_range r (rho x).

Definition eval_fn_t : Type := apron_texpr -> apron_itv.

Definition eval_fn_sound (eval_fn : eval_fn_t) (rho : var_id -> Z) : Prop :=
  forall te v, eval_texpr rho te v -> gamma_aitv (eval_fn te) v.

Definition oracle_fn_t : Type := c_exp -> option apron_itv.

Definition oracle_fn_sound (cfg : overflow_cfg) (rho : var_id -> Z)
    (ext_val : c_exp -> Z -> Prop) (oracle_fn : oracle_fn_t) : Prop :=
  forall e iv v,
    oracle_fn e = Some iv ->
    eval_cexp cfg rho ext_val e v ->
    gamma_aitv iv v.

Definition ext_val_typed (ext_val : c_exp -> Z -> Prop) : Prop :=
  forall e r v,
    c_exp_typ e = CTInt r ->
    ext_val e v ->
    in_range r v.

(** ------------------------------------------------------------------------- *)
(** 2. Static range check and Verasco modular reduction ([reduce_fixed])      *)
(** ------------------------------------------------------------------------- *)

Definition expr_fits_in_range (vr : var_ranges_t) (te : apron_texpr)
    (r : int_range) : bool :=
  match te with
  | ATVar x =>
    match vr x with
    | Some rx => range_inclusion rx r
    | None => false
    end
  | _ => false
  end.

Definition range_top_texpr (r : int_range) : apron_texpr :=
  ATItv (AItv (Some (range_inf r)) (Some (range_sup r))).

(** Verified Verasco modular reduction, fixing:
    - [_Bool] handling: when [r.(ir_is_bool) = true], inspects the interval to
      preserve exact [0] or nonzero [1], or falls back to [[0, 1]].
    - Swapped subtraction ([apron_domain.ml:146]): checks [mx - mn >=? sz].
    - Half-bounded intervals ([apron_domain.ml:144-145]): returns
      [range_top_texpr r] whenever either bound is unbounded ([None]). *)
Definition reduce_fixed (vr : var_ranges_t) (eval_fn : eval_fn_t)
    (te : apron_texpr) (r : int_range) : apron_texpr :=
  if expr_fits_in_range vr te r then te
  else
    let iv := eval_fn te in
    if aitv_is_bottom iv then te
    else if r.(ir_is_bool) then
      match iv with
      | AItv (Some mn) (Some mx) =>
        if (mn =? 0) && (mx =? 0) then ATCst 0
        else if (0 <? mn) || (mx <? 0) then ATCst 1
        else range_top_texpr r
      | AItv (Some mn) None =>
        if 0 <? mn then ATCst 1 else range_top_texpr r
      | AItv None (Some mx) =>
        if mx <? 0 then ATCst 1 else range_top_texpr r
      | _ => range_top_texpr r
      end
    else
      let inf := range_inf r in
      let sup := range_sup r in
      let sz := range_size r in
      match iv with
      | AItv (Some mn) (Some mx) =>
        if sz <=? (mx - mn) then range_top_texpr r
        else
          let factor := Z.div (mn - inf) sz in
          let shift := factor * sz in
          if sup <? (mx - shift) then range_top_texpr r
          else if factor =? 0 then te
          else ATBinop ABSub te (ATCst shift)
      | _ => range_top_texpr r
      end.

Theorem reduce_fixed_sound : forall vr eval_fn rho te r v,
  wf_range r ->
  var_ranges_sound vr rho ->
  eval_fn_sound eval_fn rho ->
  eval_texpr rho te v ->
  eval_texpr rho (reduce_fixed vr eval_fn te r) (c99_wrap r v).
Proof.
  intros vr eval_fn rho te r v Hwf Hvr Heval Hte.
  unfold reduce_fixed.
  destruct (expr_fits_in_range vr te r) eqn:Hfit.
  - destruct te; try discriminate.
    simpl in Hfit. destruct (vr v0) as [rx|] eqn:Hrx; [| discriminate].
    destruct (Hvr v0 rx Hrx) as [Hwfx Hinx].
    inversion Hte; subst.
    assert (Hinr : in_range r (rho v0)).
    { eapply range_inclusion_sound; eassumption. }
    rewrite c99_wrap_idempotent by assumption. exact Hte.
  - set (iv := eval_fn te).
    assert (Hiv : gamma_aitv iv v) by (apply Heval; exact Hte).
    destruct (aitv_is_bottom iv) eqn:Hbot.
    + exfalso. eapply aitv_is_bottom_sound; eassumption.
    + destruct r.(ir_is_bool) eqn:Hbool.
      * unfold c99_wrap; rewrite Hbool.
        destruct iv as [|lo hi]; [contradiction |].
        destruct Hiv as [Hlo Hhi]. unfold IvalSpec.bound_le, IvalSpec.bound_ge in Hlo, Hhi. simpl in Hlo, Hhi.
        destruct lo as [mn|], hi as [mx|].
        -- destruct ((mn =? 0) && (mx =? 0)) eqn:Hz.
           ++ apply andb_true_iff in Hz. destruct Hz as [Hz1 Hz2].
              apply Z.eqb_eq in Hz1; apply Z.eqb_eq in Hz2.
              assert (Hv0 : v = 0) by lia. rewrite Hv0; simpl. constructor.
           ++ destruct ((0 <? mn) || (mx <? 0)) eqn:Hnz.
              ** apply orb_true_iff in Hnz.
                 assert (Hvnz : v <> 0).
                 { destruct Hnz as [H1|H2]; [apply Z.ltb_lt in H1 | apply Z.ltb_lt in H2]; lia. }
                 destruct (Z.eqb_spec v 0); [lia | constructor].
              ** unfold range_top_texpr. apply ET_Itv.
                 unfold gamma_aitv, IvalSpec.bound_le, IvalSpec.bound_ge, range_inf, range_sup; rewrite Hbool.
                 destruct (Z.eqb v 0); lia.
        -- destruct (0 <? mn) eqn:Hpos.
           ++ apply Z.ltb_lt in Hpos.
              destruct (Z.eqb_spec v 0); [lia | constructor].
           ++ unfold range_top_texpr. apply ET_Itv.
              unfold gamma_aitv, IvalSpec.bound_le, IvalSpec.bound_ge, range_inf, range_sup; rewrite Hbool.
              destruct (Z.eqb v 0); lia.
        -- destruct (mx <? 0) eqn:Hneg.
           ++ apply Z.ltb_lt in Hneg.
              destruct (Z.eqb_spec v 0); [lia | constructor].
           ++ unfold range_top_texpr. apply ET_Itv.
              unfold gamma_aitv, IvalSpec.bound_le, IvalSpec.bound_ge, range_inf, range_sup; rewrite Hbool.
              destruct (Z.eqb v 0); lia.
        -- unfold range_top_texpr. apply ET_Itv.
           unfold gamma_aitv, IvalSpec.bound_le, IvalSpec.bound_ge, range_inf, range_sup; rewrite Hbool.
           destruct (Z.eqb v 0); lia.
      * destruct iv as [|lo hi]; [contradiction |].
        destruct Hiv as [Hlo Hhi]. unfold IvalSpec.bound_le, IvalSpec.bound_ge in Hlo, Hhi. simpl in Hlo, Hhi.
        destruct lo as [mn|], hi as [mx|];
          try (unfold range_top_texpr; apply ET_Itv;
               pose proof (c99_wrap_in_range r v Hwf) as Hin;
               unfold in_range in Hin; simpl; exact Hin).
        destruct (range_size r <=? mx - mn) eqn:Hwide.
        -- unfold range_top_texpr. apply ET_Itv.
           pose proof (c99_wrap_in_range r v Hwf) as Hin.
           unfold in_range in Hin; simpl; exact Hin.
        -- set (factor := (mn - range_inf r) / range_size r).
           set (shift := factor * range_size r).
           destruct (range_sup r <? mx - shift) eqn:Hov.
           ++ unfold range_top_texpr. apply ET_Itv.
              pose proof (c99_wrap_in_range r v Hwf) as Hin.
              unfold in_range in Hin; simpl; exact Hin.
           ++ apply Z.ltb_ge in Hov.
              pose proof (range_size_pos r Hwf) as Hsz.
              assert (Hmod : 0 <= (mn - range_inf r) mod range_size r).
              { apply Z.mod_pos_bound; exact Hsz. }
              assert (Hdiv : mn - range_inf r = range_size r * factor + (mn - range_inf r) mod range_size r).
              { unfold factor. apply Z.div_mod; lia. }
              assert (Hlow : range_inf r <= v - shift) by (unfold shift; lia).
              assert (Hhigh : v - shift <= range_sup r) by lia.
              assert (Hwrap : c99_wrap r v = v - shift).
              { unfold shift. apply c99_wrap_shift; try assumption.
                unfold in_range; unfold shift in Hlow, Hhigh; lia. }
              rewrite Hwrap.
              destruct (Z.eqb_spec factor 0) as [Hf0|Hfnz].
              ** assert (Hs0 : shift = 0) by (unfold shift; rewrite Hf0; lia).
                 rewrite Hs0, Z.sub_0_r. exact Hte.
              ** apply ET_Sub; [exact Hte | constructor].
Qed.

(** ------------------------------------------------------------------------- *)
(** 3. Coercion ([coerce_fixed]) and C-to-Apron translation                   *)
(** ------------------------------------------------------------------------- *)

Definition coerce_fixed (cfg : overflow_cfg) (cast : bool) (vr : var_ranges_t)
    (eval_fn : eval_fn_t) (r : int_range) (te : apron_texpr) : apron_texpr :=
  if (negb cast) && overflow_forbidden cfg r then
    te
  else
    reduce_fixed vr eval_fn te r.

Definition texpr_matches (cfg : overflow_cfg) (r : int_range)
    (rho : var_id -> Z) (te : apron_texpr) (v : Z) : Prop :=
  exists w, eval_texpr rho te w /\
    (w = v \/
     (r.(ir_is_bool) = false /\ overflow_forbidden cfg r = false /\ c99_wrap r w = v)).

Lemma eval_cexp_in_range : forall cfg rho ext_val e r v,
  wf_cexp e ->
  ext_val_typed ext_val ->
  c_exp_typ e = CTInt r ->
  eval_cexp cfg rho ext_val e v ->
  in_range r v.
Proof.
  intros cfg rho ext_val e r v Hwf Hext Hty Hev.
  induction Hev; simpl in *; try discriminate;
    try (eapply Hext; eassumption);
    try (inversion Hty; subst; assumption);
    try (inversion Hty; subst;
         match goal with
         | Hw : wf_range _ /\ _ , Ha : c99_apply_result _ _ _ _ |- _ =>
           destruct Hw as [Hwfr _]; unfold c99_apply_result in Ha;
           destruct (overflow_forbidden cfg r);
           [destruct Ha as [Hin Hres]; subst; exact Hin
           |subst; apply c99_wrap_in_range; exact Hwfr]
         end).
  - inversion Hty; subst. destruct Hwf as [_ [Hin0 [Hin1 _]]].
    subst. destruct (Z.eqb v1 0); assumption.
  - inversion Hty; subst. destruct Hwf as [_ [Hin0 [Hin1 _]]].
    match goal with
    | Hc : (_ /\ _ = 1) \/ (_ /\ _ = 0) |- _ =>
      destruct Hc as [[_ Hres]|[_ Hres]]; subst; assumption
    end.
  - inversion Hty; subst. destruct Hwf as [Hwfr _].
    apply c99_wrap_in_range; exact Hwfr.
Qed.

Theorem coerce_fixed_noncast_sound : forall cfg vr eval_fn rho te r v,
  wf_range r ->
  in_range r v ->
  var_ranges_sound vr rho ->
  eval_fn_sound eval_fn rho ->
  texpr_matches cfg r rho te v ->
  eval_texpr rho (coerce_fixed cfg false vr eval_fn r te) v.
Proof.
  intros cfg vr eval_fn rho te r v Hwf Hinv Hvr Heval [w [Hte Hmatch]].
  unfold coerce_fixed; simpl.
  destruct (overflow_forbidden cfg r) eqn:Hforb.
  - destruct Hmatch as [Heq | [_ [Habs _]]]; [subst; exact Hte | discriminate].
  - destruct Hmatch as [Heq | [_ [_ Hwrap]]].
    + subst. rewrite <- (c99_wrap_idempotent r v Hwf Hinv).
      apply reduce_fixed_sound; assumption.
    + rewrite <- Hwrap.
      apply reduce_fixed_sound; assumption.
Qed.

Theorem coerce_fixed_cast_sound : forall cfg vr eval_fn rho te dst v,
  wf_range dst ->
  var_ranges_sound vr rho ->
  eval_fn_sound eval_fn rho ->
  eval_texpr rho te v ->
  eval_texpr rho (coerce_fixed cfg true vr eval_fn dst te) (c99_wrap dst v).
Proof.
  intros cfg vr eval_fn rho te dst v Hwf Hvr Heval Hte.
  unfold coerce_fixed; simpl.
  apply reduce_fixed_sound; assumption.
Qed.

Definition translate_binop_opt (op : c_binop) : option apron_binop :=
  match op with
  | CBPlus => Some ABAdd
  | CBMinus => Some ABSub
  | CBMult => Some ABMul
  | CBDiv => Some ABDiv
  | CBMod => Some ABMod
  | _ => None
  end.

Definition fallback_oracle (oracle_fn : oracle_fn_t) (e : c_exp) : option apron_texpr :=
  if is_integral_typ (c_exp_typ e) then
    match oracle_fn e with
    | Some iv => Some (ATItv iv)
    | None => None
    end
  else None.

(** Verified C-to-Apron expression translator, fixing DEF-APRON-01 (#118):
    - [CECast (CTInt dst) e1]: when [e1] has integral type [CTInt src],
      coerces the translated [e1] to [src] FIRST before coercing to [dst]
      with [cast = true].
    - [CEUnop CUNeg e1 r]: when [r.(ir_is_bool)] is true, coerces [e1] and
      reduces the result to avoid deferred congruence on [_Bool].
    - [CEBinop (CBDiv|CBMod) e1 e2 r]: coerces both operands to [r] first.
    - Non-linear/volatile/bitfield/float/pointer subexpressions fall back to
      [fallback_oracle oracle_fn e]. *)
Fixpoint translate_expr_fixed (cfg : overflow_cfg) (vr : var_ranges_t)
    (eval_fn : eval_fn_t) (oracle_fn : oracle_fn_t) (e : c_exp)
    : option apron_texpr :=
  let raw :=
    match e with
    | CEConst c _ => Some (ATCst c)
    | CELval (LVVar x _) =>
      match vr x with
      | Some _ => Some (ATVar x)
      | None => None
      end
    | CELval _ => None
    | CEUnop CUNeg e1 r =>
      match c_exp_typ e1 with
      | CTInt r1 =>
        match translate_expr_fixed cfg vr eval_fn oracle_fn e1 with
        | Some te1 =>
          if r.(ir_is_bool) then
            let te1' := coerce_fixed cfg false vr eval_fn r1 te1 in
            Some (reduce_fixed vr eval_fn (ATUnop AUNeg te1') r)
          else
            Some (ATUnop AUNeg te1)
        | None => None
        end
      | _ => None
      end
    | CEUnop _ _ _ => None
    | CEBinop op e1 e2 r =>
      match translate_binop_opt op, c_exp_typ e1, c_exp_typ e2 with
      | Some aop, CTInt r1, CTInt r2 =>
        match translate_expr_fixed cfg vr eval_fn oracle_fn e1,
              translate_expr_fixed cfg vr eval_fn oracle_fn e2 with
        | Some te1, Some te2 =>
          let need_c :=
            match op with
            | CBDiv | CBMod => true
            | _ => r.(ir_is_bool)
            end in
          let te1' := if need_c then coerce_fixed cfg false vr eval_fn r1 te1 else te1 in
          let te2' := if need_c then coerce_fixed cfg false vr eval_fn r2 te2 else te2 in
          let res := ATBinop aop te1' te2' in
          if r.(ir_is_bool) then Some (reduce_fixed vr eval_fn res r) else Some res
        | _, _ => None
        end
      | _, _, _ => None
      end
    | CECmp _ _ _ _ => None
    | CECast (CTInt dst) e1 =>
      match c_exp_typ e1 with
      | CTInt src =>
        match translate_expr_fixed cfg vr eval_fn oracle_fn e1 with
        | Some te1 =>
          let te1_c := coerce_fixed cfg false vr eval_fn src te1 in
          Some (coerce_fixed cfg true vr eval_fn dst te1_c)
        | None => None
        end
      | _ => None
      end
    | CECast _ _ => None
    | CEAddrOf _ => None
    | CEFloat => None
    end
  in
  match raw with
  | Some te => Some te
  | None => fallback_oracle oracle_fn e
  end.

Lemma fallback_oracle_sound : forall cfg rho ext_val oracle_fn e r te v,
  oracle_fn_sound cfg rho ext_val oracle_fn ->
  eval_cexp cfg rho ext_val e v ->
  fallback_oracle oracle_fn e = Some te ->
  texpr_matches cfg r rho te v.
Proof.
  intros cfg rho ext_val oracle_fn e r te v Hor Hev Hfb.
  unfold fallback_oracle in Hfb.
  destruct (is_integral_typ (c_exp_typ e)); [| discriminate].
  destruct (oracle_fn e) as [iv|] eqn:Ho; [| discriminate].
  inversion Hfb; subst.
  exists v. split; [apply ET_Itv; eapply Hor; eassumption | left; reflexivity].
Qed.

Lemma c99_apply_texpr_matches : forall cfg r rho te raw res,
  wf_range r ->
  r.(ir_is_bool) = false ->
  eval_texpr rho te raw ->
  c99_apply_result cfg r raw res ->
  texpr_matches cfg r rho te res.
Proof.
  intros cfg r rho te raw res Hwf Hnb Hte Happ.
  unfold c99_apply_result in Happ.
  destruct (overflow_forbidden cfg r) eqn:Hforb.
  - destruct Happ as [_ Heq]; subst. exists raw; split; [exact Hte | left; reflexivity].
  - subst. exists raw; split; [exact Hte | right; repeat split; assumption].
Qed.

Lemma texpr_matches_binop_ring : forall cfg r rho te1 te2 v1 v2 res aop
    (f : Z -> Z -> Z),
  wf_range r ->
  r.(ir_is_bool) = false ->
  (forall w1 w2, eval_texpr rho te1 w1 -> eval_texpr rho te2 w2 ->
     eval_texpr rho (ATBinop aop te1 te2) (f w1 w2)) ->
  (forall w1 w2, c99_wrap r (f (c99_wrap r w1) (c99_wrap r w2)) = c99_wrap r (f w1 w2)) ->
  (forall w1 w2, c99_wrap r (f (c99_wrap r w1) w2) = c99_wrap r (f w1 w2)) ->
  (forall w1 w2, c99_wrap r (f w1 (c99_wrap r w2)) = c99_wrap r (f w1 w2)) ->
  texpr_matches cfg r rho te1 v1 ->
  texpr_matches cfg r rho te2 v2 ->
  c99_apply_result cfg r (f v1 v2) res ->
  texpr_matches cfg r rho (ATBinop aop te1 te2) res.
Proof.
  intros cfg r rho te1 te2 v1 v2 res aop f Hwf Hnb Hsem Hcong12 Hcong1 Hcong2
         [w1 [Hte1 Hm1]] [w2 [Hte2 Hm2]] Happ.
  unfold c99_apply_result in Happ.
  destruct (overflow_forbidden cfg r) eqn:Hforb.
  - destruct Hm1 as [He1 | [_ [Habs _]]]; [| discriminate].
    destruct Hm2 as [He2 | [_ [Habs _]]]; [| discriminate].
    destruct Happ as [_ Hres]; subst.
    exists (f v1 v2). split; [apply Hsem; assumption | left; reflexivity].
  - subst res.
    exists (f w1 w2). split; [apply Hsem; assumption |].
    right; repeat split; try assumption.
    destruct Hm1 as [He1 | [_ [_ Hw1]]]; destruct Hm2 as [He2 | [_ [_ Hw2]]]; subst;
      try reflexivity; [rewrite Hcong2 | rewrite Hcong1 | rewrite Hcong12]; reflexivity.
Qed.

Lemma c99_wrap_congruent_add_l : forall r a b,
  wf_range r -> r.(ir_is_bool) = false ->
  c99_wrap r (c99_wrap r a + b) = c99_wrap r (a + b).
Proof.
  intros r a b Hwf Hnb.
  rewrite <- c99_wrap_congruent_add by assumption.
  rewrite (c99_wrap_idempotent r (c99_wrap r a) Hwf (c99_wrap_in_range r a Hwf)).
  rewrite c99_wrap_congruent_add by assumption. reflexivity.
Qed.

Lemma c99_wrap_congruent_add_r : forall r a b,
  wf_range r -> r.(ir_is_bool) = false ->
  c99_wrap r (a + c99_wrap r b) = c99_wrap r (a + b).
Proof.
  intros r a b Hwf Hnb.
  rewrite <- c99_wrap_congruent_add by assumption.
  rewrite (c99_wrap_idempotent r (c99_wrap r b) Hwf (c99_wrap_in_range r b Hwf)).
  rewrite c99_wrap_congruent_add by assumption. reflexivity.
Qed.

Lemma c99_wrap_congruent_sub_l : forall r a b,
  wf_range r -> r.(ir_is_bool) = false ->
  c99_wrap r (c99_wrap r a - b) = c99_wrap r (a - b).
Proof.
  intros r a b Hwf Hnb.
  rewrite <- c99_wrap_congruent_sub by assumption.
  rewrite (c99_wrap_idempotent r (c99_wrap r a) Hwf (c99_wrap_in_range r a Hwf)).
  rewrite c99_wrap_congruent_sub by assumption. reflexivity.
Qed.

Lemma c99_wrap_congruent_sub_r : forall r a b,
  wf_range r -> r.(ir_is_bool) = false ->
  c99_wrap r (a - c99_wrap r b) = c99_wrap r (a - b).
Proof.
  intros r a b Hwf Hnb.
  rewrite <- c99_wrap_congruent_sub by assumption.
  rewrite (c99_wrap_idempotent r (c99_wrap r b) Hwf (c99_wrap_in_range r b Hwf)).
  rewrite c99_wrap_congruent_sub by assumption. reflexivity.
Qed.

Lemma c99_wrap_congruent_mul_l : forall r a b,
  wf_range r -> r.(ir_is_bool) = false ->
  c99_wrap r (c99_wrap r a * b) = c99_wrap r (a * b).
Proof.
  intros r a b Hwf Hnb.
  rewrite <- c99_wrap_congruent_mul by assumption.
  rewrite (c99_wrap_idempotent r (c99_wrap r a) Hwf (c99_wrap_in_range r a Hwf)).
  rewrite c99_wrap_congruent_mul by assumption. reflexivity.
Qed.

Lemma c99_wrap_congruent_mul_r : forall r a b,
  wf_range r -> r.(ir_is_bool) = false ->
  c99_wrap r (a * c99_wrap r b) = c99_wrap r (a * b).
Proof.
  intros r a b Hwf Hnb.
  rewrite <- c99_wrap_congruent_mul by assumption.
  rewrite (c99_wrap_idempotent r (c99_wrap r b) Hwf (c99_wrap_in_range r b Hwf)).
  rewrite c99_wrap_congruent_mul by assumption. reflexivity.
Qed.

Lemma wf_cexp_typ_wf_range : forall e r,
  wf_cexp e -> c_exp_typ e = CTInt r -> wf_range r.
Proof.
  intros e r Hwf Hty.
  destruct e as [? ?|lv|u ? ?|? ? ? ?|? ? ? ?|t ?|?|]; simpl in Hty, Hwf; try discriminate;
    try (inversion Hty; subst; tauto).
  - destruct lv as [? ?|? ?|? ?|[?| | |]]; simpl in Hty, Hwf; try discriminate; inversion Hty; subst; exact Hwf.
  - destruct u; simpl in Hty, Hwf; inversion Hty; subst; tauto.
Qed.

Theorem translate_expr_fixed_sound : forall cfg vr eval_fn oracle_fn rho ext_val e r te v,
  wf_cexp e ->
  var_ranges_sound vr rho ->
  eval_fn_sound eval_fn rho ->
  ext_val_typed ext_val ->
  oracle_fn_sound cfg rho ext_val oracle_fn ->
  c_exp_typ e = CTInt r ->
  eval_cexp cfg rho ext_val e v ->
  translate_expr_fixed cfg vr eval_fn oracle_fn e = Some te ->
  texpr_matches cfg r rho te v.
Proof.
  intros cfg vr eval_fn oracle_fn rho ext_val e.
  induction e as
    [c rc
    |lv
    |u e1 IH1 ru
    |b e1 IH1 e2 IH2 rb
    |op e1 IH1 e2 IH2 rc
    |t e1 IH1
    |x
    |];
    intros r te v Hwf Hvr Heval Hext Hor Hty Hev Htr;
    simpl in Hty, Htr.
  - (* CEConst *)
    inversion Hty; subst. inversion Htr; subst.
    inversion Hev; subst; [| simpl in *; discriminate].
    exists v; split; [constructor | left; reflexivity].
  - (* CELval *)
    destruct lv as [x rx|x rx|x rx|tl].
    + inversion Hty; subst.
      destruct (vr x) as [rx'|] eqn:Hrx.
      * inversion Htr; subst.
        inversion Hev; subst; [| simpl in *; discriminate].
        exists (rho x); split; [constructor | left; reflexivity].
      * eapply fallback_oracle_sound; eassumption.
    + eapply fallback_oracle_sound; eassumption.
    + eapply fallback_oracle_sound; eassumption.
    + eapply fallback_oracle_sound; eassumption.
  - (* CEUnop *)
    inversion Hty; subst.
    destruct u.
    + (* CUNeg *)
      destruct Hwf as [Hwfr Hwf1].
      destruct (c_exp_typ e1) as [r1| | |] eqn:Ht1;
        [| eapply fallback_oracle_sound; eassumption
         | eapply fallback_oracle_sound; eassumption
         | eapply fallback_oracle_sound; eassumption].
      destruct (translate_expr_fixed cfg vr eval_fn oracle_fn e1) as [te1|] eqn:Htr1;
        [| eapply fallback_oracle_sound; eassumption].
      inversion Hev; subst; [simpl in *; discriminate |].
      match goal with H : c_exp_typ e1 = CTInt _ |- _ => rewrite Ht1 in H; inversion H; subst r1 end.
      assert (Hm1 : texpr_matches cfg r rho te1 v1)
        by (eapply IH1; [exact Hwf1 | exact Hvr | exact Heval | exact Hext | exact Hor | reflexivity | assumption | reflexivity]).
      assert (Hinv1 : in_range r v1)
        by (eapply eval_cexp_in_range; [exact Hwf1 | exact Hext | exact Ht1 | eassumption]).
      match goal with
      | Happ : c99_apply_result cfg r (- v1) v |- _ =>
        destruct r.(ir_is_bool) eqn:Hbool; inversion Htr; subst;
        [assert (Hte1' : eval_texpr rho (coerce_fixed cfg false vr eval_fn r te1) v1)
           by (apply coerce_fixed_noncast_sound; assumption);
         unfold c99_apply_result, overflow_forbidden in Happ; rewrite Hbool in Happ; subst v;
         exists (c99_wrap r (- v1)); split; [| left; reflexivity];
         apply reduce_fixed_sound; try assumption; apply ET_Neg; exact Hte1'
        |destruct Hm1 as [w1 [Hte1 Hm1']];
         unfold c99_apply_result in Happ;
         destruct (overflow_forbidden cfg r) eqn:Hforb;
         [destruct Hm1' as [He1 | [_ [Habs _]]]; [| discriminate];
          destruct Happ as [_ Hv]; subst;
          exists (- v1); split; [apply ET_Neg; exact Hte1 | left; reflexivity]
         |subst v; exists (- w1); split; [apply ET_Neg; exact Hte1 |];
          right; repeat split; try assumption;
          destruct Hm1' as [He1 | [_ [_ Hw1]]]; subst; [reflexivity |];
          rewrite c99_wrap_congruent_neg by assumption; reflexivity]]
      end.
    + (* CUBNot *)
      eapply fallback_oracle_sound; eassumption.
    + (* CULNot *)
      eapply fallback_oracle_sound; eassumption.
  - (* CEBinop *)
    inversion Hty; subst.
    destruct Hwf as [Hwfr [Hwf1 Hwf2]].
    destruct (translate_binop_opt b) as [aop|] eqn:Hop;
      [| eapply fallback_oracle_sound; eassumption].
    destruct (c_exp_typ e1) as [r1| | |] eqn:Ht1;
      try (eapply fallback_oracle_sound; eassumption).
    destruct (c_exp_typ e2) as [r2| | |] eqn:Ht2;
      try (eapply fallback_oracle_sound; eassumption).
    destruct (translate_expr_fixed cfg vr eval_fn oracle_fn e1) as [te1|] eqn:Htr1;
      [| eapply fallback_oracle_sound; eassumption].
    destruct (translate_expr_fixed cfg vr eval_fn oracle_fn e2) as [te2|] eqn:Htr2;
      [| eapply fallback_oracle_sound; eassumption].
    destruct b; simpl in Hop; try discriminate; inversion Hop; subst aop;
      inversion Hev; subst; try (simpl in *; discriminate);
      rewrite Ht1 in *; rewrite Ht2 in *;
      repeat match goal with
      | H : CTInt _ = CTInt _ |- _ => inversion H; subst; clear H
      end;
      assert (Hm1 : texpr_matches cfg r rho te1 v1)
        by (eapply IH1; [exact Hwf1 | exact Hvr | exact Heval | exact Hext | exact Hor | reflexivity | assumption | reflexivity]);
      assert (Hm2 : texpr_matches cfg r rho te2 v2)
        by (eapply IH2; [exact Hwf2 | exact Hvr | exact Heval | exact Hext | exact Hor | reflexivity | assumption | reflexivity]);
      assert (Hinv1 : in_range r v1)
        by (eapply eval_cexp_in_range; [exact Hwf1 | exact Hext | exact Ht1 | eassumption]);
      assert (Hinv2 : in_range r v2)
        by (eapply eval_cexp_in_range; [exact Hwf2 | exact Hext | exact Ht2 | eassumption]).
    + (* CBPlus *)
      destruct r.(ir_is_bool) eqn:Hbool; inversion Htr; subst.
      * unfold c99_apply_result, overflow_forbidden in *; rewrite Hbool in *; subst v.
        exists (c99_wrap r (v1 + v2)); split; [| left; reflexivity].
        apply reduce_fixed_sound; try assumption.
        apply ET_Add; apply coerce_fixed_noncast_sound; assumption.
      * eapply texpr_matches_binop_ring with (f := Z.add); try eassumption.
        -- intros w1 w2 H1 H2; apply ET_Add; assumption.
        -- intros; apply c99_wrap_congruent_add; assumption.
        -- intros; apply c99_wrap_congruent_add_l; assumption.
        -- intros; apply c99_wrap_congruent_add_r; assumption.
    + (* CBMinus *)
      destruct r.(ir_is_bool) eqn:Hbool; inversion Htr; subst.
      * unfold c99_apply_result, overflow_forbidden in *; rewrite Hbool in *; subst v.
        exists (c99_wrap r (v1 - v2)); split; [| left; reflexivity].
        apply reduce_fixed_sound; try assumption.
        apply ET_Sub; apply coerce_fixed_noncast_sound; assumption.
      * eapply texpr_matches_binop_ring with (f := Z.sub); try eassumption.
        -- intros w1 w2 H1 H2; apply ET_Sub; assumption.
        -- intros; apply c99_wrap_congruent_sub; assumption.
        -- intros; apply c99_wrap_congruent_sub_l; assumption.
        -- intros; apply c99_wrap_congruent_sub_r; assumption.
    + (* CBMult *)
      destruct r.(ir_is_bool) eqn:Hbool; inversion Htr; subst.
      * unfold c99_apply_result, overflow_forbidden in *; rewrite Hbool in *; subst v.
        exists (c99_wrap r (v1 * v2)); split; [| left; reflexivity].
        apply reduce_fixed_sound; try assumption.
        apply ET_Mul; apply coerce_fixed_noncast_sound; assumption.
      * eapply texpr_matches_binop_ring with (f := Z.mul); try eassumption.
        -- intros w1 w2 H1 H2; apply ET_Mul; assumption.
        -- intros; apply c99_wrap_congruent_mul; assumption.
        -- intros; apply c99_wrap_congruent_mul_l; assumption.
        -- intros; apply c99_wrap_congruent_mul_r; assumption.
    + (* CBDiv *)
      assert (Hte1' : eval_texpr rho (coerce_fixed cfg false vr eval_fn r te1) v1)
        by (apply coerce_fixed_noncast_sound; assumption).
      assert (Hte2' : eval_texpr rho (coerce_fixed cfg false vr eval_fn r te2) v2)
        by (apply coerce_fixed_noncast_sound; assumption).
      assert (Hdiv : eval_texpr rho (ATBinop ABDiv (coerce_fixed cfg false vr eval_fn r te1)
                                                    (coerce_fixed cfg false vr eval_fn r te2))
                                (Z.quot v1 v2)).
      { eapply ET_Div; [exact Hte1' | exact Hte2' | assumption | left; reflexivity]. }
      destruct r.(ir_is_bool) eqn:Hbool; inversion Htr; subst.
      * unfold c99_apply_result, overflow_forbidden in *; rewrite Hbool in *; subst v.
        exists (c99_wrap r (Z.quot v1 v2)); split; [| left; reflexivity].
        apply reduce_fixed_sound; assumption.
      * eapply c99_apply_texpr_matches; eassumption.
    + (* CBMod *)
      assert (Hte1' : eval_texpr rho (coerce_fixed cfg false vr eval_fn r te1) v1)
        by (apply coerce_fixed_noncast_sound; assumption).
      assert (Hte2' : eval_texpr rho (coerce_fixed cfg false vr eval_fn r te2) v2)
        by (apply coerce_fixed_noncast_sound; assumption).
      assert (Hmod : eval_texpr rho (ATBinop ABMod (coerce_fixed cfg false vr eval_fn r te1)
                                                    (coerce_fixed cfg false vr eval_fn r te2))
                                (Z.rem v1 v2)).
      { eapply ET_Mod; [exact Hte1' | exact Hte2' | assumption | reflexivity]. }
      destruct r.(ir_is_bool) eqn:Hbool; inversion Htr; subst.
      * unfold c99_apply_result, overflow_forbidden in *; rewrite Hbool in *; subst v.
        exists (c99_wrap r (Z.rem v1 v2)); split; [| left; reflexivity].
        apply reduce_fixed_sound; assumption.
      * eapply c99_apply_texpr_matches; eassumption.
  - (* CECmp *)
    eapply fallback_oracle_sound; eassumption.
  - (* CECast *)
    destruct t as [dst| | |]; try discriminate.
    inversion Hty; subst dst.
    destruct Hwf as [Hwfr Hwf1].
    destruct (c_exp_typ e1) as [src| | |] eqn:Ht1;
      try (eapply fallback_oracle_sound; eassumption).
    destruct (translate_expr_fixed cfg vr eval_fn oracle_fn e1) as [te1|] eqn:Htr1;
      [| eapply fallback_oracle_sound; eassumption].
    inversion Htr; subst.
    inversion Hev; subst.
    + match goal with H : is_ext_cexp _ = true |- _ => simpl in H; rewrite Ht1 in H; simpl in H; discriminate end.
    + assert (Hwfsrc : wf_range src) by (eapply wf_cexp_typ_wf_range; [exact Hwf1 | exact Ht1]).
      assert (Hm1 : texpr_matches cfg src rho te1 v1)
        by (eapply IH1; [exact Hwf1 | exact Hvr | exact Heval | exact Hext | exact Hor | reflexivity | assumption | reflexivity]).
      assert (Hinv1 : in_range src v1)
        by (eapply eval_cexp_in_range; [exact Hwf1 | exact Hext | exact Ht1 | eassumption]).
      assert (Hte1c : eval_texpr rho (coerce_fixed cfg false vr eval_fn src te1) v1).
      { apply coerce_fixed_noncast_sound; assumption. }
      exists (c99_wrap r v1); split; [| left; reflexivity].
      apply coerce_fixed_cast_sound; assumption.
  - (* CEAddrOf *)
    discriminate.
  - (* CEFloat *)
    discriminate.
Qed.

(** ------------------------------------------------------------------------- *)
(** 4. Constraint lowering ([constraint_expr_fixed])                          *)
(** ------------------------------------------------------------------------- *)

Definition translate_relation_fixed (e : apron_texpr) (op : c_rel) : apron_tcons :=
  match op with
  | CRLe => mk_apron_tcons (ATUnop AUNeg e) ARSupeq
  | CRLt => mk_apron_tcons (ATUnop AUNeg e) ARSup
  | CRGe => mk_apron_tcons e ARSupeq
  | CRGt => mk_apron_tcons e ARSup
  | CREq => mk_apron_tcons e AREq
  | CRNe => mk_apron_tcons e ARDiseq
  end.

Lemma translate_relation_fixed_sound : forall rho e1 e2 v1 v2 op,
  eval_texpr rho e1 v1 ->
  eval_texpr rho e2 v2 ->
  eval_c_rel op v1 v2 ->
  eval_tcons rho (translate_relation_fixed (ATBinop ABSub e1 e2) op).
Proof.
  intros rho e1 e2 v1 v2 op H1 H2 Hrel.
  unfold eval_tcons, translate_relation_fixed; destruct op; simpl in *.
  - exists (-(v1 - v2)); split; [apply ET_Neg; apply ET_Sub; assumption | lia].
  - exists (-(v1 - v2)); split; [apply ET_Neg; apply ET_Sub; assumption | lia].
  - exists (v1 - v2); split; [apply ET_Sub; assumption | lia].
  - exists (v1 - v2); split; [apply ET_Sub; assumption | lia].
  - exists (v1 - v2); split; [apply ET_Sub; assumption | lia].
  - exists (v1 - v2); split; [apply ET_Sub; assumption | lia].
Qed.

Fixpoint constraint_expr_fixed (cfg : overflow_cfg) (vr : var_ranges_t)
    (eval_fn : eval_fn_t) (oracle_fn : oracle_fn_t)
    (e : c_exp) (positive : bool) : option apron_tcons :=
  match e with
  | CEUnop CULNot e1 _ =>
    constraint_expr_fixed cfg vr eval_fn oracle_fn e1 (negb positive)
  | CECmp op e1 e2 _ =>
    match c_exp_typ e1, c_exp_typ e2 with
    | CTInt r1, CTInt r2 =>
      match translate_expr_fixed cfg vr eval_fn oracle_fn e1,
            translate_expr_fixed cfg vr eval_fn oracle_fn e2 with
      | Some te1, Some te2 =>
        let te1' := coerce_fixed cfg false vr eval_fn r1 te1 in
        let te2' := coerce_fixed cfg false vr eval_fn r2 te2 in
        let op' := if positive then op else opposite_c_rel op in
        Some (translate_relation_fixed (ATBinop ABSub te1' te2') op')
      | _, _ => None
      end
    | _, _ => None
    end
  | _ => None
  end.

Theorem constraint_expr_fixed_sound :
  forall cfg vr eval_fn oracle_fn rho ext_val e (positive : bool) tc v,
  wf_cexp e ->
  var_ranges_sound vr rho ->
  eval_fn_sound eval_fn rho ->
  ext_val_typed ext_val ->
  oracle_fn_sound cfg rho ext_val oracle_fn ->
  eval_cexp cfg rho ext_val e v ->
  (if positive then v <> 0 else v = 0) ->
  constraint_expr_fixed cfg vr eval_fn oracle_fn e positive = Some tc ->
  eval_tcons rho tc.
Proof.
  intros cfg vr eval_fn oracle_fn rho ext_val e.
  induction e as
    [c rc | lv | u e1 IH1 ru | b e1 IH1 e2 IH2 rb | op e1 IH1 e2 IH2 rc | t e1 IH1 | x |];
    intros positive tc v Hwf Hvr Heval Hext Hor Hev Hpol Hc;
    simpl in Hc; try discriminate.
  - (* CEUnop CULNot *)
    destruct u; try discriminate.
    destruct Hwf as [_ [_ [_ Hwf1]]].
    inversion Hev; subst; [simpl in *; discriminate |].
    eapply IH1; try eassumption.
    destruct positive; simpl in *; destruct (Z.eqb_spec v1 0); lia.
  - (* CECmp *)
    destruct Hwf as [_ [_ [_ [Hwf1 Hwf2]]]].
    destruct (c_exp_typ e1) as [r1| | |] eqn:Ht1; try discriminate.
    destruct (c_exp_typ e2) as [r2| | |] eqn:Ht2; try discriminate.
    destruct (translate_expr_fixed cfg vr eval_fn oracle_fn e1) as [te1|] eqn:Htr1; try discriminate.
    destruct (translate_expr_fixed cfg vr eval_fn oracle_fn e2) as [te2|] eqn:Htr2; try discriminate.
    inversion Hc; subst tc.
    inversion Hev; subst; [simpl in *; discriminate |].
    match goal with
    | Hty1 : c_exp_typ e1 = CTInt _, Hty2 : c_exp_typ e2 = CTInt _,
      He1 : eval_cexp cfg rho ext_val e1 v1, He2 : eval_cexp cfg rho ext_val e2 v2,
      Hrel : (_ /\ _ = 1) \/ (_ /\ _ = 0) |- _ =>
      rewrite Ht1 in Hty1; inversion Hty1; subst r1;
      rewrite Ht2 in Hty2; inversion Hty2; subst r2;
      assert (Hwfrc : wf_range rc0) by (eapply wf_cexp_typ_wf_range; [exact Hwf1 | exact Ht1]);
      assert (Hm1 : texpr_matches cfg rc0 rho te1 v1)
        by (eapply translate_expr_fixed_sound; [exact Hwf1 | exact Hvr | exact Heval | exact Hext | exact Hor | exact Ht1 | exact He1 | exact Htr1]);
      assert (Hm2 : texpr_matches cfg rc0 rho te2 v2)
        by (eapply translate_expr_fixed_sound; [exact Hwf2 | exact Hvr | exact Heval | exact Hext | exact Hor | exact Ht2 | exact He2 | exact Htr2]);
      assert (Hinv1 : in_range rc0 v1)
        by (eapply eval_cexp_in_range; [exact Hwf1 | exact Hext | exact Ht1 | exact He1]);
      assert (Hinv2 : in_range rc0 v2)
        by (eapply eval_cexp_in_range; [exact Hwf2 | exact Hext | exact Ht2 | exact He2]);
      assert (Hte1' : eval_texpr rho (coerce_fixed cfg false vr eval_fn rc0 te1) v1)
        by (apply coerce_fixed_noncast_sound; assumption);
      assert (Hte2' : eval_texpr rho (coerce_fixed cfg false vr eval_fn rc0 te2) v2)
        by (apply coerce_fixed_noncast_sound; assumption);
      apply translate_relation_fixed_sound with (v1 := v1) (v2 := v2); try assumption;
      destruct positive;
      [destruct Hrel as [[Hr _]|[_ H0]]; [exact Hr | lia]
      |apply opposite_c_rel_spec; destruct Hrel as [[_ H1]|[Hnr _]]; [lia | exact Hnr]]
    end.
Qed.

(** ------------------------------------------------------------------------- *)
(** 5. Interval truncation ([truncate_interval_fixed]) & Cvalue reducer       *)
(** ------------------------------------------------------------------------- *)

Definition aitv_meet_bounds (iv : apron_itv) (inf sup : Z) : apron_itv :=
  match iv with
  | AItvBot => AItvBot
  | AItv lo hi =>
    let lo' := match lo with None => Some inf | Some l => Some (Z.max l inf) end in
    let hi' := match hi with None => Some sup | Some h => Some (Z.min h sup) end in
    aitv_of_bounds lo' hi'
  end.

(** Fixed [truncate_interval] (DEF-APRON-03, #120):
    Clamps [iv] to [[range_inf r, range_sup r]] ONLY when [overflow_forbidden cfg r = true]
    (UB on overflow). Under modular wraparound ([overflow_forbidden cfg r = false]),
    clamping an unreduced overflowing interval is unsound and must NOT be done. *)
Definition truncate_interval_fixed (cfg : overflow_cfg) (r : int_range)
    (iv : apron_itv) : apron_itv :=
  if overflow_forbidden cfg r then
    aitv_meet_bounds iv (range_inf r) (range_sup r)
  else
    iv.

Theorem truncate_interval_fixed_sound : forall cfg r iv raw res,
  gamma_aitv iv raw ->
  c99_apply_result cfg r raw res ->
  (overflow_forbidden cfg r = false -> raw = res) ->
  gamma_aitv (truncate_interval_fixed cfg r iv) res.
Proof.
  intros cfg r iv raw res Hiv Happ Hwrap.
  unfold truncate_interval_fixed.
  destruct (overflow_forbidden cfg r) eqn:Hforb.
  - unfold c99_apply_result in Happ; rewrite Hforb in Happ.
    destruct Happ as [[Hlo Hhi] Hres]; subst res.
    destruct iv as [|lo hi]; [contradiction |].
    destruct Hiv as [Hglo Hghi].
    unfold IvalSpec.bound_le, IvalSpec.bound_ge in Hglo, Hghi.
    unfold aitv_meet_bounds. apply aitv_of_bounds_gamma;
      [destruct lo as [l|]; simpl in *; unfold IvalSpec.bound_le; lia
      |destruct hi as [h|]; simpl in *; unfold IvalSpec.bound_ge; lia].
  - rewrite <- (Hwrap eq_refl). exact Hiv.
Qed.

(** Safe conversions between [IvalSpec.itv] and [apron_itv] plus fixed
    [reduce_apron_itv_fixed] (DEF-APRON-04, #121). *)
Definition ival_to_apron_itv_fixed (o : IvalSpec.or_bottom IvalSpec.itv) : apron_itv :=
  match o with
  | IvalSpec.Bottom => AItvBot
  | IvalSpec.Value t => aitv_of_bounds t.(IvalSpec.min) t.(IvalSpec.max)
  end.

Definition apron_itv_to_ival_fixed (iv : apron_itv) : IvalSpec.or_bottom IvalSpec.itv :=
  match iv with
  | AItvBot => IvalSpec.Bottom
  | AItv lo hi =>
    if aitv_is_bottom iv then IvalSpec.Bottom
    else IvalSpec.Value (IvalSpec.inject_range lo hi)
  end.

Theorem ival_to_apron_itv_fixed_sound : forall t v,
  IvalSpec.gamma t v -> gamma_aitv (ival_to_apron_itv_fixed (IvalSpec.Value t)) v.
Proof.
  intros t v [Hlo [Hhi _]]. unfold ival_to_apron_itv_fixed.
  apply aitv_of_bounds_gamma; assumption.
Qed.

Theorem apron_itv_to_ival_fixed_sound : forall iv v,
  gamma_aitv iv v ->
  exists t, apron_itv_to_ival_fixed iv = IvalSpec.Value t /\ IvalSpec.gamma t v.
Proof.
  intros iv v Hg. unfold apron_itv_to_ival_fixed.
  destruct iv as [|lo hi]; [contradiction |].
  destruct (aitv_is_bottom (AItv lo hi)) eqn:Hbot.
  - exfalso. eapply aitv_is_bottom_sound; eassumption.
  - exists (IvalSpec.inject_range lo hi); split; [reflexivity |].
    destruct Hg as [Hlo Hhi].
    unfold IvalSpec.gamma, IvalSpec.inject_range; simpl. repeat split; try assumption.
    rewrite Z.mod_1_r. reflexivity.
Qed.

(** Fixed [reduce_apron_itv] (DEF-APRON-04, #121): returns [or_bottom (itv * itv)]
    so an empty intersection cleanly signals [Bottom] instead of injecting
    [Ival.bottom] into [Main_values.Interval.t]. *)
Definition reduce_apron_itv_fixed (cval_itv : IvalSpec.itv) (apron_opt : option IvalSpec.itv)
    : IvalSpec.or_bottom (IvalSpec.itv * IvalSpec.itv) :=
  match apron_opt with
  | None => IvalSpec.Value (cval_itv, cval_itv)
  | Some a_itv =>
    match IvalLattice.narrow a_itv cval_itv with
    | IvalSpec.Bottom => IvalSpec.Bottom
    | IvalSpec.Value red => IvalSpec.Value (red, red)
    end
  end.

Theorem reduce_apron_itv_fixed_sound : forall cval_itv apron_opt v,
  IvalSpec.wf cval_itv ->
  IvalSpec.gamma cval_itv v ->
  (match apron_opt with None => True | Some a => IvalSpec.wf a /\ IvalSpec.gamma a v end) ->
  exists r1 r2,
    reduce_apron_itv_fixed cval_itv apron_opt = IvalSpec.Value (r1, r2) /\
    IvalSpec.gamma r1 v /\ IvalSpec.gamma r2 v.
Proof.
  intros cval_itv apron_opt v Hwfc Hgc Hga.
  unfold reduce_apron_itv_fixed.
  destruct apron_opt as [a|].
  - destruct Hga as [Hwfa Hga].
    destruct (IvalLattice.narrow_sound a cval_itv Hwfa Hwfc v Hga Hgc)
      as [red [Hnar Hgred]].
    rewrite Hnar. exists red, red. split; [reflexivity | split; exact Hgred].
  - exists cval_itv, cval_itv. split; [reflexivity | split; exact Hgc].
Qed.
