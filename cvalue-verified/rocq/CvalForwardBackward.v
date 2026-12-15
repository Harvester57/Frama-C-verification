From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith IvalBitwise IvalBackward.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalArith FvalBackward FvalCast.
From OffsetmapVerified Require Import TrOffset.
From CvalueVerified Require Import CvalTypes IntSet IvalUnified CvalSpec CvalLattice CvalPointerArith.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** CvalForwardBackward.v: Alarm guards (atruth), forward expression/cast     *)
(** evaluation, bit-level reinterpretation, and backward refinement (with     *)
(** overflow-guarded BMult, sound BShiftlt, and float<->int inverse casts).   *)
(**                                                                           *)
(** All discrete theorems are Closed under the global context; only Flocq     *)
(** float-backed theorems use the 4 standard Stdlib.Reals axioms.             *)
(** ========================================================================= *)

Local Arguments sorted_strict _ : simpl never.
Local Arguments map_lookup _ _ : simpl never.
Local Arguments cv_map_bases _ : simpl never.
Local Arguments bs_union _ _ : simpl never.
Local Arguments bs_inter _ _ : simpl never.
Local Arguments base_set_mem _ _ : simpl never.

(** ========================================================================= *)
(** Part 1: Relation helpers, integer bounds, and float extraction helpers    *)
(** ========================================================================= *)

Definition crel_swap (r : crel) : crel :=
  match r with
  | CLt => CGt
  | CLe => CGe
  | CGt => CLt
  | CGe => CLe
  | CEq => CEq
  | CNe => CNe
  end.

Definition crel_neg (r : crel) : crel :=
  match r with
  | CLt => CGe
  | CLe => CGt
  | CGt => CLe
  | CGe => CLt
  | CEq => CNe
  | CNe => CEq
  end.

Definition is_equality_rel (r : crel) : bool :=
  match r with
  | CEq | CNe => true
  | _ => false
  end.

Definition binop_to_crel (op : binop) : option crel :=
  match op with
  | BLt => Some CLt
  | BGt => Some CGt
  | BLe => Some CLe
  | BGe => Some CGe
  | BEq => Some CEq
  | BNe => Some CNe
  | _ => None
  end.

Lemma eval_crel_swap : forall r x y,
  eval_crel (crel_swap r) y x <-> eval_crel r x y.
Proof.
  intros [] x y; unfold eval_crel, IvalSpec.eval_rel; simpl; lia.
Qed.

Lemma eval_crel_neg : forall r x y,
  eval_crel (crel_neg r) x y <-> ~ eval_crel r x y.
Proof.
  intros [] x y; unfold eval_crel, IvalSpec.eval_rel; simpl; lia.
Qed.

Lemma flt_rel_eval_swap : forall prec emax r (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_rel_eval prec emax (crel_to_fval (crel_swap r)) y x =
  flt_rel_eval prec emax (crel_to_fval r) x y.
Proof.
  intros prec emax r x y Hprec Hmax.
  unfold flt_rel_eval.
  destruct (flt_is_nan prec emax x) eqn:Hnx.
  - apply flt_is_nan_iff in Hnx; subst x.
    rewrite flt_ieee_compare_nan_l, flt_ieee_compare_nan_r.
    destruct r; reflexivity.
  - destruct (flt_is_nan prec emax y) eqn:Hny.
    + apply flt_is_nan_iff in Hny; subst y.
      rewrite flt_ieee_compare_nan_l, flt_ieee_compare_nan_r.
      destruct r; reflexivity.
    + rewrite !FvalBackward.flt_ieee_compare_rank by assumption.
      destruct (Z.compare_spec (FvalBackward.flt_ieee_rank prec emax x)
                               (FvalBackward.flt_ieee_rank prec emax y)) as [Heq | Hlt | Hgt].
      * rewrite Heq, Z.compare_refl. destruct r; reflexivity.
      * rewrite (proj2 (Z.compare_gt_iff _ _) Hlt). destruct r; reflexivity.
      * rewrite (proj2 (Z.compare_lt_iff _ _) Hgt). destruct r; reflexivity.
Qed.

(** Integer type bounds and exact identity of [z_cast] within bounds. *)

Definition ik_bounds_itv (ik : ikind) : IvalSpec.itv :=
  if Z.leb ik.(ik_size) 0 then IvalSpec.top
  else IvalSpec.inject_range
         (Some (FvalCast.min_int ik.(ik_signed) ik.(ik_size)))
         (Some (FvalCast.max_int ik.(ik_signed) ik.(ik_size))).

Definition ik_bounds_cval (ik : ikind) : cval :=
  CVMap [(base_null, ITop (ik_bounds_itv ik))].

Lemma ik_bounds_itv_wf : forall ik, IvalSpec.wf (ik_bounds_itv ik).
Proof.
  intros [sz sg]. unfold ik_bounds_itv; simpl.
  destruct (Z.leb_spec sz 0) as [Hle | Hpos]; [apply IvalSpec.top_wf |].
  apply IvalSpec.inject_range_wf.
  unfold FvalCast.min_int, FvalCast.max_int.
  destruct sg.
  - pose proof (Z.pow_pos_nonneg 2 (sz - 1) ltac:(lia) ltac:(lia)). lia.
  - pose proof (Z.pow_pos_nonneg 2 sz ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma ik_bounds_cval_wf : forall sc ik, wf_cval sc (ik_bounds_cval ik).
Proof.
  intros sc ik. unfold ik_bounds_cval.
  cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
  constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
  split; [lia | split; [apply ik_bounds_itv_wf | split; [exact I | intro; lia]]].
Qed.

Lemma ik_bounds_cval_sound_int : forall ik z,
  1 <= ik.(ik_size) ->
  gamma_cval (ik_bounds_cval ik) (CCInt z) <->
  FvalCast.min_int ik.(ik_signed) ik.(ik_size) <= z <=
  FvalCast.max_int ik.(ik_signed) ik.(ik_size).
Proof.
  intros [sz sg] z Hsz. unfold ik_bounds_cval, ik_bounds_itv; simpl in *.
  rewrite (proj2 (Z.leb_gt sz 0) ltac:(lia)).
  cbn [gamma_cval]. unfold map_lookup; simpl.
  rewrite IvalSpec.inject_range_sound. simpl. tauto.
Qed.

Lemma z_cast_id_in_bounds : forall size signed z,
  1 <= size ->
  FvalCast.min_int signed size <= z <= FvalCast.max_int signed size ->
  IvalSpec.z_cast size signed z = z.
Proof.
  intros size signed z Hsz Hbd.
  unfold IvalSpec.z_cast, FvalCast.min_int, FvalCast.max_int in *.
  destruct signed.
  - assert (Hpow : Z.pow 2 size = 2 * Z.pow 2 (size - 1)).
    { replace size with (Z.succ (size - 1)) at 1 by lia.
      rewrite Z.pow_succ_r by lia. reflexivity. }
    rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. reflexivity.
Qed.

Definition no_overflow_int (ik : ikind) (v_math : cval) : bool :=
  Z.ltb 0 ik.(ik_size) && cv_is_included v_math (ik_bounds_cval ik).

Lemma no_overflow_int_sound : forall sc ik v_math z,
  wf_cval sc v_math ->
  no_overflow_int ik v_math = true ->
  gamma_cval v_math (CCInt z) ->
  IvalSpec.z_cast ik.(ik_size) ik.(ik_signed) z = z.
Proof.
  intros sc ik v_math z Hwf Hno Hgam.
  unfold no_overflow_int in Hno.
  rewrite andb_true_iff, Z.ltb_lt in Hno. destruct Hno as [Hsz Hinc].
  pose proof (cv_is_included_sound sc v_math (ik_bounds_cval ik) Hwf (ik_bounds_cval_wf sc ik) Hinc (CCInt z) Hgam) as Hbd.
  apply ik_bounds_cval_sound_int in Hbd; [| lia].
  apply z_cast_id_in_bounds; [lia | exact Hbd].
Qed.

(** Helpers for extracting float intervals from [cval]. *)

Definition cv_extract_f32 (v : cval) : option (FvalSpec.fval 24 128) :=
  match v with
  | CVTop _ _ => Some (FvalSpec.top 24 128)
  | CVMap m =>
      match map_lookup base_null m with
      | Some (IFloat32 fv) => Some fv
      | Some (ISet s) =>
          if sorted_mem_b 0 s then Some (FvalSpec.singleton 24 128 (flt_pos_zero 24 128))
          else None
      | Some (ITop iv) =>
          if IvalSpec.mem 0 iv then Some (FvalSpec.singleton 24 128 (flt_pos_zero 24 128))
          else None
      | _ => None
      end
  end.

Definition cv_extract_f64 (v : cval) : option (FvalSpec.fval 53 1024) :=
  match v with
  | CVTop _ _ => Some (FvalSpec.top 53 1024)
  | CVMap m =>
      match map_lookup base_null m with
      | Some (IFloat64 fv) => Some fv
      | Some (ISet s) =>
          if sorted_mem_b 0 s then Some (FvalSpec.singleton 53 1024 (flt_pos_zero 53 1024))
          else None
      | Some (ITop iv) =>
          if IvalSpec.mem 0 iv then Some (FvalSpec.singleton 53 1024 (flt_pos_zero 53 1024))
          else None
      | _ => None
      end
  end.

Lemma cv_extract_f32_wf : forall sc v fv,
  wf_cval sc v -> cv_extract_f32 v = Some fv -> FvalSpec.wf fv.
Proof.
  intros sc [bs org | m] fv Hwf Heq; simpl in Heq.
  - inversion Heq; subst. apply FvalSpec.top_wf; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax].
  - destruct Hwf as [Hsort Hfor].
    destruct (map_lookup base_null m) as [[s | fv0 | fv0 | iv]|] eqn:Hlk; try discriminate.
    + destruct (sorted_mem_b 0 s); [| discriminate].
      inversion Heq; subst. apply FvalSpec.singleton_wf; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax].
    + inversion Heq; subst.
      apply map_lookup_In in Hlk; [| exact Hsort].
      rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))).
    + destruct (IvalSpec.mem 0 iv); [| discriminate].
      inversion Heq; subst. apply FvalSpec.singleton_wf; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax].
Qed.

Lemma cv_extract_f32_sound : forall sc v f,
  wf_cval sc v ->
  gamma_cval v (CCFloat32 f) ->
  exists fv, cv_extract_f32 v = Some fv /\ FvalSpec.gamma fv f.
Proof.
  intros sc [bs org | m] f Hwf Hgam; simpl in *.
  - exists (FvalSpec.top 24 128). split; [reflexivity |].
    apply FvalSpec.top_sound; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax].
  - destruct Hwf as [Hsort Hfor].
    destruct (map_lookup base_null m) as [[s | fv0 | fv0 | iv]|] eqn:Hlk; try contradiction.
    + destruct Hgam as [H0 ->].
      apply map_lookup_In in Hlk; [| exact Hsort].
      rewrite Forall_forall in Hfor.
      pose proof (proj1 (proj2 (Hfor _ Hlk))) as [Hss _].
      rewrite (proj2 (sorted_mem_b_iff 0 s Hss) H0).
      eexists; split; [reflexivity | apply FvalSpec.singleton_sound; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax | reflexivity]].
    + exists fv0. split; [reflexivity | exact Hgam].
    + destruct Hgam as [H0 ->].
      rewrite (proj2 (IvalSpec.mem_iff 0 iv) H0).
      eexists; split; [reflexivity | apply FvalSpec.singleton_sound; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax | reflexivity]].
Qed.

Lemma cv_extract_f64_wf : forall sc v fv,
  wf_cval sc v -> cv_extract_f64 v = Some fv -> FvalSpec.wf fv.
Proof.
  intros sc [bs org | m] fv Hwf Heq; simpl in Heq.
  - inversion Heq; subst. apply FvalSpec.top_wf; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax].
  - destruct Hwf as [Hsort Hfor].
    destruct (map_lookup base_null m) as [[s | fv0 | fv0 | iv]|] eqn:Hlk; try discriminate.
    + destruct (sorted_mem_b 0 s); [| discriminate].
      inversion Heq; subst. apply FvalSpec.singleton_wf; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax].
    + inversion Heq; subst.
      apply map_lookup_In in Hlk; [| exact Hsort].
      rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))).
    + destruct (IvalSpec.mem 0 iv); [| discriminate].
      inversion Heq; subst. apply FvalSpec.singleton_wf; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax].
Qed.

Lemma cv_extract_f64_sound : forall sc v f,
  wf_cval sc v ->
  gamma_cval v (CCFloat64 f) ->
  exists fv, cv_extract_f64 v = Some fv /\ FvalSpec.gamma fv f.
Proof.
  intros sc [bs org | m] f Hwf Hgam; simpl in *.
  - exists (FvalSpec.top 53 1024). split; [reflexivity |].
    apply FvalSpec.top_sound; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax].
  - destruct Hwf as [Hsort Hfor].
    destruct (map_lookup base_null m) as [[s | fv0 | fv0 | iv]|] eqn:Hlk; try contradiction.
    + destruct Hgam as [H0 ->].
      apply map_lookup_In in Hlk; [| exact Hsort].
      rewrite Forall_forall in Hfor.
      pose proof (proj1 (proj2 (Hfor _ Hlk))) as [Hss _].
      rewrite (proj2 (sorted_mem_b_iff 0 s Hss) H0).
      eexists; split; [reflexivity | apply FvalSpec.singleton_sound; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax | reflexivity]].
    + exists fv0. split; [reflexivity | exact Hgam].
    + destruct Hgam as [H0 ->].
      rewrite (proj2 (IvalSpec.mem_iff 0 iv) H0).
      eexists; split; [reflexivity | apply FvalSpec.singleton_sound; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax | reflexivity]].
Qed.

(** Helper: truth value to [cval] ({0}, {1}, or {0, 1}). *)

Definition cv_of_ctruth (sc : Z) (t : ctruth) : cval :=
  match t with
  | CTTrue => cv_inject_ival (iv_inject_singleton sc 1)
  | CTFalse => cv_inject_ival (iv_inject_singleton sc 0)
  | CTUnknown => cv_inject_ival (iv_inject_set sc [0; 1])
  end.

Lemma cv_of_ctruth_wf : forall sc t, wf_cval sc (cv_of_ctruth sc t).
Proof.
  intros sc []; unfold cv_of_ctruth; apply cv_inject_ival_wf;
    [apply iv_inject_singleton_wf | apply iv_inject_singleton_wf | apply iv_inject_set_wf].
Qed.

Lemma cv_of_ctruth_sound : forall sc t b,
  (t = CTTrue -> b = true) ->
  (t = CTFalse -> b = false) ->
  gamma_cval (cv_of_ctruth sc t) (CCInt (if b then 1 else 0)).
Proof.
  intros sc [] b Ht Hf; unfold cv_of_ctruth; rewrite cv_inject_ival_sound_int.
  - rewrite (Ht eq_refl). apply iv_inject_singleton_sound; reflexivity.
  - rewrite (Hf eq_refl). apply iv_inject_singleton_sound; reflexivity.
  - apply iv_inject_set_sound. destruct b; simpl; auto.
Qed.

Definition cv_non_bottom_opt (v : cval) : option cval :=
  if cv_is_bottom v then None else Some v.

(** ========================================================================= *)
(** Part 2: Alarm Guards returning [atruth] (100% Discrete)                   *)
(** ========================================================================= *)

(** 2.1. [assume_non_zero] *)

Definition P_non_zero (c : cval_conc) : Prop :=
  match c with
  | CCInt z => z <> 0
  | CCFloat32 f =>
      flt_is_nan 24 128 f = true \/
      (f <> flt_pos_zero 24 128 /\ f <> flt_neg_zero 24 128)
  | CCFloat64 f =>
      flt_is_nan 53 1024 f = true \/
      (f <> flt_pos_zero 53 1024 /\ f <> flt_neg_zero 53 1024)
  | CCPtr _ _ => Logic.True
  | CCGarbled _ => Logic.True
  end.

Definition ival_remove_zero (iv : ival) : ival :=
  match iv with
  | ISet s => ISet (sorted_remove 0 s)
  | ITop t =>
      match IvalBackward.backward_comp_left IvalSpec.Ne t (IvalSpec.inject_singleton 0) with
      | IvalSpec.Bottom => ISet []
      | IvalSpec.Value t' => ITop t'
      end
  | IFloat32 _ | IFloat64 _ => iv
  end.

Lemma sorted_remove_length_le : forall x l,
  (length (sorted_remove x l) <= length l)%nat.
Proof.
  intros x l. induction l as [| y ys IH]; simpl; [lia |].
  destruct (Z.ltb x y); [simpl; lia |].
  destruct (Z.eqb x y); [simpl; lia |].
  simpl; lia.
Qed.

Lemma ival_remove_zero_wf : forall sc iv,
  0 <= sc -> wf_ival sc iv -> wf_ival sc (ival_remove_zero iv).
Proof.
  intros sc [s | fv | fv | t] Hsc Hwf; cbn [ival_remove_zero wf_ival] in *; try exact Hwf.
  - destruct Hwf as [Hs Hlen]. split.
    + apply sorted_remove_sorted; exact Hs.
    + pose proof (sorted_remove_length_le 0 s). lia.
  - destruct (IvalBackward.backward_comp_left IvalSpec.Ne t (IvalSpec.inject_singleton 0)) as [| t'] eqn:E;
      cbn [wf_ival].
    + unfold wf_int_set; split; [unfold sorted_strict; exact I | simpl; lia].
    + eapply IvalBackward.backward_comp_left_wf;
        [exact Hwf | apply IvalSpec.inject_singleton_wf | exact E].
Qed.

Definition assume_non_zero (sc : Z) (v : cval) : atruth cval :=
  if cv_is_bottom v then TTrue
  else if negb (cv_contains_zero v) then TTrue
  else if negb (cv_contains_non_zero v) then TFalse
  else
    match v with
    | CVTop bs org => TUnknown (CVTop bs org)
    | CVMap m =>
        match map_lookup base_null m with
        | None => TTrue
        | Some iv =>
            let iv' := ival_remove_zero iv in
            if ival_is_bottom_b iv' then TUnknown (CVMap (cv_map_remove base_null m))
            else TUnknown (CVMap (cv_map_insert base_null iv' m))
        end
    end.

Lemma flt_contains_a_zero_false_nz : forall prec emax (fv : FvalSpec.fval prec emax) f,
  1 < prec -> prec < emax ->
  FvalSpec.wf fv ->
  FvalSpec.contains_a_zero prec emax fv = false ->
  FvalSpec.gamma fv f ->
  flt_is_nan prec emax f = true \/ (f <> flt_pos_zero prec emax /\ f <> flt_neg_zero prec emax).
Proof.
  intros prec emax fv f Hprec Hmax Hwf Hcz Hgam.
  destruct (flt_is_nan prec emax f) eqn:Hn; [left; reflexivity |].
  right. split; intro Heq; subst f.
  - pose proof (proj2 (FvalSpec.contains_a_zero_sound prec emax fv Hprec Hmax Hwf) (or_intror Hgam)).
    congruence.
  - pose proof (proj2 (FvalSpec.contains_a_zero_sound prec emax fv Hprec Hmax Hwf) (or_introl Hgam)).
    congruence.
Qed.

Lemma flt_contains_non_zero_false_zero : forall prec emax (fv : FvalSpec.fval prec emax) f,
  1 < prec -> prec < emax ->
  FvalSpec.wf fv ->
  FvalSpec.contains_non_zero prec emax fv = false ->
  FvalSpec.gamma fv f ->
  ~ (flt_is_nan prec emax f = true \/ (f <> flt_pos_zero prec emax /\ f <> flt_neg_zero prec emax)).
Proof.
  intros prec emax fv f Hprec Hmax Hwf Hcnz Hgam Hnz.
  assert (Hspec : FvalSpec.contains_non_zero prec emax fv = true).
  { apply (proj2 (FvalSpec.contains_non_zero_sound prec emax fv Hprec Hmax Hwf)).
    exists f. split; [exact Hgam |].
    destruct Hnz as [Hn | [H1 H2]]; split; intro Heq; subst f; try discriminate; contradiction. }
  congruence.
Qed.

Theorem assume_non_zero_sound : forall sc v,
  0 <= sc -> wf_cval sc v ->
  atruth_sound (wf_cval sc) gamma_cval P_non_zero v (assume_non_zero sc v).
Proof.
  intros sc v Hsc Hwf. unfold assume_non_zero.
  destruct (cv_is_bottom v) eqn:Hb.
  - simpl. intros c Hgam. exfalso. eapply cv_is_bottom_sound; eauto.
  - destruct (cv_contains_zero v) eqn:Hcz; simpl.
    + destruct (cv_contains_non_zero v) eqn:Hcnz; simpl.
      * destruct v as [bs org | m]; simpl.
        -- split; [exact Hwf | intros c Hgam _; exact Hgam].
        -- destruct Hwf as [Hsort Hfor].
           destruct (map_lookup base_null m) as [iv|] eqn:Hlk.
           ++ assert (Hiv_wf : wf_ival sc iv).
              { apply map_lookup_In in Hlk; [| exact Hsort].
                rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))). }
              assert (Hiv'_wf : wf_ival sc (ival_remove_zero iv)) by (apply ival_remove_zero_wf; assumption).
              destruct (ival_is_bottom_b (ival_remove_zero iv)) eqn:Hbot.
              ** split.
                 { split; [apply cv_map_remove_sorted; exact Hsort | apply cv_map_remove_Forall; exact Hfor]. }
                 { intros [z | f | f | b ofs | bs'] Hgam Hnz; cbn [gamma_cval] in *.
                   - rewrite Hlk in Hgam. rewrite cv_map_remove_lookup by exact Hsort. rewrite Z.eqb_refl.
                     destruct iv as [s | fv | fv | t]; cbn [ival_remove_zero ival_is_bottom_b] in *; try discriminate; try contradiction.
                     + destruct (sorted_remove 0 s) eqn:Erem; [| discriminate].
                       destruct Hiv_wf as [Hs _].
                       assert (Hin : In z (sorted_remove 0 s)) by (rewrite sorted_remove_In by exact Hs; split; assumption).
                       rewrite Erem in Hin. exact Hin.
                     + destruct (IvalBackward.backward_comp_left IvalSpec.Ne t (IvalSpec.inject_singleton 0)) as [| t'] eqn:Eb; [| discriminate].
                       destruct (IvalBackward.backward_comp_left_sound IvalSpec.Ne t (IvalSpec.inject_singleton 0)
                                   Hiv_wf (IvalSpec.inject_singleton_wf 0) z 0 Hgam
                                   (proj2 (IvalSpec.inject_singleton_sound 0 0) eq_refl) Hnz) as [r [Er _]].
                       congruence.
                   - rewrite Hlk in Hgam. destruct iv as [s | fv | fv | t]; cbn [gamma_ival ival_remove_zero ival_is_bottom_b] in *; try discriminate; try contradiction;
                       destruct Hgam as [_ ->]; (destruct Hnz as [Hn | [H1 _]]; [discriminate | contradiction]).
                   - rewrite Hlk in Hgam. destruct iv as [s | fv | fv | t]; cbn [gamma_ival ival_remove_zero ival_is_bottom_b] in *; try discriminate; try contradiction;
                       destruct Hgam as [_ ->]; (destruct Hnz as [Hn | [H1 _]]; [discriminate | contradiction]).
                   - destruct Hgam as [Hpos Hlk_b]. split; [exact Hpos |].
                     rewrite cv_map_remove_lookup by exact Hsort.
                     destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | exact Hlk_b].
                   - contradiction. }
              ** split.
                 { split; [apply cv_map_insert_sorted; exact Hsort |].
                   apply cv_map_insert_Forall; [| exact Hfor].
                   unfold wf_cval_entry, base_null; simpl.
                   split; [lia | split; [exact Hiv'_wf | split; [| intro; lia]]].
                   destruct (ival_remove_zero iv) as [[| x xs] | fv | fv | t]; simpl in *; try discriminate; exact I. }
                 { intros [z | f | f | b ofs | bs'] Hgam Hnz; cbn [gamma_cval] in *.
                   - rewrite Hlk in Hgam. rewrite cv_map_insert_lookup by exact Hsort. rewrite Z.eqb_refl.
                     destruct iv as [s | fv | fv | t]; cbn [ival_remove_zero gamma_ival] in *; try contradiction.
                     + destruct Hiv_wf as [Hs _]. rewrite sorted_remove_In by exact Hs. split; assumption.
                     + destruct (IvalBackward.backward_comp_left_sound IvalSpec.Ne t (IvalSpec.inject_singleton 0)
                                   Hiv_wf (IvalSpec.inject_singleton_wf 0) z 0 Hgam
                                   (proj2 (IvalSpec.inject_singleton_sound 0 0) eq_refl) Hnz) as [r [Er Hr]].
                       rewrite Er. exact Hr.
                   - rewrite Hlk in Hgam. rewrite cv_map_insert_lookup by exact Hsort. rewrite Z.eqb_refl.
                     destruct iv as [s | fv | fv | t]; cbn [ival_remove_zero gamma_ival] in *; try contradiction; try exact Hgam;
                       destruct Hgam as [_ ->]; (destruct Hnz as [Hn | [H1 _]]; [discriminate | contradiction]).
                   - rewrite Hlk in Hgam. rewrite cv_map_insert_lookup by exact Hsort. rewrite Z.eqb_refl.
                     destruct iv as [s | fv | fv | t]; cbn [ival_remove_zero gamma_ival] in *; try contradiction; try exact Hgam;
                       destruct Hgam as [_ ->]; (destruct Hnz as [Hn | [H1 _]]; [discriminate | contradiction]).
                   - destruct Hgam as [Hpos Hlk_b]. split; [exact Hpos |].
                     rewrite cv_map_insert_lookup by exact Hsort.
                     destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | exact Hlk_b].
                   - contradiction. }
           ++ intros [z | f | f | b ofs | bs'] Hgam; cbn [gamma_cval P_non_zero] in *;
                try (rewrite Hlk in Hgam; contradiction); exact I.
      * (* cv_contains_non_zero v = false *)
        intros [z | f | f | b ofs | bs'] Hgam Hnz.
        -- destruct (Z.eq_dec z 0) as [-> | Hne]; [exact (Hnz eq_refl) |].
           pose proof (cv_contains_non_zero_sound_int sc v z Hwf Hgam Hne). congruence.
        -- destruct v as [bs org | [| [k iv] [| p ps]]]; simpl in Hcnz; try discriminate; try contradiction.
           destruct (Z.eqb_spec k base_null) as [-> |]; [| discriminate].
           cbn [gamma_cval] in Hgam. unfold map_lookup in Hgam; rewrite Z.eqb_refl in Hgam.
           destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
           destruct Hkv as (_ & Hiv_wf & _ & _). simpl in Hiv_wf.
           destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
           ++ destruct Hgam as [_ ->]. destruct Hnz as [Hn | [H1 _]]; [discriminate | exact (H1 eq_refl)].
           ++ eapply flt_contains_non_zero_false_zero; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax | exact Hiv_wf | exact Hcnz | exact Hgam | exact Hnz].
           ++ destruct Hgam as [_ ->]. destruct Hnz as [Hn | [H1 _]]; [discriminate | exact (H1 eq_refl)].
        -- destruct v as [bs org | [| [k iv] [| p ps]]]; simpl in Hcnz; try discriminate; try contradiction.
           destruct (Z.eqb_spec k base_null) as [-> |]; [| discriminate].
           cbn [gamma_cval] in Hgam. unfold map_lookup in Hgam; rewrite Z.eqb_refl in Hgam.
           destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
           destruct Hkv as (_ & Hiv_wf & _ & _). simpl in Hiv_wf.
           destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
           ++ destruct Hgam as [_ ->]. destruct Hnz as [Hn | [H1 _]]; [discriminate | exact (H1 eq_refl)].
           ++ eapply flt_contains_non_zero_false_zero; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax | exact Hiv_wf | exact Hcnz | exact Hgam | exact Hnz].
           ++ destruct Hgam as [_ ->]. destruct Hnz as [Hn | [H1 _]]; [discriminate | exact (H1 eq_refl)].
        -- pose proof (cv_contains_non_zero_sound_ptr v b ofs Hgam). congruence.
        -- destruct v as [bs org | m]; simpl in *; [discriminate | contradiction].
    + (* cv_contains_zero v = false *)
      intros [z | f | f | b ofs | bs'] Hgam; cbn [P_non_zero]; try exact I.
      * intro Heq; subst z.
        pose proof (cv_contains_zero_sound_int sc v Hwf Hgam). congruence.
      * destruct v as [bs org | m]; simpl in *; [discriminate |].
        destruct Hwf as [Hsort Hfor].
        destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
        apply map_lookup_In in Hlk; [| exact Hsort].
        rewrite Forall_forall in Hfor. pose proof (proj1 (proj2 (Hfor _ Hlk))) as Hiv_wf. simpl in Hiv_wf.
        destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
        -- destruct Hgam as [H0 _]. destruct Hiv_wf as [Hs _].
           rewrite (proj2 (sorted_mem_b_iff 0 s Hs) H0) in Hcz. discriminate.
        -- eapply flt_contains_a_zero_false_nz; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax | exact Hiv_wf | exact Hcz | exact Hgam].
        -- destruct Hgam as [H0 _]. rewrite (proj2 (IvalSpec.mem_iff 0 t) H0) in Hcz. discriminate.
      * destruct v as [bs org | m]; simpl in *; [discriminate |].
        destruct Hwf as [Hsort Hfor].
        destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
        apply map_lookup_In in Hlk; [| exact Hsort].
        rewrite Forall_forall in Hfor. pose proof (proj1 (proj2 (Hfor _ Hlk))) as Hiv_wf. simpl in Hiv_wf.
        destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
        -- destruct Hgam as [H0 _]. destruct Hiv_wf as [Hs _].
           rewrite (proj2 (sorted_mem_b_iff 0 s Hs) H0) in Hcz. discriminate.
        -- eapply flt_contains_a_zero_false_nz; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax | exact Hiv_wf | exact Hcz | exact Hgam].
        -- destruct Hgam as [H0 _]. rewrite (proj2 (IvalSpec.mem_iff 0 t) H0) in Hcz. discriminate.
Qed.

(** 2.2. [assume_bounded] *)

Definition P_bounded (lo hi : Z) (c : cval_conc) : Prop :=
  match c with
  | CCInt z => lo <= z <= hi
  | CCFloat32 f => f = flt_pos_zero 24 128 /\ lo <= 0 <= hi
  | CCFloat64 f => f = flt_pos_zero 53 1024 /\ lo <= 0 <= hi
  | CCPtr _ _ => Logic.False
  | CCGarbled _ => Logic.False
  end.

Definition range_cval (lo hi : Z) : cval :=
  CVMap [(base_null, ITop (IvalSpec.inject_range (Some lo) (Some hi)))].

Lemma range_cval_wf : forall sc lo hi,
  lo <= hi -> wf_cval sc (range_cval lo hi).
Proof.
  intros sc lo hi Hle. unfold range_cval.
  cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
  constructor; [| constructor]. unfold wf_cval_entry, base_null; simpl.
  split; [lia | split; [apply IvalSpec.inject_range_wf; exact Hle | split; [exact I | intro; lia]]].
Qed.

Lemma range_cval_gamma_iff : forall lo hi c,
  lo <= hi ->
  gamma_cval (range_cval lo hi) c <-> P_bounded lo hi c.
Proof.
  intros lo hi [z | f | f | b ofs | bs] Hle; unfold range_cval, P_bounded;
    cbn [gamma_cval]; unfold map_lookup; simpl;
    try rewrite IvalSpec.inject_range_sound; simpl; try tauto.
  - split; [intros [Hb Hlk]; destruct b; [lia | exact Hlk | lia] | contradiction].
Qed.

Definition assume_bounded (sc : Z) (lo hi : Z) (v : cval) : atruth cval :=
  if Z.ltb hi lo then TFalse
  else
    let rng := range_cval lo hi in
    if cv_is_included v rng then TTrue
    else
      let r := cv_narrow v rng in
      if cv_is_bottom r then TFalse
      else TUnknown r.

Theorem assume_bounded_sound : forall sc lo hi v,
  0 <= sc -> wf_cval sc v ->
  atruth_sound (wf_cval sc) gamma_cval (P_bounded lo hi) v (assume_bounded sc lo hi v).
Proof.
  intros sc lo hi v Hsc Hwf. unfold assume_bounded.
  destruct (Z.ltb_spec hi lo) as [Hlt | Hle].
  - simpl. intros [z | f | f | b ofs | bs] _ HP; simpl in HP; lia.
  - set (rng := range_cval lo hi).
    assert (Hrwf : wf_cval sc rng) by (apply range_cval_wf; exact Hle).
    destruct (cv_is_included v rng) eqn:Hinc; simpl.
    + intros c Hgam.
      apply range_cval_gamma_iff; [exact Hle |].
      exact (cv_is_included_sound sc v rng Hwf Hrwf Hinc c Hgam).
    + destruct (cv_is_bottom (cv_narrow v rng)) eqn:Hbot; simpl.
      * intros c Hgam HP.
        apply range_cval_gamma_iff in HP; [| exact Hle].
        pose proof (cv_narrow_sound sc v rng Hwf Hrwf c Hgam HP) as Hnar.
        exact (cv_is_bottom_sound _ Hbot c Hnar).
      * split.
        -- apply cv_narrow_wf; assumption.
        -- intros c Hgam HP.
           apply range_cval_gamma_iff in HP; [| exact Hle].
           exact (cv_narrow_sound sc v rng Hwf Hrwf c Hgam HP).
Qed.

(** 2.3. [assume_not_nan] *)

Definition P_not_nan (p : fprec) (c : cval_conc) : Prop :=
  match p, c with
  | Single, CCFloat32 f => flt_is_nan 24 128 f = false
  | Double, CCFloat64 f => flt_is_nan 53 1024 f = false
  | _, _ => Logic.True
  end.

Definition assume_not_nan (p : fprec) (v : cval) : atruth cval :=
  match v with
  | CVTop bs org => TUnknown (CVTop bs org)
  | CVMap m =>
      match map_lookup base_null m with
      | None => TTrue
      | Some (ISet _) | Some (ITop _) => TTrue
      | Some (IFloat32 fv) =>
          match p with
          | Double => TTrue
          | Single =>
              match fv with
              | FNaN =>
                  let m' := cv_map_remove base_null m in
                  match m' with
                  | [] => TFalse
                  | _ => TUnknown (CVMap m')
                  end
              | FItv _ _ false => TTrue
              | FItv lo hi true =>
                  TUnknown (CVMap (cv_map_insert base_null (IFloat32 (FItv lo hi false)) m))
              end
          end
      | Some (IFloat64 fv) =>
          match p with
          | Single => TTrue
          | Double =>
              match fv with
              | FNaN =>
                  let m' := cv_map_remove base_null m in
                  match m' with
                  | [] => TFalse
                  | _ => TUnknown (CVMap m')
                  end
              | FItv _ _ false => TTrue
              | FItv lo hi true =>
                  TUnknown (CVMap (cv_map_insert base_null (IFloat64 (FItv lo hi false)) m))
              end
          end
      end
  end.

Theorem assume_not_nan_sound : forall sc p v,
  wf_cval sc v ->
  atruth_sound (wf_cval sc) gamma_cval (P_not_nan p) v (assume_not_nan p v).
Proof.
  intros sc p [bs org | m] Hwf; unfold assume_not_nan.
  - simpl. split; [exact Hwf | intros c Hgam _; exact Hgam].
  - destruct Hwf as [Hsort Hfor].
    destruct (map_lookup base_null m) as [[s | fv | fv | iv]|] eqn:Hlk; simpl.
    + intros [z | f | f | b ofs | bs'] Hgam; destruct p; simpl in *; try exact I;
        rewrite Hlk in Hgam; destruct Hgam as [_ ->]; reflexivity.
    + destruct p.
      * assert (Hfv_wf : FvalSpec.wf fv).
        { apply map_lookup_In in Hlk; [| exact Hsort].
          rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))). }
        destruct fv as [| lo hi [|]].
        -- destruct (cv_map_remove base_null m) as [| kv rest] eqn:Erem; cbn [atruth_sound].
           ++ intros [z | f | f | b ofs | bs'] Hgam HP; cbn [gamma_cval P_not_nan] in *;
                try contradiction; try (rewrite Hlk in Hgam; contradiction).
              ** rewrite Hlk in Hgam. unfold FvalSpec.gamma in Hgam. congruence.
              ** destruct Hgam as [Hpos Hlk_b].
                 assert (Hlk' : map_lookup b (cv_map_remove base_null m) = map_lookup b m).
                 { rewrite cv_map_remove_lookup by exact Hsort.
                   destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | reflexivity]. }
                 rewrite Erem in Hlk'. simpl in Hlk'. rewrite <- Hlk' in Hlk_b. contradiction.
           ++ split.
              { rewrite <- Erem. split; [apply cv_map_remove_sorted; exact Hsort | apply cv_map_remove_Forall; exact Hfor]. }
              { intros [z | f | f | b ofs | bs'] Hgam HP; cbn [gamma_cval P_not_nan] in *;
                  try contradiction; try (rewrite Hlk in Hgam; contradiction).
                - rewrite Hlk in Hgam. unfold FvalSpec.gamma in Hgam. congruence.
                - destruct Hgam as [Hpos Hlk_b]. split; [exact Hpos |].
                  rewrite <- Erem, cv_map_remove_lookup by exact Hsort.
                  destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | exact Hlk_b]. }
        -- split.
           { split; [apply cv_map_insert_sorted; exact Hsort |].
             apply cv_map_insert_Forall; [| exact Hfor].
             unfold wf_cval_entry, base_null; simpl.
             split; [lia | split; [exact Hfv_wf | split; [exact I | intro; lia]]]. }
           { intros [z | f | f | b ofs | bs'] Hgam HP; cbn [gamma_cval P_not_nan] in *;
               try contradiction; try (rewrite Hlk in Hgam; contradiction).
             - rewrite Hlk in Hgam. rewrite cv_map_insert_lookup by exact Hsort. rewrite Z.eqb_refl.
               cbn [gamma_ival] in *. unfold FvalSpec.gamma in *. rewrite HP in *. exact Hgam.
             - destruct Hgam as [Hpos Hlk_b]. split; [exact Hpos |].
               rewrite cv_map_insert_lookup by exact Hsort.
               destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | exact Hlk_b]. }
        -- intros [z | f | f | b ofs | bs'] Hgam; cbn [gamma_cval P_not_nan] in *; try exact I.
           rewrite Hlk in Hgam. cbn [gamma_ival] in Hgam. unfold FvalSpec.gamma in Hgam.
           destruct (flt_is_nan 24 128 f); [discriminate | reflexivity].
      * intros [z | f | f | b ofs | bs'] Hgam; simpl in *; try exact I.
        rewrite Hlk in Hgam. contradiction.
    + destruct p.
      * intros [z | f | f | b ofs | bs'] Hgam; simpl in *; try exact I.
        rewrite Hlk in Hgam. contradiction.
      * assert (Hfv_wf : FvalSpec.wf fv).
        { apply map_lookup_In in Hlk; [| exact Hsort].
          rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))). }
        destruct fv as [| lo hi [|]].
        -- destruct (cv_map_remove base_null m) as [| kv rest] eqn:Erem; cbn [atruth_sound].
           ++ intros [z | f | f | b ofs | bs'] Hgam HP; cbn [gamma_cval P_not_nan] in *;
                try contradiction; try (rewrite Hlk in Hgam; contradiction).
              ** rewrite Hlk in Hgam. unfold FvalSpec.gamma in Hgam. congruence.
              ** destruct Hgam as [Hpos Hlk_b].
                 assert (Hlk' : map_lookup b (cv_map_remove base_null m) = map_lookup b m).
                 { rewrite cv_map_remove_lookup by exact Hsort.
                   destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | reflexivity]. }
                 rewrite Erem in Hlk'. simpl in Hlk'. rewrite <- Hlk' in Hlk_b. contradiction.
           ++ split.
              { rewrite <- Erem. split; [apply cv_map_remove_sorted; exact Hsort | apply cv_map_remove_Forall; exact Hfor]. }
              { intros [z | f | f | b ofs | bs'] Hgam HP; cbn [gamma_cval P_not_nan] in *;
                  try contradiction; try (rewrite Hlk in Hgam; contradiction).
                - rewrite Hlk in Hgam. unfold FvalSpec.gamma in Hgam. congruence.
                - destruct Hgam as [Hpos Hlk_b]. split; [exact Hpos |].
                  rewrite <- Erem, cv_map_remove_lookup by exact Hsort.
                  destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | exact Hlk_b]. }
        -- split.
           { split; [apply cv_map_insert_sorted; exact Hsort |].
             apply cv_map_insert_Forall; [| exact Hfor].
             unfold wf_cval_entry, base_null; simpl.
             split; [lia | split; [exact Hfv_wf | split; [exact I | intro; lia]]]. }
           { intros [z | f | f | b ofs | bs'] Hgam HP; cbn [gamma_cval P_not_nan] in *;
               try contradiction; try (rewrite Hlk in Hgam; contradiction).
             - rewrite Hlk in Hgam. rewrite cv_map_insert_lookup by exact Hsort. rewrite Z.eqb_refl.
               cbn [gamma_ival] in *. unfold FvalSpec.gamma in *. rewrite HP in *. exact Hgam.
             - destruct Hgam as [Hpos Hlk_b]. split; [exact Hpos |].
               rewrite cv_map_insert_lookup by exact Hsort.
               destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | exact Hlk_b]. }
        -- intros [z | f | f | b ofs | bs'] Hgam; cbn [gamma_cval P_not_nan] in *; try exact I.
           rewrite Hlk in Hgam. cbn [gamma_ival] in Hgam. unfold FvalSpec.gamma in Hgam.
           destruct (flt_is_nan 53 1024 f); [discriminate | reflexivity].
    + intros [z | f | f | b ofs | bs'] Hgam; destruct p; simpl in *; try exact I;
        rewrite Hlk in Hgam; destruct Hgam as [_ ->]; reflexivity.
    + intros [z | f | f | b ofs | bs'] Hgam; destruct p; simpl in *; try exact I;
        rewrite Hlk in Hgam; contradiction.
Qed.

(** 2.4. [assume_pointer] *)

Definition P_pointer (c : cval_conc) : Prop :=
  match c with
  | CCPtr _ _ => Logic.True
  | CCInt z => z = 0
  | CCFloat32 f => f = flt_pos_zero 24 128
  | CCFloat64 f => f = flt_pos_zero 53 1024
  | CCGarbled _ => Logic.False
  end.

Definition assume_pointer (sc : Z) (v : cval) : atruth cval :=
  match v with
  | CVTop bs org => TUnknown (CVTop bs org)
  | CVMap m =>
      match map_lookup base_null m with
      | None => TTrue
      | Some iv =>
          if ival_is_zero_b iv then TTrue
          else
            let keep_zero :=
              match iv with
              | ISet s => sorted_mem_b 0 s
              | ITop t => IvalSpec.mem 0 t
              | IFloat32 fv => FvalSpec.contains_pos_zero 24 128 fv
              | IFloat64 fv => FvalSpec.contains_pos_zero 53 1024 fv
              end in
            if keep_zero then
              TUnknown (CVMap (cv_map_insert base_null (ITop (IvalSpec.inject_singleton 0)) m))
            else
              let m' := cv_map_remove base_null m in
              match m' with
              | [] => TFalse
              | _ => TUnknown (CVMap m')
              end
      end
  end.

Theorem assume_pointer_sound : forall sc v,
  wf_cval sc v ->
  atruth_sound (wf_cval sc) gamma_cval P_pointer v (assume_pointer sc v).
Proof.
  intros sc [bs org | m] Hwf; unfold assume_pointer.
  - simpl. split; [exact Hwf | intros c Hgam _; exact Hgam].
  - destruct Hwf as [Hsort Hfor].
    destruct (map_lookup base_null m) as [iv|] eqn:Hlk; simpl.
    + assert (Hiv_wf : wf_ival sc iv).
      { apply map_lookup_In in Hlk; [| exact Hsort].
        rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))). }
      destruct (ival_is_zero_b iv) eqn:Hz; simpl.
      * intros [z | f | f | b ofs | bs'] Hgam; cbn [gamma_cval P_pointer] in *; try exact I; try contradiction;
          rewrite Hlk in Hgam.
        -- destruct iv as [[| x [| y ys]] | fv | fv | [mn mx r md]]; simpl in *; try discriminate; try contradiction.
           ++ apply Z.eqb_eq in Hz; subst x. destruct Hgam as [-> | []]; reflexivity.
           ++ destruct mn as [a|], mx as [b|]; try discriminate.
              rewrite andb_true_iff, !Z.eqb_eq in Hz; destruct Hz as [-> ->].
              destruct Hgam as [H1 [H2 _]]; simpl in *; lia.
        -- destruct iv as [s | fv | fv | t]; simpl in *; try discriminate; destruct Hgam as [_ ->]; reflexivity.
        -- destruct iv as [s | fv | fv | t]; simpl in *; try discriminate; destruct Hgam as [_ ->]; reflexivity.
      * set (kz := match iv with
                   | ISet s => sorted_mem_b 0 s
                   | ITop t => IvalSpec.mem 0 t
                   | IFloat32 fv => FvalSpec.contains_pos_zero 24 128 fv
                   | IFloat64 fv => FvalSpec.contains_pos_zero 53 1024 fv
                   end).
        destruct kz eqn:Hkz; simpl.
        -- split.
           { split; [apply cv_map_insert_sorted; exact Hsort |].
             apply cv_map_insert_Forall; [| exact Hfor].
             unfold wf_cval_entry, base_null; simpl.
             split; [lia | split; [apply IvalSpec.inject_singleton_wf | split; [exact I | intro; lia]]]. }
           { intros [z | f | f | b ofs | bs'] Hgam HP; cbn [gamma_cval P_pointer] in *; try contradiction.
             - subst z. rewrite cv_map_insert_lookup by exact Hsort. rewrite Z.eqb_refl.
               apply IvalSpec.inject_singleton_sound; reflexivity.
             - subst f. rewrite cv_map_insert_lookup by exact Hsort. rewrite Z.eqb_refl.
               split; [apply IvalSpec.inject_singleton_sound; reflexivity | reflexivity].
             - subst f. rewrite cv_map_insert_lookup by exact Hsort. rewrite Z.eqb_refl.
               split; [apply IvalSpec.inject_singleton_sound; reflexivity | reflexivity].
             - destruct Hgam as [Hpos Hlk_b]. split; [exact Hpos |].
               rewrite cv_map_insert_lookup by exact Hsort.
               destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | exact Hlk_b]. }
        -- assert (Hno0 : forall c, gamma_cval (CVMap m) c -> P_pointer c ->
                            match c with CCPtr _ _ => Logic.True | _ => Logic.False end).
           { intros [z | f | f | b ofs | bs'] Hgam HP; cbn [gamma_cval P_pointer] in *; try exact I; try contradiction;
               rewrite Hlk in Hgam; unfold kz in Hkz.
             - subst z. destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
               + destruct Hiv_wf as [Hs _]. rewrite (proj2 (sorted_mem_b_iff 0 s Hs) Hgam) in Hkz. discriminate.
               + rewrite (proj2 (IvalSpec.mem_iff 0 t) Hgam) in Hkz. discriminate.
             - subst f. destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
               + destruct Hgam as [H0 _]. destruct Hiv_wf as [Hs _].
                 rewrite (proj2 (sorted_mem_b_iff 0 s Hs) H0) in Hkz. discriminate.
               + pose proof (proj2 (FvalSpec.contains_pos_zero_sound 24 128 fv CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax Hiv_wf) Hgam).
                 congruence.
               + destruct Hgam as [H0 _]. rewrite (proj2 (IvalSpec.mem_iff 0 t) H0) in Hkz. discriminate.
             - subst f. destruct iv as [s | fv | fv | t]; simpl in *; try contradiction.
               + destruct Hgam as [H0 _]. destruct Hiv_wf as [Hs _].
                 rewrite (proj2 (sorted_mem_b_iff 0 s Hs) H0) in Hkz. discriminate.
               + pose proof (proj2 (FvalSpec.contains_pos_zero_sound 53 1024 fv CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax Hiv_wf) Hgam).
                 congruence.
               + destruct Hgam as [H0 _]. rewrite (proj2 (IvalSpec.mem_iff 0 t) H0) in Hkz. discriminate. }
           destruct (cv_map_remove base_null m) as [| kv rest] eqn:Erem; cbn [atruth_sound].
           ++ intros c Hgam HP. pose proof (Hno0 c Hgam HP) as Hptr.
              destruct c as [z | f | f | b ofs | bs']; try exact Hptr.
              destruct Hgam as [Hpos Hlk_b].
              assert (Hlk' : map_lookup b (cv_map_remove base_null m) = map_lookup b m).
              { rewrite cv_map_remove_lookup by exact Hsort.
                destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | reflexivity]. }
              rewrite Erem in Hlk'. simpl in Hlk'. rewrite <- Hlk' in Hlk_b. contradiction.
           ++ split.
              { rewrite <- Erem. split; [apply cv_map_remove_sorted; exact Hsort | apply cv_map_remove_Forall; exact Hfor]. }
              { intros c Hgam HP. pose proof (Hno0 c Hgam HP) as Hptr.
                destruct c as [z | f | f | b ofs | bs']; try contradiction.
                destruct Hgam as [Hpos Hlk_b]. split; [exact Hpos |].
                rewrite <- Erem, cv_map_remove_lookup by exact Hsort.
                destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | exact Hlk_b]. }
    + intros [z | f | f | b ofs | bs'] Hgam; cbn [gamma_cval P_pointer] in *; try exact I; try contradiction;
        rewrite Hlk in Hgam; contradiction.
Qed.

(** 2.5. [assume_aligned] *)

Definition P_aligned (align : Z) (c : cval_conc) : Prop :=
  0 < align /\
  match c with
  | CCInt z => Z.modulo z align = 0
  | CCPtr _ ofs => Z.modulo ofs align = 0
  | CCFloat32 f => f = flt_pos_zero 24 128
  | CCFloat64 f => f = flt_pos_zero 53 1024
  | CCGarbled _ => Logic.True
  end.

Definition align_itv (align : Z) : IvalSpec.itv :=
  IvalSpec.mk_itv None None 0 align.

Lemma align_itv_wf : forall align, 0 < align -> IvalSpec.wf (align_itv align).
Proof.
  intros align Ha. unfold align_itv, IvalSpec.wf; simpl. repeat split; lia.
Qed.

Lemma align_itv_gamma : forall align z,
  IvalSpec.gamma (align_itv align) z <-> Z.modulo z align = 0.
Proof.
  intros align z. unfold align_itv, IvalSpec.gamma; simpl. tauto.
Qed.

Fixpoint cv_map_narrow_ival (target : ival) (m : list (base_id * ival))
  : list (base_id * ival) :=
  match m with
  | [] => []
  | (k, v) :: rest =>
      let v' := CvalLattice.iv_narrow v target in
      if ival_is_bottom_b v' then cv_map_narrow_ival target rest
      else (k, v') :: cv_map_narrow_ival target rest
  end.

Lemma cv_map_narrow_ival_keys : forall target m k,
  In k (map fst (cv_map_narrow_ival target m)) -> In k (map fst m).
Proof.
  intros target. induction m as [| [k0 v0] rest IH]; intros k Hin; simpl in *; [exact Hin |].
  destruct (ival_is_bottom_b (CvalLattice.iv_narrow v0 target)).
  - right; apply IH; exact Hin.
  - simpl in Hin. destruct Hin as [-> | Hin']; [left; reflexivity | right; apply IH; exact Hin'].
Qed.

Lemma cv_map_narrow_ival_sorted : forall target m,
  sorted_strict (map fst m) ->
  sorted_strict (map fst (cv_map_narrow_ival target m)).
Proof.
  intros target. induction m as [| [k0 v0] rest IH]; intros Hsort; [simpl; exact I |].
  cbn [map fst] in Hsort. rewrite sorted_strict_cons_iff in Hsort. destruct Hsort as [Hrest Hlt].
  cbn [cv_map_narrow_ival].
  destruct (ival_is_bottom_b (CvalLattice.iv_narrow v0 target)).
  - apply IH; exact Hrest.
  - cbn [map fst]. rewrite sorted_strict_cons_iff. split; [apply IH; exact Hrest |].
    intros z Hin. apply Hlt. eapply cv_map_narrow_ival_keys; exact Hin.
Qed.

Lemma cv_map_narrow_ival_Forall : forall sc target m,
  0 <= sc -> wf_ival sc target -> ival_is_int_only target ->
  Forall (wf_cval_entry sc) m ->
  Forall (wf_cval_entry sc) (cv_map_narrow_ival target m).
Proof.
  intros sc target m Hsc Hwt Hio Hm. induction Hm as [| [k0 v0] rest Hkv Hrest IH]; simpl; [constructor |].
  destruct (ival_is_bottom_b (CvalLattice.iv_narrow v0 target)) eqn:Hbot; [exact IH |].
  constructor; [| exact IH].
  destruct Hkv as (Hk0 & Hw0 & _ & Hio0). simpl in *.
  destruct (CvalLattice.iv_narrow_wf sc v0 target Hsc Hw0 Hwt) as [Hw' Hio'].
  unfold wf_cval_entry; simpl.
  split; [exact Hk0 | split; [exact Hw' | split]].
  - destruct (CvalLattice.iv_narrow v0 target) as [[| x xs] | fv | fv | t]; simpl in *; try discriminate; exact I.
  - intro Hpos. apply Hio'; [apply Hio0; exact Hpos | exact Hio].
Qed.

Lemma cv_map_narrow_ival_lookup : forall target m k,
  sorted_strict (map fst m) ->
  map_lookup k (cv_map_narrow_ival target m) =
  match map_lookup k m with
  | None => None
  | Some v =>
      let v' := CvalLattice.iv_narrow v target in
      if ival_is_bottom_b v' then None else Some v'
  end.
Proof.
  intros target. induction m as [| [k0 v0] rest IH]; intros k Hsort; [reflexivity |].
  cbn [map fst] in Hsort. rewrite sorted_strict_cons_iff in Hsort. destruct Hsort as [Hrest Hlt].
  cbn [cv_map_narrow_ival].
  assert (Hlk_cons : map_lookup k ((k0, v0) :: rest) =
                     if Z.eqb k0 k then Some v0 else if Z.ltb k k0 then None else map_lookup k rest)
    by reflexivity.
  destruct (ival_is_bottom_b (CvalLattice.iv_narrow v0 target)) eqn:Hbot.
  - rewrite Hlk_cons. destruct (Z.eqb_spec k0 k) as [-> | Hne].
    + rewrite Hbot. rewrite IH by exact Hrest.
      destruct (map_lookup k rest) as [v|] eqn:Hfind; [| reflexivity].
      apply map_lookup_In in Hfind; [| exact Hrest].
      assert (Hin : In k (map fst rest)) by (apply in_map_iff; exists (k, v); auto).
      specialize (Hlt k Hin). lia.
    + destruct (Z.ltb_spec k k0) as [Hkk0 | Hgk0].
      * rewrite IH by exact Hrest.
        destruct (map_lookup k rest) as [v|] eqn:Hfind; [| reflexivity].
        apply map_lookup_In in Hfind; [| exact Hrest].
        assert (Hin : In k (map fst rest)) by (apply in_map_iff; exists (k, v); auto).
        specialize (Hlt k Hin). lia.
      * apply IH; exact Hrest.
  - rewrite Hlk_cons.
    change (map_lookup k ((k0, CvalLattice.iv_narrow v0 target) :: cv_map_narrow_ival target rest))
      with (if Z.eqb k0 k then Some (CvalLattice.iv_narrow v0 target)
            else if Z.ltb k k0 then None else map_lookup k (cv_map_narrow_ival target rest)).
    destruct (Z.eqb_spec k0 k) as [-> | Hne]; [rewrite Hbot; reflexivity |].
    destruct (Z.ltb_spec k k0); [reflexivity | apply IH; exact Hrest].
Qed.

Definition assume_aligned (sc : Z) (align : Z) (v : cval) : atruth cval :=
  if Z.leb align 0 then TFalse
  else
    match v with
    | CVTop bs org => TUnknown (CVTop bs org)
    | CVMap m =>
        let target := ITop (align_itv align) in
        if forallb (fun kv => ival_is_int_only_b (snd kv) && CvalLattice.iv_is_included (snd kv) target) m
        then TTrue
        else
          let m' := cv_map_narrow_ival target m in
          match m' with
          | [] => TFalse
          | _ => TUnknown (CVMap m')
          end
    end.

Theorem assume_aligned_sound : forall sc align v,
  0 <= sc -> wf_cval sc v ->
  atruth_sound (wf_cval sc) gamma_cval (P_aligned align) v (assume_aligned sc align v).
Proof.
  intros sc align v Hsc Hwf. unfold assume_aligned.
  destruct (Z.leb_spec align 0) as [Hle | Hpos]; simpl.
  - intros c _ [Ha _]. lia.
  - destruct v as [bs org | m]; simpl.
    + split; [exact Hwf | intros c Hgam _; exact Hgam].
    + destruct Hwf as [Hsort Hfor].
      set (target := ITop (align_itv align)).
      assert (Htwf : wf_ival sc target) by (apply align_itv_wf; exact Hpos).
      destruct (forallb (fun kv => ival_is_int_only_b (snd kv) && CvalLattice.iv_is_included (snd kv) target) m) eqn:Hall; simpl.
      * rewrite forallb_forall in Hall.
        intros [z | f | f | b ofs | bs'] Hgam; cbn [gamma_cval P_aligned] in *; try contradiction.
        -- destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
           apply map_lookup_In in Hlk; [| exact Hsort].
           pose proof (Hall _ Hlk) as Hkv. rewrite andb_true_iff in Hkv. destruct Hkv as [_ Hinc].
           rewrite Forall_forall in Hfor. pose proof (proj1 (proj2 (Hfor _ Hlk))) as Hw.
           split; [exact Hpos |].
           rewrite <- align_itv_gamma.
           exact (CvalLattice.iv_is_included_sound sc iv target Hw Htwf Hinc (CSInt z) Hgam).
        -- destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
           apply map_lookup_In in Hlk; [| exact Hsort].
           pose proof (Hall _ Hlk) as Hkv. rewrite andb_true_iff in Hkv. destruct Hkv as [Hio _].
           destruct iv as [s | fv | fv | t]; simpl in *; try discriminate; destruct Hgam as [_ ->]; (split; [exact Hpos | reflexivity]).
        -- destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
           apply map_lookup_In in Hlk; [| exact Hsort].
           pose proof (Hall _ Hlk) as Hkv. rewrite andb_true_iff in Hkv. destruct Hkv as [Hio _].
           destruct iv as [s | fv | fv | t]; simpl in *; try discriminate; destruct Hgam as [_ ->]; (split; [exact Hpos | reflexivity]).
        -- destruct Hgam as [Hbp Hlk].
           destruct (map_lookup b m) as [iv|] eqn:Hfind; [| contradiction].
           apply map_lookup_In in Hfind; [| exact Hsort].
           pose proof (Hall _ Hfind) as Hkv. rewrite andb_true_iff in Hkv. destruct Hkv as [_ Hinc].
           rewrite Forall_forall in Hfor. pose proof (proj1 (proj2 (Hfor _ Hfind))) as Hw.
           split; [exact Hpos |].
           rewrite <- align_itv_gamma.
           exact (CvalLattice.iv_is_included_sound sc iv target Hw Htwf Hinc (CSInt ofs) Hlk).
      * assert (Hnar_gam : forall c, gamma_cval (CVMap m) c -> P_aligned align c ->
                                     gamma_cval (CVMap (cv_map_narrow_ival target m)) c).
        { intros [z | f | f | b ofs | bs'] Hgam [_ HP]; cbn [gamma_cval] in *; try contradiction.
          - destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
            rewrite cv_map_narrow_ival_lookup by exact Hsort. rewrite Hlk.
            apply map_lookup_In in Hlk; [| exact Hsort].
            rewrite Forall_forall in Hfor. pose proof (proj1 (proj2 (Hfor _ Hlk))) as Hw.
            pose proof (CvalLattice.iv_narrow_sound sc iv target Hw Htwf (CSInt z) Hgam
                          (proj2 (align_itv_gamma align z) HP)) as Hn.
            destruct (CvalLattice.iv_narrow iv target) as [[| x xs] | fv | fv | t]; simpl in *; try contradiction; exact Hn.
          - destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
            rewrite cv_map_narrow_ival_lookup by exact Hsort. rewrite Hlk.
            apply map_lookup_In in Hlk; [| exact Hsort].
            rewrite Forall_forall in Hfor. pose proof (proj1 (proj2 (Hfor _ Hlk))) as Hw.
            assert (Ht0 : gamma_ival target (CSFloat32 f)).
            { subst f. split; [apply align_itv_gamma; apply Z.mod_0_l; lia | reflexivity]. }
            pose proof (CvalLattice.iv_narrow_sound sc iv target Hw Htwf (CSFloat32 f) Hgam Ht0) as Hn.
            destruct (CvalLattice.iv_narrow iv target) as [[| x xs] | fv | fv | t]; simpl in *; try tauto; exact Hn.
          - destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
            rewrite cv_map_narrow_ival_lookup by exact Hsort. rewrite Hlk.
            apply map_lookup_In in Hlk; [| exact Hsort].
            rewrite Forall_forall in Hfor. pose proof (proj1 (proj2 (Hfor _ Hlk))) as Hw.
            assert (Ht0 : gamma_ival target (CSFloat64 f)).
            { subst f. split; [apply align_itv_gamma; apply Z.mod_0_l; lia | reflexivity]. }
            pose proof (CvalLattice.iv_narrow_sound sc iv target Hw Htwf (CSFloat64 f) Hgam Ht0) as Hn.
            destruct (CvalLattice.iv_narrow iv target) as [[| x xs] | fv | fv | t]; simpl in *; try tauto; exact Hn.
          - destruct Hgam as [Hbp Hlk].
            destruct (map_lookup b m) as [iv|] eqn:Hfind; [| contradiction].
            split; [exact Hbp |].
            rewrite cv_map_narrow_ival_lookup by exact Hsort. rewrite Hfind.
            apply map_lookup_In in Hfind; [| exact Hsort].
            rewrite Forall_forall in Hfor. pose proof (proj1 (proj2 (Hfor _ Hfind))) as Hw.
            pose proof (CvalLattice.iv_narrow_sound sc iv target Hw Htwf (CSInt ofs) Hlk
                          (proj2 (align_itv_gamma align ofs) HP)) as Hn.
            destruct (CvalLattice.iv_narrow iv target) as [[| x xs] | fv | fv | t]; simpl in *; try contradiction; exact Hn. }
        destruct (cv_map_narrow_ival target m) as [| kv rest] eqn:Enar; cbn [atruth_sound].
        -- intros c Hgam HP. exact (cv_bottom_sound c (Hnar_gam c Hgam HP)).
        -- split.
           ++ rewrite <- Enar. split; [apply cv_map_narrow_ival_sorted; exact Hsort |].
              apply cv_map_narrow_ival_Forall; try exact Hsc; try exact Htwf; try exact I; exact Hfor.
           ++ intros c Hgam HP. apply Hnar_gam; assumption.
Qed.

(** 2.6. [assume_comparable] (same-base, distinct-base, NULL, one-past-the-end, weak-validity) *)

Definition valid_ptr_or_one_past_bounds (val : TrOffset.base_validity) : option (Z * Z) :=
  match val with
  | VInvalid => None
  | VEmpty => Some (0, 0)
  | VKnown lo hi => if lo <=? hi + 1 then Some (lo, hi + 1) else None
  | VUnknown lo _ max_hi => if lo <=? max_hi + 1 then Some (lo, max_hi + 1) else None
  | VVariable _ _ max_alloc => if 0 <=? max_alloc + 1 then Some (0, max_alloc + 1) else None
  end.

Definition valid_ptr_or_one_past (val : TrOffset.base_validity) (ofs : Z) : Prop :=
  match valid_ptr_or_one_past_bounds val with
  | None => Logic.False
  | Some (lo, hi) => lo <= ofs <= hi
  end.

Theorem valid_ptr_or_one_past_spec : forall val ofs,
  valid_ptr_or_one_past val ofs <->
  match val with
  | VInvalid => Logic.False
  | VEmpty => ofs = 0
  | VKnown lo hi => lo <= ofs <= hi + 1
  | VUnknown lo _ max_hi => lo <= ofs <= max_hi + 1
  | VVariable _ _ max_alloc => 0 <= ofs <= max_alloc + 1
  end.
Proof.
  intros [| | lo hi | lo kh mh | w ma mxa] ofs; unfold valid_ptr_or_one_past, valid_ptr_or_one_past_bounds.
  - tauto.
  - lia.
  - destruct (Z.leb_spec lo (hi + 1)); lia.
  - destruct (Z.leb_spec lo (mh + 1)); lia.
  - destruct (Z.leb_spec 0 (mxa + 1)); lia.
Qed.

Definition P_comparable (env : base_env) (r : crel) (p : cval_conc * cval_conc) : Prop :=
  match fst p, snd p with
  | CCPtr b1 o1, CCPtr b2 o2 =>
      valid_ptr_or_one_past (env b1) o1 /\
      valid_ptr_or_one_past (env b2) o2 /\
      if Z.eqb b1 b2 then
        if TrOffset.is_weak_validity (env b1) then is_equality_rel r = true
        else Logic.True
      else is_equality_rel r = true
  | CCPtr b o, CCInt z | CCInt z, CCPtr b o =>
      z = 0 /\ is_equality_rel r = true /\ valid_ptr_or_one_past (env b) o
  | CCPtr b o, CCFloat32 f | CCFloat32 f, CCPtr b o =>
      f = flt_pos_zero 24 128 /\ is_equality_rel r = true /\ valid_ptr_or_one_past (env b) o
  | CCPtr b o, CCFloat64 f | CCFloat64 f, CCPtr b o =>
      f = flt_pos_zero 53 1024 /\ is_equality_rel r = true /\ valid_ptr_or_one_past (env b) o
  | CCGarbled _, _ | _, CCGarbled _ => Logic.False
  | _, _ => Logic.True
  end.

Definition wf_cval_pair (sc : Z) (p : cval * cval) : Prop :=
  wf_cval sc (fst p) /\ wf_cval sc (snd p).

Definition gamma_cval_pair (p : cval * cval) (c : cval_conc * cval_conc) : Prop :=
  gamma_cval (fst p) (fst c) /\ gamma_cval (snd p) (snd c).

Definition ptr_valid_ival (val : TrOffset.base_validity) : option ival :=
  match valid_ptr_or_one_past_bounds val with
  | None => None
  | Some (lo, hi) => Some (ITop (IvalSpec.inject_range (Some lo) (Some hi)))
  end.

Lemma ptr_valid_ival_wf : forall sc val iv,
  ptr_valid_ival val = Some iv -> wf_ival sc iv /\ ival_is_int_only iv.
Proof.
  intros sc val iv Heq. unfold ptr_valid_ival in Heq.
  destruct (valid_ptr_or_one_past_bounds val) as [[lo hi]|] eqn:Hb; [| discriminate].
  inversion Heq; subst; clear Heq.
  split; [| exact I].
  destruct val as [| | lo0 hi0 | lo0 kh mh | w ma mxa]; simpl in Hb; try discriminate.
  - inversion Hb; subst. apply IvalSpec.inject_range_wf; lia.
  - destruct (Z.leb_spec lo0 (hi0 + 1)); [inversion Hb; subst; apply IvalSpec.inject_range_wf; lia | discriminate].
  - destruct (Z.leb_spec lo0 (mh + 1)); [inversion Hb; subst; apply IvalSpec.inject_range_wf; lia | discriminate].
  - destruct (Z.leb_spec 0 (mxa + 1)); [inversion Hb; subst; apply IvalSpec.inject_range_wf; lia | discriminate].
Qed.

Lemma ptr_valid_ival_sound : forall val iv ofs,
  ptr_valid_ival val = Some iv ->
  (gamma_ival iv (CSInt ofs) <-> valid_ptr_or_one_past val ofs).
Proof.
  intros val iv ofs Heq. unfold ptr_valid_ival, valid_ptr_or_one_past in *.
  destruct (valid_ptr_or_one_past_bounds val) as [[lo hi]|]; [| discriminate].
  inversion Heq; subst; clear Heq.
  simpl. rewrite IvalSpec.inject_range_sound. simpl. tauto.
Qed.

Definition assume_comparable (env : base_env) (sc : Z) (r : crel) (v1 v2 : cval)
  : atruth (cval * cval) :=
  if cv_is_bottom v1 || cv_is_bottom v2 then TTrue
  else if cv_is_arithmetic v1 && cv_is_arithmetic v2 then TTrue
  else
    match v1, v2 with
    | CVMap [(b1, iv1)], CVMap [(b2, iv2)] =>
        if Z.eqb b1 base_null then
          (* NULL vs pointer b2 *)
          if negb (is_equality_rel r) then TFalse
          else
            match ptr_valid_ival (env b2) with
            | None => TFalse
            | Some val_iv2 =>
                if ival_is_zero_b iv1 && CvalLattice.iv_is_included iv2 val_iv2 then TTrue
                else
                  let z_iv := ITop (IvalSpec.inject_singleton 0) in
                  let iv1' := CvalLattice.iv_narrow iv1 z_iv in
                  let iv2' := CvalLattice.iv_narrow iv2 val_iv2 in
                  if ival_is_bottom_b iv1' || ival_is_bottom_b iv2' then TFalse
                  else TUnknown (CVMap [(base_null, iv1')], CVMap [(b2, iv2')])
            end
        else if Z.eqb b2 base_null then
          (* pointer b1 vs NULL *)
          if negb (is_equality_rel r) then TFalse
          else
            match ptr_valid_ival (env b1) with
            | None => TFalse
            | Some val_iv1 =>
                if CvalLattice.iv_is_included iv1 val_iv1 && ival_is_zero_b iv2 then TTrue
                else
                  let z_iv := ITop (IvalSpec.inject_singleton 0) in
                  let iv1' := CvalLattice.iv_narrow iv1 val_iv1 in
                  let iv2' := CvalLattice.iv_narrow iv2 z_iv in
                  if ival_is_bottom_b iv1' || ival_is_bottom_b iv2' then TFalse
                  else TUnknown (CVMap [(b1, iv1')], CVMap [(base_null, iv2')])
            end
        else
          (* pointer b1 vs pointer b2 *)
          let base_ok :=
            if Z.eqb b1 b2 then
              if TrOffset.is_weak_validity (env b1) then is_equality_rel r else true
            else is_equality_rel r in
          if negb base_ok then TFalse
          else
            match ptr_valid_ival (env b1), ptr_valid_ival (env b2) with
            | Some val_iv1, Some val_iv2 =>
                if CvalLattice.iv_is_included iv1 val_iv1 && CvalLattice.iv_is_included iv2 val_iv2 then TTrue
                else
                  let iv1' := CvalLattice.iv_narrow iv1 val_iv1 in
                  let iv2' := CvalLattice.iv_narrow iv2 val_iv2 in
                  if ival_is_bottom_b iv1' || ival_is_bottom_b iv2' then TFalse
                  else TUnknown (CVMap [(b1, iv1')], CVMap [(b2, iv2')])
            | _, _ => TFalse
            end
    | _, _ => TUnknown (v1, v2)
    end.

Lemma ival_is_zero_b_gamma_scalar : forall iv c,
  ival_is_zero_b iv = true ->
  gamma_ival iv c ->
  match c with
  | CSInt z => z = 0
  | CSFloat32 f => f = flt_pos_zero 24 128
  | CSFloat64 f => f = flt_pos_zero 53 1024
  end.
Proof.
  intros iv [z | f | f] Hz Hgam.
  - destruct iv as [[| x [| y ys]] | fv | fv | [mn mx r md]]; simpl in *; try discriminate; try contradiction.
    + apply Z.eqb_eq in Hz; subst x. destruct Hgam as [-> | []]; reflexivity.
    + destruct mn as [a|], mx as [b|]; try discriminate.
      rewrite andb_true_iff, !Z.eqb_eq in Hz; destruct Hz as [-> ->].
      destruct Hgam as [H1 [H2 _]]; simpl in *; lia.
  - destruct iv as [s | fv | fv | t]; simpl in *; try discriminate; destruct Hgam as [_ ->]; reflexivity.
  - destruct iv as [s | fv | fv | t]; simpl in *; try discriminate; destruct Hgam as [_ ->]; reflexivity.
Qed.

Lemma wf_cval_singleton_map : forall sc b iv,
  0 <= b -> wf_ival sc iv -> ival_is_bottom_b iv = false ->
  (0 < b -> ival_is_int_only iv) ->
  wf_cval sc (CVMap [(b, iv)]).
Proof.
  intros sc b iv Hb Hw Hnb Hio.
  cbn [wf_cval map fst]. split; [unfold sorted_strict; exact I |].
  constructor; [| constructor]. unfold wf_cval_entry; simpl.
  split; [exact Hb | split; [exact Hw | split; [| exact Hio]]].
  destruct iv as [[| x xs] | fv | fv | t]; simpl in *; try discriminate; exact I.
Qed.

Theorem assume_comparable_sound : forall env sc r v1 v2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 ->
  atruth_sound (wf_cval_pair sc) gamma_cval_pair
    (P_comparable env r) (v1, v2) (assume_comparable env sc r v1 v2).
Proof.
  intros env sc r v1 v2 Hsc Hw1 Hw2. unfold assume_comparable.
  destruct (cv_is_bottom v1) eqn:Hb1; simpl.
  { intros [c1 c2] [H1 _]. exfalso; exact (cv_is_bottom_sound v1 Hb1 c1 H1). }
  destruct (cv_is_bottom v2) eqn:Hb2; simpl.
  { intros [c1 c2] [_ H2]. exfalso; exact (cv_is_bottom_sound v2 Hb2 c2 H2). }
  destruct (cv_is_arithmetic v1 && cv_is_arithmetic v2) eqn:Harith.
  { rewrite andb_true_iff in Harith. destruct Harith as [Ha1 Ha2].
    destruct (cv_is_arithmetic_sound v1 Ha1) as [Hp1 Hg1].
    destruct (cv_is_arithmetic_sound v2 Ha2) as [Hp2 Hg2].
    simpl. intros [[z1 | f1 | f1 | b1 o1 | bs1] [z2 | f2 | f2 | b2 o2 | bs2]] [H1 H2];
      cbn [P_comparable fst snd] in *;
      try exact I; try (exfalso; exact (Hp1 _ _ H1)); try (exfalso; exact (Hp2 _ _ H2));
      try (exfalso; exact (Hg1 _ H1)); try (exfalso; exact (Hg2 _ H2)). }
  destruct v1 as [bs1 o1 | [| [b1 iv1] [| p1 r1]]];
    try (simpl in Hb1; discriminate);
    try (cbv iota; cbn [atruth_sound]; split; [unfold wf_cval_pair; split; assumption | intros c H _; exact H]).
  destruct v2 as [bs2 o2 | [| [b2 iv2] [| p2 r2]]];
    try (simpl in Hb2; discriminate);
    try (cbv iota; cbn [atruth_sound]; split; [unfold wf_cval_pair; split; assumption | intros c H _; exact H]).
  pose proof Hw1 as [_ Hf1]. inversion Hf1 as [| ? ? Hkv1 _]; subst.
  destruct Hkv1 as (Hb1_ge & Hiv1_wf & _ & Hio1). simpl in Hb1_ge, Hiv1_wf, Hio1.
  pose proof Hw2 as [_ Hf2]. inversion Hf2 as [| ? ? Hkv2 _]; subst.
  destruct Hkv2 as (Hb2_ge & Hiv2_wf & _ & Hio2). simpl in Hb2_ge, Hiv2_wf, Hio2.
  destruct (Z.eqb_spec b1 base_null) as [-> | Hnb1].
  - (* b1 = base_null, b2 > 0 (since not both arithmetic) *)
    assert (Hb2_pos : 0 < b2).
    { destruct (Z.eqb_spec b2 base_null) as [-> | Hne]; [simpl in Harith; discriminate | unfold base_null in *; lia]. }
    destruct (is_equality_rel r) eqn:Heq_r; simpl.
    + destruct (ptr_valid_ival (env b2)) as [val_iv2|] eqn:Hpv2.
      * pose proof (ptr_valid_ival_wf sc _ _ Hpv2) as [Hv2_wf Hv2_io].
        destruct (ival_is_zero_b iv1 && CvalLattice.iv_is_included iv2 val_iv2) eqn:Hok; simpl.
        -- rewrite andb_true_iff in Hok. destruct Hok as [Hz1 Hinc2].
           intros [[z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2]] [H1 H2];
             cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
             unfold map_lookup in H1, H2;
             try (destruct H1 as [Hpb1 Hlk1]; unfold base_null in *; destruct (Z.eqb_spec 0 pb1); [lia | destruct (Z.ltb pb1 0); contradiction]);
             try (destruct (Z.eqb_spec b2 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b2); contradiction]).
           ++ rewrite Z.eqb_refl in H1. destruct H2 as [Hpb2 Hlk2].
              destruct (Z.eqb_spec b2 pb2) as [-> |]; [| destruct (Z.ltb pb2 b2); contradiction].
              repeat split; [exact (ival_is_zero_b_gamma_scalar iv1 (CSInt z1) Hz1 H1) | exact Heq_r |].
              apply (ptr_valid_ival_sound _ val_iv2 _ Hpv2).
              exact (CvalLattice.iv_is_included_sound sc iv2 val_iv2 Hiv2_wf Hv2_wf Hinc2 (CSInt po2) Hlk2).
           ++ rewrite Z.eqb_refl in H1. destruct H2 as [Hpb2 Hlk2].
              destruct (Z.eqb_spec b2 pb2) as [-> |]; [| destruct (Z.ltb pb2 b2); contradiction].
              repeat split; [exact (ival_is_zero_b_gamma_scalar iv1 (CSFloat32 f1) Hz1 H1) | exact Heq_r |].
              apply (ptr_valid_ival_sound _ val_iv2 _ Hpv2).
              exact (CvalLattice.iv_is_included_sound sc iv2 val_iv2 Hiv2_wf Hv2_wf Hinc2 (CSInt po2) Hlk2).
           ++ rewrite Z.eqb_refl in H1. destruct H2 as [Hpb2 Hlk2].
              destruct (Z.eqb_spec b2 pb2) as [-> |]; [| destruct (Z.ltb pb2 b2); contradiction].
              repeat split; [exact (ival_is_zero_b_gamma_scalar iv1 (CSFloat64 f1) Hz1 H1) | exact Heq_r |].
              apply (ptr_valid_ival_sound _ val_iv2 _ Hpv2).
              exact (CvalLattice.iv_is_included_sound sc iv2 val_iv2 Hiv2_wf Hv2_wf Hinc2 (CSInt po2) Hlk2).
        -- set (z_iv := ITop (IvalSpec.inject_singleton 0)).
           assert (Hz_wf : wf_ival sc z_iv) by (apply IvalSpec.inject_singleton_wf).
           set (iv1' := CvalLattice.iv_narrow iv1 z_iv).
           set (iv2' := CvalLattice.iv_narrow iv2 val_iv2).
           assert (Hnar_sound : forall c1 c2,
             gamma_cval (CVMap [(base_null, iv1)]) c1 ->
             gamma_cval (CVMap [(b2, iv2)]) c2 ->
             P_comparable env r (c1, c2) ->
             gamma_cval (CVMap [(base_null, iv1')]) c1 /\
             gamma_cval (CVMap [(b2, iv2')]) c2).
           { intros [z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2] H1 H2 HP;
               cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
               unfold map_lookup in *;
               try (destruct H1 as [Hpb1 Hlk1]; unfold base_null in *; destruct (Z.eqb_spec 0 pb1); [lia | destruct (Z.ltb pb1 0); contradiction]);
               try (destruct (Z.eqb_spec b2 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b2); contradiction]).
             - rewrite Z.eqb_refl in *. destruct H2 as [Hpb2 Hlk2].
               destruct (Z.eqb_spec b2 pb2) as [-> |]; [| destruct (Z.ltb pb2 b2); contradiction].
               destruct HP as [-> [_ Hval]]. split.
               + apply (CvalLattice.iv_narrow_sound sc iv1 z_iv Hiv1_wf Hz_wf (CSInt 0) H1).
                 apply IvalSpec.inject_singleton_sound; reflexivity.
               + split; [exact Hpb2 |].
                 apply (CvalLattice.iv_narrow_sound sc iv2 val_iv2 Hiv2_wf Hv2_wf (CSInt po2) Hlk2).
                 apply (ptr_valid_ival_sound _ val_iv2 _ Hpv2); exact Hval.
             - rewrite Z.eqb_refl in *. destruct H2 as [Hpb2 Hlk2].
               destruct (Z.eqb_spec b2 pb2) as [-> |]; [| destruct (Z.ltb pb2 b2); contradiction].
               destruct HP as [-> [_ Hval]]. split.
               + apply (CvalLattice.iv_narrow_sound sc iv1 z_iv Hiv1_wf Hz_wf (CSFloat32 _) H1).
                 split; [apply IvalSpec.inject_singleton_sound; reflexivity | reflexivity].
               + split; [exact Hpb2 |].
                 apply (CvalLattice.iv_narrow_sound sc iv2 val_iv2 Hiv2_wf Hv2_wf (CSInt po2) Hlk2).
                 apply (ptr_valid_ival_sound _ val_iv2 _ Hpv2); exact Hval.
             - rewrite Z.eqb_refl in *. destruct H2 as [Hpb2 Hlk2].
               destruct (Z.eqb_spec b2 pb2) as [-> |]; [| destruct (Z.ltb pb2 b2); contradiction].
               destruct HP as [-> [_ Hval]]. split.
               + apply (CvalLattice.iv_narrow_sound sc iv1 z_iv Hiv1_wf Hz_wf (CSFloat64 _) H1).
                 split; [apply IvalSpec.inject_singleton_sound; reflexivity | reflexivity].
               + split; [exact Hpb2 |].
                 apply (CvalLattice.iv_narrow_sound sc iv2 val_iv2 Hiv2_wf Hv2_wf (CSInt po2) Hlk2).
                 apply (ptr_valid_ival_sound _ val_iv2 _ Hpv2); exact Hval. }
           destruct (ival_is_bottom_b iv1' || ival_is_bottom_b iv2') eqn:Hbot; simpl.
           ++ intros [c1 c2] [H1 H2] HP.
              destruct (Hnar_sound c1 c2 H1 H2 HP) as [H1' H2'].
              rewrite orb_true_iff in Hbot. destruct Hbot as [Hb | Hb].
              ** destruct iv1' as [[| x xs] | | |]; simpl in Hb; try discriminate.
                 destruct c1 as [z1 | f1 | f1 | pb1 po1 | bs1]; cbn [gamma_cval] in H1'; unfold map_lookup in H1';
                   try (rewrite Z.eqb_refl in H1'; simpl in H1'; tauto); try contradiction.
                 destruct H1' as [Hpb1 Hlk1]; unfold base_null in *; destruct (Z.eqb_spec 0 pb1); [lia | destruct (Z.ltb pb1 0); contradiction].
              ** destruct iv2' as [[| x xs] | | |]; simpl in Hb; try discriminate.
                 destruct c2 as [z2 | f2 | f2 | pb2 po2 | bs2]; cbn [gamma_cval] in H2'; unfold map_lookup in H2';
                   try (destruct (Z.eqb_spec b2 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b2); contradiction]); try contradiction.
                 destruct H2' as [_ Hlk2]. destruct (Z.eqb_spec b2 pb2); [simpl in Hlk2; exact Hlk2 | destruct (Z.ltb pb2 b2); contradiction].
           ++ rewrite orb_false_iff in Hbot. destruct Hbot as [Hnb1' Hnb2'].
              destruct (CvalLattice.iv_narrow_wf sc iv1 z_iv Hsc Hiv1_wf Hz_wf) as [Hw1' _].
              destruct (CvalLattice.iv_narrow_wf sc iv2 val_iv2 Hsc Hiv2_wf Hv2_wf) as [Hw2' Hio2'].
              split.
              { split; apply wf_cval_singleton_map; try assumption; try lia;
                  [intro; unfold base_null in *; lia | intro; apply Hio2'; [apply Hio2; lia | exact Hv2_io]]. }
              { intros [c1 c2] [H1 H2] HP. apply Hnar_sound; assumption. }
      * (* ptr_valid_ival (env b2) = None *)
        simpl. intros [[z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2]] [H1 H2] HP;
          cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
          unfold map_lookup in H1, H2;
          try (destruct H1 as [Hpb1 Hlk1]; unfold base_null in *; destruct (Z.eqb_spec 0 pb1); [lia | destruct (Z.ltb pb1 0); contradiction]);
          try (destruct (Z.eqb_spec b2 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b2); contradiction]);
          (destruct H2 as [_ Hlk2]; destruct (Z.eqb_spec b2 pb2) as [-> |]; [| destruct (Z.ltb pb2 b2); contradiction];
           destruct HP as [_ [_ Hval]]; unfold ptr_valid_ival, valid_ptr_or_one_past in *;
           destruct (valid_ptr_or_one_past_bounds (env pb2)) as [[? ?]|]; [discriminate | exact Hval]).
    + (* is_equality_rel r = false *)
      intros [[z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2]] [H1 H2] HP;
        cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
        unfold map_lookup in H1, H2;
        try (destruct H1 as [Hpb1 Hlk1]; unfold base_null in *; destruct (Z.eqb_spec 0 pb1); [lia | destruct (Z.ltb pb1 0); contradiction]);
        try (destruct (Z.eqb_spec b2 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b2); contradiction]);
        destruct HP as [_ [Hre _]]; congruence.
  - (* b1 > 0 *)
    assert (Hb1_pos : 0 < b1) by (unfold base_null in *; lia).
    destruct (Z.eqb_spec b2 base_null) as [-> | Hnb2].
    + (* pointer b1 vs NULL *)
      destruct (is_equality_rel r) eqn:Heq_r; simpl.
      * destruct (ptr_valid_ival (env b1)) as [val_iv1|] eqn:Hpv1.
        -- pose proof (ptr_valid_ival_wf sc _ _ Hpv1) as [Hv1_wf Hv1_io].
           destruct (CvalLattice.iv_is_included iv1 val_iv1 && ival_is_zero_b iv2) eqn:Hok; simpl.
           ++ rewrite andb_true_iff in Hok. destruct Hok as [Hinc1 Hz2].
              intros [[z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2]] [H1 H2];
                cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
                unfold map_lookup in H1, H2;
                try (destruct (Z.eqb_spec b1 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b1); contradiction]);
                try (destruct H2 as [Hpb2 Hlk2]; unfold base_null in *; destruct (Z.eqb_spec 0 pb2); [lia | destruct (Z.ltb pb2 0); contradiction]).
              ** rewrite Z.eqb_refl in H2. destruct H1 as [Hpb1 Hlk1].
                 destruct (Z.eqb_spec b1 pb1) as [-> |]; [| destruct (Z.ltb pb1 b1); contradiction].
                 repeat split; [exact (ival_is_zero_b_gamma_scalar iv2 (CSInt z2) Hz2 H2) | exact Heq_r |].
                 apply (ptr_valid_ival_sound _ val_iv1 _ Hpv1).
                 exact (CvalLattice.iv_is_included_sound sc iv1 val_iv1 Hiv1_wf Hv1_wf Hinc1 (CSInt po1) Hlk1).
              ** rewrite Z.eqb_refl in H2. destruct H1 as [Hpb1 Hlk1].
                 destruct (Z.eqb_spec b1 pb1) as [-> |]; [| destruct (Z.ltb pb1 b1); contradiction].
                 repeat split; [exact (ival_is_zero_b_gamma_scalar iv2 (CSFloat32 f2) Hz2 H2) | exact Heq_r |].
                 apply (ptr_valid_ival_sound _ val_iv1 _ Hpv1).
                 exact (CvalLattice.iv_is_included_sound sc iv1 val_iv1 Hiv1_wf Hv1_wf Hinc1 (CSInt po1) Hlk1).
              ** rewrite Z.eqb_refl in H2. destruct H1 as [Hpb1 Hlk1].
                 destruct (Z.eqb_spec b1 pb1) as [-> |]; [| destruct (Z.ltb pb1 b1); contradiction].
                 repeat split; [exact (ival_is_zero_b_gamma_scalar iv2 (CSFloat64 f2) Hz2 H2) | exact Heq_r |].
                 apply (ptr_valid_ival_sound _ val_iv1 _ Hpv1).
                 exact (CvalLattice.iv_is_included_sound sc iv1 val_iv1 Hiv1_wf Hv1_wf Hinc1 (CSInt po1) Hlk1).
           ++ set (z_iv := ITop (IvalSpec.inject_singleton 0)).
              assert (Hz_wf : wf_ival sc z_iv) by (apply IvalSpec.inject_singleton_wf).
              set (iv1' := CvalLattice.iv_narrow iv1 val_iv1).
              set (iv2' := CvalLattice.iv_narrow iv2 z_iv).
              assert (Hnar_sound : forall c1 c2,
                gamma_cval (CVMap [(b1, iv1)]) c1 ->
                gamma_cval (CVMap [(base_null, iv2)]) c2 ->
                P_comparable env r (c1, c2) ->
                gamma_cval (CVMap [(b1, iv1')]) c1 /\
                gamma_cval (CVMap [(base_null, iv2')]) c2).
              { intros [z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2] H1 H2 HP;
                  cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
                  unfold map_lookup in *;
                  try (destruct (Z.eqb_spec b1 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b1); contradiction]);
                  try (destruct H2 as [Hpb2 Hlk2]; unfold base_null in *; destruct (Z.eqb_spec 0 pb2); [lia | destruct (Z.ltb pb2 0); contradiction]).
                - rewrite Z.eqb_refl in *. destruct H1 as [Hpb1 Hlk1].
                  destruct (Z.eqb_spec b1 pb1) as [-> |]; [| destruct (Z.ltb pb1 b1); contradiction].
                  destruct HP as [-> [_ Hval]]. split.
                  + split; [exact Hpb1 |].
                    apply (CvalLattice.iv_narrow_sound sc iv1 val_iv1 Hiv1_wf Hv1_wf (CSInt po1) Hlk1).
                    apply (ptr_valid_ival_sound _ val_iv1 _ Hpv1); exact Hval.
                  + apply (CvalLattice.iv_narrow_sound sc iv2 z_iv Hiv2_wf Hz_wf (CSInt 0) H2).
                    apply IvalSpec.inject_singleton_sound; reflexivity.
                - rewrite Z.eqb_refl in *. destruct H1 as [Hpb1 Hlk1].
                  destruct (Z.eqb_spec b1 pb1) as [-> |]; [| destruct (Z.ltb pb1 b1); contradiction].
                  destruct HP as [-> [_ Hval]]. split.
                  + split; [exact Hpb1 |].
                    apply (CvalLattice.iv_narrow_sound sc iv1 val_iv1 Hiv1_wf Hv1_wf (CSInt po1) Hlk1).
                    apply (ptr_valid_ival_sound _ val_iv1 _ Hpv1); exact Hval.
                  + apply (CvalLattice.iv_narrow_sound sc iv2 z_iv Hiv2_wf Hz_wf (CSFloat32 _) H2).
                    split; [apply IvalSpec.inject_singleton_sound; reflexivity | reflexivity].
                - rewrite Z.eqb_refl in *. destruct H1 as [Hpb1 Hlk1].
                  destruct (Z.eqb_spec b1 pb1) as [-> |]; [| destruct (Z.ltb pb1 b1); contradiction].
                  destruct HP as [-> [_ Hval]]. split.
                  + split; [exact Hpb1 |].
                    apply (CvalLattice.iv_narrow_sound sc iv1 val_iv1 Hiv1_wf Hv1_wf (CSInt po1) Hlk1).
                    apply (ptr_valid_ival_sound _ val_iv1 _ Hpv1); exact Hval.
                  + apply (CvalLattice.iv_narrow_sound sc iv2 z_iv Hiv2_wf Hz_wf (CSFloat64 _) H2).
                    split; [apply IvalSpec.inject_singleton_sound; reflexivity | reflexivity]. }
              destruct (ival_is_bottom_b iv1' || ival_is_bottom_b iv2') eqn:Hbot; simpl.
              ** intros [c1 c2] [H1 H2] HP.
                 destruct (Hnar_sound c1 c2 H1 H2 HP) as [H1' H2'].
                 rewrite orb_true_iff in Hbot. destruct Hbot as [Hb | Hb].
                 --- destruct iv1' as [[| x xs] | | |]; simpl in Hb; try discriminate.
                     destruct c1 as [z1 | f1 | f1 | pb1 po1 | bs1]; cbn [gamma_cval] in H1'; unfold map_lookup in H1';
                       try (destruct (Z.eqb_spec b1 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b1); contradiction]); try contradiction.
                     destruct H1' as [_ Hlk1]. destruct (Z.eqb_spec b1 pb1); [simpl in Hlk1; exact Hlk1 | destruct (Z.ltb pb1 b1); contradiction].
                 --- destruct iv2' as [[| x xs] | | |]; simpl in Hb; try discriminate.
                     destruct c2 as [z2 | f2 | f2 | pb2 po2 | bs2]; cbn [gamma_cval] in H2'; unfold map_lookup in H2';
                       try (rewrite Z.eqb_refl in H2'; simpl in H2'; tauto); try contradiction.
                     destruct H2' as [Hpb2 Hlk2]; unfold base_null in *; destruct (Z.eqb_spec 0 pb2); [lia | destruct (Z.ltb pb2 0); contradiction].
              ** rewrite orb_false_iff in Hbot. destruct Hbot as [Hnb1' Hnb2'].
                 destruct (CvalLattice.iv_narrow_wf sc iv1 val_iv1 Hsc Hiv1_wf Hv1_wf) as [Hw1' Hio1'].
                 destruct (CvalLattice.iv_narrow_wf sc iv2 z_iv Hsc Hiv2_wf Hz_wf) as [Hw2' _].
                 split.
                 { split; apply wf_cval_singleton_map; try assumption; try lia;
                     [intro; apply Hio1'; [apply Hio1; lia | exact Hv1_io] | intro; unfold base_null in *; lia]. }
                 { intros [c1 c2] [H1 H2] HP. apply Hnar_sound; assumption. }
        -- simpl. intros [[z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2]] [H1 H2] HP;
             cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
             unfold map_lookup in H1, H2;
             try (destruct (Z.eqb_spec b1 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b1); contradiction]);
             try (destruct H2 as [Hpb2 Hlk2]; unfold base_null in *; destruct (Z.eqb_spec 0 pb2); [lia | destruct (Z.ltb pb2 0); contradiction]);
             (destruct H1 as [_ Hlk1]; destruct (Z.eqb_spec b1 pb1) as [-> |]; [| destruct (Z.ltb pb1 b1); contradiction];
              destruct HP as [_ [_ Hval]]; unfold ptr_valid_ival, valid_ptr_or_one_past in *;
              destruct (valid_ptr_or_one_past_bounds (env pb1)) as [[? ?]|]; [discriminate | exact Hval]).
      * intros [[z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2]] [H1 H2] HP;
          cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
          unfold map_lookup in H1, H2;
          try (destruct (Z.eqb_spec b1 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b1); contradiction]);
          try (destruct H2 as [Hpb2 Hlk2]; unfold base_null in *; destruct (Z.eqb_spec 0 pb2); [lia | destruct (Z.ltb pb2 0); contradiction]);
          destruct HP as [_ [Hre _]]; congruence.
    + (* b1 > 0 and b2 > 0 *)
      assert (Hb2_pos : 0 < b2) by (unfold base_null in *; lia).
      set (base_ok := if Z.eqb b1 b2 then if is_weak_validity (env b1) then is_equality_rel r else true
                      else is_equality_rel r).
      destruct base_ok eqn:Hbok; simpl.
      * destruct (ptr_valid_ival (env b1)) as [val_iv1|] eqn:Hpv1,
                 (ptr_valid_ival (env b2)) as [val_iv2|] eqn:Hpv2; simpl.
        -- pose proof (ptr_valid_ival_wf sc _ _ Hpv1) as [Hv1_wf Hv1_io].
           pose proof (ptr_valid_ival_wf sc _ _ Hpv2) as [Hv2_wf Hv2_io].
           destruct (CvalLattice.iv_is_included iv1 val_iv1 && CvalLattice.iv_is_included iv2 val_iv2) eqn:Hok; simpl.
           ++ rewrite andb_true_iff in Hok. destruct Hok as [Hinc1 Hinc2].
              intros [[z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2]] [H1 H2];
                cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
                unfold map_lookup in H1, H2;
                try (destruct (Z.eqb_spec b1 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b1); contradiction]);
                try (destruct (Z.eqb_spec b2 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b2); contradiction]).
              destruct H1 as [_ Hlk1], H2 as [_ Hlk2].
              destruct (Z.eqb_spec b1 pb1) as [-> |]; [| destruct (Z.ltb pb1 b1); contradiction].
              destruct (Z.eqb_spec b2 pb2) as [-> |]; [| destruct (Z.ltb pb2 b2); contradiction].
              repeat split.
              ** apply (ptr_valid_ival_sound _ val_iv1 _ Hpv1).
                 exact (CvalLattice.iv_is_included_sound sc iv1 val_iv1 Hiv1_wf Hv1_wf Hinc1 (CSInt po1) Hlk1).
              ** apply (ptr_valid_ival_sound _ val_iv2 _ Hpv2).
                 exact (CvalLattice.iv_is_included_sound sc iv2 val_iv2 Hiv2_wf Hv2_wf Hinc2 (CSInt po2) Hlk2).
              ** unfold base_ok in Hbok.
                 destruct (Z.eqb pb1 pb2); [destruct (is_weak_validity (env pb1)); [exact Hbok | exact I] | exact Hbok].
           ++ set (iv1' := CvalLattice.iv_narrow iv1 val_iv1).
              set (iv2' := CvalLattice.iv_narrow iv2 val_iv2).
              assert (Hnar_sound : forall c1 c2,
                gamma_cval (CVMap [(b1, iv1)]) c1 ->
                gamma_cval (CVMap [(b2, iv2)]) c2 ->
                P_comparable env r (c1, c2) ->
                gamma_cval (CVMap [(b1, iv1')]) c1 /\
                gamma_cval (CVMap [(b2, iv2')]) c2).
              { intros [z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2] H1 H2 HP;
                  cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
                  unfold map_lookup in *;
                  try (destruct (Z.eqb_spec b1 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b1); contradiction]);
                  try (destruct (Z.eqb_spec b2 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b2); contradiction]).
                destruct H1 as [Hpb1 Hlk1], H2 as [Hpb2 Hlk2].
                destruct (Z.eqb_spec b1 pb1) as [-> |]; [| destruct (Z.ltb pb1 b1); contradiction].
                destruct (Z.eqb_spec b2 pb2) as [-> |]; [| destruct (Z.ltb pb2 b2); contradiction].
                destruct HP as [Hv1 [Hv2 _]]. split; split; try assumption.
                - apply (CvalLattice.iv_narrow_sound sc iv1 val_iv1 Hiv1_wf Hv1_wf (CSInt po1) Hlk1).
                  apply (ptr_valid_ival_sound _ val_iv1 _ Hpv1); exact Hv1.
                - apply (CvalLattice.iv_narrow_sound sc iv2 val_iv2 Hiv2_wf Hv2_wf (CSInt po2) Hlk2).
                  apply (ptr_valid_ival_sound _ val_iv2 _ Hpv2); exact Hv2. }
              destruct (ival_is_bottom_b iv1' || ival_is_bottom_b iv2') eqn:Hbot; simpl.
              ** intros [c1 c2] [H1 H2] HP.
                 destruct (Hnar_sound c1 c2 H1 H2 HP) as [H1' H2'].
                 rewrite orb_true_iff in Hbot. destruct Hbot as [Hb | Hb].
                 --- destruct iv1' as [[| x xs] | | |]; simpl in Hb; try discriminate.
                     destruct c1 as [z1 | f1 | f1 | pb1 po1 | bs1]; cbn [gamma_cval] in H1'; unfold map_lookup in H1';
                       try (destruct (Z.eqb_spec b1 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b1); contradiction]); try contradiction.
                     destruct H1' as [_ Hlk1]. destruct (Z.eqb_spec b1 pb1); [simpl in Hlk1; exact Hlk1 | destruct (Z.ltb pb1 b1); contradiction].
                 --- destruct iv2' as [[| x xs] | | |]; simpl in Hb; try discriminate.
                     destruct c2 as [z2 | f2 | f2 | pb2 po2 | bs2]; cbn [gamma_cval] in H2'; unfold map_lookup in H2';
                       try (destruct (Z.eqb_spec b2 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b2); contradiction]); try contradiction.
                     destruct H2' as [_ Hlk2]. destruct (Z.eqb_spec b2 pb2); [simpl in Hlk2; exact Hlk2 | destruct (Z.ltb pb2 b2); contradiction].
              ** rewrite orb_false_iff in Hbot. destruct Hbot as [Hnb1' Hnb2'].
                 destruct (CvalLattice.iv_narrow_wf sc iv1 val_iv1 Hsc Hiv1_wf Hv1_wf) as [Hw1' Hio1'].
                 destruct (CvalLattice.iv_narrow_wf sc iv2 val_iv2 Hsc Hiv2_wf Hv2_wf) as [Hw2' Hio2'].
                 split.
                 { split; apply wf_cval_singleton_map; try assumption; try lia;
                     [intro; apply Hio1'; [apply Hio1; lia | exact Hv1_io]
                     | intro; apply Hio2'; [apply Hio2; lia | exact Hv2_io]]. }
                 { intros [c1 c2] [H1 H2] HP. apply Hnar_sound; assumption. }
        -- intros [[z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2]] [H1 H2] HP;
             cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
             unfold map_lookup in H1, H2;
             try (destruct (Z.eqb_spec b1 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b1); contradiction]);
             try (destruct (Z.eqb_spec b2 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b2); contradiction]).
           destruct H2 as [_ Hlk2]. destruct (Z.eqb_spec b2 pb2) as [-> |]; [| destruct (Z.ltb pb2 b2); contradiction].
           destruct HP as [_ [Hv2 _]]. unfold ptr_valid_ival, valid_ptr_or_one_past in *.
           destruct (valid_ptr_or_one_past_bounds (env pb2)) as [[? ?]|]; [discriminate | exact Hv2].
        -- intros [[z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2]] [H1 H2] HP;
             cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
             unfold map_lookup in H1, H2;
             try (destruct (Z.eqb_spec b1 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b1); contradiction]);
             try (destruct (Z.eqb_spec b2 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b2); contradiction]).
           destruct H1 as [_ Hlk1]. destruct (Z.eqb_spec b1 pb1) as [-> |]; [| destruct (Z.ltb pb1 b1); contradiction].
           destruct HP as [Hv1 _]. unfold ptr_valid_ival, valid_ptr_or_one_past in *.
           destruct (valid_ptr_or_one_past_bounds (env pb1)) as [[? ?]|]; [discriminate | exact Hv1].
        -- intros [[z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2]] [H1 H2] HP;
             cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
             unfold map_lookup in H1, H2;
             try (destruct (Z.eqb_spec b1 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b1); contradiction]);
             try (destruct (Z.eqb_spec b2 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b2); contradiction]).
           destruct H1 as [_ Hlk1]. destruct (Z.eqb_spec b1 pb1) as [-> |]; [| destruct (Z.ltb pb1 b1); contradiction].
           destruct HP as [Hv1 _]. unfold ptr_valid_ival, valid_ptr_or_one_past in *.
           destruct (valid_ptr_or_one_past_bounds (env pb1)) as [[? ?]|]; [discriminate | exact Hv1].
      * (* base_ok = false *)
        intros [[z1 | f1 | f1 | pb1 po1 | bs1] [z2 | f2 | f2 | pb2 po2 | bs2]] [H1 H2] HP;
          cbn [gamma_cval P_comparable fst snd] in *; try contradiction;
          unfold map_lookup in H1, H2;
          try (destruct (Z.eqb_spec b1 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b1); contradiction]);
          try (destruct (Z.eqb_spec b2 base_null); [unfold base_null in *; lia | destruct (Z.ltb base_null b2); contradiction]).
        destruct H1 as [_ Hlk1], H2 as [_ Hlk2].
        destruct (Z.eqb_spec b1 pb1) as [-> |]; [| destruct (Z.ltb pb1 b1); contradiction].
        destruct (Z.eqb_spec b2 pb2) as [-> |]; [| destruct (Z.ltb pb2 b2); contradiction].
        destruct HP as [_ [_ Hrest]]. unfold base_ok in Hbok.
        destruct (Z.eqb pb1 pb2); [destruct (is_weak_validity (env pb1)); [congruence | discriminate] | congruence].
Qed.

(** ========================================================================= *)
(** Part 3: Forward Evaluation ([rewrap_integer], [forward_unop],             *)
(**         [forward_binop_int], [forward_binop_float], [forward_cast],       *)
(**         [reinterpret])                                                    *)
(** ========================================================================= *)

(** 3.1. [rewrap_integer] *)

Definition rewrap_integer (sc : Z) (ik : ikind) (v : cval) : cval :=
  cv_cast_int_to_int ik.(ik_size) ik.(ik_signed) v.

Theorem rewrap_integer_wf : forall sc ik v,
  wf_cval sc v -> wf_cval sc (rewrap_integer sc ik v).
Proof.
  intros sc ik v Hwf. apply cv_cast_int_to_int_wf; exact Hwf.
Qed.

Theorem rewrap_integer_sound_int : forall sc ik v z,
  wf_cval sc v -> 1 <= ik.(ik_size) ->
  gamma_cval v (CCInt z) ->
  gamma_cval (rewrap_integer sc ik v) (CCInt (IvalSpec.z_cast ik.(ik_size) ik.(ik_signed) z)).
Proof.
  intros sc ik v z Hwf Hsz Hgam. apply (cv_cast_int_to_int_sound_int sc); assumption.
Qed.

Theorem rewrap_integer_sound_ptr : forall sc ik v b ofs,
  wf_cval sc v -> 1 <= ik.(ik_size) ->
  gamma_cval v (CCPtr b ofs) ->
  gamma_cval (rewrap_integer sc ik v) (CCPtr b ofs).
Proof.
  intros sc ik v b ofs Hwf Hsz Hgam. apply (cv_cast_int_to_int_sound_ptr sc); assumption.
Qed.

(** 3.2. [forward_unop] *)

Definition forward_unop (sc : Z) (op : unop) (ty : ctype) (v : cval) : cval :=
  if cv_is_bottom v then cv_bottom
  else
    match op with
    | UNeg =>
        match ty with
        | CTInt ik => rewrap_integer sc ik (cv_lift_unop_itv IvalArith.neg v)
        | CTFloat Single =>
            match cv_extract_f32 v with
            | Some fv => cv_inject_float32 (FvalArith.neg 24 128 fv)
            | None => cv_bottom
            end
        | CTFloat Double =>
            match cv_extract_f64 v with
            | Some fv => cv_inject_float64 (FvalArith.neg 53 1024 fv)
            | None => cv_bottom
            end
        | CTPtr _ => cv_lift_unop_itv IvalArith.neg v
        end
    | UBNot =>
        match ty with
        | CTInt ik => rewrap_integer sc ik (cv_bitwise_not v)
        | CTPtr _ => cv_bitwise_not v
        | CTFloat _ => cv_topify_with_origin 0 v
        end
    | ULNot =>
        match cv_contains_zero v, cv_contains_non_zero v with
        | true, false => cv_inject_ival (iv_inject_singleton sc 1)
        | false, true => cv_inject_ival (iv_inject_singleton sc 0)
        | true, true => cv_inject_ival (iv_inject_set sc [0; 1])
        | false, false => cv_bottom
        end
    end.

Theorem forward_unop_wf : forall sc op ty v,
  wf_cval sc v -> wf_cval sc (forward_unop sc op ty v).
Proof.
  intros sc op ty v Hwf. unfold forward_unop.
  destruct (cv_is_bottom v); [apply cv_bottom_wf |].
  destruct op.
  - destruct ty as [ik | [] | ps].
    + apply rewrap_integer_wf, cv_lift_unop_itv_wf; [apply IvalArith.neg_wf | exact Hwf].
    + destruct (cv_extract_f32 v) as [fv|] eqn:Ef; [| apply cv_bottom_wf].
      apply cv_inject_float32_wf, FvalArith.neg_wf;
        [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax | eapply cv_extract_f32_wf; eauto].
    + destruct (cv_extract_f64 v) as [fv|] eqn:Ef; [| apply cv_bottom_wf].
      apply cv_inject_float64_wf, FvalArith.neg_wf;
        [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax | eapply cv_extract_f64_wf; eauto].
    + apply cv_lift_unop_itv_wf; [apply IvalArith.neg_wf | exact Hwf].
  - destruct ty as [ik | p | ps].
    + apply rewrap_integer_wf, cv_bitwise_not_wf; exact Hwf.
    + apply cv_topify_with_origin_wf; exact Hwf.
    + apply cv_bitwise_not_wf; exact Hwf.
  - destruct (cv_contains_zero v), (cv_contains_non_zero v);
      try apply cv_bottom_wf; apply cv_inject_ival_wf;
      try apply iv_inject_singleton_wf; apply iv_inject_set_wf.
Qed.

Theorem forward_unop_sound_neg_int : forall sc ik v z,
  wf_cval sc v -> 1 <= ik.(ik_size) ->
  gamma_cval v (CCInt z) ->
  gamma_cval (forward_unop sc UNeg (CTInt ik) v)
             (CCInt (IvalSpec.z_cast ik.(ik_size) ik.(ik_signed) (- z))).
Proof.
  intros sc ik v z Hwf Hsz Hgam. unfold forward_unop.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; exact (cv_is_bottom_sound v Hb _ Hgam) |].
  apply (rewrap_integer_sound_int sc); [apply cv_lift_unop_itv_wf; [apply IvalArith.neg_wf | exact Hwf] | exact Hsz |].
  apply (cv_lift_unop_itv_sound_int sc IvalArith.neg Z.opp); [apply IvalArith.neg_sound | exact Hwf | exact Hgam].
Qed.

Theorem forward_unop_sound_neg_f32 : forall sc v f,
  wf_cval sc v ->
  gamma_cval v (CCFloat32 f) ->
  gamma_cval (forward_unop sc UNeg (CTFloat Single) v) (CCFloat32 (flt_neg 24 128 f)).
Proof.
  intros sc v f Hwf Hgam. unfold forward_unop.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; exact (cv_is_bottom_sound v Hb _ Hgam) |].
  destruct (cv_extract_f32_sound sc v f Hwf Hgam) as [fv [Ef Hfv]].
  rewrite Ef. apply cv_inject_float32_sound.
  apply FvalArith.neg_sound; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax | eapply cv_extract_f32_wf; eauto | exact Hfv].
Qed.

Theorem forward_unop_sound_neg_f64 : forall sc v f,
  wf_cval sc v ->
  gamma_cval v (CCFloat64 f) ->
  gamma_cval (forward_unop sc UNeg (CTFloat Double) v) (CCFloat64 (flt_neg 53 1024 f)).
Proof.
  intros sc v f Hwf Hgam. unfold forward_unop.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; exact (cv_is_bottom_sound v Hb _ Hgam) |].
  destruct (cv_extract_f64_sound sc v f Hwf Hgam) as [fv [Ef Hfv]].
  rewrite Ef. apply cv_inject_float64_sound.
  apply FvalArith.neg_sound; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax | eapply cv_extract_f64_wf; eauto | exact Hfv].
Qed.

Theorem forward_unop_sound_bnot_int : forall sc ik v z,
  wf_cval sc v -> 1 <= ik.(ik_size) ->
  gamma_cval v (CCInt z) ->
  gamma_cval (forward_unop sc UBNot (CTInt ik) v)
             (CCInt (IvalSpec.z_cast ik.(ik_size) ik.(ik_signed) (Z.lnot z))).
Proof.
  intros sc ik v z Hwf Hsz Hgam. unfold forward_unop.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; exact (cv_is_bottom_sound v Hb _ Hgam) |].
  apply (rewrap_integer_sound_int sc); [apply cv_bitwise_not_wf; exact Hwf | exact Hsz |].
  apply (cv_bitwise_not_sound_int sc); assumption.
Qed.

Theorem forward_unop_sound_lnot_int : forall sc ty v z,
  wf_cval sc v ->
  gamma_cval v (CCInt z) ->
  gamma_cval (forward_unop sc ULNot ty v) (CCInt (if Z.eqb z 0 then 1 else 0)).
Proof.
  intros sc ty v z Hwf Hgam. unfold forward_unop.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; exact (cv_is_bottom_sound v Hb _ Hgam) |].
  destruct (Z.eqb_spec z 0) as [-> | Hnz].
  - rewrite (cv_contains_zero_sound_int sc v Hwf Hgam).
    destruct (cv_contains_non_zero v); rewrite cv_inject_ival_sound_int;
      [apply iv_inject_set_sound; simpl; auto | apply iv_inject_singleton_sound; reflexivity].
  - rewrite (cv_contains_non_zero_sound_int sc v z Hwf Hgam Hnz).
    destruct (cv_contains_zero v); rewrite cv_inject_ival_sound_int;
      [apply iv_inject_set_sound; simpl; auto | apply iv_inject_singleton_sound; reflexivity].
Qed.

(** 3.3. [forward_binop_int] *)

Definition forward_binop_int (sc : Z) (op : binop) (ik : ikind) (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else
    match op with
    | BPlusA => rewrap_integer sc ik (cv_add_untyped 1 v1 v2)
    | BMinusA => rewrap_integer sc ik (cv_sub_untyped_pointwise 1 v1 v2)
    | BMult => rewrap_integer sc ik (cv_mul v1 v2)
    | BDiv => rewrap_integer sc ik (cv_div v1 v2)
    | BMod => rewrap_integer sc ik (cv_c_rem v1 v2)
    | BShiftlt => rewrap_integer sc ik (cv_shift_left v1 v2)
    | BShiftrt => rewrap_integer sc ik (cv_shift_right v1 v2)
    | BBAnd => rewrap_integer sc ik (cv_bitwise_and v1 v2)
    | BBOr => rewrap_integer sc ik (cv_bitwise_or v1 v2)
    | BBXor => rewrap_integer sc ik (cv_bitwise_xor v1 v2)
    | BLt => cv_of_ctruth sc (cv_forward_comp_int CLt v1 v2)
    | BGt => cv_of_ctruth sc (cv_forward_comp_int CGt v1 v2)
    | BLe => cv_of_ctruth sc (cv_forward_comp_int CLe v1 v2)
    | BGe => cv_of_ctruth sc (cv_forward_comp_int CGe v1 v2)
    | BEq => cv_of_ctruth sc (cv_forward_comp_int CEq v1 v2)
    | BNe => cv_of_ctruth sc (cv_forward_comp_int CNe v1 v2)
    | BPlusPI factor => cv_add_untyped factor v1 v2
    | BMinusPI factor => cv_add_untyped (- factor) v1 v2
    | BMinusPP factor => rewrap_integer sc ik (cv_sub_untyped_pointwise factor v1 v2)
    end.

Theorem forward_binop_int_wf : forall sc op ik v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (forward_binop_int sc op ik v1 v2).
Proof.
  intros sc op ik v1 v2 H1 H2. unfold forward_binop_int.
  destruct (cv_is_bottom v1 || cv_is_bottom v2); [apply cv_bottom_wf |].
  destruct op;
    try apply cv_of_ctruth_wf;
    try (apply rewrap_integer_wf);
    try (apply cv_add_untyped_wf; assumption);
    try (apply cv_sub_untyped_pointwise_wf; assumption);
    try (apply cv_mul_wf; assumption);
    try (apply cv_div_wf; assumption);
    try (apply cv_c_rem_wf; assumption);
    try (apply cv_shift_left_wf; assumption);
    try (apply cv_shift_right_wf; assumption);
    try (apply cv_bitwise_and_wf; assumption);
    try (apply cv_bitwise_or_wf; assumption);
    try (apply cv_bitwise_xor_wf; assumption).
Qed.

Definition eval_binop_int_cond (op : binop) (z1 z2 : Z) : Prop :=
  match op with
  | BDiv | BMod => z2 <> 0
  | BShiftlt | BShiftrt => 0 <= z2
  | BMinusPP factor => factor <> 0
  | _ => Logic.True
  end.

Definition eval_binop_int (op : binop) (ik : ikind) (z1 z2 : Z) : Z :=
  let wrap x := IvalSpec.z_cast ik.(ik_size) ik.(ik_signed) x in
  match op with
  | BPlusA => wrap (z1 + z2)
  | BMinusA => wrap (z1 - z2)
  | BMult => wrap (z1 * z2)
  | BDiv => wrap (Z.quot z1 z2)
  | BMod => wrap (Z.rem z1 z2)
  | BShiftlt => wrap (Z.shiftl z1 z2)
  | BShiftrt => wrap (Z.shiftr z1 z2)
  | BBAnd => wrap (Z.land z1 z2)
  | BBOr => wrap (Z.lor z1 z2)
  | BBXor => wrap (Z.lxor z1 z2)
  | BLt => if eval_crel_bool CLt z1 z2 then 1 else 0
  | BGt => if eval_crel_bool CGt z1 z2 then 1 else 0
  | BLe => if eval_crel_bool CLe z1 z2 then 1 else 0
  | BGe => if eval_crel_bool CGe z1 z2 then 1 else 0
  | BEq => if eval_crel_bool CEq z1 z2 then 1 else 0
  | BNe => if eval_crel_bool CNe z1 z2 then 1 else 0
  | BPlusPI factor => z1 + factor * z2
  | BMinusPI factor => z1 + (- factor) * z2
  | BMinusPP factor => wrap (Z.quot (z1 - z2) factor)
  end.

Lemma cv_of_ctruth_comp_sound : forall sc r v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  gamma_cval (cv_of_ctruth sc (cv_forward_comp_int r v1 v2))
             (CCInt (if eval_crel_bool r z1 z2 then 1 else 0)).
Proof.
  intros sc r v1 v2 z1 z2 H1 H2 Hg1 Hg2.
  pose proof (cv_forward_comp_int_sound sc r v1 v2 z1 z2 H1 H2 Hg1 Hg2) as Hfc.
  apply cv_of_ctruth_sound; intro Heq; rewrite Heq in Hfc.
  - apply eval_crel_bool_spec; exact Hfc.
  - destruct (eval_crel_bool r z1 z2) eqn:Eb; [exfalso; apply Hfc, eval_crel_bool_spec; exact Eb | reflexivity].
Qed.

Theorem forward_binop_int_sound_int : forall sc op ik v1 v2 z1 z2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  1 <= ik.(ik_size) ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  eval_binop_int_cond op z1 z2 ->
  gamma_cval (forward_binop_int sc op ik v1 v2) (CCInt (eval_binop_int op ik z1 z2)).
Proof.
  intros sc op ik v1 v2 z1 z2 H1 H2 Hsz Hg1 Hg2 Hcond. unfold forward_binop_int.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  simpl. destruct op; simpl in *.
  - replace (z1 + z2) with (z1 + 1 * z2) by lia.
    apply (rewrap_integer_sound_int sc); [apply cv_add_untyped_wf; assumption | exact Hsz | apply (cv_add_untyped_sound_int sc); assumption].
  - replace (z1 - z2) with (Z.quot (z1 - z2) 1) by (rewrite Z.quot_1_r; reflexivity).
    apply (rewrap_integer_sound_int sc); [apply cv_sub_untyped_pointwise_wf; assumption | exact Hsz | apply (cv_sub_untyped_pointwise_sound_int sc); try lia; assumption].
  - apply (rewrap_integer_sound_int sc); [apply cv_mul_wf; assumption | exact Hsz | apply (cv_mul_sound_int sc); assumption].
  - apply (rewrap_integer_sound_int sc); [apply cv_div_wf; assumption | exact Hsz | apply (cv_div_sound_int sc); assumption].
  - apply (rewrap_integer_sound_int sc); [apply cv_c_rem_wf; assumption | exact Hsz | apply (cv_c_rem_sound_int sc); assumption].
  - apply (rewrap_integer_sound_int sc); [apply cv_shift_left_wf; assumption | exact Hsz | apply (cv_shift_left_sound_int sc); assumption].
  - apply (rewrap_integer_sound_int sc); [apply cv_shift_right_wf; assumption | exact Hsz | apply (cv_shift_right_sound_int sc); assumption].
  - apply (rewrap_integer_sound_int sc); [apply cv_bitwise_and_wf; assumption | exact Hsz | apply (cv_bitwise_and_sound_int sc); assumption].
  - apply (rewrap_integer_sound_int sc); [apply cv_bitwise_or_wf; assumption | exact Hsz | apply (cv_bitwise_or_sound_int sc); assumption].
  - apply (rewrap_integer_sound_int sc); [apply cv_bitwise_xor_wf; assumption | exact Hsz | apply (cv_bitwise_xor_sound_int sc); assumption].
  - apply (cv_of_ctruth_comp_sound sc CLt); assumption.
  - apply (cv_of_ctruth_comp_sound sc CGt); assumption.
  - apply (cv_of_ctruth_comp_sound sc CLe); assumption.
  - apply (cv_of_ctruth_comp_sound sc CGe); assumption.
  - apply (cv_of_ctruth_comp_sound sc CEq); assumption.
  - apply (cv_of_ctruth_comp_sound sc CNe); assumption.
  - apply (cv_add_untyped_sound_int sc); assumption.
  - apply (cv_add_untyped_sound_int sc); assumption.
  - apply (rewrap_integer_sound_int sc); [apply cv_sub_untyped_pointwise_wf; assumption | exact Hsz | apply (cv_sub_untyped_pointwise_sound_int sc); assumption].
Qed.

Theorem forward_binop_int_sound_plus_pi : forall sc factor ik v1 v2 b ofs z,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCPtr b ofs) -> gamma_cval v2 (CCInt z) ->
  gamma_cval (forward_binop_int sc (BPlusPI factor) ik v1 v2) (CCPtr b (ofs + factor * z)).
Proof.
  intros sc factor ik v1 v2 b ofs z H1 H2 Hg1 Hg2. unfold forward_binop_int.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  simpl. apply (cv_add_untyped_sound_ptr_int sc); assumption.
Qed.

Theorem forward_binop_int_sound_minus_pi : forall sc factor ik v1 v2 b ofs z,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCPtr b ofs) -> gamma_cval v2 (CCInt z) ->
  gamma_cval (forward_binop_int sc (BMinusPI factor) ik v1 v2) (CCPtr b (ofs - factor * z)).
Proof.
  intros sc factor ik v1 v2 b ofs z H1 H2 Hg1 Hg2. unfold forward_binop_int.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  simpl. replace (ofs - factor * z) with (ofs + (- factor) * z) by lia.
  apply (cv_add_untyped_sound_ptr_int sc); assumption.
Qed.

Theorem forward_binop_int_sound_minus_pp : forall sc factor ik v1 v2 b o1 o2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  1 <= ik.(ik_size) -> factor <> 0 ->
  gamma_cval v1 (CCPtr b o1) -> gamma_cval v2 (CCPtr b o2) ->
  gamma_cval (forward_binop_int sc (BMinusPP factor) ik v1 v2)
             (CCInt (IvalSpec.z_cast ik.(ik_size) ik.(ik_signed) (Z.quot (o1 - o2) factor))).
Proof.
  intros sc factor ik v1 v2 b o1 o2 H1 H2 Hsz Hfac Hg1 Hg2. unfold forward_binop_int.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  simpl. apply (rewrap_integer_sound_int sc); [apply cv_sub_untyped_pointwise_wf; assumption | exact Hsz |].
  eapply (cv_sub_untyped_pointwise_sound_same_ptr sc); eassumption.
Qed.

(** 3.4. [forward_binop_float] *)

Definition cv_of_fval_truth (t : FvalSpec.truth) : cval :=
  match t with
  | FvalSpec.True => CVMap [(base_null, ITop (IvalSpec.inject_singleton 1))]
  | FvalSpec.False => CVMap [(base_null, ITop (IvalSpec.inject_singleton 0))]
  | FvalSpec.Unknown => CVMap [(base_null, ITop (IvalSpec.inject_range (Some 0) (Some 1)))]
  end.

Lemma cv_of_fval_truth_wf : forall sc t, wf_cval sc (cv_of_fval_truth t).
Proof.
  intros sc []; unfold cv_of_fval_truth;
    cbn [wf_cval map fst]; split; try (unfold sorted_strict; exact I);
    constructor; try constructor; unfold wf_cval_entry, base_null; simpl;
    repeat split; try lia; try exact I;
    try apply IvalSpec.inject_singleton_wf; apply IvalSpec.inject_range_wf; lia.
Qed.

Definition forward_binop_float (p : fprec) (op : binop) (v1 v2 : cval) : cval :=
  if cv_is_bottom v1 || cv_is_bottom v2 then cv_bottom
  else
    match p with
    | Single =>
        match cv_extract_f32 v1, cv_extract_f32 v2 with
        | Some fv1, Some fv2 =>
            match op with
            | BPlusA => cv_inject_float32 (FvalArith.add 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax fv1 fv2)
            | BMinusA => cv_inject_float32 (FvalArith.sub 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax fv1 fv2)
            | BMult => cv_inject_float32 (FvalArith.mul 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax fv1 fv2)
            | BDiv => cv_inject_float32 (FvalArith.div 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax fv1 fv2)
            | BLt => cv_of_fval_truth (FvalBackward.forward_comp 24 128 FvalFloat.Lt fv1 fv2)
            | BGt => cv_of_fval_truth (FvalBackward.forward_comp 24 128 FvalFloat.Gt fv1 fv2)
            | BLe => cv_of_fval_truth (FvalBackward.forward_comp 24 128 FvalFloat.Le fv1 fv2)
            | BGe => cv_of_fval_truth (FvalBackward.forward_comp 24 128 FvalFloat.Ge fv1 fv2)
            | BEq => cv_of_fval_truth (FvalBackward.forward_comp 24 128 FvalFloat.Eq fv1 fv2)
            | BNe => cv_of_fval_truth (FvalBackward.forward_comp 24 128 FvalFloat.Ne fv1 fv2)
            | _ => cv_top
            end
        | _, _ => cv_bottom
        end
    | Double =>
        match cv_extract_f64 v1, cv_extract_f64 v2 with
        | Some fv1, Some fv2 =>
            match op with
            | BPlusA => cv_inject_float64 (FvalArith.add 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax fv1 fv2)
            | BMinusA => cv_inject_float64 (FvalArith.sub 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax fv1 fv2)
            | BMult => cv_inject_float64 (FvalArith.mul 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax fv1 fv2)
            | BDiv => cv_inject_float64 (FvalArith.div 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax fv1 fv2)
            | BLt => cv_of_fval_truth (FvalBackward.forward_comp 53 1024 FvalFloat.Lt fv1 fv2)
            | BGt => cv_of_fval_truth (FvalBackward.forward_comp 53 1024 FvalFloat.Gt fv1 fv2)
            | BLe => cv_of_fval_truth (FvalBackward.forward_comp 53 1024 FvalFloat.Le fv1 fv2)
            | BGe => cv_of_fval_truth (FvalBackward.forward_comp 53 1024 FvalFloat.Ge fv1 fv2)
            | BEq => cv_of_fval_truth (FvalBackward.forward_comp 53 1024 FvalFloat.Eq fv1 fv2)
            | BNe => cv_of_fval_truth (FvalBackward.forward_comp 53 1024 FvalFloat.Ne fv1 fv2)
            | _ => cv_top
            end
        | _, _ => cv_bottom
        end
    end.

Theorem forward_binop_float_wf : forall sc p op v1 v2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  wf_cval sc (forward_binop_float p op v1 v2).
Proof.
  intros sc p op v1 v2 H1 H2. unfold forward_binop_float.
  destruct (cv_is_bottom v1 || cv_is_bottom v2); [apply cv_bottom_wf |].
  destruct p.
  - destruct (cv_extract_f32 v1) as [fv1|] eqn:E1; [| apply cv_bottom_wf].
    destruct (cv_extract_f32 v2) as [fv2|] eqn:E2; [| apply cv_bottom_wf].
    assert (Hw1 : FvalSpec.wf fv1) by exact (cv_extract_f32_wf sc v1 fv1 H1 E1).
    assert (Hw2 : FvalSpec.wf fv2) by exact (cv_extract_f32_wf sc v2 fv2 H2 E2).
    destruct op;
      try apply cv_top_wf;
      try apply cv_of_fval_truth_wf;
      apply cv_inject_float32_wf;
      [apply FvalArith.add_wf | apply FvalArith.sub_wf | apply FvalArith.mul_wf | apply FvalArith.div_wf];
      assumption.
  - destruct (cv_extract_f64 v1) as [fv1|] eqn:E1; [| apply cv_bottom_wf].
    destruct (cv_extract_f64 v2) as [fv2|] eqn:E2; [| apply cv_bottom_wf].
    assert (Hw1 : FvalSpec.wf fv1) by exact (cv_extract_f64_wf sc v1 fv1 H1 E1).
    assert (Hw2 : FvalSpec.wf fv2) by exact (cv_extract_f64_wf sc v2 fv2 H2 E2).
    destruct op;
      try apply cv_top_wf;
      try apply cv_of_fval_truth_wf;
      apply cv_inject_float64_wf;
      [apply FvalArith.add_wf | apply FvalArith.sub_wf | apply FvalArith.mul_wf | apply FvalArith.div_wf];
      assumption.
Qed.

Theorem forward_binop_float_sound_f32 : forall sc op v1 v2 f1 f2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCFloat32 f1) -> gamma_cval v2 (CCFloat32 f2) ->
  match op with
  | BPlusA => gamma_cval (forward_binop_float Single op v1 v2)
                (CCFloat32 (flt_add 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax mode_NE f1 f2))
  | BMinusA => gamma_cval (forward_binop_float Single op v1 v2)
                (CCFloat32 (flt_sub 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax mode_NE f1 f2))
  | BMult => gamma_cval (forward_binop_float Single op v1 v2)
                (CCFloat32 (flt_mul 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax mode_NE f1 f2))
  | BDiv => gamma_cval (forward_binop_float Single op v1 v2)
                (CCFloat32 (flt_div 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax mode_NE f1 f2))
  | _ => Logic.True
  end.
Proof.
  intros sc op v1 v2 f1 f2 H1 H2 Hg1 Hg2.
  destruct op; try exact I;
    unfold forward_binop_float;
    (destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |]);
    (destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |]);
    simpl;
    destruct (cv_extract_f32_sound sc v1 f1 H1 Hg1) as [fv1 [E1 Hfv1]];
    destruct (cv_extract_f32_sound sc v2 f2 H2 Hg2) as [fv2 [E2 Hfv2]];
    rewrite E1, E2; apply cv_inject_float32_sound;
    [apply FvalArith.add_sound | apply FvalArith.sub_sound | apply FvalArith.mul_sound | apply FvalArith.div_sound];
    try exact (cv_extract_f32_wf sc v1 fv1 H1 E1);
    try exact (cv_extract_f32_wf sc v2 fv2 H2 E2); assumption.
Qed.

Theorem forward_binop_float_sound_f64 : forall sc op v1 v2 f1 f2,
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCFloat64 f1) -> gamma_cval v2 (CCFloat64 f2) ->
  match op with
  | BPlusA => gamma_cval (forward_binop_float Double op v1 v2)
                (CCFloat64 (flt_add 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax mode_NE f1 f2))
  | BMinusA => gamma_cval (forward_binop_float Double op v1 v2)
                (CCFloat64 (flt_sub 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax mode_NE f1 f2))
  | BMult => gamma_cval (forward_binop_float Double op v1 v2)
                (CCFloat64 (flt_mul 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax mode_NE f1 f2))
  | BDiv => gamma_cval (forward_binop_float Double op v1 v2)
                (CCFloat64 (flt_div 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax mode_NE f1 f2))
  | _ => Logic.True
  end.
Proof.
  intros sc op v1 v2 f1 f2 H1 H2 Hg1 Hg2.
  destruct op; try exact I;
    unfold forward_binop_float;
    (destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |]);
    (destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |]);
    simpl;
    destruct (cv_extract_f64_sound sc v1 f1 H1 Hg1) as [fv1 [E1 Hfv1]];
    destruct (cv_extract_f64_sound sc v2 f2 H2 Hg2) as [fv2 [E2 Hfv2]];
    rewrite E1, E2; apply cv_inject_float64_sound;
    [apply FvalArith.add_sound | apply FvalArith.sub_sound | apply FvalArith.mul_sound | apply FvalArith.div_sound];
    try exact (cv_extract_f64_wf sc v1 fv1 H1 E1);
    try exact (cv_extract_f64_wf sc v2 fv2 H2 E2); assumption.
Qed.

Theorem forward_binop_float_comp_sound_f32 : forall sc r op v1 v2 f1 f2,
  binop_to_crel op = Some r ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCFloat32 f1) -> gamma_cval v2 (CCFloat32 f2) ->
  gamma_cval (forward_binop_float Single op v1 v2)
             (CCInt (if flt_rel_eval 24 128 (crel_to_fval r) f1 f2 then 1 else 0)).
Proof.
  intros sc r op v1 v2 f1 f2 Hop H1 H2 Hg1 Hg2.
  unfold forward_binop_float.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  simpl.
  destruct (cv_extract_f32_sound sc v1 f1 H1 Hg1) as [fv1 [E1 Hfv1]].
  destruct (cv_extract_f32_sound sc v2 f2 H2 Hg2) as [fv2 [E2 Hfv2]].
  assert (Hw1 : FvalSpec.wf fv1) by exact (cv_extract_f32_wf sc v1 fv1 H1 E1).
  assert (Hw2 : FvalSpec.wf fv2) by exact (cv_extract_f32_wf sc v2 fv2 H2 E2).
  rewrite E1, E2.
  destruct op; simpl in Hop; try discriminate; inversion Hop; subst r;
    match goal with
    | |- context [FvalBackward.forward_comp 24 128 ?rop fv1 fv2] =>
        pose proof (FvalBackward.forward_comp_sound 24 128 rop fv1 fv2
                      CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax Hw1 Hw2) as Hfc;
        destruct (FvalBackward.forward_comp 24 128 rop fv1 fv2); cbn [cv_of_fval_truth gamma_cval];
        unfold map_lookup; simpl;
        try (rewrite (Hfc f1 f2 Hfv1 Hfv2); apply IvalSpec.inject_singleton_sound; reflexivity);
        rewrite IvalSpec.inject_range_sound; simpl; destruct (flt_rel_eval 24 128 rop f1 f2); lia
    end.
Qed.

Theorem forward_binop_float_comp_sound_f64 : forall sc r op v1 v2 f1 f2,
  binop_to_crel op = Some r ->
  wf_cval sc v1 -> wf_cval sc v2 ->
  gamma_cval v1 (CCFloat64 f1) -> gamma_cval v2 (CCFloat64 f2) ->
  gamma_cval (forward_binop_float Double op v1 v2)
             (CCInt (if flt_rel_eval 53 1024 (crel_to_fval r) f1 f2 then 1 else 0)).
Proof.
  intros sc r op v1 v2 f1 f2 Hop H1 H2 Hg1 Hg2.
  unfold forward_binop_float.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  simpl.
  destruct (cv_extract_f64_sound sc v1 f1 H1 Hg1) as [fv1 [E1 Hfv1]].
  destruct (cv_extract_f64_sound sc v2 f2 H2 Hg2) as [fv2 [E2 Hfv2]].
  assert (Hw1 : FvalSpec.wf fv1) by exact (cv_extract_f64_wf sc v1 fv1 H1 E1).
  assert (Hw2 : FvalSpec.wf fv2) by exact (cv_extract_f64_wf sc v2 fv2 H2 E2).
  rewrite E1, E2.
  destruct op; simpl in Hop; try discriminate; inversion Hop; subst r;
    match goal with
    | |- context [FvalBackward.forward_comp 53 1024 ?rop fv1 fv2] =>
        pose proof (FvalBackward.forward_comp_sound 53 1024 rop fv1 fv2
                      CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax Hw1 Hw2) as Hfc;
        destruct (FvalBackward.forward_comp 53 1024 rop fv1 fv2); cbn [cv_of_fval_truth gamma_cval];
        unfold map_lookup; simpl;
        try (rewrite (Hfc f1 f2 Hfv1 Hfv2); apply IvalSpec.inject_singleton_sound; reflexivity);
        rewrite IvalSpec.inject_range_sound; simpl; destruct (flt_rel_eval 53 1024 rop f1 f2); lia
    end.
Qed.

(** 3.5. [forward_cast] *)

Definition forward_cast (sc : Z) (src dst : ctype) (v : cval) : cval :=
  if cv_is_bottom v then cv_bottom
  else
    match src, dst with
    | CTInt _, CTInt ik2 | CTPtr _, CTInt ik2 =>
        rewrap_integer sc ik2 v
    | CTInt _, CTPtr _ | CTPtr _, CTPtr _ => v
    | CTFloat Single, CTFloat Single =>
        match cv_extract_f32 v with
        | Some fv => cv_inject_float32 fv
        | None => cv_bottom
        end
    | CTFloat Double, CTFloat Double =>
        match cv_extract_f64 v with
        | Some fv => cv_inject_float64 fv
        | None => cv_bottom
        end
    | CTFloat Single, CTFloat Double =>
        match cv_extract_f32 v with
        | Some fv => cv_inject_float64 (FvalCast.forward_cast_s2d fv)
        | None => cv_bottom
        end
    | CTFloat Double, CTFloat Single =>
        match cv_extract_f64 v with
        | Some fv => cv_inject_float32 (FvalCast.forward_cast_d2s fv)
        | None => cv_bottom
        end
    | CTInt _, CTFloat p2 | CTPtr _, CTFloat p2 =>
        match v with
        | CVTop _ _ =>
            match p2 with
            | Single => cv_inject_float32 (FvalSpec.top 24 128)
            | Double => cv_inject_float64 (FvalSpec.top 53 1024)
            end
        | CVMap m =>
            match map_lookup base_null m with
            | Some iv => cv_inject_ival (iv_cast_int_to_float p2 iv)
            | None => cv_bottom
            end
        end
    | CTFloat _, CTInt ik2 =>
        match v with
        | CVTop _ _ => cv_top_int
        | CVMap m =>
            match map_lookup base_null m with
            | Some iv => cv_inject_ival (iv_cast_float_to_int sc ik2.(ik_signed) ik2.(ik_size) iv)
            | None => cv_bottom
            end
        end
    | CTFloat _, CTPtr _ => cv_top
    end.

Theorem forward_cast_wf : forall sc src dst v,
  0 <= sc -> wf_cval sc v -> wf_cval sc (forward_cast sc src dst v).
Proof.
  intros sc src dst v Hsc Hwf. unfold forward_cast.
  destruct (cv_is_bottom v); [apply cv_bottom_wf |].
  destruct src as [ik1 | [] | ps1], dst as [ik2 | [] | ps2];
    try (apply rewrap_integer_wf; exact Hwf);
    try exact Hwf;
    try apply cv_top_wf.
  - destruct v as [bs org | m].
    + apply cv_inject_float32_wf, FvalSpec.top_wf; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax].
    + destruct Hwf as [Hsort Hfor].
      destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| apply cv_bottom_wf].
      apply map_lookup_In in Hlk; [| exact Hsort].
      rewrite Forall_forall in Hfor.
      apply cv_inject_ival_wf, iv_cast_int_to_float_wf; [exact Hsc | exact (proj1 (proj2 (Hfor _ Hlk)))].
  - destruct v as [bs org | m].
    + apply cv_inject_float64_wf, FvalSpec.top_wf; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax].
    + destruct Hwf as [Hsort Hfor].
      destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| apply cv_bottom_wf].
      apply map_lookup_In in Hlk; [| exact Hsort].
      rewrite Forall_forall in Hfor.
      apply cv_inject_ival_wf, iv_cast_int_to_float_wf; [exact Hsc | exact (proj1 (proj2 (Hfor _ Hlk)))].
  - destruct v as [bs org | m]; [apply cv_top_int_wf |].
    destruct Hwf as [Hsort Hfor].
    destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| apply cv_bottom_wf].
    apply map_lookup_In in Hlk; [| exact Hsort].
    rewrite Forall_forall in Hfor.
    apply cv_inject_ival_wf, iv_cast_float_to_int_wf; [exact Hsc | exact (proj1 (proj2 (Hfor _ Hlk)))].
  - destruct (cv_extract_f32 v) as [fv|] eqn:Ef; [| apply cv_bottom_wf].
    apply cv_inject_float32_wf; eapply cv_extract_f32_wf; eauto.
  - destruct (cv_extract_f32 v) as [fv|] eqn:Ef; [| apply cv_bottom_wf].
    apply cv_inject_float64_wf, FvalCast.forward_cast_s2d_wf; eapply cv_extract_f32_wf; eauto.
  - destruct v as [bs org | m]; [apply cv_top_int_wf |].
    destruct Hwf as [Hsort Hfor].
    destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| apply cv_bottom_wf].
    apply map_lookup_In in Hlk; [| exact Hsort].
    rewrite Forall_forall in Hfor.
    apply cv_inject_ival_wf, iv_cast_float_to_int_wf; [exact Hsc | exact (proj1 (proj2 (Hfor _ Hlk)))].
  - destruct (cv_extract_f64 v) as [fv|] eqn:Ef; [| apply cv_bottom_wf].
    apply cv_inject_float32_wf, FvalCast.forward_cast_d2s_wf; eapply cv_extract_f64_wf; eauto.
  - destruct (cv_extract_f64 v) as [fv|] eqn:Ef; [| apply cv_bottom_wf].
    apply cv_inject_float64_wf; eapply cv_extract_f64_wf; eauto.
  - destruct v as [bs org | m].
    + apply cv_inject_float32_wf, FvalSpec.top_wf; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax].
    + destruct Hwf as [Hsort Hfor].
      destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| apply cv_bottom_wf].
      apply map_lookup_In in Hlk; [| exact Hsort].
      rewrite Forall_forall in Hfor.
      apply cv_inject_ival_wf, iv_cast_int_to_float_wf; [exact Hsc | exact (proj1 (proj2 (Hfor _ Hlk)))].
  - destruct v as [bs org | m].
    + apply cv_inject_float64_wf, FvalSpec.top_wf; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax].
    + destruct Hwf as [Hsort Hfor].
      destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| apply cv_bottom_wf].
      apply map_lookup_In in Hlk; [| exact Hsort].
      rewrite Forall_forall in Hfor.
      apply cv_inject_ival_wf, iv_cast_int_to_float_wf; [exact Hsc | exact (proj1 (proj2 (Hfor _ Hlk)))].
Qed.

Theorem forward_cast_sound_int_to_int : forall sc ik1 ik2 v z,
  wf_cval sc v -> 1 <= ik2.(ik_size) ->
  gamma_cval v (CCInt z) ->
  gamma_cval (forward_cast sc (CTInt ik1) (CTInt ik2) v)
             (CCInt (IvalSpec.z_cast ik2.(ik_size) ik2.(ik_signed) z)).
Proof.
  intros sc ik1 ik2 v z Hwf Hsz Hgam. unfold forward_cast.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; exact (cv_is_bottom_sound v Hb _ Hgam) |].
  apply (rewrap_integer_sound_int sc); assumption.
Qed.

Theorem forward_cast_sound_s2d : forall sc v f,
  wf_cval sc v ->
  gamma_cval v (CCFloat32 f) ->
  gamma_cval (forward_cast sc (CTFloat Single) (CTFloat Double) v)
             (CCFloat64 (flt_conv 24 128 53 1024 (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE f)).
Proof.
  intros sc v f Hwf Hgam. unfold forward_cast.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; exact (cv_is_bottom_sound v Hb _ Hgam) |].
  destruct (cv_extract_f32_sound sc v f Hwf Hgam) as [fv [Ef Hfv]].
  rewrite Ef. apply cv_inject_float64_sound.
  exact (FvalCast.forward_cast_s2d_sound fv f Hfv).
Qed.

Theorem forward_cast_sound_d2s : forall sc v f,
  wf_cval sc v ->
  gamma_cval v (CCFloat64 f) ->
  gamma_cval (forward_cast sc (CTFloat Double) (CTFloat Single) v)
             (CCFloat32 (flt_conv 53 1024 24 128 (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE f)).
Proof.
  intros sc v f Hwf Hgam. unfold forward_cast.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; exact (cv_is_bottom_sound v Hb _ Hgam) |].
  destruct (cv_extract_f64_sound sc v f Hwf Hgam) as [fv [Ef Hfv]].
  rewrite Ef. apply cv_inject_float32_sound.
  exact (FvalCast.forward_cast_d2s_sound fv f Hfv).
Qed.

Theorem forward_cast_sound_int_to_f32 : forall sc ik v z,
  wf_cval sc v ->
  gamma_cval v (CCInt z) ->
  gamma_cval (forward_cast sc (CTInt ik) (CTFloat Single) v)
             (CCFloat32 (flt_of_Z 24 128 IvalUnified.f32_prec_gt_1 IvalUnified.f32_prec_lt_emax mode_NE z)).
Proof.
  intros sc ik v z Hwf Hgam. unfold forward_cast.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; exact (cv_is_bottom_sound v Hb _ Hgam) |].
  destruct v as [bs org | m].
  - apply cv_inject_float32_sound, FvalSpec.top_sound; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax].
  - destruct Hwf as [Hsort Hfor]. cbn [gamma_cval] in Hgam.
    destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
    apply map_lookup_In in Hlk; [| exact Hsort].
    rewrite Forall_forall in Hfor.
    rewrite cv_inject_ival_sound_f32.
    apply (iv_cast_int_to_float_sound_f32 sc); [exact (proj1 (proj2 (Hfor _ Hlk))) | exact Hgam].
Qed.

Theorem forward_cast_sound_int_to_f64 : forall sc ik v z,
  wf_cval sc v ->
  gamma_cval v (CCInt z) ->
  gamma_cval (forward_cast sc (CTInt ik) (CTFloat Double) v)
             (CCFloat64 (flt_of_Z 53 1024 IvalUnified.f64_prec_gt_1 IvalUnified.f64_prec_lt_emax mode_NE z)).
Proof.
  intros sc ik v z Hwf Hgam. unfold forward_cast.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; exact (cv_is_bottom_sound v Hb _ Hgam) |].
  destruct v as [bs org | m].
  - apply cv_inject_float64_sound, FvalSpec.top_sound; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax].
  - destruct Hwf as [Hsort Hfor]. cbn [gamma_cval] in Hgam.
    destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
    apply map_lookup_In in Hlk; [| exact Hsort].
    rewrite Forall_forall in Hfor.
    rewrite cv_inject_ival_sound_f64.
    apply (iv_cast_int_to_float_sound_f64 sc); [exact (proj1 (proj2 (Hfor _ Hlk))) | exact Hgam].
Qed.

Theorem forward_cast_sound_f32_to_int : forall sc ik v f z,
  0 < ik.(ik_size) -> wf_cval sc v ->
  gamma_cval v (CCFloat32 f) ->
  flt_trunc_to_Z 24 128 f = Some z ->
  FvalCast.min_int ik.(ik_signed) ik.(ik_size) <= z <= FvalCast.max_int ik.(ik_signed) ik.(ik_size) ->
  gamma_cval (forward_cast sc (CTFloat Single) (CTInt ik) v) (CCInt z).
Proof.
  intros sc ik v f z Hsz Hwf Hgam Htz Hbd. unfold forward_cast.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; exact (cv_is_bottom_sound v Hb _ Hgam) |].
  destruct v as [bs org | m]; [apply cv_top_int_sound |].
  destruct Hwf as [Hsort Hfor]. cbn [gamma_cval] in Hgam.
  destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
  apply map_lookup_In in Hlk; [| exact Hsort].
  rewrite Forall_forall in Hfor.
  rewrite cv_inject_ival_sound_int.
  eapply iv_cast_float_to_int_sound_f32; [exact Hsz | exact (proj1 (proj2 (Hfor _ Hlk))) | exact Hgam | exact Htz | exact Hbd].
Qed.

Theorem forward_cast_sound_f64_to_int : forall sc ik v f z,
  0 < ik.(ik_size) -> wf_cval sc v ->
  gamma_cval v (CCFloat64 f) ->
  flt_trunc_to_Z 53 1024 f = Some z ->
  FvalCast.min_int ik.(ik_signed) ik.(ik_size) <= z <= FvalCast.max_int ik.(ik_signed) ik.(ik_size) ->
  gamma_cval (forward_cast sc (CTFloat Double) (CTInt ik) v) (CCInt z).
Proof.
  intros sc ik v f z Hsz Hwf Hgam Htz Hbd. unfold forward_cast.
  destruct (cv_is_bottom v) eqn:Hb; [exfalso; exact (cv_is_bottom_sound v Hb _ Hgam) |].
  destruct v as [bs org | m]; [apply cv_top_int_sound |].
  destruct Hwf as [Hsort Hfor]. cbn [gamma_cval] in Hgam.
  destruct (map_lookup base_null m) as [iv|] eqn:Hlk; [| contradiction].
  apply map_lookup_In in Hlk; [| exact Hsort].
  rewrite Forall_forall in Hfor.
  rewrite cv_inject_ival_sound_int.
  eapply iv_cast_float_to_int_sound_f64; [exact Hsz | exact (proj1 (proj2 (Hfor _ Hlk))) | exact Hgam | exact Htz | exact Hbd].
Qed.

(** 3.6. [reinterpret] (100% Discrete!) *)

Definition reinterpret (sc : Z) (ty : ctype) (v : cval) : cval :=
  match v with
  | CVTop bs org => CVTop bs org
  | CVMap [] => cv_bottom
  | CVMap m =>
      match ty with
      | CTInt ik =>
          if Z.leb ik.(ik_size) 0 then cv_topify_with_origin 0 (CVMap m)
          else
            match map_lookup base_null m with
            | None => CVMap m
            | Some iv =>
                let iv' := iv_reinterpret_as_int sc ik.(ik_signed) ik.(ik_size) iv in
                if ival_is_bottom_b iv' then CVMap (cv_map_remove base_null m)
                else CVMap (cv_map_insert base_null iv' m)
            end
      | CTFloat p =>
          match m with
          | [(b, iv)] =>
              if Z.eqb b base_null then cv_inject_ival (iv_reinterpret_as_float p iv)
              else cv_topify_with_origin 0 (CVMap m)
          | _ => cv_topify_with_origin 0 (CVMap m)
          end
      | CTPtr _ =>
          if cv_map_all_int_only m then CVMap m
          else cv_topify_with_origin 0 (CVMap m)
      end
  end.

Theorem reinterpret_wf : forall sc ty v,
  0 <= sc -> wf_cval sc v -> wf_cval sc (reinterpret sc ty v).
Proof.
  intros sc ty [bs org | [| p rest]] Hsc Hwf; unfold reinterpret; try exact Hwf; try apply cv_bottom_wf.
  destruct ty as [ik | fp | ps].
  - destruct (Z.leb ik.(ik_size) 0); [apply cv_topify_with_origin_wf; exact Hwf |].
    destruct Hwf as [Hsort Hfor].
    destruct (map_lookup base_null (p :: rest)) as [iv|] eqn:Hlk; [| split; assumption].
    assert (Hiv_wf : wf_ival sc iv).
    { apply map_lookup_In in Hlk; [| exact Hsort].
      rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))). }
    set (iv' := iv_reinterpret_as_int sc ik.(ik_signed) ik.(ik_size) iv).
    destruct (ival_is_bottom_b iv') eqn:Hbot.
    + split; [apply cv_map_remove_sorted; exact Hsort | apply cv_map_remove_Forall; exact Hfor].
    + split; [apply cv_map_insert_sorted; exact Hsort |].
      apply cv_map_insert_Forall; [| exact Hfor].
      unfold wf_cval_entry, base_null; simpl.
      split; [lia | split; [apply iv_reinterpret_as_int_wf; assumption | split; [| intro; lia]]].
      destruct iv' as [[| x xs] | fv | fv | t]; simpl in *; try discriminate; exact I.
  - destruct p as [b iv]. destruct rest as [| p2 rest']; [| apply cv_topify_with_origin_wf; exact Hwf].
    destruct (Z.eqb b base_null); [| apply cv_topify_with_origin_wf; exact Hwf].
    destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
    apply cv_inject_ival_wf, iv_reinterpret_as_float_wf; [exact Hsc | exact (proj1 (proj2 Hkv))].
  - destruct (cv_map_all_int_only (p :: rest)); [exact Hwf | apply cv_topify_with_origin_wf; exact Hwf].
Qed.

Theorem reinterpret_sound_int_to_f32 : forall sc v z,
  wf_cval sc v ->
  gamma_cval v (CCInt z) ->
  gamma_cval (reinterpret sc (CTFloat Single) v)
             (CCFloat32 (flt32_of_bits (IvalSpec.z_cast 32 false z))).
Proof.
  intros sc [bs org | [| [b iv] [| p2 rest']]] z Hwf Hgam; unfold reinterpret;
    try (simpl; exact I); try (exfalso; exact (cv_bottom_sound _ Hgam)).
  destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
  destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
  cbn [gamma_cval] in Hgam. unfold map_lookup in Hgam; rewrite Z.eqb_refl in Hgam.
  rewrite cv_inject_ival_sound_f32.
  apply (iv_reinterpret_as_float32_sound sc); [exact (proj1 (proj2 Hkv)) | exact Hgam].
Qed.

Theorem reinterpret_sound_int_to_f64 : forall sc v z,
  wf_cval sc v ->
  gamma_cval v (CCInt z) ->
  gamma_cval (reinterpret sc (CTFloat Double) v)
             (CCFloat64 (flt64_of_bits (IvalSpec.z_cast 64 false z))).
Proof.
  intros sc [bs org | [| [b iv] [| p2 rest']]] z Hwf Hgam; unfold reinterpret;
    try (simpl; exact I); try (exfalso; exact (cv_bottom_sound _ Hgam)).
  destruct (Z.eqb_spec b base_null) as [-> | Hne]; [| simpl; exact I].
  destruct Hwf as [_ Hfor]. inversion Hfor as [| ? ? Hkv _]; subst.
  cbn [gamma_cval] in Hgam. unfold map_lookup in Hgam; rewrite Z.eqb_refl in Hgam.
  rewrite cv_inject_ival_sound_f64.
  apply (iv_reinterpret_as_float64_sound sc); [exact (proj1 (proj2 Hkv)) | exact Hgam].
Qed.

Theorem reinterpret_sound_f32_to_int : forall sc ik v f b,
  0 <= sc -> 1 <= ik.(ik_size) -> wf_cval sc v ->
  gamma_cval v (CCFloat32 f) ->
  0 <= b < f32_mod_bits -> flt32_of_bits b = f ->
  gamma_cval (reinterpret sc (CTInt ik) v)
             (CCInt (IvalSpec.z_cast ik.(ik_size) ik.(ik_signed) b)).
Proof.
  intros sc ik [bs org | [| p rest]] f b Hsc Hsz Hwf Hgam Hbd Hbf; unfold reinterpret;
    try (simpl; exact I); try (exfalso; exact (cv_bottom_sound _ Hgam)).
  rewrite (proj2 (Z.leb_gt ik.(ik_size) 0) ltac:(lia)).
  destruct Hwf as [Hsort Hfor]. cbn [gamma_cval] in Hgam.
  destruct (map_lookup base_null (p :: rest)) as [iv|] eqn:Hlk; [| contradiction].
  assert (Hiv_wf : wf_ival sc iv).
  { apply map_lookup_In in Hlk; [| exact Hsort].
    rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))). }
  pose proof (iv_reinterpret_as_int_sound_f32 sc ik.(ik_signed) ik.(ik_size) iv f b Hsc Hsz Hiv_wf Hgam Hbd Hbf) as Hres.
  set (iv' := iv_reinterpret_as_int sc ik.(ik_signed) ik.(ik_size) iv) in *.
  destruct (ival_is_bottom_b iv') eqn:Hbot.
  - destruct iv' as [[| x xs] | | |]; simpl in *; try discriminate; contradiction.
  - cbn [gamma_cval]. rewrite cv_map_insert_lookup by exact Hsort. rewrite Z.eqb_refl. exact Hres.
Qed.

Theorem reinterpret_sound_f64_to_int : forall sc ik v f b,
  0 <= sc -> 1 <= ik.(ik_size) -> wf_cval sc v ->
  gamma_cval v (CCFloat64 f) ->
  0 <= b < f64_mod_bits -> flt64_of_bits b = f ->
  gamma_cval (reinterpret sc (CTInt ik) v)
             (CCInt (IvalSpec.z_cast ik.(ik_size) ik.(ik_signed) b)).
Proof.
  intros sc ik [bs org | [| p rest]] f b Hsc Hsz Hwf Hgam Hbd Hbf; unfold reinterpret;
    try (simpl; exact I); try (exfalso; exact (cv_bottom_sound _ Hgam)).
  rewrite (proj2 (Z.leb_gt ik.(ik_size) 0) ltac:(lia)).
  destruct Hwf as [Hsort Hfor]. cbn [gamma_cval] in Hgam.
  destruct (map_lookup base_null (p :: rest)) as [iv|] eqn:Hlk; [| contradiction].
  assert (Hiv_wf : wf_ival sc iv).
  { apply map_lookup_In in Hlk; [| exact Hsort].
    rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))). }
  pose proof (iv_reinterpret_as_int_sound_f64 sc ik.(ik_signed) ik.(ik_size) iv f b Hsc Hsz Hiv_wf Hgam Hbd Hbf) as Hres.
  set (iv' := iv_reinterpret_as_int sc ik.(ik_signed) ik.(ik_size) iv) in *.
  destruct (ival_is_bottom_b iv') eqn:Hbot.
  - destruct iv' as [[| x xs] | | |]; simpl in *; try discriminate; contradiction.
  - cbn [gamma_cval]. rewrite cv_map_insert_lookup by exact Hsort. rewrite Z.eqb_refl. exact Hres.
Qed.

Theorem reinterpret_sound_ptr : forall sc ty v b ofs,
  wf_cval sc v ->
  gamma_cval v (CCPtr b ofs) ->
  gamma_cval (reinterpret sc ty v) (CCPtr b ofs).
Proof.
  intros sc ty [bs org | [| p rest]] b ofs Hwf Hgam; unfold reinterpret;
    try exact Hgam; try (exfalso; exact (cv_bottom_sound _ Hgam)).
  destruct ty as [ik | fp | ps].
  - destruct (Z.leb ik.(ik_size) 0); [apply (cv_topify_with_origin_sound sc); assumption |].
    destruct Hwf as [Hsort _].
    destruct (map_lookup base_null (p :: rest)) as [iv|]; [| exact Hgam].
    destruct (ival_is_bottom_b (iv_reinterpret_as_int sc ik.(ik_signed) ik.(ik_size) iv)).
    + destruct Hgam as [Hpos Hlk]. split; [exact Hpos |].
      rewrite cv_map_remove_lookup by exact Hsort.
      destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | exact Hlk].
    + destruct Hgam as [Hpos Hlk]. split; [exact Hpos |].
      rewrite cv_map_insert_lookup by exact Hsort.
      destruct (Z.eqb_spec b base_null); [unfold base_null in *; lia | exact Hlk].
  - destruct p as [k iv]. destruct rest as [| p2 rest']; [| apply (cv_topify_with_origin_sound sc); assumption].
    destruct (Z.eqb_spec k base_null) as [-> | Hne]; [| apply (cv_topify_with_origin_sound sc); assumption].
    cbn [gamma_cval] in Hgam. destruct Hgam as [Hpos Hlk].
    unfold map_lookup, base_null in Hlk. destruct b; [lia | contradiction | lia].
  - destruct (cv_map_all_int_only (p :: rest)); [exact Hgam | apply (cv_topify_with_origin_sound sc); assumption].
Qed.

(** ========================================================================= *)
(** Part 4: Backward Evaluation ([backward_unop], [backward_binop],           *)
(**         [backward_cast])                                                  *)
(** ========================================================================= *)

(** 4.1. [backward_unop] *)

Definition backward_unop (sc : Z) (op : unop) (ty : ctype) (v res : cval) : option cval :=
  if cv_is_bottom v || cv_is_bottom res then None
  else
    match op with
    | UNeg =>
        match ty with
        | CTFloat Single =>
            match cv_extract_f32 res with
            | Some fv_res => cv_non_bottom_opt (cv_narrow v (cv_inject_float32 (FvalArith.neg 24 128 fv_res)))
            | None => None
            end
        | CTFloat Double =>
            match cv_extract_f64 res with
            | Some fv_res => cv_non_bottom_opt (cv_narrow v (cv_inject_float64 (FvalArith.neg 53 1024 fv_res)))
            | None => None
            end
        | CTInt ik =>
            if no_overflow_int ik (cv_lift_unop_itv IvalArith.neg v) then
              cv_non_bottom_opt (cv_narrow v (cv_lift_unop_itv IvalArith.neg res))
            else Some v
        | CTPtr _ => Some v
        end
    | UBNot =>
        match ty with
        | CTInt ik =>
            if no_overflow_int ik (cv_bitwise_not v) then
              cv_non_bottom_opt (cv_narrow v (cv_bitwise_not res))
            else Some v
        | _ => Some v
        end
    | ULNot =>
        match ty with
        | CTInt _ =>
            if negb (cv_contains_zero res) then
              cv_non_bottom_opt (cv_narrow v (CVMap [(base_null, ITop (IvalSpec.inject_singleton 0))]))
            else if negb (cv_contains_non_zero res) then
              match assume_non_zero sc v with
              | TTrue => Some v
              | TFalse => None
              | TUnknown v' => cv_non_bottom_opt v'
              end
            else Some v
        | _ => Some v
        end
    end.

Lemma cv_non_bottom_opt_wf : forall sc v v',
  wf_cval sc v -> cv_non_bottom_opt v = Some v' -> wf_cval sc v'.
Proof.
  intros sc v v' Hwf Heq. unfold cv_non_bottom_opt in Heq.
  destruct (cv_is_bottom v); [discriminate | inversion Heq; subst; exact Hwf].
Qed.

Lemma cv_non_bottom_opt_sound : forall v c,
  gamma_cval v c ->
  exists v', cv_non_bottom_opt v = Some v' /\ gamma_cval v' c.
Proof.
  intros v c Hgam. unfold cv_non_bottom_opt.
  destruct (cv_is_bottom v) eqn:Hb.
  - exfalso; exact (cv_is_bottom_sound v Hb c Hgam).
  - exists v. split; [reflexivity | exact Hgam].
Qed.

Theorem backward_unop_wf : forall sc op ty v res v',
  0 <= sc -> wf_cval sc v -> wf_cval sc res ->
  backward_unop sc op ty v res = Some v' ->
  wf_cval sc v'.
Proof.
  intros sc op ty v res v' Hsc Hwv Hwr Heq. unfold backward_unop in Heq.
  destruct (cv_is_bottom v || cv_is_bottom res); [discriminate |].
  destruct op.
  - destruct ty as [ik | [] | ps].
    + destruct (no_overflow_int ik (cv_lift_unop_itv IvalArith.neg v)).
      * eapply cv_non_bottom_opt_wf; [| exact Heq].
        apply cv_narrow_wf; [exact Hsc | exact Hwv | apply cv_lift_unop_itv_wf; [apply IvalArith.neg_wf | exact Hwr]].
      * inversion Heq; subst; exact Hwv.
    + destruct (cv_extract_f32 res) as [fv_res|] eqn:Ef; [| discriminate].
      eapply cv_non_bottom_opt_wf; [| exact Heq].
      apply cv_narrow_wf; [exact Hsc | exact Hwv |].
      apply cv_inject_float32_wf, FvalArith.neg_wf;
        [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax | eapply cv_extract_f32_wf; eauto].
    + destruct (cv_extract_f64 res) as [fv_res|] eqn:Ef; [| discriminate].
      eapply cv_non_bottom_opt_wf; [| exact Heq].
      apply cv_narrow_wf; [exact Hsc | exact Hwv |].
      apply cv_inject_float64_wf, FvalArith.neg_wf;
        [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax | eapply cv_extract_f64_wf; eauto].
    + inversion Heq; subst; exact Hwv.
  - destruct ty as [ik | p | ps]; try (inversion Heq; subst; exact Hwv).
    destruct (no_overflow_int ik (cv_bitwise_not v)); [| inversion Heq; subst; exact Hwv].
    eapply cv_non_bottom_opt_wf; [| exact Heq].
    apply cv_narrow_wf; [exact Hsc | exact Hwv | apply cv_bitwise_not_wf; exact Hwr].
  - destruct ty as [ik | p | ps]; try (inversion Heq; subst; exact Hwv).
    destruct (negb (cv_contains_zero res)).
    + eapply cv_non_bottom_opt_wf; [| exact Heq].
      apply cv_narrow_wf; [exact Hsc | exact Hwv |].
      apply wf_cval_singleton_map; [unfold base_null; lia | apply IvalSpec.inject_singleton_wf | reflexivity | intro; unfold base_null in *; lia].
    + destruct (negb (cv_contains_non_zero res)); [| inversion Heq; subst; exact Hwv].
      pose proof (assume_non_zero_sound sc v Hsc Hwv) as Hanz.
      destruct (assume_non_zero sc v) as [| | v0]; simpl in Hanz; try discriminate.
      * inversion Heq; subst; exact Hwv.
      * eapply cv_non_bottom_opt_wf; [exact (proj1 Hanz) | exact Heq].
Qed.

Theorem backward_unop_sound_neg_int : forall sc ik v res z,
  wf_cval sc v -> wf_cval sc res ->
  gamma_cval v (CCInt z) ->
  gamma_cval res (CCInt (IvalSpec.z_cast ik.(ik_size) ik.(ik_signed) (- z))) ->
  exists v', backward_unop sc UNeg (CTInt ik) v res = Some v' /\ gamma_cval v' (CCInt z).
Proof.
  intros sc ik v res z Hwv Hwr Hgv Hgr. unfold backward_unop.
  destruct (cv_is_bottom v) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v Hb1 _ Hgv) |].
  destruct (cv_is_bottom res) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound res Hb2 _ Hgr) |].
  simpl.
  destruct (no_overflow_int ik (cv_lift_unop_itv IvalArith.neg v)) eqn:Hno.
  - assert (Hneg_wf : wf_cval sc (cv_lift_unop_itv IvalArith.neg v))
      by (apply cv_lift_unop_itv_wf; [apply IvalArith.neg_wf | exact Hwv]).
    assert (Hneg_g : gamma_cval (cv_lift_unop_itv IvalArith.neg v) (CCInt (- z)))
      by (apply (cv_lift_unop_itv_sound_int sc IvalArith.neg Z.opp); [apply IvalArith.neg_sound | exact Hwv | exact Hgv]).
    rewrite (no_overflow_int_sound sc ik _ (- z) Hneg_wf Hno Hneg_g) in Hgr.
    apply cv_non_bottom_opt_sound.
    apply (cv_narrow_sound sc); [exact Hwv | apply cv_lift_unop_itv_wf; [apply IvalArith.neg_wf | exact Hwr] | exact Hgv |].
    replace z with (- (- z)) by lia.
    apply (cv_lift_unop_itv_sound_int sc IvalArith.neg Z.opp); [apply IvalArith.neg_sound | exact Hwr | exact Hgr].
  - exists v. split; [reflexivity | exact Hgv].
Qed.

Theorem backward_unop_sound_neg_f32 : forall sc v res f,
  wf_cval sc v -> wf_cval sc res ->
  gamma_cval v (CCFloat32 f) ->
  gamma_cval res (CCFloat32 (flt_neg 24 128 f)) ->
  exists v', backward_unop sc UNeg (CTFloat Single) v res = Some v' /\ gamma_cval v' (CCFloat32 f).
Proof.
  intros sc v res f Hwv Hwr Hgv Hgr. unfold backward_unop.
  destruct (cv_is_bottom v) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v Hb1 _ Hgv) |].
  destruct (cv_is_bottom res) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound res Hb2 _ Hgr) |].
  simpl.
  destruct (cv_extract_f32_sound sc res (flt_neg 24 128 f) Hwr Hgr) as [fv_res [Ef Hfv]].
  rewrite Ef.
  assert (Hwf_res : FvalSpec.wf fv_res) by exact (cv_extract_f32_wf sc res fv_res Hwr Ef).
  apply cv_non_bottom_opt_sound.
  apply (cv_narrow_sound sc);
    [exact Hwv | apply cv_inject_float32_wf, FvalArith.neg_wf; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax | exact Hwf_res] | exact Hgv |].
  apply cv_inject_float32_sound.
  rewrite <- (flt_neg_invol 24 128 f).
  apply FvalArith.neg_sound; [apply CvalLattice.f32_prec_gt_1 | apply CvalLattice.f32_prec_lt_emax | exact Hwf_res | exact Hfv].
Qed.

Theorem backward_unop_sound_neg_f64 : forall sc v res f,
  wf_cval sc v -> wf_cval sc res ->
  gamma_cval v (CCFloat64 f) ->
  gamma_cval res (CCFloat64 (flt_neg 53 1024 f)) ->
  exists v', backward_unop sc UNeg (CTFloat Double) v res = Some v' /\ gamma_cval v' (CCFloat64 f).
Proof.
  intros sc v res f Hwv Hwr Hgv Hgr. unfold backward_unop.
  destruct (cv_is_bottom v) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v Hb1 _ Hgv) |].
  destruct (cv_is_bottom res) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound res Hb2 _ Hgr) |].
  simpl.
  destruct (cv_extract_f64_sound sc res (flt_neg 53 1024 f) Hwr Hgr) as [fv_res [Ef Hfv]].
  rewrite Ef.
  assert (Hwf_res : FvalSpec.wf fv_res) by exact (cv_extract_f64_wf sc res fv_res Hwr Ef).
  apply cv_non_bottom_opt_sound.
  apply (cv_narrow_sound sc);
    [exact Hwv | apply cv_inject_float64_wf, FvalArith.neg_wf; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax | exact Hwf_res] | exact Hgv |].
  apply cv_inject_float64_sound.
  rewrite <- (flt_neg_invol 53 1024 f).
  apply FvalArith.neg_sound; [apply CvalLattice.f64_prec_gt_1 | apply CvalLattice.f64_prec_lt_emax | exact Hwf_res | exact Hfv].
Qed.

Theorem backward_unop_sound_bnot_int : forall sc ik v res z,
  wf_cval sc v -> wf_cval sc res ->
  gamma_cval v (CCInt z) ->
  gamma_cval res (CCInt (IvalSpec.z_cast ik.(ik_size) ik.(ik_signed) (Z.lnot z))) ->
  exists v', backward_unop sc UBNot (CTInt ik) v res = Some v' /\ gamma_cval v' (CCInt z).
Proof.
  intros sc ik v res z Hwv Hwr Hgv Hgr. unfold backward_unop.
  destruct (cv_is_bottom v) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v Hb1 _ Hgv) |].
  destruct (cv_is_bottom res) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound res Hb2 _ Hgr) |].
  simpl.
  destruct (no_overflow_int ik (cv_bitwise_not v)) eqn:Hno.
  - assert (Hbn_wf : wf_cval sc (cv_bitwise_not v)) by (apply cv_bitwise_not_wf; exact Hwv).
    assert (Hbn_g : gamma_cval (cv_bitwise_not v) (CCInt (Z.lnot z))) by (apply (cv_bitwise_not_sound_int sc); assumption).
    rewrite (no_overflow_int_sound sc ik _ (Z.lnot z) Hbn_wf Hno Hbn_g) in Hgr.
    apply cv_non_bottom_opt_sound.
    apply (cv_narrow_sound sc); [exact Hwv | apply cv_bitwise_not_wf; exact Hwr | exact Hgv |].
    replace z with (Z.lnot (Z.lnot z)) by (rewrite Z.lnot_involutive; reflexivity).
    apply (cv_bitwise_not_sound_int sc); assumption.
  - exists v. split; [reflexivity | exact Hgv].
Qed.

Theorem backward_unop_sound_lnot_int : forall sc ik v res z,
  0 <= sc -> wf_cval sc v -> wf_cval sc res ->
  gamma_cval v (CCInt z) ->
  gamma_cval res (CCInt (if Z.eqb z 0 then 1 else 0)) ->
  exists v', backward_unop sc ULNot (CTInt ik) v res = Some v' /\ gamma_cval v' (CCInt z).
Proof.
  intros sc ik v res z Hsc Hwv Hwr Hgv Hgr. unfold backward_unop.
  destruct (cv_is_bottom v) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v Hb1 _ Hgv) |].
  destruct (cv_is_bottom res) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound res Hb2 _ Hgr) |].
  simpl.
  destruct (cv_contains_zero res) eqn:Hcz; simpl.
  - destruct (cv_contains_non_zero res) eqn:Hcnz; simpl.
    + exists v. split; [reflexivity | exact Hgv].
    + assert (Hnz : z <> 0).
      { intro Heq; subst z. simpl in Hgr.
        pose proof (cv_contains_non_zero_sound_int sc res 1 Hwr Hgr ltac:(lia)). congruence. }
      pose proof (assume_non_zero_sound sc v Hsc Hwv) as Hanz.
      destruct (assume_non_zero sc v) as [| | v0]; simpl in Hanz.
      * exists v. split; [reflexivity | exact Hgv].
      * exfalso; exact (Hanz (CCInt z) Hgv Hnz).
      * apply cv_non_bottom_opt_sound. apply (proj2 Hanz); assumption.
  - assert (Hz0 : z = 0).
    { destruct (Z.eqb_spec z 0) as [-> | Hne]; [reflexivity |].
      pose proof (cv_contains_zero_sound_int sc res Hwr Hgr). congruence. }
    subst z. apply cv_non_bottom_opt_sound.
    apply (cv_narrow_sound sc); [exact Hwv | apply wf_cval_singleton_map; [unfold base_null; lia | apply IvalSpec.inject_singleton_wf | reflexivity | intro; unfold base_null in *; lia] | exact Hgv |].
    cbn [gamma_cval]. unfold map_lookup; rewrite Z.eqb_refl. apply IvalSpec.inject_singleton_sound; reflexivity.
Qed.

(** 4.2. [backward_binop] (overflow-guarded BMult, sound BShiftlt, arith, comp, float) *)

Definition cv_pair_non_bottom_opt (v1 v2 : cval) : option (cval * cval) :=
  if cv_is_bottom v1 || cv_is_bottom v2 then None
  else Some (v1, v2).

Definition backward_binop (sc : Z) (op : binop) (ty : ctype) (v1 v2 res : cval)
  : option (cval * cval) :=
  if cv_is_bottom v1 || cv_is_bottom v2 || cv_is_bottom res then None
  else
    match ty with
    | CTFloat Single =>
        match op with
        | BPlusA =>
            match cv_extract_f32 v1, cv_extract_f32 v2, cv_extract_f32 res with
            | Some fv1, Some fv2, Some fvr =>
                match FvalBackward.backward_add 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax fv1 fv2 fvr with
                | FvalSpec.Bottom => None
                | FvalSpec.Value (l', r') =>
                    cv_pair_non_bottom_opt (cv_narrow v1 (cv_inject_float32 l'))
                                           (cv_narrow v2 (cv_inject_float32 r'))
                end
            | _, _, _ => None
            end
        | BMinusA =>
            match cv_extract_f32 v1, cv_extract_f32 v2, cv_extract_f32 res with
            | Some fv1, Some fv2, Some fvr =>
                match FvalBackward.backward_sub 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax fv1 fv2 fvr with
                | FvalSpec.Bottom => None
                | FvalSpec.Value (l', r') =>
                    cv_pair_non_bottom_opt (cv_narrow v1 (cv_inject_float32 l'))
                                           (cv_narrow v2 (cv_inject_float32 r'))
                end
            | _, _, _ => None
            end
        | BLt | BGt | BLe | BGe | BEq | BNe =>
            match binop_to_crel op with
            | None => Some (v1, v2)
            | Some r =>
                if negb (cv_contains_zero res) then
                  cv_pair_non_bottom_opt (cv_backward_comp_float32_left_true r v1 v2)
                                         (cv_backward_comp_float32_left_true (crel_swap r) v2 v1)
                else if negb (cv_contains_non_zero res) then
                  cv_pair_non_bottom_opt (cv_backward_comp_float32_left_false r v1 v2)
                                         (cv_backward_comp_float32_left_false (crel_swap r) v2 v1)
                else Some (v1, v2)
            end
        | _ => Some (v1, v2)
        end
    | CTFloat Double =>
        match op with
        | BPlusA =>
            match cv_extract_f64 v1, cv_extract_f64 v2, cv_extract_f64 res with
            | Some fv1, Some fv2, Some fvr =>
                match FvalBackward.backward_add 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax fv1 fv2 fvr with
                | FvalSpec.Bottom => None
                | FvalSpec.Value (l', r') =>
                    cv_pair_non_bottom_opt (cv_narrow v1 (cv_inject_float64 l'))
                                           (cv_narrow v2 (cv_inject_float64 r'))
                end
            | _, _, _ => None
            end
        | BMinusA =>
            match cv_extract_f64 v1, cv_extract_f64 v2, cv_extract_f64 res with
            | Some fv1, Some fv2, Some fvr =>
                match FvalBackward.backward_sub 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax fv1 fv2 fvr with
                | FvalSpec.Bottom => None
                | FvalSpec.Value (l', r') =>
                    cv_pair_non_bottom_opt (cv_narrow v1 (cv_inject_float64 l'))
                                           (cv_narrow v2 (cv_inject_float64 r'))
                end
            | _, _, _ => None
            end
        | BLt | BGt | BLe | BGe | BEq | BNe =>
            match binop_to_crel op with
            | None => Some (v1, v2)
            | Some r =>
                if negb (cv_contains_zero res) then
                  cv_pair_non_bottom_opt (cv_backward_comp_float64_left_true r v1 v2)
                                         (cv_backward_comp_float64_left_true (crel_swap r) v2 v1)
                else if negb (cv_contains_non_zero res) then
                  cv_pair_non_bottom_opt (cv_backward_comp_float64_left_false r v1 v2)
                                         (cv_backward_comp_float64_left_false (crel_swap r) v2 v1)
                else Some (v1, v2)
            end
        | _ => Some (v1, v2)
        end
    | CTInt ik =>
        match op with
        | BPlusA =>
            if no_overflow_int ik (cv_add_untyped 1 v1 v2) then
              cv_pair_non_bottom_opt (cv_narrow v1 (cv_sub_untyped_pointwise 1 res v2))
                                     (cv_narrow v2 (cv_sub_untyped_pointwise 1 res v1))
            else Some (v1, v2)
        | BMinusA =>
            if no_overflow_int ik (cv_sub_untyped_pointwise 1 v1 v2) then
              cv_pair_non_bottom_opt (cv_narrow v1 (cv_add_untyped 1 res v2))
                                     (cv_narrow v2 (cv_sub_untyped_pointwise 1 v1 res))
            else Some (v1, v2)
        | BMult =>
            (* Sound overflow-guarded backward multiplication! *)
            if no_overflow_int ik (cv_mul v1 v2) then
              match cv_backward_mult_int_left v2 res, cv_backward_mult_int_left v1 res with
              | CVBot, _ | _, CVBot => None
              | CVVal o1, CVVal o2 =>
                  let v1' := match o1 with Some c1 => cv_narrow v1 c1 | None => v1 end in
                  let v2' := match o2 with Some c2 => cv_narrow v2 c2 | None => v2 end in
                  cv_pair_non_bottom_opt v1' v2'
              end
            else Some (v1, v2)
        | BShiftlt =>
            (* Sound backward left shift: clamp shift count to [0, size-1]
               and guard inversion by no-overflow on [v1 << v2_clamped]. *)
            if Z.leb ik.(ik_size) 0 then Some (v1, v2)
            else
              let shift_rng := range_cval 0 (ik.(ik_size) - 1) in
              let v2' := cv_narrow v2 shift_rng in
              if cv_is_bottom v2' then None
              else if no_overflow_int ik (cv_shift_left v1 v2') then
                let v1' := cv_narrow v1 (cv_shift_right res v2') in
                cv_pair_non_bottom_opt v1' v2'
              else Some (v1, v2')
        | BLt | BGt | BLe | BGe | BEq | BNe =>
            match binop_to_crel op with
            | None => Some (v1, v2)
            | Some r =>
                if negb (cv_contains_zero res) then
                  cv_pair_non_bottom_opt (cv_backward_comp_int_left r v1 v2)
                                         (cv_backward_comp_int_left (crel_swap r) v2 v1)
                else if negb (cv_contains_non_zero res) then
                  cv_pair_non_bottom_opt (cv_backward_comp_int_left (crel_neg r) v1 v2)
                                         (cv_backward_comp_int_left (crel_swap (crel_neg r)) v2 v1)
                else Some (v1, v2)
            end
        | _ => Some (v1, v2)
        end
    | CTPtr _ => Some (v1, v2)
    end.

Lemma cv_pair_non_bottom_opt_wf : forall sc a b a' b',
  wf_cval sc a -> wf_cval sc b ->
  cv_pair_non_bottom_opt a b = Some (a', b') ->
  wf_cval sc a' /\ wf_cval sc b'.
Proof.
  intros sc a b a' b' Ha Hb Heq. unfold cv_pair_non_bottom_opt in Heq.
  destruct (cv_is_bottom a || cv_is_bottom b); [discriminate | inversion Heq; subst; split; assumption].
Qed.

Lemma cv_pair_non_bottom_opt_sound : forall a b c1 c2,
  gamma_cval a c1 -> gamma_cval b c2 ->
  exists a' b', cv_pair_non_bottom_opt a b = Some (a', b') /\ gamma_cval a' c1 /\ gamma_cval b' c2.
Proof.
  intros a b c1 c2 H1 H2. unfold cv_pair_non_bottom_opt.
  destruct (cv_is_bottom a) eqn:Ha; [exfalso; exact (cv_is_bottom_sound a Ha _ H1) |].
  destruct (cv_is_bottom b) eqn:Hb; [exfalso; exact (cv_is_bottom_sound b Hb _ H2) |].
  exists a, b. repeat split; assumption.
Qed.

Theorem backward_binop_wf : forall sc op ty v1 v2 res v1' v2',
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc res ->
  backward_binop sc op ty v1 v2 res = Some (v1', v2') ->
  wf_cval sc v1' /\ wf_cval sc v2'.
Proof.
  intros sc op ty v1 v2 res v1' v2' Hsc H1 H2 Hr Heq. unfold backward_binop in Heq.
  destruct (cv_is_bottom v1 || cv_is_bottom v2 || cv_is_bottom res); [discriminate |].
  destruct ty as [ik | [] | ps]; try (inversion Heq; subst; split; assumption).
  - (* CTInt ik *)
    destruct op; try (inversion Heq; subst; split; assumption).
    + destruct (no_overflow_int ik (cv_add_untyped 1 v1 v2)); [| inversion Heq; subst; split; assumption].
      eapply cv_pair_non_bottom_opt_wf; [| | exact Heq];
        apply cv_narrow_wf; try assumption; apply cv_sub_untyped_pointwise_wf; assumption.
    + destruct (no_overflow_int ik (cv_sub_untyped_pointwise 1 v1 v2)); [| inversion Heq; subst; split; assumption].
      eapply cv_pair_non_bottom_opt_wf; [| | exact Heq];
        apply cv_narrow_wf; try assumption; [apply cv_add_untyped_wf | apply cv_sub_untyped_pointwise_wf]; assumption.
    + destruct (no_overflow_int ik (cv_mul v1 v2)); [| inversion Heq; subst; split; assumption].
      destruct (cv_backward_mult_int_left v2 res) as [| o1] eqn:Em1; [discriminate |].
      destruct (cv_backward_mult_int_left v1 res) as [| o2] eqn:Em2; [discriminate |].
      eapply cv_pair_non_bottom_opt_wf; [| | exact Heq].
      * destruct o1 as [c1|]; [apply cv_narrow_wf; [exact Hsc | exact H1 | exact (cv_backward_mult_int_left_wf sc v2 res c1 H2 Hr Em1)] | exact H1].
      * destruct o2 as [c2|]; [apply cv_narrow_wf; [exact Hsc | exact H2 | exact (cv_backward_mult_int_left_wf sc v1 res c2 H1 Hr Em2)] | exact H2].
    + destruct (Z.leb_spec ik.(ik_size) 0) as [Hle | Hpos]; [inversion Heq; subst; split; assumption |].
      assert (Hv2'_wf : wf_cval sc (cv_narrow v2 (range_cval 0 (ik.(ik_size) - 1)))).
      { apply cv_narrow_wf; [exact Hsc | exact H2 | apply range_cval_wf; lia]. }
      destruct (cv_is_bottom (cv_narrow v2 (range_cval 0 (ik.(ik_size) - 1)))); [discriminate |].
      destruct (no_overflow_int ik (cv_shift_left v1 (cv_narrow v2 (range_cval 0 (ik.(ik_size) - 1))))).
      * eapply cv_pair_non_bottom_opt_wf; [| exact Hv2'_wf | exact Heq].
        apply cv_narrow_wf; [exact Hsc | exact H1 | apply cv_shift_right_wf; assumption].
      * inversion Heq; subst; split; assumption.
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_int_left_wf | apply cv_backward_comp_int_left_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_int_left_wf | apply cv_backward_comp_int_left_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_int_left_wf | apply cv_backward_comp_int_left_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_int_left_wf | apply cv_backward_comp_int_left_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_int_left_wf | apply cv_backward_comp_int_left_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_int_left_wf | apply cv_backward_comp_int_left_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_int_left_wf | apply cv_backward_comp_int_left_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_int_left_wf | apply cv_backward_comp_int_left_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_int_left_wf | apply cv_backward_comp_int_left_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_int_left_wf | apply cv_backward_comp_int_left_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_int_left_wf | apply cv_backward_comp_int_left_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_int_left_wf | apply cv_backward_comp_int_left_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
  - (* CTFloat Single *)
    destruct op; try (inversion Heq; subst; split; assumption).
    + destruct (cv_extract_f32 v1) as [fv1|] eqn:E1; [| discriminate].
      destruct (cv_extract_f32 v2) as [fv2|] eqn:E2; [| discriminate].
      destruct (cv_extract_f32 res) as [fvr|] eqn:Er; [| discriminate].
      destruct (FvalBackward.backward_add 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax fv1 fv2 fvr) as [| [l' r']] eqn:Eba; [discriminate |].
      pose proof (FvalBackward.backward_add_wf 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax fv1 fv2 fvr l' r'
                    (cv_extract_f32_wf sc v1 fv1 H1 E1) (cv_extract_f32_wf sc v2 fv2 H2 E2) Eba) as [Hwl Hwr'].
      eapply cv_pair_non_bottom_opt_wf; [| | exact Heq];
        apply cv_narrow_wf; try assumption; apply cv_inject_float32_wf; assumption.
    + destruct (cv_extract_f32 v1) as [fv1|] eqn:E1; [| discriminate].
      destruct (cv_extract_f32 v2) as [fv2|] eqn:E2; [| discriminate].
      destruct (cv_extract_f32 res) as [fvr|] eqn:Er; [| discriminate].
      destruct (FvalBackward.backward_sub 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax fv1 fv2 fvr) as [| [l' r']] eqn:Ebs; [discriminate |].
      pose proof (FvalBackward.backward_sub_wf 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax fv1 fv2 fvr l' r'
                    (cv_extract_f32_wf sc v1 fv1 H1 E1) (cv_extract_f32_wf sc v2 fv2 H2 E2) Ebs) as [Hwl Hwr'].
      eapply cv_pair_non_bottom_opt_wf; [| | exact Heq];
        apply cv_narrow_wf; try assumption; apply cv_inject_float32_wf; assumption.
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float32_left_true_wf | apply cv_backward_comp_float32_left_true_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float32_left_false_wf | apply cv_backward_comp_float32_left_false_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float32_left_true_wf | apply cv_backward_comp_float32_left_true_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float32_left_false_wf | apply cv_backward_comp_float32_left_false_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float32_left_true_wf | apply cv_backward_comp_float32_left_true_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float32_left_false_wf | apply cv_backward_comp_float32_left_false_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float32_left_true_wf | apply cv_backward_comp_float32_left_true_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float32_left_false_wf | apply cv_backward_comp_float32_left_false_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float32_left_true_wf | apply cv_backward_comp_float32_left_true_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float32_left_false_wf | apply cv_backward_comp_float32_left_false_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float32_left_true_wf | apply cv_backward_comp_float32_left_true_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float32_left_false_wf | apply cv_backward_comp_float32_left_false_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
  - (* CTFloat Double *)
    destruct op; try (inversion Heq; subst; split; assumption).
    + destruct (cv_extract_f64 v1) as [fv1|] eqn:E1; [| discriminate].
      destruct (cv_extract_f64 v2) as [fv2|] eqn:E2; [| discriminate].
      destruct (cv_extract_f64 res) as [fvr|] eqn:Er; [| discriminate].
      destruct (FvalBackward.backward_add 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax fv1 fv2 fvr) as [| [l' r']] eqn:Eba; [discriminate |].
      pose proof (FvalBackward.backward_add_wf 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax fv1 fv2 fvr l' r'
                    (cv_extract_f64_wf sc v1 fv1 H1 E1) (cv_extract_f64_wf sc v2 fv2 H2 E2) Eba) as [Hwl Hwr'].
      eapply cv_pair_non_bottom_opt_wf; [| | exact Heq];
        apply cv_narrow_wf; try assumption; apply cv_inject_float64_wf; assumption.
    + destruct (cv_extract_f64 v1) as [fv1|] eqn:E1; [| discriminate].
      destruct (cv_extract_f64 v2) as [fv2|] eqn:E2; [| discriminate].
      destruct (cv_extract_f64 res) as [fvr|] eqn:Er; [| discriminate].
      destruct (FvalBackward.backward_sub 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax fv1 fv2 fvr) as [| [l' r']] eqn:Ebs; [discriminate |].
      pose proof (FvalBackward.backward_sub_wf 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax fv1 fv2 fvr l' r'
                    (cv_extract_f64_wf sc v1 fv1 H1 E1) (cv_extract_f64_wf sc v2 fv2 H2 E2) Ebs) as [Hwl Hwr'].
      eapply cv_pair_non_bottom_opt_wf; [| | exact Heq];
        apply cv_narrow_wf; try assumption; apply cv_inject_float64_wf; assumption.
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float64_left_true_wf | apply cv_backward_comp_float64_left_true_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float64_left_false_wf | apply cv_backward_comp_float64_left_false_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float64_left_true_wf | apply cv_backward_comp_float64_left_true_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float64_left_false_wf | apply cv_backward_comp_float64_left_false_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float64_left_true_wf | apply cv_backward_comp_float64_left_true_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float64_left_false_wf | apply cv_backward_comp_float64_left_false_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float64_left_true_wf | apply cv_backward_comp_float64_left_true_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float64_left_false_wf | apply cv_backward_comp_float64_left_false_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float64_left_true_wf | apply cv_backward_comp_float64_left_true_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float64_left_false_wf | apply cv_backward_comp_float64_left_false_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
    + destruct (negb (cv_contains_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float64_left_true_wf | apply cv_backward_comp_float64_left_true_wf | exact Heq]; assumption |].
      destruct (negb (cv_contains_non_zero res)); [eapply cv_pair_non_bottom_opt_wf; [apply cv_backward_comp_float64_left_false_wf | apply cv_backward_comp_float64_left_false_wf | exact Heq]; assumption | inversion Heq; subst; split; assumption].
Qed.

Lemma z_shiftr_shiftl_exact : forall x n,
  0 <= n -> Z.shiftr (Z.shiftl x n) n = x.
Proof.
  intros x n Hn.
  rewrite Z.shiftl_mul_pow2 by exact Hn.
  rewrite Z.shiftr_div_pow2 by exact Hn.
  rewrite Z.div_mul by (pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) Hn); lia).
  reflexivity.
Qed.

Theorem backward_binop_sound_int : forall sc op ik v1 v2 res z1 z2,
  0 <= sc -> wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc res ->
  1 <= ik.(ik_size) ->
  gamma_cval v1 (CCInt z1) -> gamma_cval v2 (CCInt z2) ->
  (op = BShiftlt -> 0 <= z2 < ik.(ik_size)) ->
  gamma_cval res (CCInt (eval_binop_int op ik z1 z2)) ->
  exists v1' v2',
    backward_binop sc op (CTInt ik) v1 v2 res = Some (v1', v2') /\
    gamma_cval v1' (CCInt z1) /\ gamma_cval v2' (CCInt z2).
Proof.
  intros sc op ik v1 v2 res z1 z2 Hsc H1 H2 Hr Hsz Hg1 Hg2 Hsh Hgres.
  unfold backward_binop.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  destruct (cv_is_bottom res) eqn:Hbr; [exfalso; exact (cv_is_bottom_sound res Hbr _ Hgres) |].
  simpl.
  destruct op; cbn [eval_binop_int] in Hgres; try (exists v1, v2; repeat split; assumption).
  - (* BPlusA *)
    destruct (no_overflow_int ik (cv_add_untyped 1 v1 v2)) eqn:Hno; [| exists v1, v2; repeat split; assumption].
    assert (Hadd_wf : wf_cval sc (cv_add_untyped 1 v1 v2)) by (apply cv_add_untyped_wf; assumption).
    assert (Hadd_g : gamma_cval (cv_add_untyped 1 v1 v2) (CCInt (z1 + z2))).
    { replace (z1 + z2) with (z1 + 1 * z2) by lia. apply (cv_add_untyped_sound_int sc); assumption. }
    rewrite (no_overflow_int_sound sc ik _ (z1 + z2) Hadd_wf Hno Hadd_g) in Hgres.
    apply cv_pair_non_bottom_opt_sound.
    + apply (cv_narrow_sound sc); [exact H1 | apply cv_sub_untyped_pointwise_wf; assumption | exact Hg1 |].
      replace z1 with (Z.quot ((z1 + z2) - z2) 1) by (rewrite Z.quot_1_r; lia).
      apply (cv_sub_untyped_pointwise_sound_int sc); try lia; assumption.
    + apply (cv_narrow_sound sc); [exact H2 | apply cv_sub_untyped_pointwise_wf; assumption | exact Hg2 |].
      replace z2 with (Z.quot ((z1 + z2) - z1) 1) by (rewrite Z.quot_1_r; lia).
      apply (cv_sub_untyped_pointwise_sound_int sc); try lia; assumption.
  - (* BMinusA *)
    destruct (no_overflow_int ik (cv_sub_untyped_pointwise 1 v1 v2)) eqn:Hno; [| exists v1, v2; repeat split; assumption].
    assert (Hsub_wf : wf_cval sc (cv_sub_untyped_pointwise 1 v1 v2)) by (apply cv_sub_untyped_pointwise_wf; assumption).
    assert (Hsub_g : gamma_cval (cv_sub_untyped_pointwise 1 v1 v2) (CCInt (z1 - z2))).
    { replace (z1 - z2) with (Z.quot (z1 - z2) 1) by (rewrite Z.quot_1_r; reflexivity).
      apply (cv_sub_untyped_pointwise_sound_int sc); try lia; assumption. }
    rewrite (no_overflow_int_sound sc ik _ (z1 - z2) Hsub_wf Hno Hsub_g) in Hgres.
    apply cv_pair_non_bottom_opt_sound.
    + apply (cv_narrow_sound sc); [exact H1 | apply cv_add_untyped_wf; assumption | exact Hg1 |].
      replace z1 with ((z1 - z2) + 1 * z2) by lia.
      apply (cv_add_untyped_sound_int sc); assumption.
    + apply (cv_narrow_sound sc); [exact H2 | apply cv_sub_untyped_pointwise_wf; assumption | exact Hg2 |].
      replace z2 with (Z.quot (z1 - (z1 - z2)) 1) by (rewrite Z.quot_1_r; lia).
      apply (cv_sub_untyped_pointwise_sound_int sc); try lia; assumption.
  - (* BMult: overflow-guarded *)
    destruct (no_overflow_int ik (cv_mul v1 v2)) eqn:Hno; [| exists v1, v2; repeat split; assumption].
    assert (Hmul_wf : wf_cval sc (cv_mul v1 v2)) by (apply cv_mul_wf; assumption).
    assert (Hmul_g : gamma_cval (cv_mul v1 v2) (CCInt (z1 * z2))) by (apply (cv_mul_sound_int sc); assumption).
    rewrite (no_overflow_int_sound sc ik _ (z1 * z2) Hmul_wf Hno Hmul_g) in Hgres.
    pose proof (cv_backward_mult_int_left_sound sc v2 res z1 z2 H2 Hr Hg2 Hgres) as Hbm1.
    assert (Hgres_comm : gamma_cval res (CCInt (z2 * z1))) by (rewrite Z.mul_comm; exact Hgres).
    pose proof (cv_backward_mult_int_left_sound sc v1 res z2 z1 H1 Hr Hg1 Hgres_comm) as Hbm2.
    destruct (cv_backward_mult_int_left v2 res) as [| [c1|]] eqn:Em1; [contradiction | |];
    (destruct (cv_backward_mult_int_left v1 res) as [| [c2|]] eqn:Em2; [contradiction | |]);
    apply cv_pair_non_bottom_opt_sound; try assumption;
      apply (cv_narrow_sound sc); try assumption;
      try exact (cv_backward_mult_int_left_wf sc v2 res c1 H2 Hr Em1);
      try exact (cv_backward_mult_int_left_wf sc v1 res c2 H1 Hr Em2).
  - (* BShiftlt: clamped shift count + overflow-guarded inversion *)
    destruct (Z.leb_spec ik.(ik_size) 0); [lia |].
    specialize (Hsh eq_refl).
    assert (Hsr_wf : wf_cval sc (range_cval 0 (ik.(ik_size) - 1))) by (apply range_cval_wf; lia).
    assert (Hg2' : gamma_cval (cv_narrow v2 (range_cval 0 (ik.(ik_size) - 1))) (CCInt z2)).
    { apply (cv_narrow_sound sc); [exact H2 | exact Hsr_wf | exact Hg2 |].
      apply range_cval_gamma_iff; [lia | simpl; lia]. }
    assert (Hw2' : wf_cval sc (cv_narrow v2 (range_cval 0 (ik.(ik_size) - 1))))
      by (apply cv_narrow_wf; assumption).
    destruct (cv_is_bottom (cv_narrow v2 (range_cval 0 (ik.(ik_size) - 1)))) eqn:Hb2';
      [exfalso; exact (cv_is_bottom_sound _ Hb2' _ Hg2') |].
    destruct (no_overflow_int ik (cv_shift_left v1 (cv_narrow v2 (range_cval 0 (ik.(ik_size) - 1))))) eqn:Hno.
    + assert (Hsl_wf : wf_cval sc (cv_shift_left v1 (cv_narrow v2 (range_cval 0 (ik.(ik_size) - 1)))))
        by (apply cv_shift_left_wf; assumption).
      assert (Hsl_g : gamma_cval (cv_shift_left v1 (cv_narrow v2 (range_cval 0 (ik.(ik_size) - 1)))) (CCInt (Z.shiftl z1 z2)))
        by (apply (cv_shift_left_sound_int sc); [exact H1 | exact Hw2' | exact Hg1 | exact Hg2' | lia]).
      rewrite (no_overflow_int_sound sc ik _ (Z.shiftl z1 z2) Hsl_wf Hno Hsl_g) in Hgres.
      apply cv_pair_non_bottom_opt_sound; [| exact Hg2'].
      apply (cv_narrow_sound sc); [exact H1 | apply cv_shift_right_wf; assumption | exact Hg1 |].
      rewrite <- (z_shiftr_shiftl_exact z1 z2 ltac:(lia)).
      apply (cv_shift_right_sound_int sc); [exact Hr | exact Hw2' | exact Hgres | exact Hg2' | lia].
    + exists v1, (cv_narrow v2 (range_cval 0 (ik.(ik_size) - 1))). repeat split; assumption.
  - (* BLt *)
    destruct (cv_contains_zero res) eqn:Hcz; simpl.
    + destruct (cv_contains_non_zero res) eqn:Hcnz; simpl; [exists v1, v2; repeat split; assumption |].
      assert (Hrel : ~ eval_crel CLt z1 z2).
      { intro Hc. rewrite (proj2 (eval_crel_bool_spec CLt z1 z2) Hc) in Hgres.
        pose proof (cv_contains_non_zero_sound_int sc res 1 Hr Hgres ltac:(lia)). congruence. }
      apply cv_pair_non_bottom_opt_sound;
        [eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia
        | eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia].
    + assert (Hrel : eval_crel CLt z1 z2).
      { apply eval_crel_bool_spec. destruct (eval_crel_bool CLt z1 z2); [reflexivity |].
        pose proof (cv_contains_zero_sound_int sc res Hr Hgres). congruence. }
      apply cv_pair_non_bottom_opt_sound;
        [eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia
        | eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia].
  - (* BGt *)
    destruct (cv_contains_zero res) eqn:Hcz; simpl.
    + destruct (cv_contains_non_zero res) eqn:Hcnz; simpl; [exists v1, v2; repeat split; assumption |].
      assert (Hrel : ~ eval_crel CGt z1 z2).
      { intro Hc. rewrite (proj2 (eval_crel_bool_spec CGt z1 z2) Hc) in Hgres.
        pose proof (cv_contains_non_zero_sound_int sc res 1 Hr Hgres ltac:(lia)). congruence. }
      apply cv_pair_non_bottom_opt_sound;
        [eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia
        | eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia].
    + assert (Hrel : eval_crel CGt z1 z2).
      { apply eval_crel_bool_spec. destruct (eval_crel_bool CGt z1 z2); [reflexivity |].
        pose proof (cv_contains_zero_sound_int sc res Hr Hgres). congruence. }
      apply cv_pair_non_bottom_opt_sound;
        [eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia
        | eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia].
  - (* BLe *)
    destruct (cv_contains_zero res) eqn:Hcz; simpl.
    + destruct (cv_contains_non_zero res) eqn:Hcnz; simpl; [exists v1, v2; repeat split; assumption |].
      assert (Hrel : ~ eval_crel CLe z1 z2).
      { intro Hc. rewrite (proj2 (eval_crel_bool_spec CLe z1 z2) Hc) in Hgres.
        pose proof (cv_contains_non_zero_sound_int sc res 1 Hr Hgres ltac:(lia)). congruence. }
      apply cv_pair_non_bottom_opt_sound;
        [eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia
        | eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia].
    + assert (Hrel : eval_crel CLe z1 z2).
      { apply eval_crel_bool_spec. destruct (eval_crel_bool CLe z1 z2); [reflexivity |].
        pose proof (cv_contains_zero_sound_int sc res Hr Hgres). congruence. }
      apply cv_pair_non_bottom_opt_sound;
        [eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia
        | eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia].
  - (* BGe *)
    destruct (cv_contains_zero res) eqn:Hcz; simpl.
    + destruct (cv_contains_non_zero res) eqn:Hcnz; simpl; [exists v1, v2; repeat split; assumption |].
      assert (Hrel : ~ eval_crel CGe z1 z2).
      { intro Hc. rewrite (proj2 (eval_crel_bool_spec CGe z1 z2) Hc) in Hgres.
        pose proof (cv_contains_non_zero_sound_int sc res 1 Hr Hgres ltac:(lia)). congruence. }
      apply cv_pair_non_bottom_opt_sound;
        [eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia
        | eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia].
    + assert (Hrel : eval_crel CGe z1 z2).
      { apply eval_crel_bool_spec. destruct (eval_crel_bool CGe z1 z2); [reflexivity |].
        pose proof (cv_contains_zero_sound_int sc res Hr Hgres). congruence. }
      apply cv_pair_non_bottom_opt_sound;
        [eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia
        | eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia].
  - (* BEq *)
    destruct (cv_contains_zero res) eqn:Hcz; simpl.
    + destruct (cv_contains_non_zero res) eqn:Hcnz; simpl; [exists v1, v2; repeat split; assumption |].
      assert (Hrel : ~ eval_crel CEq z1 z2).
      { intro Hc. rewrite (proj2 (eval_crel_bool_spec CEq z1 z2) Hc) in Hgres.
        pose proof (cv_contains_non_zero_sound_int sc res 1 Hr Hgres ltac:(lia)). congruence. }
      apply cv_pair_non_bottom_opt_sound;
        [eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia
        | eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia].
    + assert (Hrel : eval_crel CEq z1 z2).
      { apply eval_crel_bool_spec. destruct (eval_crel_bool CEq z1 z2); [reflexivity |].
        pose proof (cv_contains_zero_sound_int sc res Hr Hgres). congruence. }
      apply cv_pair_non_bottom_opt_sound;
        [eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia
        | eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia].
  - (* BNe *)
    destruct (cv_contains_zero res) eqn:Hcz; simpl.
    + destruct (cv_contains_non_zero res) eqn:Hcnz; simpl; [exists v1, v2; repeat split; assumption |].
      assert (Hrel : ~ eval_crel CNe z1 z2).
      { intro Hc. rewrite (proj2 (eval_crel_bool_spec CNe z1 z2) Hc) in Hgres.
        pose proof (cv_contains_non_zero_sound_int sc res 1 Hr Hgres ltac:(lia)). congruence. }
      apply cv_pair_non_bottom_opt_sound;
        [eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia
        | eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia].
    + assert (Hrel : eval_crel CNe z1 z2).
      { apply eval_crel_bool_spec. destruct (eval_crel_bool CNe z1 z2); [reflexivity |].
        pose proof (cv_contains_zero_sound_int sc res Hr Hgres). congruence. }
      apply cv_pair_non_bottom_opt_sound;
        [eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia
        | eapply (cv_backward_comp_int_left_sound sc); try eassumption; unfold eval_crel, IvalSpec.eval_rel in *; simpl in *; lia].
Qed.

Theorem backward_binop_sound_add_f32 : forall sc v1 v2 res f1 f2,
  wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc res ->
  gamma_cval v1 (CCFloat32 f1) -> gamma_cval v2 (CCFloat32 f2) ->
  gamma_cval res (CCFloat32 (flt_add 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax mode_NE f1 f2)) ->
  exists v1' v2',
    backward_binop sc BPlusA (CTFloat Single) v1 v2 res = Some (v1', v2') /\
    gamma_cval v1' (CCFloat32 f1) /\ gamma_cval v2' (CCFloat32 f2).
Proof.
  intros sc v1 v2 res f1 f2 H1 H2 Hr Hg1 Hg2 Hgr. unfold backward_binop.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  destruct (cv_is_bottom res) eqn:Hbr; [exfalso; exact (cv_is_bottom_sound res Hbr _ Hgr) |].
  simpl.
  destruct (cv_extract_f32_sound sc v1 f1 H1 Hg1) as [fv1 [E1 Hfv1]].
  destruct (cv_extract_f32_sound sc v2 f2 H2 Hg2) as [fv2 [E2 Hfv2]].
  destruct (cv_extract_f32_sound sc res _ Hr Hgr) as [fvr [Er Hfvr]].
  rewrite E1, E2, Er.
  assert (Hw1 : FvalSpec.wf fv1) by exact (cv_extract_f32_wf sc v1 fv1 H1 E1).
  assert (Hw2 : FvalSpec.wf fv2) by exact (cv_extract_f32_wf sc v2 fv2 H2 E2).
  assert (Hwr : FvalSpec.wf fvr) by (eapply cv_extract_f32_wf; eauto).
  destruct (FvalBackward.backward_add_sound 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax
              fv1 fv2 fvr f1 f2 Hw1 Hw2 Hwr Hfv1 Hfv2 Hfvr) as [l' [r' [Eba [Hl' Hr']]]].
  rewrite Eba.
  pose proof (FvalBackward.backward_add_wf 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax
                fv1 fv2 fvr l' r' Hw1 Hw2 Eba) as [Hwl' Hwr'].
  apply cv_pair_non_bottom_opt_sound;
    apply (cv_narrow_sound sc); try assumption; try (apply cv_inject_float32_wf; assumption);
    apply cv_inject_float32_sound; assumption.
Qed.

Theorem backward_binop_sound_sub_f32 : forall sc v1 v2 res f1 f2,
  wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc res ->
  gamma_cval v1 (CCFloat32 f1) -> gamma_cval v2 (CCFloat32 f2) ->
  gamma_cval res (CCFloat32 (flt_sub 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax mode_NE f1 f2)) ->
  exists v1' v2',
    backward_binop sc BMinusA (CTFloat Single) v1 v2 res = Some (v1', v2') /\
    gamma_cval v1' (CCFloat32 f1) /\ gamma_cval v2' (CCFloat32 f2).
Proof.
  intros sc v1 v2 res f1 f2 H1 H2 Hr Hg1 Hg2 Hgr. unfold backward_binop.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  destruct (cv_is_bottom res) eqn:Hbr; [exfalso; exact (cv_is_bottom_sound res Hbr _ Hgr) |].
  simpl.
  destruct (cv_extract_f32_sound sc v1 f1 H1 Hg1) as [fv1 [E1 Hfv1]].
  destruct (cv_extract_f32_sound sc v2 f2 H2 Hg2) as [fv2 [E2 Hfv2]].
  destruct (cv_extract_f32_sound sc res _ Hr Hgr) as [fvr [Er Hfvr]].
  rewrite E1, E2, Er.
  assert (Hw1 : FvalSpec.wf fv1) by exact (cv_extract_f32_wf sc v1 fv1 H1 E1).
  assert (Hw2 : FvalSpec.wf fv2) by exact (cv_extract_f32_wf sc v2 fv2 H2 E2).
  assert (Hwr : FvalSpec.wf fvr) by (eapply cv_extract_f32_wf; eauto).
  destruct (FvalBackward.backward_sub_sound 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax
              fv1 fv2 fvr f1 f2 Hw1 Hw2 Hwr Hfv1 Hfv2 Hfvr) as [l' [r' [Ebs [Hl' Hr']]]].
  rewrite Ebs.
  pose proof (FvalBackward.backward_sub_wf 24 128 CvalLattice.f32_prec_gt_1 CvalLattice.f32_prec_lt_emax
                fv1 fv2 fvr l' r' Hw1 Hw2 Ebs) as [Hwl' Hwr'].
  apply cv_pair_non_bottom_opt_sound;
    apply (cv_narrow_sound sc); try assumption; try (apply cv_inject_float32_wf; assumption);
    apply cv_inject_float32_sound; assumption.
Qed.

Theorem backward_binop_sound_add_f64 : forall sc v1 v2 res f1 f2,
  wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc res ->
  gamma_cval v1 (CCFloat64 f1) -> gamma_cval v2 (CCFloat64 f2) ->
  gamma_cval res (CCFloat64 (flt_add 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax mode_NE f1 f2)) ->
  exists v1' v2',
    backward_binop sc BPlusA (CTFloat Double) v1 v2 res = Some (v1', v2') /\
    gamma_cval v1' (CCFloat64 f1) /\ gamma_cval v2' (CCFloat64 f2).
Proof.
  intros sc v1 v2 res f1 f2 H1 H2 Hr Hg1 Hg2 Hgr. unfold backward_binop.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  destruct (cv_is_bottom res) eqn:Hbr; [exfalso; exact (cv_is_bottom_sound res Hbr _ Hgr) |].
  simpl.
  destruct (cv_extract_f64_sound sc v1 f1 H1 Hg1) as [fv1 [E1 Hfv1]].
  destruct (cv_extract_f64_sound sc v2 f2 H2 Hg2) as [fv2 [E2 Hfv2]].
  destruct (cv_extract_f64_sound sc res _ Hr Hgr) as [fvr [Er Hfvr]].
  rewrite E1, E2, Er.
  assert (Hw1 : FvalSpec.wf fv1) by exact (cv_extract_f64_wf sc v1 fv1 H1 E1).
  assert (Hw2 : FvalSpec.wf fv2) by exact (cv_extract_f64_wf sc v2 fv2 H2 E2).
  assert (Hwr : FvalSpec.wf fvr) by (eapply cv_extract_f64_wf; eauto).
  destruct (FvalBackward.backward_add_sound 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax
              fv1 fv2 fvr f1 f2 Hw1 Hw2 Hwr Hfv1 Hfv2 Hfvr) as [l' [r' [Eba [Hl' Hr']]]].
  rewrite Eba.
  pose proof (FvalBackward.backward_add_wf 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax
                fv1 fv2 fvr l' r' Hw1 Hw2 Eba) as [Hwl' Hwr'].
  apply cv_pair_non_bottom_opt_sound;
    apply (cv_narrow_sound sc); try assumption; try (apply cv_inject_float64_wf; assumption);
    apply cv_inject_float64_sound; assumption.
Qed.

Theorem backward_binop_sound_sub_f64 : forall sc v1 v2 res f1 f2,
  wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc res ->
  gamma_cval v1 (CCFloat64 f1) -> gamma_cval v2 (CCFloat64 f2) ->
  gamma_cval res (CCFloat64 (flt_sub 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax mode_NE f1 f2)) ->
  exists v1' v2',
    backward_binop sc BMinusA (CTFloat Double) v1 v2 res = Some (v1', v2') /\
    gamma_cval v1' (CCFloat64 f1) /\ gamma_cval v2' (CCFloat64 f2).
Proof.
  intros sc v1 v2 res f1 f2 H1 H2 Hr Hg1 Hg2 Hgr. unfold backward_binop.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  destruct (cv_is_bottom res) eqn:Hbr; [exfalso; exact (cv_is_bottom_sound res Hbr _ Hgr) |].
  simpl.
  destruct (cv_extract_f64_sound sc v1 f1 H1 Hg1) as [fv1 [E1 Hfv1]].
  destruct (cv_extract_f64_sound sc v2 f2 H2 Hg2) as [fv2 [E2 Hfv2]].
  destruct (cv_extract_f64_sound sc res _ Hr Hgr) as [fvr [Er Hfvr]].
  rewrite E1, E2, Er.
  assert (Hw1 : FvalSpec.wf fv1) by exact (cv_extract_f64_wf sc v1 fv1 H1 E1).
  assert (Hw2 : FvalSpec.wf fv2) by exact (cv_extract_f64_wf sc v2 fv2 H2 E2).
  assert (Hwr : FvalSpec.wf fvr) by (eapply cv_extract_f64_wf; eauto).
  destruct (FvalBackward.backward_sub_sound 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax
              fv1 fv2 fvr f1 f2 Hw1 Hw2 Hwr Hfv1 Hfv2 Hfvr) as [l' [r' [Ebs [Hl' Hr']]]].
  rewrite Ebs.
  pose proof (FvalBackward.backward_sub_wf 53 1024 CvalLattice.f64_prec_gt_1 CvalLattice.f64_prec_lt_emax
                fv1 fv2 fvr l' r' Hw1 Hw2 Ebs) as [Hwl' Hwr'].
  apply cv_pair_non_bottom_opt_sound;
    apply (cv_narrow_sound sc); try assumption; try (apply cv_inject_float64_wf; assumption);
    apply cv_inject_float64_sound; assumption.
Qed.

Theorem backward_binop_sound_comp_f32 : forall sc r op v1 v2 res f1 f2,
  binop_to_crel op = Some r ->
  wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc res ->
  gamma_cval v1 (CCFloat32 f1) -> gamma_cval v2 (CCFloat32 f2) ->
  gamma_cval res (CCInt (if flt_rel_eval 24 128 (crel_to_fval r) f1 f2 then 1 else 0)) ->
  exists v1' v2',
    backward_binop sc op (CTFloat Single) v1 v2 res = Some (v1', v2') /\
    gamma_cval v1' (CCFloat32 f1) /\ gamma_cval v2' (CCFloat32 f2).
Proof.
  intros sc r op v1 v2 res f1 f2 Hop H1 H2 Hr Hg1 Hg2 Hgr. unfold backward_binop.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  destruct (cv_is_bottom res) eqn:Hbr; [exfalso; exact (cv_is_bottom_sound res Hbr _ Hgr) |].
  simpl.
  destruct op; simpl in Hop; try discriminate; inversion Hop; clear Hop;
  (destruct (cv_contains_zero res) eqn:Hcz; simpl;
   [ destruct (cv_contains_non_zero res) eqn:Hcnz; simpl;
     [exists v1, v2; repeat split; assumption
     | assert (Hrel : flt_rel_eval 24 128 (crel_to_fval r) f1 f2 = false)
         by (destruct (flt_rel_eval 24 128 (crel_to_fval r) f1 f2); [pose proof (cv_contains_non_zero_sound_int sc res 1 Hr Hgr ltac:(lia)); congruence | reflexivity]);
       assert (Hrel_s : flt_rel_eval 24 128 (crel_to_fval (crel_swap r)) f2 f1 = false)
         by (rewrite flt_rel_eval_swap by (apply CvalLattice.f32_prec_gt_1 || apply CvalLattice.f32_prec_lt_emax); exact Hrel);
       subst r; apply cv_pair_non_bottom_opt_sound;
         [eapply (cv_backward_comp_float32_left_false_sound sc); eassumption
         | eapply (cv_backward_comp_float32_left_false_sound sc); try eassumption; exact Hrel_s]]
   | assert (Hrel : flt_rel_eval 24 128 (crel_to_fval r) f1 f2 = true)
       by (destruct (flt_rel_eval 24 128 (crel_to_fval r) f1 f2); [reflexivity | pose proof (cv_contains_zero_sound_int sc res Hr Hgr); congruence]);
     assert (Hrel_s : flt_rel_eval 24 128 (crel_to_fval (crel_swap r)) f2 f1 = true)
       by (rewrite flt_rel_eval_swap by (apply CvalLattice.f32_prec_gt_1 || apply CvalLattice.f32_prec_lt_emax); exact Hrel);
     subst r; apply cv_pair_non_bottom_opt_sound;
       [eapply (cv_backward_comp_float32_left_true_sound sc); eassumption
       | eapply (cv_backward_comp_float32_left_true_sound sc); try eassumption; exact Hrel_s]]).
Qed.

Theorem backward_binop_sound_comp_f64 : forall sc r op v1 v2 res f1 f2,
  binop_to_crel op = Some r ->
  wf_cval sc v1 -> wf_cval sc v2 -> wf_cval sc res ->
  gamma_cval v1 (CCFloat64 f1) -> gamma_cval v2 (CCFloat64 f2) ->
  gamma_cval res (CCInt (if flt_rel_eval 53 1024 (crel_to_fval r) f1 f2 then 1 else 0)) ->
  exists v1' v2',
    backward_binop sc op (CTFloat Double) v1 v2 res = Some (v1', v2') /\
    gamma_cval v1' (CCFloat64 f1) /\ gamma_cval v2' (CCFloat64 f2).
Proof.
  intros sc r op v1 v2 res f1 f2 Hop H1 H2 Hr Hg1 Hg2 Hgr. unfold backward_binop.
  destruct (cv_is_bottom v1) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v1 Hb1 _ Hg1) |].
  destruct (cv_is_bottom v2) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound v2 Hb2 _ Hg2) |].
  destruct (cv_is_bottom res) eqn:Hbr; [exfalso; exact (cv_is_bottom_sound res Hbr _ Hgr) |].
  simpl.
  destruct op; simpl in Hop; try discriminate; inversion Hop; clear Hop;
  (destruct (cv_contains_zero res) eqn:Hcz; simpl;
   [ destruct (cv_contains_non_zero res) eqn:Hcnz; simpl;
     [exists v1, v2; repeat split; assumption
     | assert (Hrel : flt_rel_eval 53 1024 (crel_to_fval r) f1 f2 = false)
         by (destruct (flt_rel_eval 53 1024 (crel_to_fval r) f1 f2); [pose proof (cv_contains_non_zero_sound_int sc res 1 Hr Hgr ltac:(lia)); congruence | reflexivity]);
       assert (Hrel_s : flt_rel_eval 53 1024 (crel_to_fval (crel_swap r)) f2 f1 = false)
         by (rewrite flt_rel_eval_swap by (apply CvalLattice.f64_prec_gt_1 || apply CvalLattice.f64_prec_lt_emax); exact Hrel);
       subst r; apply cv_pair_non_bottom_opt_sound;
         [eapply (cv_backward_comp_float64_left_false_sound sc); eassumption
         | eapply (cv_backward_comp_float64_left_false_sound sc); try eassumption; exact Hrel_s]]
   | assert (Hrel : flt_rel_eval 53 1024 (crel_to_fval r) f1 f2 = true)
       by (destruct (flt_rel_eval 53 1024 (crel_to_fval r) f1 f2); [reflexivity | pose proof (cv_contains_zero_sound_int sc res Hr Hgr); congruence]);
     assert (Hrel_s : flt_rel_eval 53 1024 (crel_to_fval (crel_swap r)) f2 f1 = true)
       by (rewrite flt_rel_eval_swap by (apply CvalLattice.f64_prec_gt_1 || apply CvalLattice.f64_prec_lt_emax); exact Hrel);
     subst r; apply cv_pair_non_bottom_opt_sound;
       [eapply (cv_backward_comp_float64_left_true_sound sc); eassumption
       | eapply (cv_backward_comp_float64_left_true_sound sc); try eassumption; exact Hrel_s]]).
Qed.

(** 4.3. [backward_cast] (uses [iv_cast_float_to_int_inverse] and [iv_cast_int_to_float_inverse]!) *)

Definition backward_cast (sc : Z) (src dst : ctype) (v res : cval) : option cval :=
  if cv_is_bottom v || cv_is_bottom res then None
  else
    match src, dst with
    | CTFloat p, CTInt ik =>
        let res_b := if Z.ltb 0 ik.(ik_size) then cv_narrow res (ik_bounds_cval ik) else res in
        match res_b with
        | CVTop _ _ => Some v
        | CVMap m =>
            match map_lookup base_null m with
            | None => None
            | Some iv_res =>
                match iv_cast_float_to_int_inverse p iv_res with
                | None => None
                | Some iv_pre => cv_non_bottom_opt (cv_narrow v (cv_inject_ival iv_pre))
                end
            end
        end
    | CTInt _, CTFloat p =>
        match res with
        | CVTop _ _ => Some v
        | CVMap m =>
            match map_lookup base_null m with
            | None => None
            | Some iv_res =>
                match iv_cast_int_to_float_inverse sc p iv_res with
                | None => None
                | Some iv_pre => cv_non_bottom_opt (cv_narrow v (cv_inject_ival iv_pre))
                end
            end
        end
    | CTFloat Single, CTFloat Double =>
        match cv_extract_f64 res with
        | None => None
        | Some fv_res =>
            match FvalCast.backward_cast_s2d fv_res with
            | FvalSpec.Bottom => None
            | FvalSpec.Value fv_pre => cv_non_bottom_opt (cv_narrow v (cv_inject_float32 fv_pre))
            end
        end
    | CTFloat Double, CTFloat Single =>
        match cv_extract_f32 res with
        | None => None
        | Some fv_res =>
            match FvalCast.backward_cast_d2s fv_res with
            | FvalSpec.Bottom => None
            | FvalSpec.Value fv_pre => cv_non_bottom_opt (cv_narrow v (cv_inject_float64 fv_pre))
            end
        end
    | CTFloat Single, CTFloat Single | CTFloat Double, CTFloat Double =>
        cv_non_bottom_opt (cv_narrow v res)
    | CTInt _, CTInt ik2 =>
        if no_overflow_int ik2 v then cv_non_bottom_opt (cv_narrow v res)
        else Some v
    | _, _ => Some v
    end.

Theorem backward_cast_wf : forall sc src dst v res v',
  0 <= sc -> wf_cval sc v -> wf_cval sc res ->
  backward_cast sc src dst v res = Some v' ->
  wf_cval sc v'.
Proof.
  intros sc src dst v res v' Hsc Hwv Hwr Heq. unfold backward_cast in Heq.
  destruct (cv_is_bottom v || cv_is_bottom res); [discriminate |].
  destruct src as [ik1 | [] | ps1], dst as [ik2 | [] | ps2];
    try (inversion Heq; subst; exact Hwv).
  - (* CTInt -> CTInt *)
    destruct (no_overflow_int ik2 v); [| inversion Heq; subst; exact Hwv].
    eapply cv_non_bottom_opt_wf; [| exact Heq]. apply cv_narrow_wf; assumption.
  - (* CTInt -> CTFloat Single *)
    destruct res as [bs org | m]; [inversion Heq; subst; exact Hwv |].
    destruct (map_lookup base_null m) as [iv_res|]; [| discriminate].
    destruct (iv_cast_int_to_float_inverse sc Single iv_res) as [iv_pre|] eqn:Einv; [| discriminate].
    eapply cv_non_bottom_opt_wf; [| exact Heq].
    apply cv_narrow_wf; [exact Hsc | exact Hwv |].
    apply cv_inject_ival_wf; eapply iv_cast_int_to_float_inverse_wf; [exact Hsc | exact Einv].
  - (* CTInt -> CTFloat Double *)
    destruct res as [bs org | m]; [inversion Heq; subst; exact Hwv |].
    destruct (map_lookup base_null m) as [iv_res|]; [| discriminate].
    destruct (iv_cast_int_to_float_inverse sc Double iv_res) as [iv_pre|] eqn:Einv; [| discriminate].
    eapply cv_non_bottom_opt_wf; [| exact Heq].
    apply cv_narrow_wf; [exact Hsc | exact Hwv |].
    apply cv_inject_ival_wf; eapply iv_cast_int_to_float_inverse_wf; [exact Hsc | exact Einv].
  - (* CTFloat Single -> CTInt *)
    set (res_b := if 0 <? ik2.(ik_size) then cv_narrow res (ik_bounds_cval ik2) else res) in *.
    destruct res_b as [bs org | m]; [inversion Heq; subst; exact Hwv |].
    destruct (map_lookup base_null m) as [iv_res|]; [| discriminate].
    destruct (iv_cast_float_to_int_inverse Single iv_res) as [iv_pre|] eqn:Einv; [| discriminate].
    eapply cv_non_bottom_opt_wf; [| exact Heq].
    apply cv_narrow_wf; [exact Hsc | exact Hwv |].
    apply cv_inject_ival_wf; eapply iv_cast_float_to_int_inverse_wf; exact Einv.
  - (* CTFloat Single -> CTFloat Single *)
    eapply cv_non_bottom_opt_wf; [| exact Heq]. apply cv_narrow_wf; assumption.
  - (* CTFloat Single -> CTFloat Double *)
    destruct (cv_extract_f64 res) as [fv_res|] eqn:Ef; [| discriminate].
    destruct (FvalCast.backward_cast_s2d fv_res) as [| fv_pre] eqn:Ebc; [discriminate |].
    eapply cv_non_bottom_opt_wf; [| exact Heq].
    apply cv_narrow_wf; [exact Hsc | exact Hwv |].
    apply cv_inject_float32_wf; eapply FvalCast.backward_cast_s2d_wf; [exact (cv_extract_f64_wf sc res fv_res Hwr Ef) | exact Ebc].
  - (* CTFloat Double -> CTInt *)
    set (res_b := if 0 <? ik2.(ik_size) then cv_narrow res (ik_bounds_cval ik2) else res) in *.
    destruct res_b as [bs org | m]; [inversion Heq; subst; exact Hwv |].
    destruct (map_lookup base_null m) as [iv_res|]; [| discriminate].
    destruct (iv_cast_float_to_int_inverse Double iv_res) as [iv_pre|] eqn:Einv; [| discriminate].
    eapply cv_non_bottom_opt_wf; [| exact Heq].
    apply cv_narrow_wf; [exact Hsc | exact Hwv |].
    apply cv_inject_ival_wf; eapply iv_cast_float_to_int_inverse_wf; exact Einv.
  - (* CTFloat Double -> CTFloat Single *)
    destruct (cv_extract_f32 res) as [fv_res|] eqn:Ef; [| discriminate].
    destruct (FvalCast.backward_cast_d2s fv_res) as [| fv_pre] eqn:Ebc; [discriminate |].
    eapply cv_non_bottom_opt_wf; [| exact Heq].
    apply cv_narrow_wf; [exact Hsc | exact Hwv |].
    apply cv_inject_float64_wf; eapply FvalCast.backward_cast_d2s_wf; [exact (cv_extract_f32_wf sc res fv_res Hwr Ef) | exact Ebc].
  - (* CTFloat Double -> CTFloat Double *)
    eapply cv_non_bottom_opt_wf; [| exact Heq]. apply cv_narrow_wf; assumption.
Qed.

Theorem backward_cast_sound_int_to_int : forall sc ik1 ik2 v res z,
  wf_cval sc v -> wf_cval sc res ->
  gamma_cval v (CCInt z) ->
  gamma_cval res (CCInt (IvalSpec.z_cast ik2.(ik_size) ik2.(ik_signed) z)) ->
  exists v', backward_cast sc (CTInt ik1) (CTInt ik2) v res = Some v' /\ gamma_cval v' (CCInt z).
Proof.
  intros sc ik1 ik2 v res z Hwv Hwr Hgv Hgr. unfold backward_cast.
  destruct (cv_is_bottom v) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v Hb1 _ Hgv) |].
  destruct (cv_is_bottom res) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound res Hb2 _ Hgr) |].
  simpl.
  destruct (no_overflow_int ik2 v) eqn:Hno; [| exists v; split; [reflexivity | exact Hgv]].
  rewrite (no_overflow_int_sound sc ik2 v z Hwv Hno Hgv) in Hgr.
  apply cv_non_bottom_opt_sound. apply (cv_narrow_sound sc); assumption.
Qed.

Theorem backward_cast_sound_f32_to_int : forall sc ik v res f z,
  0 <= sc -> 0 < ik.(ik_size) ->
  wf_cval sc v -> wf_cval sc res ->
  gamma_cval v (CCFloat32 f) ->
  flt_trunc_to_Z 24 128 f = Some z ->
  FvalCast.min_int ik.(ik_signed) ik.(ik_size) <= z <= FvalCast.max_int ik.(ik_signed) ik.(ik_size) ->
  gamma_cval res (CCInt z) ->
  exists v', backward_cast sc (CTFloat Single) (CTInt ik) v res = Some v' /\ gamma_cval v' (CCFloat32 f).
Proof.
  intros sc ik v res f z Hsc Hsz Hwv Hwr Hgv Htz Hbd Hgr. unfold backward_cast.
  destruct (cv_is_bottom v) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v Hb1 _ Hgv) |].
  destruct (cv_is_bottom res) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound res Hb2 _ Hgr) |].
  simpl. rewrite (proj2 (Z.ltb_lt 0 ik.(ik_size)) Hsz).
  assert (Hrb_wf : wf_cval sc (cv_narrow res (ik_bounds_cval ik)))
    by (apply cv_narrow_wf; [exact Hsc | exact Hwr | apply ik_bounds_cval_wf]).
  assert (Hrb_g : gamma_cval (cv_narrow res (ik_bounds_cval ik)) (CCInt z)).
  { apply (cv_narrow_sound sc); [exact Hwr | apply ik_bounds_cval_wf | exact Hgr |].
    apply ik_bounds_cval_sound_int; [lia | exact Hbd]. }
  destruct (cv_narrow res (ik_bounds_cval ik)) as [bs org | m]; [exists v; split; [reflexivity | exact Hgv] |].
  destruct Hrb_wf as [Hsort Hfor]. cbn [gamma_cval] in Hrb_g.
  destruct (map_lookup base_null m) as [iv_res|] eqn:Hlk; [| contradiction].
  assert (Hiv_wf : wf_ival sc iv_res).
  { apply map_lookup_In in Hlk; [| exact Hsort].
    rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))). }
  destruct (iv_cast_float_to_int_inverse_sound_f32 sc iv_res f z Hiv_wf Htz Hrb_g) as [iv_pre [Einv Hgpre]].
  rewrite Einv.
  apply cv_non_bottom_opt_sound.
  apply (cv_narrow_sound sc);
    [exact Hwv | apply cv_inject_ival_wf; eapply iv_cast_float_to_int_inverse_wf; exact Einv | exact Hgv |].
  rewrite cv_inject_ival_sound_f32. exact Hgpre.
Qed.

Theorem backward_cast_sound_f64_to_int : forall sc ik v res f z,
  0 <= sc -> 0 < ik.(ik_size) ->
  wf_cval sc v -> wf_cval sc res ->
  gamma_cval v (CCFloat64 f) ->
  flt_trunc_to_Z 53 1024 f = Some z ->
  FvalCast.min_int ik.(ik_signed) ik.(ik_size) <= z <= FvalCast.max_int ik.(ik_signed) ik.(ik_size) ->
  gamma_cval res (CCInt z) ->
  exists v', backward_cast sc (CTFloat Double) (CTInt ik) v res = Some v' /\ gamma_cval v' (CCFloat64 f).
Proof.
  intros sc ik v res f z Hsc Hsz Hwv Hwr Hgv Htz Hbd Hgr. unfold backward_cast.
  destruct (cv_is_bottom v) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v Hb1 _ Hgv) |].
  destruct (cv_is_bottom res) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound res Hb2 _ Hgr) |].
  simpl. rewrite (proj2 (Z.ltb_lt 0 ik.(ik_size)) Hsz).
  assert (Hrb_wf : wf_cval sc (cv_narrow res (ik_bounds_cval ik)))
    by (apply cv_narrow_wf; [exact Hsc | exact Hwr | apply ik_bounds_cval_wf]).
  assert (Hrb_g : gamma_cval (cv_narrow res (ik_bounds_cval ik)) (CCInt z)).
  { apply (cv_narrow_sound sc); [exact Hwr | apply ik_bounds_cval_wf | exact Hgr |].
    apply ik_bounds_cval_sound_int; [lia | exact Hbd]. }
  destruct (cv_narrow res (ik_bounds_cval ik)) as [bs org | m]; [exists v; split; [reflexivity | exact Hgv] |].
  destruct Hrb_wf as [Hsort Hfor]. cbn [gamma_cval] in Hrb_g.
  destruct (map_lookup base_null m) as [iv_res|] eqn:Hlk; [| contradiction].
  assert (Hiv_wf : wf_ival sc iv_res).
  { apply map_lookup_In in Hlk; [| exact Hsort].
    rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))). }
  destruct (iv_cast_float_to_int_inverse_sound_f64 sc iv_res f z Hiv_wf Htz Hrb_g) as [iv_pre [Einv Hgpre]].
  rewrite Einv.
  apply cv_non_bottom_opt_sound.
  apply (cv_narrow_sound sc);
    [exact Hwv | apply cv_inject_ival_wf; eapply iv_cast_float_to_int_inverse_wf; exact Einv | exact Hgv |].
  rewrite cv_inject_ival_sound_f64. exact Hgpre.
Qed.

Theorem backward_cast_sound_int_to_f32 : forall sc ik v res z,
  0 <= sc -> wf_cval sc v -> wf_cval sc res ->
  gamma_cval v (CCInt z) ->
  gamma_cval res (CCFloat32 (flt_of_Z 24 128 IvalUnified.f32_prec_gt_1 IvalUnified.f32_prec_lt_emax mode_NE z)) ->
  exists v', backward_cast sc (CTInt ik) (CTFloat Single) v res = Some v' /\ gamma_cval v' (CCInt z).
Proof.
  intros sc ik v res z Hsc Hwv Hwr Hgv Hgr. unfold backward_cast.
  destruct (cv_is_bottom v) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v Hb1 _ Hgv) |].
  destruct (cv_is_bottom res) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound res Hb2 _ Hgr) |].
  cbn [orb].
  destruct res as [bs org | m]; [exists v; split; [reflexivity | exact Hgv] |].
  destruct Hwr as [Hsort Hfor]. cbn [gamma_cval] in Hgr.
  destruct (map_lookup base_null m) as [iv_res|] eqn:Hlk; [| contradiction].
  assert (Hiv_wf : wf_ival sc iv_res).
  { apply map_lookup_In in Hlk; [| exact Hsort].
    rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))). }
  destruct (iv_cast_int_to_float_inverse_sound_f32 sc iv_res z Hiv_wf Hgr) as [iv_pre [Einv Hgpre]].
  rewrite Einv.
  apply cv_non_bottom_opt_sound.
  apply (cv_narrow_sound sc);
    [exact Hwv | apply cv_inject_ival_wf; eapply iv_cast_int_to_float_inverse_wf; [exact Hsc | exact Einv] | exact Hgv |].
  rewrite cv_inject_ival_sound_int. exact Hgpre.
Qed.

Theorem backward_cast_sound_int_to_f64 : forall sc ik v res z,
  0 <= sc -> wf_cval sc v -> wf_cval sc res ->
  gamma_cval v (CCInt z) ->
  gamma_cval res (CCFloat64 (flt_of_Z 53 1024 IvalUnified.f64_prec_gt_1 IvalUnified.f64_prec_lt_emax mode_NE z)) ->
  exists v', backward_cast sc (CTInt ik) (CTFloat Double) v res = Some v' /\ gamma_cval v' (CCInt z).
Proof.
  intros sc ik v res z Hsc Hwv Hwr Hgv Hgr. unfold backward_cast.
  destruct (cv_is_bottom v) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v Hb1 _ Hgv) |].
  destruct (cv_is_bottom res) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound res Hb2 _ Hgr) |].
  cbn [orb].
  destruct res as [bs org | m]; [exists v; split; [reflexivity | exact Hgv] |].
  destruct Hwr as [Hsort Hfor]. cbn [gamma_cval] in Hgr.
  destruct (map_lookup base_null m) as [iv_res|] eqn:Hlk; [| contradiction].
  assert (Hiv_wf : wf_ival sc iv_res).
  { apply map_lookup_In in Hlk; [| exact Hsort].
    rewrite Forall_forall in Hfor. exact (proj1 (proj2 (Hfor _ Hlk))). }
  destruct (iv_cast_int_to_float_inverse_sound_f64 sc iv_res z Hiv_wf Hgr) as [iv_pre [Einv Hgpre]].
  rewrite Einv.
  apply cv_non_bottom_opt_sound.
  apply (cv_narrow_sound sc);
    [exact Hwv | apply cv_inject_ival_wf; eapply iv_cast_int_to_float_inverse_wf; [exact Hsc | exact Einv] | exact Hgv |].
  rewrite cv_inject_ival_sound_int. exact Hgpre.
Qed.

Theorem backward_cast_sound_s2d : forall sc v res f,
  wf_cval sc v -> wf_cval sc res ->
  gamma_cval v (CCFloat32 f) ->
  gamma_cval res (CCFloat64 (flt_conv 24 128 53 1024 (prec_of_gt_1 Double) (prec_of_lt_emax Double) mode_NE f)) ->
  exists v', backward_cast sc (CTFloat Single) (CTFloat Double) v res = Some v' /\ gamma_cval v' (CCFloat32 f).
Proof.
  intros sc v res f Hwv Hwr Hgv Hgr. unfold backward_cast.
  destruct (cv_is_bottom v) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v Hb1 _ Hgv) |].
  destruct (cv_is_bottom res) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound res Hb2 _ Hgr) |].
  simpl.
  destruct (cv_extract_f64_sound sc res _ Hwr Hgr) as [fv_res [Ef Hfv]].
  rewrite Ef.
  assert (Hwf_res : FvalSpec.wf fv_res) by exact (cv_extract_f64_wf sc res fv_res Hwr Ef).
  destruct (FvalCast.backward_cast_s2d_sound fv_res f Hwf_res Hfv) as [fv_pre [Ebc Hpre]].
  rewrite Ebc.
  apply cv_non_bottom_opt_sound.
  apply (cv_narrow_sound sc);
    [exact Hwv | apply cv_inject_float32_wf; eapply FvalCast.backward_cast_s2d_wf; [exact Hwf_res | exact Ebc] | exact Hgv |].
  apply cv_inject_float32_sound. exact Hpre.
Qed.

Theorem backward_cast_sound_d2s : forall sc v res f,
  wf_cval sc v -> wf_cval sc res ->
  gamma_cval v (CCFloat64 f) ->
  gamma_cval res (CCFloat32 (flt_conv 53 1024 24 128 (prec_of_gt_1 Single) (prec_of_lt_emax Single) mode_NE f)) ->
  exists v', backward_cast sc (CTFloat Double) (CTFloat Single) v res = Some v' /\ gamma_cval v' (CCFloat64 f).
Proof.
  intros sc v res f Hwv Hwr Hgv Hgr. unfold backward_cast.
  destruct (cv_is_bottom v) eqn:Hb1; [exfalso; exact (cv_is_bottom_sound v Hb1 _ Hgv) |].
  destruct (cv_is_bottom res) eqn:Hb2; [exfalso; exact (cv_is_bottom_sound res Hb2 _ Hgr) |].
  simpl.
  destruct (cv_extract_f32_sound sc res _ Hwr Hgr) as [fv_res [Ef Hfv]].
  rewrite Ef.
  assert (Hwf_res : FvalSpec.wf fv_res) by exact (cv_extract_f32_wf sc res fv_res Hwr Ef).
  destruct (FvalCast.backward_cast_d2s_sound fv_res f Hwf_res Hfv) as [fv_pre [Ebc Hpre]].
  rewrite Ebc.
  apply cv_non_bottom_opt_sound.
  apply (cv_narrow_sound sc);
    [exact Hwv | apply cv_inject_float64_wf; eapply FvalCast.backward_cast_d2s_wf; [exact Hwf_res | exact Ebc] | exact Hgv |].
  apply cv_inject_float64_sound. exact Hpre.
Qed.
