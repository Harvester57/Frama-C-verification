From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalArith.
From BuiltinsFloatVerified Require Import FloatBuiltinTypes.
Import ListNotations.

Open Scope Z_scope.

(** * Interval transformers behind the Eva float builtins.

    Frama-C 34.0~beta, [builtins_float.ml] registers [Frama_C_<f>] for
    cos sin acos asin atan log log10 exp sqrt floor ceil trunc round (arity 1)
    and atan2 pow fmod (arity 2), in [double] and [float] variants, and calls
    [Fval.<f>] = [Float_interval.Make(Fc_float).<f>]
    ([src/kernel/services/abstract_interp/float_interval.ml:659-1075]).

    Each transformer here mirrors the upstream one; where the upstream
    transformer relies on a property no libm guarantees (the 3-point cos/sin
    evaluation, the corner evaluation of atan2, the continuous branch of
    fmod) the verified one keeps the sound fallback of the same upstream
    function instead.  [sqrt], [fabs], [floor], [ceil], [trunc], [round] reuse
    the FvalVerified transformers, which are exact (Flocq). *)

(** ------------------------------------------------------------------------- *)
(** Monotone approximation ([approx], float_interval.ml:827-832).              *)
(** ------------------------------------------------------------------------- *)

Definition approx_un (prec emax : Z) (f : un_fn prec emax) (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FNaN
  | FItv b e n => mk_itv prec emax n (f b) (f e)
  end.

Theorem approx_un_wf : forall prec emax (f : un_fn prec emax) v,
  1 < prec -> prec < emax -> wf (approx_un prec emax f v).
Proof.
  intros prec emax f [| b e n] Hp Hm; simpl; [exact I | apply mk_itv_wf; assumption].
Qed.

(** exp, atan ([exp], [atan]: float_interval.ml:834, 1050-1051). *)
Theorem approx_un_sound : forall prec emax (f : un_fn prec emax) v x,
  1 < prec -> prec < emax ->
  nan_prop1 f ->
  mono_on (flt_neg_inf prec emax) (flt_pos_inf prec emax) f ->
  wf v -> gamma v x -> gamma (approx_un prec emax f v) (f x).
Proof.
  intros prec emax f [| b e n] x Hp Hm Hnan Hmono Hwf Hx; simpl in *.
  - apply Hnan. exact Hx.
  - apply mk_itv_sound; [exact Hp | exact Hm |].
    destruct (flt_is_nan prec emax x) eqn:Hnx.
    + rewrite (Hnan x Hnx). exact Hx.
    + destruct Hx as [Hbx Hxe].
      assert (Hb : flt_le (flt_neg_inf prec emax) b)
        by (apply flt_neg_inf_le; [exact Hp | exact Hm | exact (flt_le_nan_l _ _ _ _ Hbx)]).
      assert (He : flt_le e (flt_pos_inf prec emax))
        by (apply flt_le_pos_inf; [exact Hp | exact Hm | exact (flt_le_nan_r _ _ _ _ Hxe)]).
      assert (H1 : flt_le (f b) (f x)) by (apply Hmono; [exact Hb | exact Hbx |];
        eapply flt_le_trans; [exact Hp | exact Hm | exact Hxe | exact He]).
      assert (H2 : flt_le (f x) (f e)) by (apply Hmono; [| exact Hxe | exact He];
        eapply flt_le_trans; [exact Hp | exact Hm | exact Hb | exact Hbx]).
      rewrite (flt_le_nan_r _ _ _ _ H1). split; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** log, log10 ([log_aux], float_interval.ml:836-846).                         *)
(** ------------------------------------------------------------------------- *)

Definition log_aux (prec emax : Z) (f : un_fn prec emax) (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FNaN
  | FItv b e n =>
      if flt_ltb prec emax e (flt_neg_zero prec emax) then FNaN
      else
        let n' := n || flt_ltb prec emax b (flt_neg_zero prec emax) in
        let b' := flt_max prec emax b (flt_neg_zero prec emax) in
        mk_itv prec emax n' (f b') (f e)
  end.

Theorem log_aux_wf : forall prec emax (f : un_fn prec emax) v,
  1 < prec -> prec < emax -> wf (log_aux prec emax f v).
Proof.
  intros prec emax f [| b e n] Hp Hm; simpl; [exact I |].
  destruct (flt_ltb prec emax e (flt_neg_zero prec emax)); [exact I | apply mk_itv_wf; assumption].
Qed.

Theorem log_aux_sound : forall prec emax (f : un_fn prec emax) v x,
  1 < prec -> prec < emax ->
  nan_prop1 f ->
  nan_below (flt_neg_zero prec emax) f ->
  mono_on (flt_neg_zero prec emax) (flt_pos_inf prec emax) f ->
  wf v -> gamma v x -> gamma (log_aux prec emax f v) (f x).
Proof.
  intros prec emax f [| b e n] x Hp Hm Hnan Hneg Hmono Hwf Hx; simpl in *.
  - apply Hnan. exact Hx.
  - destruct (flt_is_nan prec emax x) eqn:Hnx.
    + destruct (flt_ltb prec emax e (flt_neg_zero prec emax)); [exact (Hnan x Hnx) |].
      apply mk_itv_sound; [exact Hp | exact Hm |]. rewrite (Hnan x Hnx). subst n. reflexivity.
    + destruct Hx as [Hbx Hxe].
      pose proof (flt_le_nan_l _ _ _ _ Hbx) as Hnb. pose proof (flt_le_nan_r _ _ _ _ Hxe) as Hne.
      destruct (flt_ltb prec emax e (flt_neg_zero prec emax)) eqn:He.
      * apply Hneg; [exact Hnx |].
        eapply flt_le_lt_trans; [exact Hp | exact Hm | exact Hxe | apply flt_ltb_true; auto].
      * apply mk_itv_sound; [exact Hp | exact Hm |].
        destruct (flt_lt_or_le prec emax x (flt_neg_zero prec emax) Hp Hm Hnx eq_refl) as [Hlt | Hge].
        -- rewrite (Hneg x Hnx Hlt).
           assert (Hbl : flt_lt b (flt_neg_zero prec emax))
             by (eapply flt_le_lt_trans; [exact Hp | exact Hm | exact Hbx | exact Hlt]).
           apply (flt_ltb_lt prec emax b (flt_neg_zero prec emax) Hp Hm Hnb eq_refl) in Hbl. rewrite Hbl, orb_true_r. reflexivity.
        -- assert (Hb'x : flt_le (flt_max prec emax b (flt_neg_zero prec emax)) x)
             by (apply flt_max_le; assumption).
           assert (Hzb' : flt_le (flt_neg_zero prec emax) (flt_max prec emax b (flt_neg_zero prec emax)))
             by (apply flt_max_ge_r; [exact Hp | exact Hm | exact Hnb | reflexivity]).
           assert (Hinf : flt_le e (flt_pos_inf prec emax)) by (apply flt_le_pos_inf; assumption).
           assert (H1 : flt_le (f (flt_max prec emax b (flt_neg_zero prec emax))) (f x)).
           { apply Hmono; [exact Hzb' | exact Hb'x |].
             eapply flt_le_trans; [exact Hp | exact Hm | exact Hxe | exact Hinf]. }
           assert (H2 : flt_le (f x) (f e)).
           { apply Hmono; [exact Hge | exact Hxe | exact Hinf]. }
           rewrite (flt_le_nan_r _ _ _ _ H1). split; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** acos, asin ([acos_asin], float_interval.ml:1028-1048).                     *)
(** ------------------------------------------------------------------------- *)

Definition clip_unit (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (b e : flt prec emax) (n : bool) : bool * flt prec emax * flt prec emax :=
  let m1 := f_minus_one prec emax Hprec Hmax in
  let p1 := f_one prec emax Hprec Hmax in
  let n' := n || flt_ltb prec emax b m1 || flt_ltb prec emax p1 e in
  let b' := if flt_ltb prec emax b m1 then m1 else b in
  let e' := if flt_ltb prec emax p1 e then p1 else e in
  (n', b', e').

Definition acos_asin (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (is_acos : bool) (f : un_fn prec emax) (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FNaN
  | FItv b e n =>
      if flt_ltb prec emax e (f_minus_one prec emax Hprec Hmax)
         || flt_ltb prec emax (f_one prec emax Hprec Hmax) b then FNaN
      else
        let '(n', b', e') := clip_unit prec emax Hprec Hmax b e n in
        if is_acos then mk_itv prec emax n' (f e') (f b')
        else mk_itv prec emax n' (f b') (f e')
  end.

Theorem acos_asin_wf : forall prec emax Hprec Hmax is_acos (f : un_fn prec emax) v,
  wf (acos_asin prec emax Hprec Hmax is_acos f v).
Proof.
  intros prec emax Hp Hm is_acos f [| b e n]; simpl; [exact I |].
  destruct (_ || _); [exact I |]. destruct is_acos; apply mk_itv_wf; assumption.
Qed.

Lemma clip_unit_facts : forall prec emax Hp Hm (b e x : flt prec emax) n,
  flt_le b x -> flt_le x e ->
  flt_le (f_minus_one prec emax Hp Hm) x -> flt_le x (f_one prec emax Hp Hm) ->
  let '(n', b', e') := clip_unit prec emax Hp Hm b e n in
  flt_le (f_minus_one prec emax Hp Hm) b' /\ flt_le b' x /\
  flt_le x e' /\ flt_le e' (f_one prec emax Hp Hm).
Proof.
  intros prec emax Hp Hm b e x n Hbx Hxe Hm1 Hp1. unfold clip_unit.
  pose proof (flt_le_nan_l _ _ _ _ Hbx) as Hnb. pose proof (flt_le_nan_r _ _ _ _ Hxe) as Hne.
  pose proof (f_minus_one_not_nan prec emax Hp Hm) as Hnm. pose proof (f_one_not_nan prec emax Hp Hm) as Hn1.
  assert (F1 : flt_ltb prec emax b (f_minus_one prec emax Hp Hm) = false ->
               flt_le (f_minus_one prec emax Hp Hm) b) by (apply flt_ltb_false; assumption).
  assert (F2 : flt_ltb prec emax (f_one prec emax Hp Hm) e = false ->
               flt_le e (f_one prec emax Hp Hm)) by (apply flt_ltb_false; assumption).
  destruct (flt_ltb prec emax b (f_minus_one prec emax Hp Hm)) eqn:E1;
  destruct (flt_ltb prec emax (f_one prec emax Hp Hm) e) eqn:E2; simpl;
  refine (conj _ (conj _ (conj _ _))); try assumption;
  try (apply flt_le_refl; assumption); auto.
Qed.

Theorem acos_asin_sound : forall prec emax Hp Hm (is_acos : bool) (f : un_fn prec emax) v x,
  nan_prop1 f ->
  nan_below (f_minus_one prec emax Hp Hm) f ->
  nan_above (f_one prec emax Hp Hm) f ->
  (if is_acos then anti_on (f_minus_one prec emax Hp Hm) (f_one prec emax Hp Hm) f
   else mono_on (f_minus_one prec emax Hp Hm) (f_one prec emax Hp Hm) f) ->
  wf v -> gamma v x -> gamma (acos_asin prec emax Hp Hm is_acos f v) (f x).
Proof.
  intros prec emax Hp Hm is_acos f [| b e n] x Hnan Hlo Hhi Hmono Hwf Hx; simpl in *.
  - apply Hnan. exact Hx.
  - pose proof (f_minus_one_not_nan prec emax Hp Hm) as Hnm. pose proof (f_one_not_nan prec emax Hp Hm) as Hn1.
    destruct (flt_is_nan prec emax x) eqn:Hnx.
    + subst n. destruct (_ || _); [exact (Hnan x Hnx) |].
      unfold clip_unit. simpl.
      destruct is_acos; apply mk_itv_sound; try assumption; rewrite (Hnan x Hnx); reflexivity.
    + destruct Hx as [Hbx Hxe].
      pose proof (flt_le_nan_l _ _ _ _ Hbx) as Hnb. pose proof (flt_le_nan_r _ _ _ _ Hxe) as Hne.
      destruct (flt_ltb prec emax e (f_minus_one prec emax Hp Hm)) eqn:E1.
      { simpl. apply Hlo; [exact Hnx |].
        eapply flt_le_lt_trans; [exact Hp | exact Hm | exact Hxe | apply flt_ltb_true; auto]. }
      destruct (flt_ltb prec emax (f_one prec emax Hp Hm) b) eqn:E2.
      { simpl. apply Hhi; [exact Hnx |].
        apply (flt_lt_le_trans prec emax _ b x Hp Hm); [apply flt_ltb_true; auto | exact Hbx]. }
      simpl.
      destruct (flt_lt_or_le prec emax x (f_minus_one prec emax Hp Hm) Hp Hm Hnx Hnm) as [Hl | Hl].
      { assert (Hb : flt_ltb prec emax b (f_minus_one prec emax Hp Hm) = true).
        { apply flt_ltb_lt; try assumption.
          eapply flt_le_lt_trans; [exact Hp | exact Hm | exact Hbx | exact Hl]. }
        unfold clip_unit. rewrite Hb. simpl.
        destruct is_acos; apply mk_itv_sound; try assumption; rewrite (Hlo x Hnx Hl), ?orb_true_r; reflexivity. }
      destruct (flt_lt_or_le prec emax (f_one prec emax Hp Hm) x Hp Hm Hn1 Hnx) as [Hh | Hh].
      { assert (He : flt_ltb prec emax (f_one prec emax Hp Hm) e = true).
        { apply flt_ltb_lt; try assumption.
          eapply flt_lt_le_trans; [exact Hp | exact Hm | exact Hh | exact Hxe]. }
        unfold clip_unit. rewrite He, !orb_true_r. simpl.
        destruct is_acos; apply mk_itv_sound; try assumption; rewrite (Hhi x Hnx Hh); reflexivity. }
      pose proof (clip_unit_facts prec emax Hp Hm b e x n Hbx Hxe Hl Hh) as Hc.
      unfold clip_unit in Hc |- *. simpl in Hc |- *.
      set (b' := if flt_ltb prec emax b (f_minus_one prec emax Hp Hm) then f_minus_one prec emax Hp Hm else b) in *.
      set (e' := if flt_ltb prec emax (f_one prec emax Hp Hm) e then f_one prec emax Hp Hm else e) in *.
      destruct Hc as [H1 [H2 [H3 H4]]].
      assert (Hb'1 : flt_le b' (f_one prec emax Hp Hm))
        by (eapply flt_le_trans; [exact Hp | exact Hm | exact H2 |];
            eapply flt_le_trans; [exact Hp | exact Hm | exact H3 | exact H4]).
      assert (Hm1e' : flt_le (f_minus_one prec emax Hp Hm) e')
        by (eapply flt_le_trans; [exact Hp | exact Hm | exact H1 |];
            eapply flt_le_trans; [exact Hp | exact Hm | exact H2 | exact H3]).
      destruct is_acos; apply mk_itv_sound; try assumption.
      * assert (Ha : flt_le (f e') (f x)) by (apply Hmono; assumption).
        assert (Hb : flt_le (f x) (f b')) by (apply Hmono; assumption).
        rewrite (flt_le_nan_r _ _ _ _ Ha). split; assumption.
      * assert (Ha : flt_le (f b') (f x)) by (apply Hmono; assumption).
        assert (Hb : flt_le (f x) (f e')) by (apply Hmono; assumption).
        rewrite (flt_le_nan_r _ _ _ _ Ha). split; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** cos, sin ([cos_sin], float_interval.ml:1001-1026).                         *)
(** The upstream 3-point evaluation on [-pi/4, pi/4] assumes libm cos and sin  *)
(** monotone between sample points (the upstream comment itself says nothing *)
(** proves that monotonicity); the verified transformer                        *)
(** keeps the singleton case and the [-1, 1] fallback.                         *)
(** ------------------------------------------------------------------------- *)

Definition with_nan (prec emax : Z) (n : bool) (v : fval prec emax) : fval prec emax :=
  if n then add_nan v else v.

Definition cos_sin (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (f : un_fn prec emax) (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FNaN
  | FItv b e n =>
      if flt_is_inf prec emax b || flt_is_inf prec emax e then
        if flt_eqb prec emax b e then FNaN
        else mk_itv prec emax true (f_minus_one prec emax Hprec Hmax) (f_one prec emax Hprec Hmax)
      else if flt_eqb prec emax b e then with_nan prec emax n (FvalSpec.singleton prec emax (f b))
      else mk_itv prec emax n (f_minus_one prec emax Hprec Hmax) (f_one prec emax Hprec Hmax)
  end.

Lemma with_nan_wf : forall prec emax n (v : fval prec emax), wf v -> wf (with_nan prec emax n v).
Proof. intros prec emax [] [| b e h] H; exact H. Qed.

Lemma with_nan_sound : forall prec emax n (v : fval prec emax) x,
  gamma v x -> gamma (with_nan prec emax n v) x.
Proof.
  intros prec emax [] [| b e h] x H; simpl in *; try exact H.
  unfold gamma in *. destruct (flt_is_nan prec emax x); [reflexivity | exact H].
Qed.

Lemma with_nan_sound_nan : forall prec emax n (v : fval prec emax) x,
  n = true ->
  flt_is_nan prec emax x = true -> gamma (with_nan prec emax n v) x.
Proof. intros prec emax n [| b e h] x Hn H; subst n; simpl; unfold gamma; rewrite H; reflexivity. Qed.

Theorem cos_sin_wf : forall prec emax Hp Hm (f : un_fn prec emax) v,
  wf (cos_sin prec emax Hp Hm f v).
Proof.
  intros prec emax Hp Hm f [| b e n]; simpl; [exact I |].
  destruct (_ || _); [destruct (flt_eqb prec emax b e); [exact I | apply mk_itv_wf; assumption] |].
  destruct (flt_eqb prec emax b e); [apply with_nan_wf, singleton_wf; assumption | apply mk_itv_wf; assumption].
Qed.

Lemma flt_eqb_true_eq : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax -> flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_eqb prec emax x y = true -> x = y.
Proof.
  intros prec emax x y Hp Hm Hx Hy H. apply flt_le_antisym; try assumption.
  - repeat split; try assumption. unfold flt_eqb in H.
    destruct (flt_total_compare prec emax x y); congruence.
  - apply flt_eqb_eq in H; [| assumption | assumption]. subst. apply flt_le_refl; assumption.
Qed.

Lemma squeeze_eq : forall prec emax (b x : flt prec emax),
  1 < prec -> prec < emax -> flt_le b x -> flt_le x b -> x = b.
Proof. intros. apply flt_le_antisym; assumption. Qed.

Lemma finite_between : forall prec emax (b e x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_inf prec emax b = false -> flt_is_inf prec emax e = false ->
  flt_le b x -> flt_le x e -> flt_is_inf prec emax x = false.
Proof.
  intros prec emax b e x Hp Hm Hb He Hbx Hxe.
  destruct (flt_is_inf prec emax x) eqn:Hix; [| reflexivity].
  apply flt_is_inf_iff in Hix. destruct Hix as [-> | ->].
  - assert (b = flt_neg_inf prec emax).
    { apply flt_le_antisym; [exact Hp | exact Hm | exact Hbx |].
      apply flt_neg_inf_le; [exact Hp | exact Hm | exact (flt_le_nan_l _ _ _ _ Hbx)]. }
    subst b. discriminate.
  - assert (e = flt_pos_inf prec emax).
    { apply flt_le_antisym; [exact Hp | exact Hm | | exact Hxe].
      apply flt_le_pos_inf; [exact Hp | exact Hm | exact (flt_le_nan_r _ _ _ _ Hxe)]. }
    subst e. discriminate.
Qed.

Theorem cos_sin_sound : forall prec emax Hp Hm (f : un_fn prec emax) v x,
  nan_prop1 f ->
  (forall y, flt_is_inf prec emax y = true -> flt_is_nan prec emax (f y) = true) ->
  (forall y, flt_is_finite prec emax y = true ->
     flt_le (f_minus_one prec emax Hp Hm) (f y) /\ flt_le (f y) (f_one prec emax Hp Hm)) ->
  wf v -> gamma v x -> gamma (cos_sin prec emax Hp Hm f v) (f x).
Proof.
  intros prec emax Hp Hm f [| b e n] x Hnan Hinf Hfin Hwf Hx; simpl in *.
  - apply Hnan. exact Hx.
  - destruct (flt_is_nan prec emax x) eqn:Hnx.
    + subst n.
      destruct (_ || _).
      * destruct (flt_eqb prec emax b e); [exact (Hnan x Hnx) |].
        apply mk_itv_sound; try assumption. rewrite (Hnan x Hnx). reflexivity.
      * destruct (flt_eqb prec emax b e).
        -- apply with_nan_sound_nan; [reflexivity | exact (Hnan x Hnx)].
        -- apply mk_itv_sound; try assumption. rewrite (Hnan x Hnx). reflexivity.
    + destruct Hx as [Hbx Hxe].
      pose proof (flt_le_nan_l _ _ _ _ Hbx) as Hnb. pose proof (flt_le_nan_r _ _ _ _ Hxe) as Hne.
      assert (Hrange : flt_is_inf prec emax x = false ->
                       if flt_is_nan prec emax (f x) then true = true
                       else flt_le (f_minus_one prec emax Hp Hm) (f x) /\ flt_le (f x) (f_one prec emax Hp Hm)).
      { intro Hix. assert (Hfx : flt_is_finite prec emax x = true)
          by (apply flt_is_finite_spec; split; assumption).
        destruct (Hfin x Hfx) as [H1 H2]. rewrite (flt_le_nan_r _ _ _ _ H1). split; assumption. }
      destruct (flt_is_inf prec emax b || flt_is_inf prec emax e) eqn:Hinfb.
      * destruct (flt_eqb prec emax b e) eqn:Heq.
        -- apply flt_eqb_true_eq in Heq; try assumption. subst e.
           pose proof (squeeze_eq prec emax b x Hp Hm Hbx Hxe). subst x.
           apply orb_true_iff in Hinfb. destruct Hinfb as [H | H]; exact (Hinf b H).
        -- apply mk_itv_sound; try assumption.
           destruct (flt_is_inf prec emax x) eqn:Hix.
           ++ rewrite (Hinf x Hix). reflexivity.
           ++ specialize (Hrange eq_refl). destruct (flt_is_nan prec emax (f x)); [reflexivity | exact Hrange].
      * apply orb_false_iff in Hinfb. destruct Hinfb as [Hib Hie].
        assert (Hix : flt_is_inf prec emax x = false) by (exact (finite_between prec emax b e x Hp Hm Hib Hie Hbx Hxe)).
        destruct (flt_eqb prec emax b e) eqn:Heq.
        -- apply flt_eqb_true_eq in Heq; try assumption. subst e.
           pose proof (squeeze_eq prec emax b x Hp Hm Hbx Hxe). subst x.
           apply with_nan_sound. apply singleton_sound; [exact Hp | exact Hm | reflexivity].
        -- apply mk_itv_sound; try assumption.
           specialize (Hrange Hix). destruct (flt_is_nan prec emax (f x)) eqn:E.
           ++ destruct (Hfin x (proj2 (flt_is_finite_spec prec emax x) (conj Hnx Hix))) as [H1 _].
              rewrite (flt_le_nan_r _ _ _ _ H1) in E. discriminate.
           ++ exact Hrange.
Qed.

(** ------------------------------------------------------------------------- *)
(** Rank form of the concretization of an interval.                            *)
(** ------------------------------------------------------------------------- *)

Lemma gamma_itv_rank : forall prec emax (b e x : flt prec emax) n,
  1 < prec -> prec < emax ->
  gamma (FItv b e n) x ->
  (flt_is_nan prec emax x = true /\ n = true) \/
  (flt_is_nan prec emax x = false /\ flt_is_nan prec emax b = false /\ flt_is_nan prec emax e = false /\
   flt_rank prec emax b <= flt_rank prec emax x <= flt_rank prec emax e).
Proof.
  intros prec emax b e x n Hp Hm H. unfold gamma in H.
  destruct (flt_is_nan prec emax x) eqn:Hx; [left; split; [reflexivity | exact H] |].
  right. destruct H as [H1 H2].
  apply (flt_le_rank prec emax _ _ Hp Hm) in H1. apply (flt_le_rank prec emax _ _ Hp Hm) in H2.
  repeat split; try tauto; lia.
Qed.

Lemma gamma_itv_of_rank : forall prec emax (b e x : flt prec emax) n,
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false -> flt_is_nan prec emax b = false -> flt_is_nan prec emax e = false ->
  flt_rank prec emax b <= flt_rank prec emax x <= flt_rank prec emax e ->
  gamma (FItv b e n) x.
Proof.
  intros prec emax b e x n Hp Hm Hx Hb He Hr. unfold gamma. rewrite Hx.
  split; apply (flt_le_rank prec emax _ _ Hp Hm); repeat split; try assumption; lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** pow ([pow], float_interval.ml:918-929).                                    *)
(** ------------------------------------------------------------------------- *)

Definition one_v (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) : fval prec emax :=
  FItv (f_one prec emax Hprec Hmax) (f_one prec emax Hprec Hmax) false.

Definition is_one (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) (v : fval prec emax) : bool :=
  match v with
  | FNaN => false
  | FItv b e n => negb n && flt_eqb prec emax b (f_one prec emax Hprec Hmax)
                  && flt_eqb prec emax e (f_one prec emax Hprec Hmax)
  end.

Definition is_a_zero (prec emax : Z) (v : fval prec emax) : bool :=
  match v with
  | FNaN => false
  | FItv b e n => negb n && is_zero_flt prec emax b && is_zero_flt prec emax e
  end.

Definition contains_one (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) (v : fval prec emax) : bool :=
  match v with
  | FNaN => false
  | FItv b e _ => flt_leb prec emax b (f_one prec emax Hprec Hmax)
                  && flt_leb prec emax (f_one prec emax Hprec Hmax) e
  end.

(** The verified transformer for two non-NaN-only operands: exact on
    singletons, [top] otherwise.  Upstream ([pow_positive_x],
    [pow_negative_x]) evaluates [pow] at the corners of the parity-split
    boxes, which assumes a monotone libm [pow]; the verified core does not. *)
Definition pow_general (prec emax : Z) (pw : bin_fn prec emax) (x y : fval prec emax) : fval prec emax :=
  match x, y with
  | FItv b1 e1 n1, FItv b2 e2 n2 =>
      if flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2
      then with_nan prec emax (n1 || n2) (FvalSpec.singleton prec emax (pw b1 b2))
      else FvalSpec.top prec emax
  | _, _ => FNaN
  end.

(** Upstream shape: [is_one x || is_a_zero y] first, then the [>>%] monad,
    which returns NaN as soon as one operand is NaN-only. *)
Definition pow_shape (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (pw : bin_fn prec emax) (x y : fval prec emax) : fval prec emax :=
  if is_one prec emax Hprec Hmax x || is_a_zero prec emax y then one_v prec emax Hprec Hmax
  else match x, y with
       | FNaN, _ | _, FNaN => FNaN
       | _, _ => pow_general prec emax pw x y
       end.

Definition add_one (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (c : bool) (r : fval prec emax) : fval prec emax :=
  if c then FvalLattice.join prec emax r (one_v prec emax Hprec Hmax) else r.

(** Fix of bug_pow_nan_special_values: C99 F.9.4.4 gives pow(x, +-0) = 1 for
    every x (NaN included) and pow(+1, y) = 1 for every y (NaN included). *)
Definition pow (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (pw : bin_fn prec emax) (x y : fval prec emax) : fval prec emax :=
  let r := pow_shape prec emax Hprec Hmax pw x y in
  let r := add_one prec emax Hprec Hmax
             (FvalSpec.contains_nan prec emax x && FvalSpec.contains_a_zero prec emax y) r in
  add_one prec emax Hprec Hmax
    (FvalSpec.contains_nan prec emax y && contains_one prec emax Hprec Hmax x) r.

(** Annex F premises on the libm [pow]. *)
Definition pow_zero_spec {prec emax : Z} (one : flt prec emax) (pw : bin_fn prec emax) : Prop :=
  forall a c, is_zero_flt prec emax c = true -> pw a c = one.

Definition pow_one_spec {prec emax : Z} (one : flt prec emax) (pw : bin_fn prec emax) : Prop :=
  forall c, pw one c = one.

Definition pow_nan_spec {prec emax : Z} (one : flt prec emax) (pw : bin_fn prec emax) : Prop :=
  forall a c, (flt_is_nan prec emax a = true \/ flt_is_nan prec emax c = true) ->
  is_zero_flt prec emax c = false -> a <> one -> flt_is_nan prec emax (pw a c) = true.

Lemma one_v_wf : forall prec emax Hp Hm, wf (one_v prec emax Hp Hm).
Proof. intros. unfold one_v, wf. apply flt_le_refl; [exact Hp | exact Hm | apply f_one_not_nan]. Qed.

Lemma one_v_gamma : forall prec emax Hp Hm, gamma (one_v prec emax Hp Hm) (f_one prec emax Hp Hm).
Proof.
  intros. unfold one_v, gamma. rewrite f_one_not_nan.
  split; apply flt_le_refl; [exact Hp | exact Hm | apply f_one_not_nan | exact Hp | exact Hm | apply f_one_not_nan].
Qed.

Lemma add_one_wf : forall prec emax Hp Hm c (r : fval prec emax),
  wf r -> wf (add_one prec emax Hp Hm c r).
Proof.
  intros prec emax Hp Hm [] r H; simpl; [apply join_wf; [exact Hp | exact Hm | exact H | apply one_v_wf] | exact H].
Qed.

Lemma add_one_sound : forall prec emax Hp Hm c (r : fval prec emax) z,
  wf r -> gamma r z -> gamma (add_one prec emax Hp Hm c r) z.
Proof.
  intros prec emax Hp Hm [] r z Hw H; simpl; [| exact H].
  apply join_sound_l; [exact Hp | exact Hm | exact Hw | apply one_v_wf | exact H].
Qed.

Lemma add_one_one : forall prec emax Hp Hm (r : fval prec emax),
  wf r -> gamma (add_one prec emax Hp Hm true r) (f_one prec emax Hp Hm).
Proof.
  intros prec emax Hp Hm r Hw. simpl.
  apply join_sound_r; [exact Hp | exact Hm | exact Hw | apply one_v_wf | apply one_v_gamma].
Qed.

Lemma pow_general_wf : forall prec emax (pw : bin_fn prec emax) x y,
  1 < prec -> prec < emax -> wf (pow_general prec emax pw x y).
Proof.
  intros prec emax pw [| b1 e1 n1] [| b2 e2 n2] Hp Hm; simpl; try exact I.
  destruct (_ && _); [apply with_nan_wf, singleton_wf; assumption | apply top_wf; assumption].
Qed.

Lemma pow_shape_wf : forall prec emax Hp Hm (pw : bin_fn prec emax) x y,
  wf (pow_shape prec emax Hp Hm pw x y).
Proof.
  intros prec emax Hp Hm pw x y. unfold pow_shape.
  destruct (_ || _); [apply one_v_wf |].
  destruct x, y; try exact I; apply pow_general_wf; assumption.
Qed.

Theorem pow_wf : forall prec emax Hp Hm (pw : bin_fn prec emax) x y,
  wf (pow prec emax Hp Hm pw x y).
Proof. intros. unfold pow. apply add_one_wf, add_one_wf, pow_shape_wf. Qed.

Lemma one_rank_ge2 : forall prec emax Hp Hm,
  flt_is_nan prec emax (f_one prec emax Hp Hm) = false.
Proof. intros. apply f_one_not_nan. Qed.

Lemma contains_a_zero_of_gamma : forall prec emax (y : fval prec emax) c,
  1 < prec -> prec < emax ->
  gamma y c -> is_zero_flt prec emax c = true -> FvalSpec.contains_a_zero prec emax y = true.
Proof.
  intros prec emax [| b e n] c Hp Hm Hy Hz.
  - unfold gamma in Hy. rewrite rank_is_zero in Hz by assumption.
    apply flt_is_nan_iff in Hy. subst c. rewrite rank_nan in Hz.
    pose proof (flt_max_mag_ge_1 prec emax Hp Hm). apply orb_true_iff in Hz.
    destruct Hz as [Hz | Hz]; apply Z.eqb_eq in Hz; lia.
  - rewrite rank_is_zero in Hz by assumption.
    destruct (gamma_itv_rank prec emax b e c n Hp Hm Hy) as [[Hn _] | [Hn [Hb [He Hr]]]].
    + apply flt_is_nan_iff in Hn. subst c. rewrite rank_nan in Hz.
      pose proof (flt_max_mag_ge_1 prec emax Hp Hm). apply orb_true_iff in Hz.
      destruct Hz as [Hz | Hz]; apply Z.eqb_eq in Hz; lia.
    + unfold FvalSpec.contains_a_zero, FvalSpec.contains_neg_zero, FvalSpec.contains_pos_zero.
      rewrite !flt_leb_rank by assumption. rewrite rank_neg_zero, rank_pos_zero.
      apply orb_true_iff in Hz. destruct Hz as [Hz | Hz]; apply Z.eqb_eq in Hz;
        apply orb_true_iff; [right | left]; apply andb_true_iff; split; apply Z.leb_le; lia.
Qed.

Lemma contains_one_of_gamma : forall prec emax Hp Hm (x : fval prec emax),
  gamma x (f_one prec emax Hp Hm) -> contains_one prec emax Hp Hm x = true.
Proof.
  intros prec emax Hp Hm [| b e n] Hx.
  - unfold gamma in Hx. rewrite f_one_not_nan in Hx. discriminate.
  - destruct (gamma_itv_rank prec emax b e _ n Hp Hm Hx) as [[Hn _] | [Hn [Hb [He Hr]]]].
    + rewrite f_one_not_nan in Hn. discriminate.
    + simpl. rewrite !flt_leb_rank by assumption. apply andb_true_iff; split; apply Z.leb_le; lia.
Qed.

Lemma is_one_gamma : forall prec emax Hp Hm (x : fval prec emax) a,
  is_one prec emax Hp Hm x = true -> gamma x a -> a = f_one prec emax Hp Hm.
Proof.
  intros prec emax Hp Hm [| b e n] a H Ha; [discriminate |].
  simpl in H. apply andb_true_iff in H as [H He]. apply andb_true_iff in H as [Hn Hb].
  apply negb_true_iff in Hn. subst n.
  apply (flt_eqb_eq prec emax _ _ Hp Hm) in Hb. apply (flt_eqb_eq prec emax _ _ Hp Hm) in He. subst b e.
  destruct (gamma_itv_rank prec emax _ _ a false Hp Hm Ha) as [[_ Hf] | [_ [_ [_ Hr]]]]; [discriminate |].
  apply flt_rank_inj; [exact Hp | exact Hm | lia].
Qed.

Lemma is_a_zero_gamma : forall prec emax (y : fval prec emax) c,
  1 < prec -> prec < emax ->
  is_a_zero prec emax y = true -> gamma y c -> is_zero_flt prec emax c = true.
Proof.
  intros prec emax [| b e n] c Hp Hm H Hc; [discriminate |].
  simpl in H. apply andb_true_iff in H as [H He]. apply andb_true_iff in H as [Hn Hb].
  apply negb_true_iff in Hn. subst n.
  rewrite rank_is_zero in Hb, He |- * by assumption.
  destruct (gamma_itv_rank prec emax b e c false Hp Hm Hc) as [[_ Hf] | [_ [_ [_ Hr]]]]; [discriminate |].
  apply orb_true_iff in Hb, He.
  destruct Hb as [Hb | Hb]; destruct He as [He | He]; apply Z.eqb_eq in Hb; apply Z.eqb_eq in He;
    apply orb_true_iff; destruct (Z.eq_dec (flt_rank prec emax c) 1);
    [left; apply Z.eqb_eq; lia | right; apply Z.eqb_eq; lia | left; apply Z.eqb_eq; lia | right; apply Z.eqb_eq; lia
    |left; apply Z.eqb_eq; lia | right; apply Z.eqb_eq; lia | left; apply Z.eqb_eq; lia | right; apply Z.eqb_eq; lia].
Qed.

Lemma singleton_pair : forall prec emax (b1 e1 b2 e2 a c : flt prec emax) n1 n2,
  1 < prec -> prec < emax ->
  flt_eqb prec emax b1 e1 = true -> flt_eqb prec emax b2 e2 = true ->
  gamma (FItv b1 e1 n1) a -> gamma (FItv b2 e2 n2) c ->
  (flt_is_nan prec emax a = false -> a = b1) /\ (flt_is_nan prec emax c = false -> c = b2) /\
  (flt_is_nan prec emax a = true -> n1 = true) /\ (flt_is_nan prec emax c = true -> n2 = true).
Proof.
  intros prec emax b1 e1 b2 e2 a c n1 n2 Hp Hm H1 H2 Ha Hc.
  apply (flt_eqb_eq prec emax _ _ Hp Hm) in H1. apply (flt_eqb_eq prec emax _ _ Hp Hm) in H2. subst e1 e2.
  destruct (gamma_itv_rank prec emax _ _ a n1 Hp Hm Ha) as [[Ha1 Ha2] | [Ha1 [_ [_ Har]]]];
  destruct (gamma_itv_rank prec emax _ _ c n2 Hp Hm Hc) as [[Hc1 Hc2] | [Hc1 [_ [_ Hcr]]]];
  repeat split; intros; try congruence;
  apply flt_rank_inj; try assumption; lia.
Qed.

Theorem pow_sound : forall prec emax Hp Hm (pw : bin_fn prec emax) x y a c,
  pow_zero_spec (f_one prec emax Hp Hm) pw ->
  pow_one_spec (f_one prec emax Hp Hm) pw ->
  pow_nan_spec (f_one prec emax Hp Hm) pw ->
  wf x -> wf y -> gamma x a -> gamma y c ->
  gamma (pow prec emax Hp Hm pw x y) (pw a c).
Proof.
  intros prec emax Hp Hm pw x y a c PZ P1 PN Hwx Hwy Ha Hc. unfold pow.
  set (r := pow_shape prec emax Hp Hm pw x y).
  assert (Hwr : wf r) by apply pow_shape_wf.
  assert (Hwr1 : forall cc, wf (add_one prec emax Hp Hm cc r)) by (intro; apply add_one_wf; exact Hwr).
  (* Generic finishing step: soundness of [r] lifts through both joins. *)
  assert (Lift : gamma r (pw a c) -> gamma (add_one prec emax Hp Hm
            (FvalSpec.contains_nan prec emax y && contains_one prec emax Hp Hm x)
            (add_one prec emax Hp Hm
               (FvalSpec.contains_nan prec emax x && FvalSpec.contains_a_zero prec emax y) r)) (pw a c)).
  { intro H. apply add_one_sound; [apply Hwr1 |]. apply add_one_sound; [exact Hwr | exact H]. }
  destruct (is_one prec emax Hp Hm x) eqn:Hone.
  { apply Lift. unfold r, pow_shape. rewrite Hone. simpl.
    rewrite (is_one_gamma prec emax Hp Hm x a Hone Ha), P1. apply one_v_gamma. }
  destruct (is_a_zero prec emax y) eqn:Hz.
  { apply Lift. unfold r, pow_shape. rewrite Hone, Hz. simpl.
    rewrite (PZ a c (is_a_zero_gamma prec emax y c Hp Hm Hz Hc)). apply one_v_gamma. }
  assert (Hr : r = match x, y with
                   | FNaN, _ | _, FNaN => FNaN
                   | _, _ => pow_general prec emax pw x y
                   end) by (unfold r, pow_shape; rewrite Hone, Hz; reflexivity).
  destruct (is_zero_flt prec emax c) eqn:Hcz.
  - (* pow(a, +-0) = 1 *)
    rewrite (PZ a c Hcz).
    destruct x as [| b1 e1 n1].
    + apply add_one_sound; [apply Hwr1 |].
      replace (FvalSpec.contains_nan prec emax FNaN && FvalSpec.contains_a_zero prec emax y) with true.
      * apply add_one_one. exact Hwr.
      * symmetry. simpl. apply (contains_a_zero_of_gamma prec emax y c Hp Hm Hc Hcz).
    + destruct y as [| b2 e2 n2].
      * unfold gamma in Hc. rewrite rank_is_zero in Hcz by assumption.
        apply flt_is_nan_iff in Hc. subst c. rewrite rank_nan in Hcz.
        pose proof (flt_max_mag_ge_1 prec emax Hp Hm). apply orb_true_iff in Hcz.
        exfalso. destruct Hcz as [Hcz | Hcz]; apply Z.eqb_eq in Hcz; lia.
      * rewrite <- (PZ a c Hcz). apply Lift. rewrite Hr. cbn [pow_general].
        destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2) eqn:Hs; [| apply top_gamma; assumption].
        apply andb_true_iff in Hs as [Hs1 Hs2].
        destruct (singleton_pair prec emax b1 e1 b2 e2 a c n1 n2 Hp Hm Hs1 Hs2 Ha Hc) as [_ [Ec _]].
        assert (Hnc : flt_is_nan prec emax c = false).
        { destruct (flt_is_nan prec emax c) eqn:E; [| reflexivity].
          apply flt_is_nan_iff in E. subst c. rewrite rank_is_zero, rank_nan in Hcz by assumption.
          pose proof (flt_max_mag_ge_1 prec emax Hp Hm). apply orb_true_iff in Hcz.
          exfalso. destruct Hcz as [Hcz | Hcz]; apply Z.eqb_eq in Hcz; lia. }
        assert (Hb2z : is_zero_flt prec emax b2 = true) by (rewrite <- (Ec Hnc); exact Hcz).
        rewrite (PZ a c Hcz). rewrite <- (PZ b1 b2 Hb2z).
        apply with_nan_sound. apply singleton_sound; [exact Hp | exact Hm | reflexivity].
  - destruct (flt_is_nan prec emax a) eqn:Hna; destruct (flt_is_nan prec emax c) eqn:Hnc.
    + (* both NaN: result NaN *)
      assert (Hne : a <> f_one prec emax Hp Hm)
        by (intro E; rewrite E, f_one_not_nan in Hna; discriminate).
      pose proof (PN a c (or_introl Hna) Hcz Hne) as Hres.
      apply Lift. rewrite Hr.
      destruct x as [| b1 e1 n1]; [exact Hres |].
      destruct y as [| b2 e2 n2]; [exact Hres |]. cbn [pow_general].
      destruct (gamma_itv_rank prec emax b1 e1 a n1 Hp Hm Ha) as [[_ Hn1] | [Hf _]]; [| congruence].
      subst n1. destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2); [apply with_nan_sound_nan; [reflexivity | exact Hres] | apply top_gamma; assumption].
    + (* a NaN, c not NaN *)
      assert (Hne : a <> f_one prec emax Hp Hm)
        by (intro E; rewrite E, f_one_not_nan in Hna; discriminate).
      pose proof (PN a c (or_introl Hna) Hcz Hne) as Hres.
      apply Lift. rewrite Hr.
      destruct x as [| b1 e1 n1]; [exact Hres |].
      destruct y as [| b2 e2 n2]; [exact Hres |]. cbn [pow_general].
      destruct (gamma_itv_rank prec emax b1 e1 a n1 Hp Hm Ha) as [[_ Hn1] | [Hf _]]; [| congruence].
      subst n1. destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2); [apply with_nan_sound_nan; [reflexivity | exact Hres] | apply top_gamma; assumption].
    + (* a not NaN, c NaN *)
      destruct (flt_eqb prec emax a (f_one prec emax Hp Hm)) eqn:Ha1.
      * apply (flt_eqb_eq prec emax _ _ Hp Hm) in Ha1. subst a. rewrite P1.
        destruct y as [| b2 e2 n2].
        -- assert (Hco : contains_one prec emax Hp Hm x = true) by (apply contains_one_of_gamma; exact Ha).
           replace (FvalSpec.contains_nan prec emax FNaN && contains_one prec emax Hp Hm x) with true
             by (rewrite Hco; reflexivity).
           apply add_one_one. apply add_one_wf. exact Hwr.
        -- rewrite <- (P1 c). apply Lift. rewrite Hr.
           destruct x as [| b1 e1 n1]; [unfold gamma in Ha; rewrite f_one_not_nan in Ha; discriminate |]. cbn [pow_general].
           destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2) eqn:Hs; [| apply top_gamma; assumption].
           apply andb_true_iff in Hs as [Hs1 Hs2].
           destruct (singleton_pair prec emax b1 e1 b2 e2 _ c n1 n2 Hp Hm Hs1 Hs2 Ha Hc) as [Ea _].
           rewrite <- (Ea (f_one_not_nan prec emax Hp Hm)), !P1.
           apply with_nan_sound. apply singleton_sound; [exact Hp | exact Hm | reflexivity].
      * assert (Hne : a <> f_one prec emax Hp Hm).
        { intro E. rewrite E in Ha1. rewrite flt_eqb_rank in Ha1 by assumption.
          rewrite Z.eqb_refl in Ha1. discriminate. }
        pose proof (PN a c (or_intror Hnc) Hcz Hne) as Hres.
        apply Lift. rewrite Hr.
        destruct x as [| b1 e1 n1]; [exact Hres |].
        destruct y as [| b2 e2 n2]; [exact Hres |]. cbn [pow_general].
        destruct (gamma_itv_rank prec emax b2 e2 c n2 Hp Hm Hc) as [[_ Hn2] | [Hf _]]; [| congruence].
        subst n2. rewrite orb_true_r.
        destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2); [apply with_nan_sound_nan; [reflexivity | exact Hres] | apply top_gamma; assumption].
    + (* neither NaN: both operands are intervals *)
      apply Lift. rewrite Hr.
      destruct x as [| b1 e1 n1]; [unfold gamma in Ha; congruence |].
      destruct y as [| b2 e2 n2]; [unfold gamma in Hc; congruence |]. cbn [pow_general].
      destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2) eqn:Hs; [| apply top_gamma; assumption].
      apply andb_true_iff in Hs as [Hs1 Hs2].
      destruct (singleton_pair prec emax b1 e1 b2 e2 a c n1 n2 Hp Hm Hs1 Hs2 Ha Hc) as [Ea [Ec _]].
      rewrite (Ea Hna), (Ec Hnc).
      apply with_nan_sound. apply singleton_sound; [exact Hp | exact Hm | reflexivity].
Qed.

(** ------------------------------------------------------------------------- *)
(** atan2 ([atan2], float_interval.ml:1053-1075).  Upstream evaluates the     *)
(** libm at the four corners, which assumes a monotone libm atan2 (and widens *)
(** by one ulp in single precision because it is not); the verified          *)
(** transformer keeps the singleton case and the [-pi, pi] bound.             *)
(** ------------------------------------------------------------------------- *)

Definition atan2 (prec emax : Z) (pi_up : flt prec emax) (at2 : bin_fn prec emax)
  (x y : fval prec emax) : fval prec emax :=
  match x, y with
  | FItv b1 e1 n1, FItv b2 e2 n2 =>
      if flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2
      then with_nan prec emax (n1 || n2) (FvalSpec.singleton prec emax (at2 b1 b2))
      else mk_itv prec emax (n1 || n2) (flt_neg prec emax pi_up) pi_up
  | _, _ => FNaN
  end.

Definition nan_prop2 {prec emax : Z} (f : bin_fn prec emax) : Prop :=
  forall a c, (flt_is_nan prec emax a = true \/ flt_is_nan prec emax c = true) ->
  flt_is_nan prec emax (f a c) = true.

Theorem atan2_wf : forall prec emax pi_up (at2 : bin_fn prec emax) x y,
  1 < prec -> prec < emax -> wf (atan2 prec emax pi_up at2 x y).
Proof.
  intros prec emax pi_up at2 [| b1 e1 n1] [| b2 e2 n2] Hp Hm; simpl; try exact I.
  destruct (_ && _); [apply with_nan_wf, singleton_wf; assumption | apply mk_itv_wf; assumption].
Qed.

Theorem atan2_sound : forall prec emax pi_up (at2 : bin_fn prec emax) x y a c,
  1 < prec -> prec < emax ->
  nan_prop2 at2 ->
  (forall a c, flt_is_nan prec emax a = false -> flt_is_nan prec emax c = false ->
     flt_le (flt_neg prec emax pi_up) (at2 a c) /\ flt_le (at2 a c) pi_up) ->
  wf x -> wf y -> gamma x a -> gamma y c -> gamma (atan2 prec emax pi_up at2 x y) (at2 a c).
Proof.
  intros prec emax pi_up at2 x y a c Hp Hm Hnan Hrange Hwx Hwy Ha Hc.
  destruct x as [| b1 e1 n1]; [apply Hnan; left; exact Ha |].
  destruct y as [| b2 e2 n2]; [apply Hnan; right; exact Hc |]. cbn [pow_general atan2].
  destruct (flt_is_nan prec emax a) eqn:Hna.
  - destruct (gamma_itv_rank prec emax b1 e1 a n1 Hp Hm Ha) as [[_ Hn1] | [Hf _]]; [| congruence]. subst n1.
    pose proof (Hnan a c (or_introl Hna)) as Hres.
    destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2); [apply with_nan_sound_nan; [reflexivity | exact Hres] |].
    apply mk_itv_sound; [exact Hp | exact Hm |]. rewrite Hres. reflexivity.
  - destruct (flt_is_nan prec emax c) eqn:Hnc.
    + destruct (gamma_itv_rank prec emax b2 e2 c n2 Hp Hm Hc) as [[_ Hn2] | [Hf _]]; [| congruence]. subst n2.
      pose proof (Hnan a c (or_intror Hnc)) as Hres. rewrite orb_true_r.
      destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2); [apply with_nan_sound_nan; [reflexivity | exact Hres] |].
      apply mk_itv_sound; [exact Hp | exact Hm |]. rewrite Hres. reflexivity.
    + destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2) eqn:Hs.
      * apply andb_true_iff in Hs as [Hs1 Hs2].
        destruct (singleton_pair prec emax b1 e1 b2 e2 a c n1 n2 Hp Hm Hs1 Hs2 Ha Hc) as [Ea [Ec _]].
        rewrite (Ea Hna), (Ec Hnc).
        apply with_nan_sound. apply singleton_sound; [exact Hp | exact Hm | reflexivity].
      * apply mk_itv_sound; [exact Hp | exact Hm |].
        destruct (Hrange a c Hna Hnc) as [H1 H2]. rewrite (flt_le_nan_r _ _ _ _ H1). split; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** fmod ([fmod], [positive_fmod], float_interval.ml:939-987).                 *)
(** Upstream takes [abs y], splits [x] by sign and joins the remainders of     *)
(** each part.  For a non-singleton argument it uses either the bounds of the  *)
(** remainders when [floor (x / y)] is constant ([is_fmod_continuous], which   *)
(** relies on the libm fmod being exact and monotone between the bounds) or    *)
(** the fallback [0 <= fmod x y <= x], [fmod x y < y].  The verified          *)
(** transformer keeps the singleton case and that fallback, with the sign of   *)
(** the remainder taken from the sign of [x] (C99 7.12.10.1).                  *)
(** ------------------------------------------------------------------------- *)

Definition fmod (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  (fm : bin_fn prec emax) (x y : fval prec emax) : fval prec emax :=
  match x, FvalArith.abs prec emax y with
  | FItv b1 e1 n1, FItv b2 e2 n2 =>
      if (flt_eqb prec emax b1 e1 && flt_is_inf prec emax b1)
         || (flt_eqb prec emax b2 e2 && is_zero_flt prec emax b2) then FNaN
      else
        let n := n1 || n2 || flt_is_inf prec emax b1 || flt_is_inf prec emax e1
                 || flt_leb prec emax b2 (flt_pos_zero prec emax) in
        if flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2
        then with_nan prec emax n (FvalSpec.singleton prec emax (fm b1 b2))
        else
          let A := flt_min prec emax
                     (flt_max prec emax (flt_abs prec emax b1) (flt_abs prec emax e1))
                     (flt_prev prec emax Hprec Hmax e2) in
          let lo := if flt_sign prec emax b1 then flt_neg prec emax A else flt_pos_zero prec emax in
          let hi := if flt_sign prec emax e1 then flt_neg_zero prec emax else A in
          mk_itv prec emax n lo hi
  | _, _ => FNaN
  end.

(** Annex F / 7.12.10.1 premises on the libm [fmod]. *)
Definition fmod_nan_spec {prec emax : Z} (fm : bin_fn prec emax) : Prop :=
  forall a c, (flt_is_nan prec emax a = true \/ flt_is_nan prec emax c = true \/
               flt_is_inf prec emax a = true \/ is_zero_flt prec emax c = true) ->
  flt_is_nan prec emax (fm a c) = true.

Definition fmod_abs_spec {prec emax : Z} (fm : bin_fn prec emax) : Prop :=
  forall a c, fm a (flt_abs prec emax c) = fm a c.

Definition fmod_bound_spec {prec emax : Z} (fm : bin_fn prec emax) : Prop :=
  forall a c, flt_is_finite prec emax a = true -> flt_is_nan prec emax c = false ->
  is_zero_flt prec emax c = false ->
  (flt_sign prec emax a = false ->
     flt_le (flt_pos_zero prec emax) (fm a c) /\ flt_le (fm a c) (flt_abs prec emax a) /\
     flt_lt (fm a c) (flt_abs prec emax c)) /\
  (flt_sign prec emax a = true ->
     flt_le (flt_neg prec emax (flt_abs prec emax a)) (fm a c) /\ flt_le (fm a c) (flt_neg_zero prec emax) /\
     flt_lt (flt_neg prec emax (flt_abs prec emax c)) (fm a c)).

Theorem fmod_wf : forall prec emax Hp Hm (fm : bin_fn prec emax) x y,
  wf (fmod prec emax Hp Hm fm x y).
Proof.
  intros prec emax Hp Hm fm x y. unfold fmod.
  destruct x as [| b1 e1 n1]; [exact I |].
  destruct (FvalArith.abs prec emax y) as [| b2 e2 n2]; [exact I |].
  destruct (_ || _); [exact I |].
  destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2);
    [apply with_nan_wf, singleton_wf; assumption | apply mk_itv_wf; assumption].
Qed.

Lemma abs_not_nan : forall prec emax (x : flt prec emax),
  flt_is_nan prec emax x = false -> flt_is_nan prec emax (flt_abs prec emax x) = false.
Proof. intros. rewrite flt_abs_is_nan. assumption. Qed.

Theorem fmod_sound : forall prec emax Hp Hm (fm : bin_fn prec emax) x y a c0,
  fmod_nan_spec fm -> fmod_abs_spec fm -> fmod_bound_spec fm ->
  wf x -> wf y -> gamma x a -> gamma y c0 ->
  gamma (fmod prec emax Hp Hm fm x y) (fm a c0).
Proof.
  intros prec emax Hp Hm fm x y a c0 FMN FMA FMB Hwx Hwy Ha Hc0.
  pose proof (flt_max_mag_ge_1 prec emax Hp Hm) as HM.
  rewrite <- (FMA a c0).
  set (c := flt_abs prec emax c0).
  assert (Hc : gamma (FvalArith.abs prec emax y) c) by (apply abs_sound; assumption).
  assert (Hnc_iff : flt_is_nan prec emax c = flt_is_nan prec emax c0) by apply flt_abs_is_nan.
  unfold fmod.
  destruct x as [| b1 e1 n1]; [apply FMN; left; exact Ha |].
  destruct (FvalArith.abs prec emax y) as [| b2 e2 n2] eqn:Hay; [apply FMN; right; left; exact Hc |].
  (* Ranks of every concrete operand. *)
  destruct (gamma_itv_rank prec emax b1 e1 a n1 Hp Hm Ha) as [[Hna Hn1] | [Hna [Hnb1 [Hne1 Ra]]]];
  destruct (gamma_itv_rank prec emax b2 e2 c n2 Hp Hm Hc) as [[Hnc Hn2] | [Hnc [Hnb2 [Hne2 Rc]]]].
  - pose proof (FMN a c (or_introl Hna)) as Hres. subst n1.
    destruct ((flt_eqb prec emax b1 e1 && flt_is_inf prec emax b1) || (flt_eqb prec emax b2 e2 && is_zero_flt prec emax b2)); [exact Hres |]. simpl orb.
    destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2);
      [apply with_nan_sound_nan; [reflexivity | exact Hres] | apply mk_itv_sound; [exact Hp | exact Hm |]; rewrite Hres; reflexivity].
  - pose proof (FMN a c (or_introl Hna)) as Hres. subst n1.
    destruct ((flt_eqb prec emax b1 e1 && flt_is_inf prec emax b1) || (flt_eqb prec emax b2 e2 && is_zero_flt prec emax b2)); [exact Hres |]. simpl orb.
    destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2);
      [apply with_nan_sound_nan; [reflexivity | exact Hres] | apply mk_itv_sound; [exact Hp | exact Hm |]; rewrite Hres; reflexivity].
  - pose proof (FMN a c (or_intror (or_introl Hnc))) as Hres. subst n2.
    destruct ((flt_eqb prec emax b1 e1 && flt_is_inf prec emax b1) || (flt_eqb prec emax b2 e2 && is_zero_flt prec emax b2)); [exact Hres |]. rewrite orb_true_r. simpl orb.
    destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2);
      [apply with_nan_sound_nan; [reflexivity | exact Hres] | apply mk_itv_sound; [exact Hp | exact Hm |]; rewrite Hres; reflexivity].
  - (* Both operands are numbers. *)
    assert (Hrc1 : 1 <= flt_rank prec emax c).
    { unfold c. rewrite Hnc_iff in Hnc. rewrite rank_abs by assumption.
      destruct (Z.leb_spec (flt_rank prec emax c0) 0); lia. }
    destruct (flt_is_inf prec emax a || is_zero_flt prec emax c) eqn:Hspecial.
    + (* inf x or zero y: NaN, which the flag covers *)
      assert (Hres : flt_is_nan prec emax (fm a c) = true).
      { apply FMN. apply orb_true_iff in Hspecial. destruct Hspecial as [H | H]; [right; right; left | right; right; right]; exact H. }
      destruct ((flt_eqb prec emax b1 e1 && flt_is_inf prec emax b1) || (flt_eqb prec emax b2 e2 && is_zero_flt prec emax b2)); [exact Hres |].
      assert (Hflag : n1 || n2 || flt_is_inf prec emax b1 || flt_is_inf prec emax e1
                      || flt_leb prec emax b2 (flt_pos_zero prec emax) = true).
      { apply orb_true_iff in Hspecial. destruct Hspecial as [Hi | Hz].
        - rewrite rank_is_inf in Hi by assumption.
          rewrite (rank_is_inf prec emax b1 Hp Hm Hnb1), (rank_is_inf prec emax e1 Hp Hm Hne1).
          pose proof (flt_rank_bounds prec emax b1 Hp Hm Hnb1). pose proof (flt_rank_bounds prec emax e1 Hp Hm Hne1).
          apply orb_true_iff in Hi. destruct Hi as [Hi | Hi]; apply Z.eqb_eq in Hi.
          + apply orb_true_iff; left. apply orb_true_iff; left. apply orb_true_iff; right.
            apply orb_true_iff; left. apply Z.eqb_eq. lia.
          + apply orb_true_iff; left. apply orb_true_iff; right.
            apply orb_true_iff; right. apply Z.eqb_eq. lia.
        - rewrite rank_is_zero in Hz by assumption.
          apply orb_true_iff; right. rewrite flt_leb_rank, rank_pos_zero by assumption.
          apply Z.leb_le. apply orb_true_iff in Hz. destruct Hz as [Hz | Hz]; apply Z.eqb_eq in Hz; lia. }
      rewrite Hflag.
      destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2);
        [apply with_nan_sound_nan; [reflexivity | exact Hres] | apply mk_itv_sound; [exact Hp | exact Hm |]; rewrite Hres; reflexivity].
    + apply orb_false_iff in Hspecial. destruct Hspecial as [Hia Hzc].
      assert (Hfa : flt_is_finite prec emax a = true) by (apply flt_is_finite_spec; split; assumption).
      destruct (FMB a c Hfa Hnc Hzc) as [Hpos Hneg].
      rewrite rank_is_zero in Hzc by assumption.
      apply orb_false_iff in Hzc. destruct Hzc as [Hz1 Hz0]. apply Z.eqb_neq in Hz1. apply Z.eqb_neq in Hz0.
      destruct ((flt_eqb prec emax b1 e1 && flt_is_inf prec emax b1)
                || (flt_eqb prec emax b2 e2 && is_zero_flt prec emax b2)) eqn:Hguard.
      { exfalso. apply orb_true_iff in Hguard. destruct Hguard as [G | G]; apply andb_true_iff in G as [G1 G2];
        rewrite flt_eqb_rank in G1 by assumption; apply Z.eqb_eq in G1.
        - rewrite rank_is_inf in G2, Hia by assumption.
          apply orb_false_iff in Hia. destruct Hia as [Hi1 Hi2]. apply Z.eqb_neq in Hi1. apply Z.eqb_neq in Hi2.
          apply orb_true_iff in G2. destruct G2 as [G2 | G2]; apply Z.eqb_eq in G2; lia.
        - rewrite rank_is_zero in G2 by assumption.
          apply orb_true_iff in G2. destruct G2 as [G2 | G2]; apply Z.eqb_eq in G2; lia. }
      destruct (flt_eqb prec emax b1 e1 && flt_eqb prec emax b2 e2) eqn:Hs.
      { apply andb_true_iff in Hs as [Hs1 Hs2].
        rewrite flt_eqb_rank in Hs1, Hs2 by assumption. apply Z.eqb_eq in Hs1. apply Z.eqb_eq in Hs2.
        assert (Ea : a = b1) by (apply flt_rank_inj; [exact Hp | exact Hm | lia]).
        assert (Ec : c = b2) by (apply flt_rank_inj; [exact Hp | exact Hm | lia]).
        rewrite Ea, Ec. apply with_nan_sound. apply singleton_sound; [exact Hp | exact Hm | reflexivity]. }
      (* Fallback interval. *)
      pose proof (flt_prev_rank prec emax Hp Hm e2 Hne2) as [Hnp Rp].
      set (A := flt_min prec emax (flt_max prec emax (flt_abs prec emax b1) (flt_abs prec emax e1))
                  (flt_prev prec emax Hp Hm e2)).
      assert (HnA : flt_is_nan prec emax A = false)
        by (apply flt_min_is_nan; [apply flt_max_is_nan; apply abs_not_nan; assumption | exact Hnp]).
      assert (RA : flt_rank prec emax A =
                   Z.min (Z.max (if flt_rank prec emax b1 <=? 0 then 1 - flt_rank prec emax b1 else flt_rank prec emax b1)
                                (if flt_rank prec emax e1 <=? 0 then 1 - flt_rank prec emax e1 else flt_rank prec emax e1))
                         (Z.max (- (flt_max_mag prec emax + 1)) (flt_rank prec emax e2 - 1))).
      { unfold A. rewrite rank_min, rank_max, !rank_abs by assumption. rewrite Rp. reflexivity. }
      apply mk_itv_sound; [exact Hp | exact Hm |].
      rewrite (rank_sign prec emax b1 Hp Hm Hnb1), (rank_sign prec emax e1 Hp Hm Hne1).
      destruct (Z.leb_spec (flt_rank prec emax a) 0) as [Hsa | Hsa].
      * (* a <= -0: remainder in [-|a|, -0] and above -|c| *)
        destruct (Hneg (eq_trans (rank_sign prec emax a Hp Hm Hna) (proj2 (Z.leb_le _ _) Hsa))) as [N1 [N2 N3]].
        apply (flt_le_rank prec emax _ _ Hp Hm) in N1. apply (flt_le_rank prec emax _ _ Hp Hm) in N2.
        apply (flt_lt_rank prec emax _ _ Hp Hm) in N3.
        destruct N1 as [_ [Hnr N1]]. destruct N2 as [_ [_ N2]]. destruct N3 as [_ [_ N3]].
        rewrite rank_neg in N1 by (apply abs_not_nan; assumption). rewrite (rank_abs prec emax a Hp Hm Hna) in N1.
        rewrite rank_neg in N3 by (apply abs_not_nan; assumption). rewrite (rank_abs prec emax c Hp Hm Hnc) in N3.
        rewrite rank_neg_zero in N2. rewrite Hnr.
        destruct (Z.leb_spec (flt_rank prec emax b1) 0); [| lia].
        destruct (Z.leb_spec (flt_rank prec emax e1) 0);
        destruct (Z.leb_spec (flt_rank prec emax a) 0); try lia;
        destruct (Z.leb_spec (flt_rank prec emax c) 0); try lia;
        split; apply (flt_le_rank prec emax _ _ Hp Hm); (repeat split); try assumption;
          try (rewrite flt_neg_is_nan; assumption);
          try (rewrite rank_neg by assumption); try rewrite rank_neg_zero; lia.
      * (* a >= +0: remainder in [+0, |a|] and below |c| *)
        destruct (Hpos (eq_trans (rank_sign prec emax a Hp Hm Hna) (proj2 (Z.leb_gt _ _) Hsa))) as [P1 [P2 P3]].
        apply (flt_le_rank prec emax _ _ Hp Hm) in P1. apply (flt_le_rank prec emax _ _ Hp Hm) in P2.
        apply (flt_lt_rank prec emax _ _ Hp Hm) in P3.
        destruct P1 as [_ [Hnr P1]]. destruct P2 as [_ [_ P2]]. destruct P3 as [_ [_ P3]].
        rewrite (rank_abs prec emax a Hp Hm Hna) in P2. rewrite (rank_abs prec emax c Hp Hm Hnc) in P3.
        rewrite rank_pos_zero in P1. rewrite Hnr.
        destruct (Z.leb_spec (flt_rank prec emax e1) 0); [lia |].
        destruct (Z.leb_spec (flt_rank prec emax a) 0); [lia |].
        destruct (Z.leb_spec (flt_rank prec emax c) 0); [lia |].
        destruct (Z.leb_spec (flt_rank prec emax b1) 0);
        split; apply (flt_le_rank prec emax _ _ Hp Hm); (repeat split); try assumption;
          try (rewrite flt_neg_is_nan; assumption);
          try (rewrite rank_neg by assumption); try rewrite rank_pos_zero; lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** Exact transformers reused from FvalVerified (Flocq-backed).                *)
(** ------------------------------------------------------------------------- *)

Definition fabs (prec emax : Z) (v : fval prec emax) : fval prec emax := FvalArith.abs prec emax v.

Theorem fabs_sound : forall prec emax (v : fval prec emax) x,
  1 < prec -> prec < emax -> wf v -> gamma v x -> gamma (fabs prec emax v) (flt_abs prec emax x).
Proof. intros. apply abs_sound; assumption. Qed.

Theorem fabs_wf : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v -> wf (fabs prec emax v).
Proof. intros. apply abs_wf; assumption. Qed.
