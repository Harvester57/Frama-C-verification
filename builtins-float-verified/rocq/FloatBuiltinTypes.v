From Stdlib Require Import ZArith Lia Bool List.
From Flocq Require Import IEEE754.BinarySingleNaN.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalArith.
Import ListNotations.

Open Scope Z_scope.

(** * Shared vocabulary of BuiltinsFloat_core.

    Floating-point values are the binary floats of FvalVerified ([flt prec emax],
    Flocq [BinarySingleNaN]); abstract values are FvalVerified [fval]s
    ([FNaN | FItv lo hi has_nan], concretization [gamma], invariant [wf]).

    The elementary functions of the C library (exp, log, pow, fmod, cos, ...)
    have no Flocq definition.  They are therefore never postulated: every
    transformer takes the libm function as an explicit argument ([un_fn] or
    [bin_fn]), and every soundness theorem states the C99 Annex F facts it
    relies on as explicit premises over that argument ([mono_on], [nan_prop1],
    ...).  The OCaml side instantiates the arguments with the host libm; the
    premise list is the elementary-math part of the trusted base (TCB_AUDIT.md). *)

Definition un_fn (prec emax : Z) : Type := flt prec emax -> flt prec emax.
Definition bin_fn (prec emax : Z) : Type := flt prec emax -> flt prec emax -> flt prec emax.

(** ------------------------------------------------------------------------- *)
(** Order helpers (all reduce to the integer rank of FvalFloat).               *)
(** ------------------------------------------------------------------------- *)

Ltac rank_all prec emax Hprec Hmax :=
  repeat match goal with
  | H : flt_le _ _ |- _ => apply (proj1 (flt_le_rank_iff prec emax _ _ Hprec Hmax)) in H;
                           destruct H as [? [? ?]]
  | H : flt_lt _ _ |- _ => apply (proj1 (flt_lt_rank_iff prec emax _ _ Hprec Hmax)) in H;
                           destruct H as [? [? ?]]
  | |- flt_le _ _ => apply (proj2 (flt_le_rank_iff prec emax _ _ Hprec Hmax)); repeat split
  | |- flt_lt _ _ => apply (proj2 (flt_lt_rank_iff prec emax _ _ Hprec Hmax)); repeat split
  end.

Lemma flt_le_nan_l : forall prec emax (x y : flt prec emax),
  flt_le x y -> flt_is_nan prec emax x = false.
Proof. intros prec emax x y [H _]. exact H. Qed.

Lemma flt_le_nan_r : forall prec emax (x y : flt prec emax),
  flt_le x y -> flt_is_nan prec emax y = false.
Proof. intros prec emax x y [_ [H _]]. exact H. Qed.

Lemma flt_ltb_true : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_ltb prec emax x y = true -> flt_lt x y.
Proof.
  intros prec emax x y Hp Hm Hx Hy H. apply (flt_ltb_lt prec emax x y Hp Hm Hx Hy). exact H.
Qed.

Lemma flt_ltb_false : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_ltb prec emax x y = false -> flt_le y x.
Proof.
  intros prec emax x y Hp Hm Hx Hy H.
  destruct (flt_le_total prec emax y x Hp Hm Hy Hx) as [Hle | Hle]; [exact Hle |].
  rank_all prec emax Hp Hm; try assumption.
  destruct (Z.eq_dec (flt_rank prec emax x) (flt_rank prec emax y)) as [E | E]; [lia |].
  assert (Hlt : flt_lt x y) by (rank_all prec emax Hp Hm; try assumption; lia).
  apply (flt_ltb_lt prec emax x y Hp Hm Hx Hy) in Hlt. congruence.
Qed.

Lemma flt_leb_true : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_leb prec emax x y = true -> flt_le x y.
Proof.
  intros prec emax x y Hp Hm Hx Hy H. apply (flt_leb_le prec emax x y Hp Hm Hx Hy). exact H.
Qed.

Lemma flt_leb_false : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_leb prec emax x y = false -> flt_lt y x.
Proof.
  intros prec emax x y Hp Hm Hx Hy H.
  destruct (flt_le_total prec emax x y Hp Hm Hx Hy) as [Hle | Hle].
  - apply (flt_leb_le prec emax x y Hp Hm Hx Hy) in Hle. congruence.
  - rank_all prec emax Hp Hm; try assumption.
    destruct (Z.eq_dec (flt_rank prec emax x) (flt_rank prec emax y)) as [E | E]; [| lia].
    assert (Hle' : flt_le x y) by (rank_all prec emax Hp Hm; try assumption; lia).
    apply (flt_leb_le prec emax x y Hp Hm Hx Hy) in Hle'. congruence.
Qed.

Lemma flt_le_lt_trans : forall prec emax (x y z : flt prec emax),
  1 < prec -> prec < emax -> flt_le x y -> flt_lt y z -> flt_lt x z.
Proof. intros prec emax x y z Hp Hm H1 H2. rank_all prec emax Hp Hm; try assumption; lia. Qed.

Lemma flt_lt_le_trans : forall prec emax (x y z : flt prec emax),
  1 < prec -> prec < emax -> flt_lt x y -> flt_le y z -> flt_lt x z.
Proof. intros prec emax x y z Hp Hm H1 H2. rank_all prec emax Hp Hm; try assumption; lia. Qed.

Lemma flt_lt_or_le : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = false -> flt_is_nan prec emax y = false ->
  flt_lt x y \/ flt_le y x.
Proof.
  intros prec emax x y Hp Hm Hx Hy.
  destruct (flt_ltb prec emax x y) eqn:E.
  - left. apply flt_ltb_true; assumption.
  - right. apply flt_ltb_false; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** Constants.                                                                 *)
(** ------------------------------------------------------------------------- *)

Definition f_one (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) : flt prec emax :=
  flt_of_Z prec emax Hprec Hmax mode_NE 1.

Definition f_minus_one (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax) : flt prec emax :=
  flt_neg prec emax (f_one prec emax Hprec Hmax).

Lemma f_one_not_nan : forall prec emax Hprec Hmax,
  flt_is_nan prec emax (f_one prec emax Hprec Hmax) = false.
Proof. intros. apply flt_of_Z_is_not_nan. Qed.

Lemma f_minus_one_not_nan : forall prec emax Hprec Hmax,
  flt_is_nan prec emax (f_minus_one prec emax Hprec Hmax) = false.
Proof. intros. unfold f_minus_one. rewrite flt_neg_is_nan. apply f_one_not_nan. Qed.

(** Zero test usable in extracted code (no pattern matching on floats). *)
Definition is_zero_flt (prec emax : Z) (x : flt prec emax) : bool :=
  flt_eqb prec emax x (flt_pos_zero prec emax) || flt_eqb prec emax x (flt_neg_zero prec emax).

(** ------------------------------------------------------------------------- *)
(** Integer-rank characterizations (every order fact then closes with lia).    *)
(** ------------------------------------------------------------------------- *)

Lemma rank_neg_zero : forall prec emax, flt_rank prec emax (flt_neg_zero prec emax) = 0.
Proof. reflexivity. Qed.

Lemma rank_pos_zero : forall prec emax, flt_rank prec emax (flt_pos_zero prec emax) = 1.
Proof. reflexivity. Qed.

Lemma rank_nan : forall prec emax,
  flt_rank prec emax (flt_nan prec emax) = - (flt_max_mag prec emax + 2).
Proof. reflexivity. Qed.

Lemma rank_pos_inf : forall prec emax,
  flt_rank prec emax (flt_pos_inf prec emax) = flt_max_mag prec emax + 2.
Proof. reflexivity. Qed.

Lemma rank_neg_inf : forall prec emax,
  flt_rank prec emax (flt_neg_inf prec emax) = - (flt_max_mag prec emax + 1).
Proof. reflexivity. Qed.

Lemma flt_eqb_rank : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_eqb prec emax x y = Z.eqb (flt_rank prec emax x) (flt_rank prec emax y).
Proof.
  intros prec emax x y Hp Hm. unfold flt_eqb. rewrite flt_total_compare_rank by assumption.
  destruct (Z.compare_spec (flt_rank prec emax x) (flt_rank prec emax y)); symmetry;
    [apply Z.eqb_eq | apply Z.eqb_neq | apply Z.eqb_neq]; lia.
Qed.

Lemma flt_leb_rank : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_leb prec emax x y = Z.leb (flt_rank prec emax x) (flt_rank prec emax y).
Proof.
  intros prec emax x y Hp Hm. unfold flt_leb. rewrite flt_total_compare_rank by assumption.
  destruct (Z.compare_spec (flt_rank prec emax x) (flt_rank prec emax y)); symmetry;
    [apply Z.leb_le | apply Z.leb_le | apply Z.leb_gt]; lia.
Qed.

Lemma flt_ltb_rank : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_ltb prec emax x y = Z.ltb (flt_rank prec emax x) (flt_rank prec emax y).
Proof.
  intros prec emax x y Hp Hm. unfold flt_ltb. rewrite flt_total_compare_rank by assumption.
  destruct (Z.compare_spec (flt_rank prec emax x) (flt_rank prec emax y)); symmetry;
    [apply Z.ltb_ge | apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma flt_nan_rank : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  flt_is_nan prec emax x = Z.eqb (flt_rank prec emax x) (- (flt_max_mag prec emax + 2)).
Proof.
  intros prec emax x Hp Hm.
  destruct (flt_is_nan prec emax x) eqn:Hx.
  - apply flt_is_nan_iff in Hx. subst x. symmetry. apply Z.eqb_eq. reflexivity.
  - pose proof (flt_rank_bounds prec emax x Hp Hm Hx). symmetry. apply Z.eqb_neq. lia.
Qed.

Lemma rank_min : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_rank prec emax (flt_min prec emax x y) = Z.min (flt_rank prec emax x) (flt_rank prec emax y).
Proof.
  intros prec emax x y Hp Hm. unfold flt_min. rewrite flt_leb_rank by assumption.
  destruct (Z.leb_spec (flt_rank prec emax x) (flt_rank prec emax y)); lia.
Qed.

Lemma rank_max : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_rank prec emax (flt_max prec emax x y) = Z.max (flt_rank prec emax x) (flt_rank prec emax y).
Proof.
  intros prec emax x y Hp Hm. unfold flt_max. rewrite flt_leb_rank by assumption.
  destruct (Z.leb_spec (flt_rank prec emax x) (flt_rank prec emax y)); lia.
Qed.

Lemma rank_abs : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax -> flt_is_nan prec emax x = false ->
  flt_rank prec emax (flt_abs prec emax x) =
  if flt_rank prec emax x <=? 0 then 1 - flt_rank prec emax x else flt_rank prec emax x.
Proof.
  intros prec emax x Hp Hm Hx.
  pose proof (flt_max_mag_ge_1 prec emax Hp Hm) as Hmg.
  destruct x as [[] | [] | | [] m e H]; unfold flt_abs, flt_rank, Babs; simpl in Hx; try discriminate;
    try (pose proof (mag_rank_bounds prec emax m e Hp Hm H));
    match goal with |- context [?a <=? ?b] => destruct (Z.leb_spec a b) end; lia.
Qed.

Lemma rank_sign : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax -> flt_is_nan prec emax x = false ->
  flt_sign prec emax x = (flt_rank prec emax x <=? 0).
Proof.
  intros prec emax x Hp Hm Hx.
  pose proof (flt_max_mag_ge_1 prec emax Hp Hm) as Hmg.
  destruct x as [[] | [] | | [] m e H]; unfold flt_sign, flt_rank, Bsign; simpl in Hx; try discriminate;
    try (pose proof (mag_rank_bounds prec emax m e Hp Hm H));
    symmetry; first [apply Z.leb_le | apply Z.leb_gt]; lia.
Qed.

Lemma rank_is_inf : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax -> flt_is_nan prec emax x = false ->
  flt_is_inf prec emax x =
  (Z.eqb (flt_rank prec emax x) (- (flt_max_mag prec emax + 1)) ||
   Z.eqb (flt_rank prec emax x) (flt_max_mag prec emax + 2)).
Proof.
  intros prec emax x Hp Hm Hx.
  pose proof (flt_max_mag_ge_1 prec emax Hp Hm) as Hmg.
  destruct x as [[] | [] | | [] m e H]; unfold flt_is_inf, flt_rank; simpl in Hx; try discriminate;
    try (pose proof (mag_rank_bounds prec emax m e Hp Hm H));
    symmetry; first [apply orb_true_iff; first [left; apply Z.eqb_eq; lia | right; apply Z.eqb_eq; lia]
                    | apply orb_false_iff; split; apply Z.eqb_neq; lia].
Qed.

Lemma rank_is_zero : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  is_zero_flt prec emax x =
  (Z.eqb (flt_rank prec emax x) 1 || Z.eqb (flt_rank prec emax x) 0).
Proof.
  intros prec emax x Hp Hm. unfold is_zero_flt. rewrite !flt_eqb_rank by assumption. reflexivity.
Qed.

Lemma rank_neg : forall prec emax (x : flt prec emax),
  flt_is_nan prec emax x = false ->
  flt_rank prec emax (flt_neg prec emax x) = 1 - flt_rank prec emax x.
Proof. intros. apply flt_neg_rank. assumption. Qed.

Lemma flt_le_rank : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_le x y <->
  (flt_is_nan prec emax x = false /\ flt_is_nan prec emax y = false /\
   flt_rank prec emax x <= flt_rank prec emax y).
Proof. intros. apply flt_le_rank_iff; assumption. Qed.

Lemma flt_lt_rank : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  flt_lt x y <->
  (flt_is_nan prec emax x = false /\ flt_is_nan prec emax y = false /\
   flt_rank prec emax x < flt_rank prec emax y).
Proof. intros. apply flt_lt_rank_iff; assumption. Qed.

(** ------------------------------------------------------------------------- *)
(** Total interval constructor.  Upstream [FRange.inject] aborts with          *)
(** [Kernel.fatal] on ill-formed bounds; the verified constructor falls back   *)
(** to [top] instead, so every transformer below is total.                     *)
(** ------------------------------------------------------------------------- *)

Definition mk_itv (prec emax : Z) (has_nan : bool) (lo hi : flt prec emax) : fval prec emax :=
  if flt_is_nan prec emax lo || flt_is_nan prec emax hi then FvalSpec.top prec emax
  else if flt_leb prec emax lo hi then FItv lo hi has_nan
  else FvalSpec.top prec emax.

Lemma top_gamma : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax -> gamma (FvalSpec.top prec emax) x.
Proof.
  intros prec emax x Hp Hm. unfold gamma, FvalSpec.top.
  destruct (flt_is_nan prec emax x) eqn:Hx; [reflexivity |].
  split; [apply flt_neg_inf_le | apply flt_le_pos_inf]; assumption.
Qed.

Lemma top_wf : forall prec emax, 1 < prec -> prec < emax -> wf (FvalSpec.top prec emax).
Proof.
  intros prec emax Hp Hm. unfold wf, FvalSpec.top.
  apply flt_neg_inf_le; [exact Hp | exact Hm | reflexivity].
Qed.

Lemma mk_itv_wf : forall prec emax (n : bool) (lo hi : flt prec emax),
  1 < prec -> prec < emax -> wf (mk_itv prec emax n lo hi).
Proof.
  intros prec emax n lo hi Hp Hm. unfold mk_itv.
  destruct (flt_is_nan prec emax lo) eqn:Hl; [apply top_wf; assumption |].
  destruct (flt_is_nan prec emax hi) eqn:Hh; [apply top_wf; assumption |].
  simpl. destruct (flt_leb prec emax lo hi) eqn:E; [| apply top_wf; assumption].
  apply flt_leb_true; assumption.
Qed.

Lemma mk_itv_sound : forall prec emax (n : bool) (lo hi x : flt prec emax),
  1 < prec -> prec < emax ->
  (if flt_is_nan prec emax x then n = true else flt_le lo x /\ flt_le x hi) ->
  gamma (mk_itv prec emax n lo hi) x.
Proof.
  intros prec emax n lo hi x Hp Hm Hx. unfold mk_itv.
  destruct (flt_is_nan prec emax lo || flt_is_nan prec emax hi); [apply top_gamma; assumption |].
  destruct (flt_leb prec emax lo hi); [| apply top_gamma; assumption].
  unfold gamma. exact Hx.
Qed.

(** ------------------------------------------------------------------------- *)
(** C99 Annex F premises over libm arguments.                                  *)
(** ------------------------------------------------------------------------- *)

(** [f] maps NaN to NaN (F.10: NaN arguments give NaN results). *)
Definition nan_prop1 {prec emax : Z} (f : un_fn prec emax) : Prop :=
  forall x, flt_is_nan prec emax x = true -> flt_is_nan prec emax (f x) = true.

(** [f] is non-decreasing (total order, -0 < +0) and NaN-free on [lo, hi]. *)
Definition mono_on {prec emax : Z} (lo hi : flt prec emax) (f : un_fn prec emax) : Prop :=
  forall x y, flt_le lo x -> flt_le x y -> flt_le y hi -> flt_le (f x) (f y).

(** [f] is non-increasing and NaN-free on [lo, hi]. *)
Definition anti_on {prec emax : Z} (lo hi : flt prec emax) (f : un_fn prec emax) : Prop :=
  forall x y, flt_le lo x -> flt_le x y -> flt_le y hi -> flt_le (f y) (f x).

(** [f] gives NaN on every non-NaN argument strictly below [b]. *)
Definition nan_below {prec emax : Z} (b : flt prec emax) (f : un_fn prec emax) : Prop :=
  forall x, flt_is_nan prec emax x = false -> flt_lt x b -> flt_is_nan prec emax (f x) = true.

(** [f] gives NaN on every non-NaN argument strictly above [b]. *)
Definition nan_above {prec emax : Z} (b : flt prec emax) (f : un_fn prec emax) : Prop :=
  forall x, flt_is_nan prec emax x = false -> flt_lt b x -> flt_is_nan prec emax (f x) = true.

(** Mode of [-warn-special-float]. *)
Inductive special_float_mode : Type :=
| SF_None
| SF_NaN
| SF_NonFinite.

(** A concrete result is kept by the mode (the builtin removes the others,
    whose alarms are emitted by the libc preconditions). *)
Definition mode_allows (prec emax : Z) (m : special_float_mode) (r : flt prec emax) : bool :=
  match m with
  | SF_None => true
  | SF_NaN => negb (flt_is_nan prec emax r)
  | SF_NonFinite => flt_is_finite prec emax r
  end.
