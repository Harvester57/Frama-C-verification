From Stdlib Require Import ZArith Lia Bool List.
From FvalVerified Require Export FvalFloat.

Open Scope Z_scope.

(** Core abstract domain types matching the shared OCaml FVAL_CORE signature.
    The term indices [prec emax : Z] are erased during OCaml extraction,
    producing [type fval = FNaN | FItv of Float_shim.t * Float_shim.t * bool]
    with zero [Obj.magic]. *)

Inductive fval (prec emax : Z) : Type :=
| FNaN : fval prec emax
| FItv : flt prec emax -> flt prec emax -> bool -> fval prec emax.

Arguments FNaN {prec emax}.
Arguments FItv {prec emax} _ _ _.

Inductive or_bottom (A : Type) : Type :=
| Bottom : or_bottom A
| Value : A -> or_bottom A.

Arguments Bottom {A}.
Arguments Value {A} _.

Inductive truth : Type :=
| True : truth
| False : truth
| Unknown : truth.

(** Well-formedness invariant and concretization-only semantics. *)

Definition wf {prec emax : Z} (v : fval prec emax) : Prop :=
  match v with
  | FNaN => Logic.True
  | FItv lo hi _ => flt_le lo hi
  end.

Definition gamma {prec emax : Z} (v : fval prec emax) (x : flt prec emax) : Prop :=
  match v with
  | FNaN => flt_is_nan prec emax x = true
  | FItv lo hi has_nan =>
      if flt_is_nan prec emax x then has_nan = true
      else flt_le lo x /\ flt_le x hi
  end.

Lemma wf_nonempty : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax ->
  wf v -> exists x, gamma v x.
Proof.
  intros prec emax v Hprec Hmax Hwf.
  destruct v as [| lo hi has_nan].
  - exists (flt_nan prec emax). reflexivity.
  - destruct Hwf as [Hlo [Hhi Hc]].
    exists lo. unfold gamma. rewrite Hlo.
    split; [apply flt_le_refl; assumption | repeat split; assumption].
Qed.

(** Core constants and constructors. *)

Definition nan (prec emax : Z) : fval prec emax :=
  FNaN.

Definition pos_infinity (prec emax : Z) : fval prec emax :=
  FItv (flt_pos_inf prec emax) (flt_pos_inf prec emax) false.

Definition neg_infinity (prec emax : Z) : fval prec emax :=
  FItv (flt_neg_inf prec emax) (flt_neg_inf prec emax) false.

Definition singleton (prec emax : Z) (x : flt prec emax) : fval prec emax :=
  if flt_is_nan prec emax x then FNaN
  else FItv x x false.

Definition inject (prec emax : Z) (has_nan : bool) (lo hi : flt prec emax)
  : or_bottom (fval prec emax) :=
  if flt_is_nan prec emax lo || flt_is_nan prec emax hi then Bottom
  else if flt_leb prec emax lo hi then Value (FItv lo hi has_nan)
  else Bottom.

Definition top (prec emax : Z) : fval prec emax :=
  FItv (flt_neg_inf prec emax) (flt_pos_inf prec emax) true.

Definition top_finite (prec emax : Z) (Hprec : 1 < prec) (Hmax : prec < emax)
  : fval prec emax :=
  FItv (flt_min_fin prec emax Hprec Hmax) (flt_max_fin prec emax Hprec Hmax) false.

Definition add_nan {prec emax : Z} (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FNaN
  | FItv lo hi _ => FItv lo hi true
  end.

Definition add_pos_infinity (prec emax : Z) (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FItv (flt_pos_inf prec emax) (flt_pos_inf prec emax) true
  | FItv lo _ has_nan => FItv lo (flt_pos_inf prec emax) has_nan
  end.

Definition add_neg_infinity (prec emax : Z) (v : fval prec emax) : fval prec emax :=
  match v with
  | FNaN => FItv (flt_neg_inf prec emax) (flt_neg_inf prec emax) true
  | FItv _ hi has_nan => FItv (flt_neg_inf prec emax) hi has_nan
  end.

(** Abstract predicates. *)

Definition is_finite (prec emax : Z) (v : fval prec emax) : truth :=
  match v with
  | FNaN => False
  | FItv lo hi has_nan =>
      if flt_eqb prec emax hi (flt_neg_inf prec emax) ||
         flt_eqb prec emax lo (flt_pos_inf prec emax) then False
      else if has_nan ||
              flt_eqb prec emax lo (flt_neg_inf prec emax) ||
              flt_eqb prec emax hi (flt_pos_inf prec emax) then Unknown
      else True
  end.

Definition is_infinite (prec emax : Z) (v : fval prec emax) : truth :=
  match v with
  | FNaN => False
  | FItv lo hi has_nan =>
      if flt_is_inf prec emax lo || flt_is_inf prec emax hi then
        if flt_eqb prec emax lo hi && negb has_nan then True
        else Unknown
      else False
  end.

Definition is_not_nan (prec emax : Z) (v : fval prec emax) : truth :=
  match v with
  | FNaN => False
  | FItv _ _ has_nan => if has_nan then Unknown else True
  end.

Definition is_negative (prec emax : Z) (v : fval prec emax) : truth :=
  match v with
  | FNaN => Unknown
  | FItv lo hi has_nan =>
      if has_nan then Unknown
      else if flt_sign prec emax hi then True
      else if negb (flt_sign prec emax lo) then False
      else Unknown
  end.

Definition contains_pos_zero (prec emax : Z) (v : fval prec emax) : bool :=
  match v with
  | FNaN => false
  | FItv lo hi _ =>
      flt_leb prec emax lo (flt_pos_zero prec emax) &&
      flt_leb prec emax (flt_pos_zero prec emax) hi
  end.

Definition contains_neg_zero (prec emax : Z) (v : fval prec emax) : bool :=
  match v with
  | FNaN => false
  | FItv lo hi _ =>
      flt_leb prec emax lo (flt_neg_zero prec emax) &&
      flt_leb prec emax (flt_neg_zero prec emax) hi
  end.

Definition contains_a_zero (prec emax : Z) (v : fval prec emax) : bool :=
  contains_neg_zero prec emax v || contains_pos_zero prec emax v.

Definition contains_non_zero (prec emax : Z) (v : fval prec emax) : bool :=
  match v with
  | FNaN => true
  | FItv lo hi has_nan =>
      has_nan ||
      flt_ltb prec emax lo (flt_neg_zero prec emax) ||
      flt_ltb prec emax (flt_pos_zero prec emax) hi
  end.

Definition contains_pos_infinity (prec emax : Z) (v : fval prec emax) : bool :=
  match v with
  | FNaN => false
  | FItv _ hi _ => flt_eqb prec emax hi (flt_pos_inf prec emax)
  end.

Definition contains_neg_infinity (prec emax : Z) (v : fval prec emax) : bool :=
  match v with
  | FNaN => false
  | FItv lo _ _ => flt_eqb prec emax lo (flt_neg_inf prec emax)
  end.

Definition contains_nan (prec emax : Z) (v : fval prec emax) : bool :=
  match v with
  | FNaN => true
  | FItv _ _ has_nan => has_nan
  end.

(** Well-formedness and soundness theorems (all purely discrete / axiom-free). *)

Theorem nan_wf : forall prec emax, wf (nan prec emax).
Proof. intros. exact I. Qed.

Theorem nan_sound : forall prec emax (x : flt prec emax),
  gamma (nan prec emax) x <-> flt_is_nan prec emax x = true.
Proof. intros. reflexivity. Qed.

Theorem pos_infinity_wf : forall prec emax,
  1 < prec -> prec < emax -> wf (pos_infinity prec emax).
Proof.
  intros prec emax Hprec Hmax.
  apply flt_le_refl; try assumption; reflexivity.
Qed.

Theorem pos_infinity_sound : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  gamma (pos_infinity prec emax) x <-> x = flt_pos_inf prec emax.
Proof.
  intros prec emax x Hprec Hmax.
  unfold gamma, pos_infinity.
  destruct (flt_is_nan prec emax x) eqn:Hx.
  - split; [discriminate | intros ->; discriminate].
  - split.
    + intros [H1 H2]. apply flt_le_antisym; assumption.
    + intros ->. split; apply flt_le_refl; try assumption; reflexivity.
Qed.

Theorem neg_infinity_wf : forall prec emax,
  1 < prec -> prec < emax -> wf (neg_infinity prec emax).
Proof.
  intros prec emax Hprec Hmax.
  apply flt_le_refl; try assumption; reflexivity.
Qed.

Theorem neg_infinity_sound : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax ->
  gamma (neg_infinity prec emax) x <-> x = flt_neg_inf prec emax.
Proof.
  intros prec emax x Hprec Hmax.
  unfold gamma, neg_infinity.
  destruct (flt_is_nan prec emax x) eqn:Hx.
  - split; [discriminate | intros ->; discriminate].
  - split.
    + intros [H1 H2]. apply flt_le_antisym; assumption.
    + intros ->. split; apply flt_le_refl; try assumption; reflexivity.
Qed.

Theorem singleton_wf : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax -> wf (singleton prec emax x).
Proof.
  intros prec emax x Hprec Hmax.
  unfold singleton, wf.
  destruct (flt_is_nan prec emax x) eqn:Hx; [exact I |].
  apply flt_le_refl; assumption.
Qed.

Theorem singleton_sound : forall prec emax (x y : flt prec emax),
  1 < prec -> prec < emax ->
  gamma (singleton prec emax x) y <-> y = x.
Proof.
  intros prec emax x y Hprec Hmax.
  unfold singleton, gamma.
  destruct (flt_is_nan prec emax x) eqn:Hx.
  - apply flt_is_nan_iff in Hx. subst x. apply flt_is_nan_iff.
  - destruct (flt_is_nan prec emax y) eqn:Hy.
    + split; [discriminate | intros ->; congruence].
    + split.
      * intros [H1 H2]. apply flt_le_antisym; assumption.
      * intros ->. split; apply flt_le_refl; assumption.
Qed.

Theorem inject_wf : forall prec emax has_nan (lo hi : flt prec emax) v,
  1 < prec -> prec < emax ->
  inject prec emax has_nan lo hi = Value v -> wf v.
Proof.
  intros prec emax has_nan lo hi v Hprec Hmax Heq.
  unfold inject in Heq.
  destruct (flt_is_nan prec emax lo) eqn:Hlo; simpl in Heq; [discriminate |].
  destruct (flt_is_nan prec emax hi) eqn:Hhi; simpl in Heq; [discriminate |].
  destruct (flt_leb prec emax lo hi) eqn:Hle; [| discriminate].
  inversion Heq; subst; clear Heq.
  apply flt_leb_le; assumption.
Qed.

Theorem inject_sound : forall prec emax has_nan (lo hi : flt prec emax) v x,
  1 < prec -> prec < emax ->
  inject prec emax has_nan lo hi = Value v ->
  (gamma v x <->
   ((flt_is_nan prec emax x = true /\ has_nan = true) \/
    (flt_is_nan prec emax x = false /\ flt_le lo x /\ flt_le x hi))).
Proof.
  intros prec emax has_nan lo hi v x Hprec Hmax Heq.
  unfold inject in Heq.
  destruct (flt_is_nan prec emax lo) eqn:Hlo; simpl in Heq; [discriminate |].
  destruct (flt_is_nan prec emax hi) eqn:Hhi; simpl in Heq; [discriminate |].
  destruct (flt_leb prec emax lo hi) eqn:Hle; [| discriminate].
  inversion Heq; subst; clear Heq.
  unfold gamma.
  destruct (flt_is_nan prec emax x) eqn:Hx; intuition discriminate.
Qed.

Theorem inject_bottom_spec : forall prec emax has_nan (lo hi : flt prec emax),
  1 < prec -> prec < emax ->
  inject prec emax has_nan lo hi = Bottom <->
  (flt_is_nan prec emax lo = true \/ flt_is_nan prec emax hi = true \/ flt_lt hi lo).
Proof.
  intros prec emax has_nan lo hi Hprec Hmax.
  unfold inject.
  destruct (flt_is_nan prec emax lo) eqn:Hlo; simpl.
  - split; [intros _; left; reflexivity | intros _; reflexivity].
  - destruct (flt_is_nan prec emax hi) eqn:Hhi; simpl.
    + split; [intros _; right; left; reflexivity | intros _; reflexivity].
    + destruct (flt_leb prec emax lo hi) eqn:Hle.
      * split; [discriminate | intros [H | [H | H]]; try discriminate].
        apply flt_leb_le in Hle; try assumption.
        apply flt_le_rank_iff in Hle; try assumption.
        apply flt_lt_rank_iff in H; try assumption. lia.
      * split; [intros _; right; right | intros _; reflexivity].
        apply flt_lt_rank_iff; try assumption. repeat split; try assumption.
        destruct (Z_lt_ge_dec (flt_rank prec emax hi) (flt_rank prec emax lo)) as [Hlt | Hge]; [exact Hlt |].
        exfalso.
        assert (Hle' : flt_le lo hi).
        { apply flt_le_rank_iff; try assumption. repeat split; try assumption; lia. }
        apply flt_leb_le in Hle'; try assumption. congruence.
Qed.

Theorem top_wf : forall prec emax,
  1 < prec -> prec < emax -> wf (top prec emax).
Proof.
  intros prec emax Hprec Hmax.
  apply flt_neg_inf_le; try assumption; reflexivity.
Qed.

Theorem top_sound : forall prec emax (x : flt prec emax),
  1 < prec -> prec < emax -> gamma (top prec emax) x.
Proof.
  intros prec emax x Hprec Hmax.
  unfold gamma, top.
  destruct (flt_is_nan prec emax x) eqn:Hx; [reflexivity |].
  split; [apply flt_neg_inf_le | apply flt_le_pos_inf]; assumption.
Qed.

Theorem top_finite_wf : forall prec emax Hprec Hmax,
  wf (top_finite prec emax Hprec Hmax).
Proof.
  intros prec emax Hprec Hmax.
  unfold wf, top_finite.
  apply flt_le_rank_iff; try assumption.
  rewrite flt_min_fin_rank, flt_max_fin_rank.
  pose proof (flt_max_mag_ge_1 prec emax Hprec Hmax).
  repeat split; try reflexivity; lia.
Qed.

Theorem top_finite_sound : forall prec emax Hprec Hmax (x : flt prec emax),
  gamma (top_finite prec emax Hprec Hmax) x <-> flt_is_finite prec emax x = true.
Proof.
  intros prec emax Hprec Hmax x.
  unfold gamma, top_finite.
  destruct (flt_is_nan prec emax x) eqn:Hx.
  - apply flt_is_nan_iff in Hx. subst x. split; intro H; discriminate.
  - symmetry. apply flt_finite_bounds.
Qed.

Theorem add_nan_wf : forall prec emax (v : fval prec emax),
  wf v -> wf (add_nan v).
Proof.
  intros prec emax [| lo hi hn] Hwf; exact Hwf.
Qed.

Theorem add_nan_sound : forall prec emax (v : fval prec emax) x,
  gamma (add_nan v) x <-> (gamma v x \/ flt_is_nan prec emax x = true).
Proof.
  intros prec emax [| lo hi hn] x; unfold gamma, add_nan;
    destruct (flt_is_nan prec emax x) eqn:Hx; intuition discriminate.
Qed.

Theorem add_pos_infinity_wf : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v -> wf (add_pos_infinity prec emax v).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold wf, add_pos_infinity in *.
  - apply flt_le_refl; try assumption; reflexivity.
  - destruct Hwf as [Hlo _]. apply flt_le_pos_inf; assumption.
Qed.

Theorem add_pos_infinity_sound : forall prec emax (v : fval prec emax) x,
  1 < prec -> prec < emax -> wf v ->
  (gamma v x \/ x = flt_pos_inf prec emax) ->
  gamma (add_pos_infinity prec emax v) x.
Proof.
  intros prec emax [| lo hi hn] x Hprec Hmax Hwf [Hv | ->]; unfold gamma, add_pos_infinity in *.
  - rewrite Hv. reflexivity.
  - split; apply flt_le_refl; try assumption; reflexivity.
  - destruct (flt_is_nan prec emax x) eqn:Hx; [exact Hv |].
    destruct Hv as [H1 _]. split; [exact H1 | apply flt_le_pos_inf; assumption].
  - destruct Hwf as [Hlo _].
    split; [apply flt_le_pos_inf; assumption | apply flt_le_refl; try assumption; reflexivity].
Qed.

Theorem add_neg_infinity_wf : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v -> wf (add_neg_infinity prec emax v).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold wf, add_neg_infinity in *.
  - apply flt_le_refl; try assumption; reflexivity.
  - destruct Hwf as [_ [Hhi _]]. apply flt_neg_inf_le; assumption.
Qed.

Theorem add_neg_infinity_sound : forall prec emax (v : fval prec emax) x,
  1 < prec -> prec < emax -> wf v ->
  (gamma v x \/ x = flt_neg_inf prec emax) ->
  gamma (add_neg_infinity prec emax v) x.
Proof.
  intros prec emax [| lo hi hn] x Hprec Hmax Hwf [Hv | ->]; unfold gamma, add_neg_infinity in *.
  - rewrite Hv. reflexivity.
  - split; apply flt_le_refl; try assumption; reflexivity.
  - destruct (flt_is_nan prec emax x) eqn:Hx; [exact Hv |].
    destruct Hv as [_ H2]. split; [apply flt_neg_inf_le; assumption | exact H2].
  - destruct Hwf as [_ [Hhi _]].
    split; [apply flt_le_refl; try assumption; reflexivity | apply flt_neg_inf_le; assumption].
Qed.

Theorem is_finite_sound : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v ->
  match is_finite prec emax v with
  | True => forall x, gamma v x -> flt_is_finite prec emax x = true
  | False => forall x, gamma v x -> flt_is_finite prec emax x = false
  | Unknown => Logic.True
  end.
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold is_finite.
  - intros x Hx. apply flt_is_nan_iff in Hx. subst x. reflexivity.
  - destruct Hwf as [Hlo [Hhi _]].
    destruct (flt_eqb prec emax hi (flt_neg_inf prec emax)) eqn:Hhi_ni; simpl.
    + apply flt_eqb_eq in Hhi_ni; try assumption. subst hi.
      intros x Hx. unfold gamma in Hx.
      destruct (flt_is_nan prec emax x) eqn:Hnx.
      * apply flt_is_nan_iff in Hnx. subst x. reflexivity.
      * destruct Hx as [_ Hle].
        assert (Heq : x = flt_neg_inf prec emax)
          by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact Hle | apply flt_neg_inf_le; assumption]).
        subst x. reflexivity.
    + destruct (flt_eqb prec emax lo (flt_pos_inf prec emax)) eqn:Hlo_pi; simpl.
      * apply flt_eqb_eq in Hlo_pi; try assumption. subst lo.
        intros x Hx. unfold gamma in Hx.
        destruct (flt_is_nan prec emax x) eqn:Hnx.
        -- apply flt_is_nan_iff in Hnx. subst x. reflexivity.
        -- destruct Hx as [Hle _].
           assert (Heq : x = flt_pos_inf prec emax)
             by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact Hle]).
           subst x. reflexivity.
      * destruct hn; simpl; [exact I |].
        destruct (flt_eqb prec emax lo (flt_neg_inf prec emax)) eqn:Hlo_ni; simpl; [exact I |].
        destruct (flt_eqb prec emax hi (flt_pos_inf prec emax)) eqn:Hhi_pi; simpl; [exact I |].
        intros x Hx. unfold gamma in Hx.
        destruct (flt_is_nan prec emax x) eqn:Hnx; [discriminate |].
        destruct Hx as [H1 H2].
        apply flt_is_finite_spec. split; [exact Hnx |].
        destruct (flt_is_inf prec emax x) eqn:Hinf; [| reflexivity].
        apply flt_is_inf_iff in Hinf. destruct Hinf as [-> | ->].
        -- assert (Heq : lo = flt_neg_inf prec emax)
             by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact H1 | apply flt_neg_inf_le; assumption]).
           subst lo. rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hlo_ni. discriminate.
        -- assert (Heq : hi = flt_pos_inf prec emax)
             by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact H2]).
           subst hi. rewrite (proj2 (flt_eqb_eq prec emax _ _ Hprec Hmax) eq_refl) in Hhi_pi. discriminate.
Qed.

Theorem is_infinite_sound : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v ->
  match is_infinite prec emax v with
  | True => forall x, gamma v x -> flt_is_inf prec emax x = true
  | False => forall x, gamma v x -> flt_is_inf prec emax x = false
  | Unknown => Logic.True
  end.
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold is_infinite.
  - intros x Hx. apply flt_is_nan_iff in Hx. subst x. reflexivity.
  - destruct Hwf as [Hlo [Hhi _]].
    destruct (flt_is_inf prec emax lo) eqn:Hli; destruct (flt_is_inf prec emax hi) eqn:Hhi_i; simpl.
    + destruct (flt_eqb prec emax lo hi) eqn:Heq; destruct hn; simpl; try exact I.
      apply flt_eqb_eq in Heq; try assumption. subst hi.
      intros x Hx. unfold gamma in Hx.
      destruct (flt_is_nan prec emax x); [discriminate |].
      destruct Hx as [H1 H2].
      assert (Hx_eq : x = lo) by (apply flt_le_antisym; assumption).
      subst x. exact Hli.
    + destruct (flt_eqb prec emax lo hi) eqn:Heq; destruct hn; simpl; try exact I.
      apply flt_eqb_eq in Heq; try assumption. subst hi. congruence.
    + destruct (flt_eqb prec emax lo hi) eqn:Heq; destruct hn; simpl; try exact I.
      apply flt_eqb_eq in Heq; try assumption. subst hi. congruence.
    + intros x Hx. unfold gamma in Hx.
      destruct (flt_is_nan prec emax x) eqn:Hnx.
      * apply flt_is_nan_iff in Hnx. subst x. reflexivity.
      * destruct Hx as [H1 H2].
        destruct (flt_is_inf prec emax x) eqn:Hxi; [| reflexivity].
        apply flt_is_inf_iff in Hxi. destruct Hxi as [-> | ->].
        -- assert (Heq : lo = flt_neg_inf prec emax)
             by (apply flt_le_antisym; [exact Hprec | exact Hmax | exact H1 | apply flt_neg_inf_le; assumption]).
           subst lo. discriminate.
        -- assert (Heq : hi = flt_pos_inf prec emax)
             by (apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact H2]).
           subst hi. discriminate.
Qed.

Theorem is_not_nan_sound : forall prec emax (v : fval prec emax),
  match is_not_nan prec emax v with
  | True => forall x, gamma v x -> flt_is_nan prec emax x = false
  | False => forall x, gamma v x -> flt_is_nan prec emax x = true
  | Unknown => Logic.True
  end.
Proof.
  intros prec emax [| lo hi []]; unfold is_not_nan; try exact I.
  - intros x Hx. exact Hx.
  - intros x Hx. unfold gamma in Hx.
    destruct (flt_is_nan prec emax x); [discriminate | reflexivity].
Qed.

Theorem is_negative_sound : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v ->
  match is_negative prec emax v with
  | True => forall x, gamma v x -> flt_is_nan prec emax x = false /\ flt_sign prec emax x = true
  | False => forall x, gamma v x -> flt_is_nan prec emax x = false /\ flt_sign prec emax x = false
  | Unknown => Logic.True
  end.
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold is_negative; [exact I |].
  destruct Hwf as [Hlo [Hhi _]].
  destruct hn; [exact I |].
  destruct (flt_sign prec emax hi) eqn:Hshi.
  - intros x Hx. unfold gamma in Hx.
    destruct (flt_is_nan prec emax x) eqn:Hnx; [discriminate |].
    destruct Hx as [_ H2]. split; [reflexivity |].
    apply flt_sign_le_neg_zero; try assumption.
    eapply flt_le_trans; [exact Hprec | exact Hmax | exact H2 |].
    apply flt_sign_le_neg_zero; assumption.
  - destruct (flt_sign prec emax lo) eqn:Hslo; simpl; [exact I |].
    intros x Hx. unfold gamma in Hx.
    destruct (flt_is_nan prec emax x) eqn:Hnx; [discriminate |].
    destruct Hx as [H1 _]. split; [reflexivity |].
    apply flt_sign_ge_pos_zero; try assumption.
    eapply flt_le_trans; [exact Hprec | exact Hmax | | exact H1].
    apply flt_sign_ge_pos_zero; assumption.
Qed.

Theorem contains_pos_zero_sound : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v ->
  contains_pos_zero prec emax v = true <-> gamma v (flt_pos_zero prec emax).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold contains_pos_zero, gamma.
  - split; intro H; discriminate.
  - destruct Hwf as [Hlo [Hhi _]].
    rewrite andb_true_iff, !flt_leb_le by (try assumption; reflexivity).
    reflexivity.
Qed.

Theorem contains_neg_zero_sound : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v ->
  contains_neg_zero prec emax v = true <-> gamma v (flt_neg_zero prec emax).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold contains_neg_zero, gamma.
  - split; intro H; discriminate.
  - destruct Hwf as [Hlo [Hhi _]].
    rewrite andb_true_iff, !flt_leb_le by (try assumption; reflexivity).
    reflexivity.
Qed.

Theorem contains_a_zero_sound : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v ->
  contains_a_zero prec emax v = true <->
  (gamma v (flt_neg_zero prec emax) \/ gamma v (flt_pos_zero prec emax)).
Proof.
  intros prec emax v Hprec Hmax Hwf.
  unfold contains_a_zero.
  rewrite orb_true_iff, contains_neg_zero_sound, contains_pos_zero_sound by assumption.
  reflexivity.
Qed.

Theorem contains_non_zero_sound : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v ->
  contains_non_zero prec emax v = true <->
  (exists x, gamma v x /\ x <> flt_neg_zero prec emax /\ x <> flt_pos_zero prec emax).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold contains_non_zero.
  - split; [intros _ | intros _; reflexivity].
    exists (flt_nan prec emax). repeat split; discriminate.
  - pose proof Hwf as [Hlo [Hhi _]].
    rewrite !orb_true_iff, !flt_ltb_lt by (try assumption; reflexivity).
    split.
    + intros [[Hhn | Hlt1] | Hlt2].
      * exists (flt_nan prec emax). unfold gamma. subst hn. repeat split; discriminate.
      * exists lo. unfold gamma. rewrite Hlo.
        split; [split; [apply flt_le_refl; assumption | exact Hwf] | split].
        -- intros ->. destruct (proj1 (flt_lt_rank_iff _ _ _ _ Hprec Hmax) Hlt1) as [_ [_ Hr]]. lia.
        -- intros ->. destruct (proj1 (flt_lt_rank_iff _ _ _ _ Hprec Hmax) Hlt1) as [_ [_ Hr]].
           cbn [flt_pos_zero flt_neg_zero flt_zero flt_rank] in Hr. lia.
      * exists hi. unfold gamma. rewrite Hhi.
        split; [split; [exact Hwf | apply flt_le_refl; assumption] | split].
        -- intros ->. destruct (proj1 (flt_lt_rank_iff _ _ _ _ Hprec Hmax) Hlt2) as [_ [_ Hr]].
           cbn [flt_pos_zero flt_neg_zero flt_zero flt_rank] in Hr. lia.
        -- intros ->. destruct (proj1 (flt_lt_rank_iff _ _ _ _ Hprec Hmax) Hlt2) as [_ [_ Hr]]. lia.
    + intros [x [Hx [Hnz1 Hnz2]]].
      unfold gamma in Hx.
      destruct (flt_is_nan prec emax x) eqn:Hnx.
      * left. left. exact Hx.
      * destruct Hx as [H1 H2].
        apply flt_le_rank_iff in H1; try assumption.
        apply flt_le_rank_iff in H2; try assumption.
        assert (Hrk_nz : flt_rank prec emax x <> 0 /\ flt_rank prec emax x <> 1).
        { split; intro Heq; [apply Hnz1 | apply Hnz2];
            apply flt_rank_inj; try assumption; exact Heq. }
        destruct (Z_lt_ge_dec (flt_rank prec emax x) 0) as [Hneg | Hpos].
        -- left. right. apply flt_lt_rank_iff; try assumption.
           cbn [flt_neg_zero flt_zero flt_is_nan flt_rank]. repeat split; try assumption; lia.
        -- right. apply flt_lt_rank_iff; try assumption.
           cbn [flt_pos_zero flt_zero flt_is_nan flt_rank]. repeat split; try assumption; lia.
Qed.

Theorem contains_pos_infinity_sound : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v ->
  contains_pos_infinity prec emax v = true <-> gamma v (flt_pos_inf prec emax).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold contains_pos_infinity, gamma.
  - split; intro H; discriminate.
  - destruct Hwf as [Hlo [Hhi _]].
    rewrite flt_eqb_eq by assumption.
    split.
    + intros ->. split; [apply flt_le_pos_inf; assumption | apply flt_le_refl; try assumption; reflexivity].
    + intros [_ H2]. apply flt_le_antisym; [exact Hprec | exact Hmax | apply flt_le_pos_inf; assumption | exact H2].
Qed.

Theorem contains_neg_infinity_sound : forall prec emax (v : fval prec emax),
  1 < prec -> prec < emax -> wf v ->
  contains_neg_infinity prec emax v = true <-> gamma v (flt_neg_inf prec emax).
Proof.
  intros prec emax [| lo hi hn] Hprec Hmax Hwf; unfold contains_neg_infinity, gamma.
  - split; intro H; discriminate.
  - destruct Hwf as [Hlo [Hhi _]].
    rewrite flt_eqb_eq by assumption.
    split.
    + intros ->. split; [apply flt_le_refl; try assumption; reflexivity | apply flt_neg_inf_le; assumption].
    + intros [H1 _]. apply flt_le_antisym; [exact Hprec | exact Hmax | exact H1 | apply flt_neg_inf_le; assumption].
Qed.

Theorem contains_nan_sound : forall prec emax (v : fval prec emax),
  contains_nan prec emax v = true <-> gamma v (flt_nan prec emax).
Proof.
  intros prec emax [| lo hi hn]; unfold contains_nan, gamma; reflexivity.
Qed.
