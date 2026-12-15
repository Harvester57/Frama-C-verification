From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith IvalBackward IvalExtended.
From FvalVerified Require Import FvalFloat FvalSpec FvalLattice FvalExt.
From CvalueVerified Require Import CvalTypes IntSet IvalUnified.

Import ListNotations.
Open Scope Z_scope.

Local Arguments is_to_itv _ : simpl never.
Local Arguments is_subset _ _ : simpl never.
Local Arguments is_union _ _ : simpl never.
Local Arguments is_inter _ _ : simpl never.
Local Arguments is_filter _ _ : simpl never.
Local Arguments is_mem _ _ : simpl never.
Local Arguments is_map _ _ : simpl never.
Local Arguments is_map2 _ _ _ : simpl never.
Local Arguments is_intersects _ _ : simpl never.
Local Arguments is_promote_or_set _ _ : simpl never.
Local Arguments iv_of_itv _ _ : simpl never.
Local Arguments iv_of_itv_or_bottom _ _ : simpl never.
Local Arguments IvalSpec.make_or_bottom _ _ _ _ : simpl never.

(** ========================================================================= *)
(** IntValExt.v: Wave 2 Int_val completeness & precision upgrades.            *)
(**                                                                           *)
(** Implements and proves (wf + soundness):                                   *)
(**   1. Congruence-preserving Set <-> Itv join ([iv_join_v2], Trap #6).      *)
(**   2. [iv_diff_if_one] / [iv_diff] with Itv -> Set demotion (Trap #7).     *)
(**   3. [iv_backward_comp_int_left_full] with CNe reduction.                 *)
(**   4. [iv_widen_full] with size threshold synthesis, card01, Itv->Set.     *)
(**   5. Missing Int_val ops: [iv_cardinal], [iv_intersects], [iv_link],      *)
(**      [iv_add_under], [iv_add_singleton], [iv_neg], [iv_abs], [iv_scale],  *)
(**      [iv_scale_div], [iv_scale_div_under], [iv_scale_rem],                *)
(**      [iv_subdivide], [iv_extract_bits], [iv_create_all_values],           *)
(**      [iv_all_values], [iv_complement_under].                              *)
(**   6. Set-preserving arithmetic: [iv_add_int_v2], [iv_sub_int_v2],         *)
(**      [iv_mul_v2], [iv_div_v2], [iv_ediv_v2], [iv_c_rem_v2],               *)
(**      [iv_shift_left_v2], [iv_shift_right_v2].                             *)
(** ========================================================================= *)

(** ========================================================================= *)
(** Part 0: IntSet helpers ([is_remove], [is_map] length, [is_subdivide])     *)
(** ========================================================================= *)

Lemma is_of_list_length_le : forall l,
  (length (is_of_list l) <= length l)%nat.
Proof.
  induction l as [| x xs IH]; simpl; [lia |].
  pose proof (is_insert_length x (is_of_list xs)). lia.
Qed.

Lemma is_map_length_le : forall f s,
  (length (is_map f s) <= length s)%nat.
Proof.
  intros f s. unfold is_map.
  pose proof (is_of_list_length_le (map f s)) as H1.
  rewrite length_map in H1. exact H1.
Qed.

Lemma is_map_wf : forall sc f s,
  wf_int_set sc s -> wf_int_set sc (is_map f s).
Proof.
  intros sc f s [_ Hlen]. split.
  - apply is_map_sorted.
  - pose proof (is_map_length_le f s). lia.
Qed.

Fixpoint is_remove (z : Z) (s : int_set) : int_set :=
  match s with
  | [] => []
  | x :: xs =>
      if Z.ltb z x then x :: xs
      else if Z.eqb z x then xs
      else x :: is_remove z xs
  end.

Lemma is_remove_In : forall z s x,
  sorted_strict s ->
  (In x (is_remove z s) <-> In x s /\ x <> z).
Proof.
  intros z s. induction s as [| y ys IH]; intros x Hsort; simpl.
  - tauto.
  - apply sorted_strict_cons_iff in Hsort. destruct Hsort as [Hys Hlt].
    destruct (Z.ltb_spec z y) as [Hzy | Hyz]; simpl.
    + split.
      * intros [<- | Hin]; [split; [left; reflexivity | lia] |].
        specialize (Hlt x Hin). split; [right; exact Hin | lia].
      * tauto.
    + destruct (Z.eqb_spec z y) as [Heq | Hne]; simpl.
      * subst y. split.
        -- intro Hin. specialize (Hlt x Hin). split; [right; exact Hin | lia].
        -- intros [[<- | Hin] Hnz]; [lia | exact Hin].
      * rewrite IH by exact Hys.
        split; [intros [<- | [Hin Hnz]]; [split; [left; reflexivity | lia]
                                         | split; [right; exact Hin | exact Hnz]]
               | intros [[<- | Hin] Hnz]; [left; reflexivity
                                         | right; split; assumption]].
Qed.

Lemma is_remove_sorted : forall z s,
  sorted_strict s -> sorted_strict (is_remove z s).
Proof.
  intros z s. induction s as [| y ys IH]; intro Hsort; simpl.
  - exact I.
  - apply sorted_strict_cons_iff in Hsort. destruct Hsort as [Hys Hlt].
    destruct (Z.ltb_spec z y) as [Hzy | Hyz].
    + apply sorted_strict_cons_iff. split; assumption.
    + destruct (Z.eqb_spec z y) as [Heq | Hne].
      * exact Hys.
      * apply sorted_strict_cons_iff. split.
        -- apply IH; exact Hys.
        -- intros w Hw. rewrite is_remove_In in Hw by exact Hys.
           apply Hlt; destruct Hw; assumption.
Qed.

Lemma is_remove_length_le : forall z s,
  (length (is_remove z s) <= length s)%nat.
Proof.
  intros z s. induction s as [| y ys IH]; simpl; [lia |].
  destruct (Z.ltb z y); [simpl; lia |].
  destruct (Z.eqb z y); [lia | simpl; lia].
Qed.

Lemma is_remove_length_In : forall z s,
  sorted_strict s -> In z s ->
  length (is_remove z s) = pred (length s).
Proof.
  intros z s. induction s as [| y ys IH]; intros Hsort Hin; simpl in *; [contradiction |].
  apply sorted_strict_cons_iff in Hsort. destruct Hsort as [Hys Hlt].
  destruct (Z.ltb_spec z y) as [Hzy | Hyz].
  - destruct Hin as [<- | Hin']; [lia | specialize (Hlt z Hin'); lia].
  - destruct (Z.eqb_spec z y) as [Heq | Hne]; [reflexivity |].
    destruct Hin as [<- | Hin']; [lia |].
    simpl. rewrite IH by assumption.
    destruct ys; [contradiction | simpl; lia].
Qed.

Theorem is_remove_wf : forall sc z s,
  wf_int_set sc s -> wf_int_set sc (is_remove z s).
Proof.
  intros sc z s [Hsort Hlen]. split.
  - apply is_remove_sorted; exact Hsort.
  - pose proof (is_remove_length_le z s). lia.
Qed.

Local Arguments is_remove _ _ : simpl never.

Definition is_subdivide (s : int_set) : option (int_set * int_set) :=
  match s with
  | [] | [_] => None
  | _ =>
      let mid := Nat.div (length s) 2 in
      Some (firstn mid s, skipn mid s)
  end.

Lemma sorted_strict_app_iff : forall l1 l2,
  sorted_strict (l1 ++ l2) <->
  (sorted_strict l1 /\ sorted_strict l2 /\
   forall x y, In x l1 -> In y l2 -> x < y).
Proof.
  induction l1 as [| a l1' IH]; intro l2.
  - simpl. split; [intro H; repeat split; try exact I; try exact H; intros x y [] | intros [_ [H _]]; exact H].
  - change ((a :: l1') ++ l2) with (a :: (l1' ++ l2)).
    rewrite sorted_strict_cons_iff, IH.
    split.
    + intros [[Hs1 [Hs2 Hlt]] Ha].
      repeat split; try assumption.
      * apply sorted_strict_cons_iff; split; [exact Hs1 | intros z Hz; apply Ha; apply in_or_app; left; exact Hz].
      * intros x y [<- | Hx] Hy.
        -- apply Ha; apply in_or_app; right; exact Hy.
        -- apply Hlt; assumption.
    + intros [Ha1 [Hs2 Hlt]].
      apply sorted_strict_cons_iff in Ha1. destruct Ha1 as [Hs1 Ha].
      split.
      * repeat split; try assumption.
        intros x y Hx Hy. apply Hlt; [right; exact Hx | exact Hy].
      * intros z Hz. apply in_app_iff in Hz. destruct Hz as [Hz | Hz].
        -- apply Ha; exact Hz.
        -- apply Hlt; [left; reflexivity | exact Hz].
Qed.

Theorem is_subdivide_spec : forall sc s s1 s2,
  wf_int_set sc s ->
  is_subdivide s = Some (s1, s2) ->
  wf_int_set sc s1 /\ wf_int_set sc s2 /\
  (forall z, gamma_int_set s z <-> gamma_int_set s1 z \/ gamma_int_set s2 z) /\
  (forall z, ~ (gamma_int_set s1 z /\ gamma_int_set s2 z)) /\
  (exists z1, gamma_int_set s1 z1) /\ (exists z2, gamma_int_set s2 z2).
Proof.
  intros sc s s1 s2 [Hsort Hlen] Hsub.
  destruct s as [| a [| b rest]]; unfold is_subdivide in Hsub; try discriminate.
  inversion Hsub; subst s1 s2; clear Hsub.
  set (l := a :: b :: rest) in *.
  set (mid := (length l / 2)%nat) in *.
  assert (Hl_ge : (2 <= length l)%nat) by (unfold l; simpl; lia).
  assert (Hmid_pos : (1 <= mid /\ mid < length l)%nat).
  { unfold mid. pose proof (Nat.div_mod (length l) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (length l) 2 ltac:(lia)). lia. }
  assert (Happ : firstn mid l ++ skipn mid l = l) by apply firstn_skipn.
  pose proof Hsort as Hsort'.
  rewrite <- Happ in Hsort'.
  apply sorted_strict_app_iff in Hsort'.
  destruct Hsort' as [Hs1 [Hs2 Hord]].
  assert (Hlen1 : length (firstn mid l) = mid) by (rewrite length_firstn; lia).
  assert (Hlen2 : length (skipn mid l) = (length l - mid)%nat) by apply length_skipn.
  split; [split; [exact Hs1 | rewrite length_firstn; lia] |].
  split; [split; [exact Hs2 | rewrite length_skipn; lia] |].
  split; [intro z; unfold gamma_int_set; rewrite <- Happ at 1; apply in_app_iff |].
  split; [intros z [H1 H2]; specialize (Hord z z H1 H2); lia |].
  split.
  - destruct (firstn mid l) as [| x1 t1] eqn:E1.
    + pose proof (f_equal (@length Z) E1) as H0. rewrite length_firstn in H0. change (length []) with 0%nat in H0. lia.
    + exists x1. unfold gamma_int_set. change (firstn _ _) with (firstn mid l). rewrite E1. left; reflexivity.
  - destruct (skipn mid l) as [| x2 t2] eqn:E2.
    + pose proof (f_equal (@length Z) E2) as H0. rewrite length_skipn in H0. change (length []) with 0%nat in H0. lia.
    + exists x2. unfold gamma_int_set. change (skipn _ _) with (skipn mid l). rewrite E2. left; reflexivity.
Qed.

Lemma iv_of_itv_sound_cscalar : forall sc t c,
  IvalSpec.wf t ->
  (gamma_ival (iv_of_itv sc t) c <-> gamma_ival (ITop t) c).
Proof.
  intros sc t [z | f | f] Hwf.
  - apply iv_of_itv_sound; exact Hwf.
  - unfold iv_of_itv. destruct (is_of_itv_opt sc t) as [s|] eqn:E; [| reflexivity].
    simpl. rewrite (is_of_itv_opt_sound sc t s 0 Hwf E). reflexivity.
  - unfold iv_of_itv. destruct (is_of_itv_opt sc t) as [s|] eqn:E; [| reflexivity].
    simpl. rewrite (is_of_itv_opt_sound sc t s 0 Hwf E). reflexivity.
Qed.

Definition fval_eqb (prec emax : Z) (f1 f2 : FvalSpec.fval prec emax) : bool :=
  match f1, f2 with
  | FNaN, FNaN => true
  | FItv lo1 hi1 n1, FItv lo2 hi2 n2 =>
      flt_eqb prec emax lo1 lo2 && flt_eqb prec emax hi1 hi2 && Bool.eqb n1 n2
  | _, _ => false
  end.

Lemma fval_eqb_eq : forall prec emax (f1 f2 : FvalSpec.fval prec emax),
  1 < prec -> prec < emax ->
  fval_eqb prec emax f1 f2 = true <-> f1 = f2.
Proof.
  intros prec emax [| lo1 hi1 n1] [| lo2 hi2 n2] Hprec Hmax; simpl;
    try (split; [intros _; reflexivity | intros _; reflexivity]);
    try (split; discriminate).
  rewrite !andb_true_iff, !flt_eqb_eq, Bool.eqb_true_iff by assumption.
  split; [intros [[-> ->] ->]; reflexivity | intro H; inversion H; repeat split; reflexivity].
Qed.

(** Structural equality on [ival]. *)
Definition iv_eqb (v1 v2 : ival) : bool :=
  match v1, v2 with
  | ISet s1, ISet s2 => is_eqb s1 s2
  | ITop t1, ITop t2 => IvalSpec.itv_eqb t1 t2
  | IFloat32 f1, IFloat32 f2 => fval_eqb 24 128 f1 f2
  | IFloat64 f1, IFloat64 f2 => fval_eqb 53 1024 f1 f2
  | _, _ => false
  end.

Lemma iv_eqb_eq : forall v1 v2,
  iv_eqb v1 v2 = true <-> v1 = v2.
Proof.
  intros [s1 | f1 | f1 | t1] [s2 | f2 | f2 | t2]; simpl;
    try (split; discriminate).
  - rewrite is_eqb_eq. split; [intros ->; reflexivity | intro H; inversion H; reflexivity].
  - rewrite fval_eqb_eq by (apply f32_prec_gt_1 || apply f32_prec_lt_emax).
    split; [intros ->; reflexivity | intro H; inversion H; reflexivity].
  - rewrite fval_eqb_eq by (apply f64_prec_gt_1 || apply f64_prec_lt_emax).
    split; [intros ->; reflexivity | intro H; inversion H; reflexivity].
  - destruct t1 as [mn1 mx1 r1 m1], t2 as [mn2 mx2 r2 m2].
    unfold IvalSpec.itv_eqb, IvalSpec.bound_eqb; simpl.
    rewrite !andb_true_iff, !Z.eqb_eq.
    destruct mn1 as [a1|], mn2 as [a2|], mx1 as [b1|], mx2 as [b2|];
      rewrite ?Z.eqb_eq; split;
      try (intros [[[H1 H2] H3] H4]; try discriminate; subst; reflexivity);
      intro H; inversion H; repeat split; reflexivity.
Qed.

(** ========================================================================= *)
(** Part 1: Congruence-preserving Set <-> Itv join (Trap #6)                  *)
(** ========================================================================= *)

Fixpoint gcd_with_set (r modu : Z) (s : int_set) : Z :=
  match s with
  | [] => modu
  | elt :: rest => gcd_with_set r (Z.gcd modu (Z.abs (r - elt))) rest
  end.

Lemma gcd_with_set_pos : forall r m s,
  0 < m -> 0 < gcd_with_set r m s.
Proof.
  intros r m s. revert m. induction s as [| e rest IH]; intros m Hm; simpl.
  - exact Hm.
  - apply IH. apply IvalSpec.gcd_pos_l. exact Hm.
Qed.

Lemma gcd_with_set_divide_acc : forall r m s,
  Z.divide (gcd_with_set r m s) m.
Proof.
  intros r m s. revert m. induction s as [| e rest IH]; intro m; simpl.
  - apply Z.divide_refl.
  - eapply Z.divide_trans; [apply IH | apply Z.gcd_divide_l].
Qed.

Lemma gcd_with_set_divide_In : forall r m s z,
  In z s -> Z.divide (gcd_with_set r m s) (r - z).
Proof.
  intros r m s. revert m. induction s as [| e rest IH]; intros m z Hin; simpl in *.
  - contradiction.
  - destruct Hin as [<- | Hin'].
    + apply Z.divide_abs_r.
      eapply Z.divide_trans; [apply gcd_with_set_divide_acc | apply Z.gcd_divide_r].
    + apply IH. exact Hin'.
Qed.

Definition join_set_and_itv (s : int_set) (t : IvalSpec.itv) : IvalSpec.itv :=
  match s with
  | [] => t
  | x :: xs =>
      let m' := gcd_with_set t.(IvalSpec.rem) t.(IvalSpec.modu) s in
      let r' := Z.modulo t.(IvalSpec.rem) m' in
      let mn' := IvalSpec.option_map (fun a => Z.min a x) t.(IvalSpec.min) in
      let mx' := IvalSpec.option_map (fun b => Z.max b (is_last x xs)) t.(IvalSpec.max) in
      IvalSpec.mk_itv mn' mx' r' m'
  end.

Theorem join_set_and_itv_wf : forall s t,
  sorted_strict s -> IvalSpec.wf t ->
  IvalSpec.wf (join_set_and_itv s t).
Proof.
  intros [| x xs] [mn mx r m] Hsort Hwf; simpl; [exact Hwf |].
  destruct Hwf as [Hm [Hr [Hmn [Hmx Hord]]]]; simpl in *.
  set (m' := gcd_with_set r m (x :: xs)).
  assert (Hm' : 0 < m') by (unfold m'; apply gcd_with_set_pos; exact Hm).
  assert (Hdiv_m : Z.divide m' m) by (unfold m'; apply gcd_with_set_divide_acc).
  assert (Hmod_x : Z.modulo x m' = Z.modulo r m').
  { symmetry. apply IvalSpec.mod_eq_iff_divide; [exact Hm' |].
    unfold m'. apply gcd_with_set_divide_In. left; reflexivity. }
  assert (Hmod_last : Z.modulo (is_last x xs) m' = Z.modulo r m').
  { symmetry. apply IvalSpec.mod_eq_iff_divide; [exact Hm' |].
    unfold m'. apply gcd_with_set_divide_In. apply is_last_In. }
  assert (Hx_le_last : x <= is_last x xs)
    by (apply is_last_ge with (d := x) (l := xs); [exact Hsort | left; reflexivity]).
  pose proof (Z.mod_pos_bound r m' Hm') as Hr'.
  unfold IvalSpec.wf; simpl.
  change (gcd_with_set r (Z.gcd m (Z.abs (r - x))) xs) with m'.
  repeat split; try lia.
  - destruct mn as [a|]; simpl in *; [| exact I].
    destruct (Z.min_spec a x) as [[_ ->] | [_ ->]]; [| exact Hmod_x].
    rewrite <- (IvalSpec.mod_of_mod_divide a m m' Hm Hm' Hdiv_m), Hmn. reflexivity.
  - destruct mx as [b|]; simpl in *; [| exact I].
    destruct (Z.max_spec b (is_last x xs)) as [[_ ->] | [_ ->]]; [exact Hmod_last |].
    rewrite <- (IvalSpec.mod_of_mod_divide b m m' Hm Hm' Hdiv_m), Hmx. reflexivity.
  - destruct mn as [a|], mx as [b|]; simpl in *; try exact I; lia.
Qed.

Theorem join_set_and_itv_sound : forall s t,
  sorted_strict s -> IvalSpec.wf t ->
  forall z,
    (gamma_int_set s z \/ IvalSpec.gamma t z) ->
    IvalSpec.gamma (join_set_and_itv s t) z.
Proof.
  intros [| x xs] [mn mx r m] Hsort Hwf z [Hs | Ht]; simpl in *;
    try contradiction; [exact Ht | |].
  - destruct Hwf as [Hm [Hr [Hmn [Hmx Hord]]]]; simpl in *.
    set (m' := gcd_with_set r m (x :: xs)).
    assert (Hm' : 0 < m') by (unfold m'; apply gcd_with_set_pos; exact Hm).
    assert (Hx_le_z : x <= z).
    { destruct Hs as [<- | Hin]; [lia |].
      pose proof (sorted_strict_hd_lt x xs z Hsort Hin). lia. }
    assert (Hz_le_last : z <= is_last x xs)
      by (apply is_last_ge with (d := x) (l := xs); assumption).
    unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    change (gcd_with_set r (Z.gcd m (Z.abs (r - x))) xs) with m'.
    repeat split.
    + destruct mn as [a|]; simpl; [lia | exact I].
    + destruct mx as [b|]; simpl; [lia | exact I].
    + symmetry. apply IvalSpec.mod_eq_iff_divide; [exact Hm' |].
      unfold m'. apply gcd_with_set_divide_In. exact Hs.
  - destruct Hwf as [Hm [Hr [Hmn [Hmx Hord]]]]; simpl in *.
    destruct Ht as [Hlo [Hhi Hmod]]; unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
    set (m' := gcd_with_set r m (x :: xs)).
    assert (Hm' : 0 < m') by (unfold m'; apply gcd_with_set_pos; exact Hm).
    assert (Hdiv_m : Z.divide m' m) by (unfold m'; apply gcd_with_set_divide_acc).
    unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    change (gcd_with_set r (Z.gcd m (Z.abs (r - x))) xs) with m'.
    repeat split.
    + destruct mn as [a|]; simpl in *; [lia | exact I].
    + destruct mx as [b|]; simpl in *; [lia | exact I].
    + rewrite <- (IvalSpec.mod_of_mod_divide z m m' Hm Hm' Hdiv_m), Hmod. reflexivity.
Qed.

Local Arguments join_set_and_itv _ _ : simpl never.

Definition iv_join_v2 (sc : Z) (v1 v2 : ival) : option ival :=
  match v1, v2 with
  | ISet [], v | v, ISet [] => Some v
  | ISet s1, ISet s2 => Some (is_promote_or_set sc (is_union s1 s2))
  | ISet s, ITop t | ITop t, ISet s =>
      Some (iv_of_itv sc (join_set_and_itv s t))
  | ITop t1, ITop t2 => Some (iv_of_itv sc (IvalLattice.join t1 t2))
  | IFloat32 f1, IFloat32 f2 => Some (IFloat32 (FvalLattice.join 24 128 f1 f2))
  | IFloat64 f1, IFloat64 f2 => Some (IFloat64 (FvalLattice.join 53 1024 f1 f2))
  | _, _ => None
  end.

Theorem iv_join_v2_wf : forall sc v1 v2 v,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_join_v2 sc v1 v2 = Some v ->
  wf_ival sc v.
Proof.
  intros sc v1 v2 v H1 H2 Heq.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    simpl in Heq; try discriminate;
    try (inversion Heq; subst; assumption).
  - inversion Heq; subst. apply is_promote_or_set_wf.
    apply is_union_sorted; [destruct H1; assumption | destruct H2; assumption].
  - inversion Heq; subst. apply iv_of_itv_wf.
    apply join_set_and_itv_wf; [destruct H1; assumption | exact H2].
  - inversion Heq; subst. simpl.
    apply FvalLattice.join_wf; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact H1 | exact H2].
  - inversion Heq; subst. simpl.
    apply FvalLattice.join_wf; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact H1 | exact H2].
  - inversion Heq; subst. apply iv_of_itv_wf.
    apply join_set_and_itv_wf; [destruct H2; assumption | exact H1].
  - inversion Heq; subst. apply iv_of_itv_wf.
    apply IvalLattice.join_wf; assumption.
Qed.

Theorem iv_join_v2_sound : forall sc v1 v2 v,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_join_v2 sc v1 v2 = Some v ->
  forall c, (gamma_ival v1 c \/ gamma_ival v2 c) -> gamma_ival v c.
Proof.
  intros sc v1 v2 v H1 H2 Heq c Hc.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    simpl in Heq; try discriminate;
    try (inversion Heq; subst; destruct Hc as [H | H];
         [try exact H; destruct c; simpl in H; tauto | try exact H; destruct c; simpl in H; tauto]).
  - inversion Heq; subst.
    apply is_promote_or_set_sound_cscalar;
      [apply is_union_sorted; [destruct H1; assumption | destruct H2; assumption] |].
    destruct c as [z | f | f]; simpl in *.
    + rewrite is_union_In. exact Hc.
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; [rewrite is_union_In; left; exact H0 | exact Hf
                                                 | rewrite is_union_In; right; exact H0 | exact Hf].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; [rewrite is_union_In; left; exact H0 | exact Hf
                                                 | rewrite is_union_In; right; exact H0 | exact Hf].
  - inversion Heq; subst.
    rewrite iv_of_itv_sound_cscalar by (apply join_set_and_itv_wf; [destruct H1; assumption | exact H2]).
    destruct c as [z | f | f]; simpl in *.
    + apply join_set_and_itv_sound; [destruct H1; assumption | exact H2 | exact Hc].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply join_set_and_itv_sound; [destruct H1; assumption | exact H2 | left; exact H0
                                      | destruct H1; assumption | exact H2 | right; exact H0].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply join_set_and_itv_sound; [destruct H1; assumption | exact H2 | left; exact H0
                                      | destruct H1; assumption | exact H2 | right; exact H0].
  - inversion Heq; subst. destruct c as [z | f | f]; simpl in *; try tauto.
    apply FvalLattice.join_sound; [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact H1 | exact H2 | exact Hc].
  - inversion Heq; subst. destruct c as [z | f | f]; simpl in *; try tauto.
    apply FvalLattice.join_sound; [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact H1 | exact H2 | exact Hc].
  - inversion Heq; subst.
    rewrite iv_of_itv_sound_cscalar by (apply join_set_and_itv_wf; [destruct H2; assumption | exact H1]).
    destruct c as [z | f | f]; simpl in *.
    + apply join_set_and_itv_sound; [destruct H2; assumption | exact H1 | destruct Hc; [right | left]; assumption].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply join_set_and_itv_sound; [destruct H2; assumption | exact H1 | right; exact H0
                                      | destruct H2; assumption | exact H1 | left; exact H0].
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply join_set_and_itv_sound; [destruct H2; assumption | exact H1 | right; exact H0
                                      | destruct H2; assumption | exact H1 | left; exact H0].
  - inversion Heq; subst.
    rewrite iv_of_itv_sound_cscalar by (apply IvalLattice.join_wf; assumption).
    destruct c as [z | f | f]; simpl in *.
    + apply IvalLattice.join_sound; assumption.
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.join_sound; try assumption; [left | right]; exact H0.
    + destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
        apply IvalLattice.join_sound; try assumption; [left | right]; exact H0.
Qed.

Definition iv_join_int_v2 (sc : Z) (v1 v2 : ival) : ival :=
  match iv_join_v2 sc v1 v2 with
  | Some v => v
  | None => iv_top
  end.

Theorem iv_join_int_v2_wf : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_join_int_v2 sc v1 v2).
Proof.
  intros sc v1 v2 H1 H2. unfold iv_join_int_v2.
  destruct (iv_join_v2 sc v1 v2) as [v|] eqn:E.
  - exact (iv_join_v2_wf sc v1 v2 v H1 H2 E).
  - apply (iv_top_wf sc).
Qed.

Theorem iv_join_int_v2_sound : forall sc v1 v2 z,
  wf_ival sc v1 -> wf_ival sc v2 ->
  (gamma_ival_int v1 z \/ gamma_ival_int v2 z) ->
  gamma_ival_int (iv_join_int_v2 sc v1 v2) z.
Proof.
  intros sc v1 v2 z H1 H2 Hz. unfold iv_join_int_v2.
  destruct (iv_join_v2 sc v1 v2) as [v|] eqn:E.
  - exact (iv_join_v2_sound sc v1 v2 v H1 H2 E (CSInt z) Hz).
  - apply iv_top_sound_int.
Qed.

(** ========================================================================= *)
(** Part 2: [iv_diff_if_one] & [iv_diff] with Itv -> Set demotion (Trap #7)   *)
(** ========================================================================= *)

Definition iv_project_singleton_int (v : ival) : option Z :=
  match v with
  | ISet [x] => Some x
  | ITop t =>
      match t.(IvalSpec.min), t.(IvalSpec.max) with
      | Some a, Some b => if Z.eqb a b then Some a else None
      | _, _ => None
      end
  | _ => None
  end.

Lemma iv_project_singleton_int_sound : forall sc v x,
  wf_ival sc v ->
  iv_project_singleton_int v = Some x ->
  forall z, gamma_ival_int v z <-> z = x.
Proof.
  intros sc [s | f | f | [mn mx r m]] x Hwf Heq z; simpl in Heq; try discriminate.
  - destruct s as [| a [| b rest]]; try discriminate.
    inversion Heq; subst a. apply is_singleton_sound.
  - destruct mn as [a|], mx as [b|]; try discriminate.
    destruct (Z.eqb_spec a b) as [<- |]; [| discriminate].
    inversion Heq; subst a.
    destruct Hwf as [Hm [Hr [Hmn [Hmx _]]]]; simpl in *.
    unfold gamma_ival_int, gamma_ival, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    split; [lia | intros ->; repeat split; lia].
Qed.

Definition iv_diff_if_one (sc : Z) (val rem : ival) : ival :=
  match iv_project_singleton_int rem with
  | None => val
  | Some v =>
      match val with
      | ISet s => ISet (is_remove v s)
      | ITop t =>
          let r := t.(IvalSpec.rem) in
          let m := t.(IvalSpec.modu) in
          match t.(IvalSpec.min), t.(IvalSpec.max) with
          | Some mn, mx =>
              if Z.eqb v mn then
                iv_of_itv_or_bottom sc (IvalSpec.make_or_bottom (Some (mn + m)) mx r m)
              else
                match mx with
                | Some mx0 =>
                    if Z.eqb v mx0 then
                      iv_of_itv_or_bottom sc (IvalSpec.make_or_bottom (Some mn) (Some (mx0 - m)) r m)
                    else if Z.ltb 0 sc && Z.eqb (mx0 - mn) (m * sc) && IvalSpec.mem v t then
                      ISet (is_remove v (gen_arith (Z.to_nat (sc + 1)) mn m))
                    else val
                | None => val
                end
          | None, Some mx0 =>
              if Z.eqb v mx0 then
                iv_of_itv_or_bottom sc (IvalSpec.make_or_bottom None (Some (mx0 - m)) r m)
              else val
          | None, None => val
          end
      | _ => val
      end
  end.

Definition iv_diff (sc : Z) (val rem : ival) : ival :=
  iv_diff_if_one sc val rem.

Theorem iv_diff_if_one_wf : forall sc val rem,
  0 <= sc -> wf_ival sc val -> wf_ival sc rem ->
  wf_ival sc (iv_diff_if_one sc val rem).
Proof.
  intros sc val rem Hsc Hval Hrem.
  unfold iv_diff_if_one.
  destruct (iv_project_singleton_int rem) as [v|]; [| exact Hval].
  destruct val as [s | f | f | [mn mx r m]]; try exact Hval.
  - apply is_remove_wf; exact Hval.
  - destruct Hval as [Hm [Hr [Hmn [Hmx Hord]]]]; simpl in *.
    destruct mn as [a|], mx as [b|]; simpl in *.
    + destruct (Z.eqb_spec v a) as [-> | Hva].
      * apply iv_of_itv_or_bottom_wf; [exact Hsc |].
        intros t Ht. apply (make_or_bottom_wf (Some (a + m)) (Some b) r m t Hm Hr); [| exact Hmx | exact Ht].
        replace (a + m) with (a + 1 * m) by lia. rewrite Z.mod_add by lia. exact Hmn.
      * destruct (Z.eqb_spec v b) as [-> | Hvb].
        -- apply iv_of_itv_or_bottom_wf; [exact Hsc |].
           intros t Ht. apply (make_or_bottom_wf (Some a) (Some (b - m)) r m t Hm Hr Hmn); [| exact Ht].
           replace (b - m) with (b + (-1) * m) by lia. rewrite Z.mod_add by lia. exact Hmx.
        -- destruct (Z.ltb_spec 0 sc) as [Hsc_pos |]; simpl; [| exact (conj Hm (conj Hr (conj Hmn (conj Hmx Hord))))].
           destruct (Z.eqb_spec (b - a) (m * sc)) as [Hspan |]; simpl; [| exact (conj Hm (conj Hr (conj Hmn (conj Hmx Hord))))].
           destruct (IvalSpec.mem v (IvalSpec.mk_itv (Some a) (Some b) r m)) eqn:Hmem;
             [| exact (conj Hm (conj Hr (conj Hmn (conj Hmx Hord))))].
           apply IvalSpec.mem_iff in Hmem.
           destruct Hmem as [Hlo [Hhi Hvm]]. unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
           assert (Hga_sort : sorted_strict (gen_arith (Z.to_nat (sc + 1)) a m))
             by (apply gen_arith_sorted; exact Hm).
           assert (Hv_in : In v (gen_arith (Z.to_nat (sc + 1)) a m)).
           { apply gen_arith_In; [exact Hm |].
             assert (Hdiv : Z.divide m (v - a)) by (apply IvalSpec.mod_eq_iff_divide; [exact Hm | congruence]).
             destruct Hdiv as [k Hk].
             exists k. rewrite Z2Nat.id by lia. split; nia. }
           split.
           ++ apply is_remove_sorted; exact Hga_sort.
           ++ rewrite is_remove_length_In by assumption.
              rewrite gen_arith_length. lia.
    + destruct (Z.eqb_spec v a) as [-> | Hva]; [| exact (conj Hm (conj Hr (conj Hmn (conj Hmx Hord))))].
      apply iv_of_itv_or_bottom_wf; [exact Hsc |].
      intros t Ht. apply (make_or_bottom_wf (Some (a + m)) None r m t Hm Hr); [| exact I | exact Ht].
      replace (a + m) with (a + 1 * m) by lia. rewrite Z.mod_add by lia. exact Hmn.
    + destruct (Z.eqb_spec v b) as [-> | Hvb]; [| exact (conj Hm (conj Hr (conj Hmn (conj Hmx Hord))))].
      apply iv_of_itv_or_bottom_wf; [exact Hsc |].
      intros t Ht. apply (make_or_bottom_wf None (Some (b - m)) r m t Hm Hr I); [| exact Ht].
      replace (b - m) with (b + (-1) * m) by lia. rewrite Z.mod_add by lia. exact Hmx.
    + exact (conj Hm (conj Hr (conj Hmn (conj Hmx Hord)))).
Qed.

Theorem iv_diff_if_one_sound : forall sc val rem z,
  wf_ival sc val -> wf_ival sc rem ->
  gamma_ival_int val z ->
  ~ gamma_ival_int rem z ->
  gamma_ival_int (iv_diff_if_one sc val rem) z.
Proof.
  intros sc val rem z Hval Hrem Hz Hnrem.
  unfold iv_diff_if_one.
  destruct (iv_project_singleton_int rem) as [v|] eqn:Hproj; [| exact Hz].
  assert (Hz_ne_v : z <> v).
  { intro Heq. apply Hnrem.
    eapply (proj2 (iv_project_singleton_int_sound sc rem v Hrem Hproj z)). exact Heq. }
  destruct val as [s | f | f | [mn mx r m]]; try exact Hz.
  - unfold gamma_ival_int, gamma_ival in *.
    destruct Hval as [Hsort _]. apply is_remove_In; [exact Hsort | split; assumption].
  - destruct Hval as [Hm [Hr [Hmn [Hmx Hord]]]].
    destruct Hz as [Hzlo [Hzhi Hzm]].
    destruct mn as [a|], mx as [b|];
      simpl in *; unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
    + destruct (Z.eqb_spec v a) as [-> | Hva].
      * assert (Hmod_am : Z.modulo (a + m) m = r).
        { replace (a + m) with (a + 1 * m) by lia. rewrite Z.mod_add by lia. exact Hmn. }
        assert (Ham_le : a + m <= z).
        { assert (Hd : Z.divide m (z - a)) by (apply IvalSpec.mod_eq_iff_divide; [exact Hm | congruence]).
          destruct Hd as [k Hk]. assert (1 <= k) by nia. nia. }
        pose proof (proj1 (make_or_bottom_sound (Some (a + m)) (Some b) r m z Hm Hr Hmod_am Hmx)
                      (conj Ham_le (conj Hzhi Hzm))) as Hmb.
        unfold iv_of_itv_or_bottom.
        destruct (IvalSpec.make_or_bottom (Some (a + m)) (Some b) r m) as [| t] eqn:Et; [contradiction |].
        apply iv_of_itv_sound; [exact (make_or_bottom_wf (Some (a + m)) (Some b) r m t Hm Hr Hmod_am Hmx Et) | exact Hmb].
      * destruct (Z.eqb_spec v b) as [-> | Hvb].
        -- assert (Hmod_bm : Z.modulo (b - m) m = r).
           { replace (b - m) with (b + (-1) * m) by lia. rewrite Z.mod_add by lia. exact Hmx. }
           assert (Hz_le_bm : z <= b - m).
           { assert (Hd : Z.divide m (b - z)) by (apply IvalSpec.mod_eq_iff_divide; [exact Hm | congruence]).
             destruct Hd as [k Hk]. assert (1 <= k) by nia. nia. }
           pose proof (proj1 (make_or_bottom_sound (Some a) (Some (b - m)) r m z Hm Hr Hmn Hmod_bm)
                         (conj Hzlo (conj Hz_le_bm Hzm))) as Hmb.
           unfold iv_of_itv_or_bottom.
           destruct (IvalSpec.make_or_bottom (Some a) (Some (b - m)) r m) as [| t] eqn:Et; [contradiction |].
           apply iv_of_itv_sound; [exact (make_or_bottom_wf (Some a) (Some (b - m)) r m t Hm Hr Hmn Hmod_bm Et) | exact Hmb].
        -- destruct (Z.ltb_spec 0 sc) as [Hsc_pos |]; simpl; [| repeat split; assumption].
           destruct (Z.eqb_spec (b - a) (m * sc)) as [Hspan |]; simpl; [| repeat split; assumption].
           destruct (IvalSpec.mem v (IvalSpec.mk_itv (Some a) (Some b) r m)); [| repeat split; assumption].
           unfold gamma_ival_int, gamma_ival.
           apply is_remove_In; [apply gen_arith_sorted; exact Hm |].
           split; [| exact Hz_ne_v].
           apply gen_arith_In; [exact Hm |].
           assert (Hd : Z.divide m (z - a)) by (apply IvalSpec.mod_eq_iff_divide; [exact Hm | congruence]).
           destruct Hd as [k Hk].
           exists k. rewrite Z2Nat.id by lia. split; nia.
    + destruct (Z.eqb_spec v a) as [-> | Hva]; [| repeat split; try exact I; assumption].
      assert (Hmod_am : Z.modulo (a + m) m = r).
      { replace (a + m) with (a + 1 * m) by lia. rewrite Z.mod_add by lia. exact Hmn. }
      assert (Ham_le : a + m <= z).
      { assert (Hd : Z.divide m (z - a)) by (apply IvalSpec.mod_eq_iff_divide; [exact Hm | congruence]).
        destruct Hd as [k Hk]. assert (1 <= k) by nia. nia. }
      pose proof (proj1 (make_or_bottom_sound (Some (a + m)) None r m z Hm Hr Hmod_am I)
                    (conj Ham_le (conj I Hzm))) as Hmb.
      unfold iv_of_itv_or_bottom.
      destruct (IvalSpec.make_or_bottom (Some (a + m)) None r m) as [| t] eqn:Et; [contradiction |].
      apply iv_of_itv_sound; [exact (make_or_bottom_wf (Some (a + m)) None r m t Hm Hr Hmod_am I Et) | exact Hmb].
    + destruct (Z.eqb_spec v b) as [-> | Hvb]; [| repeat split; try exact I; assumption].
      assert (Hmod_bm : Z.modulo (b - m) m = r).
      { replace (b - m) with (b + (-1) * m) by lia. rewrite Z.mod_add by lia. exact Hmx. }
      assert (Hz_le_bm : z <= b - m).
      { assert (Hd : Z.divide m (b - z)) by (apply IvalSpec.mod_eq_iff_divide; [exact Hm | congruence]).
        destruct Hd as [k Hk]. assert (1 <= k) by nia. nia. }
      pose proof (proj1 (make_or_bottom_sound None (Some (b - m)) r m z Hm Hr I Hmod_bm)
                    (conj I (conj Hz_le_bm Hzm))) as Hmb.
      unfold iv_of_itv_or_bottom.
      destruct (IvalSpec.make_or_bottom None (Some (b - m)) r m) as [| t] eqn:Et; [contradiction |].
      apply iv_of_itv_sound; [exact (make_or_bottom_wf None (Some (b - m)) r m t Hm Hr I Hmod_bm Et) | exact Hmb].
    + repeat split; assumption.
Qed.

(** ========================================================================= *)
(** Part 3: [iv_backward_comp_int_left_full] (adds CNe reduction)             *)
(** ========================================================================= *)

Definition iv_backward_comp_int_left_full (sc : Z) (op : crel) (l r : ival) : ival :=
  match op with
  | CNe => iv_diff_if_one sc l r
  | _ => IvalUnified.iv_backward_comp_int_left sc op l r
  end.

Theorem iv_backward_comp_int_left_full_wf : forall sc op l r,
  0 <= sc -> wf_ival sc l -> wf_ival sc r ->
  wf_ival sc (iv_backward_comp_int_left_full sc op l r).
Proof.
  intros sc op l r Hsc Hl Hr.
  destruct op; unfold iv_backward_comp_int_left_full;
    try (apply IvalUnified.iv_backward_comp_int_left_wf; assumption).
  apply iv_diff_if_one_wf; assumption.
Qed.

Theorem iv_backward_comp_int_left_full_sound : forall sc op l r x y,
  0 <= sc -> wf_ival sc l -> wf_ival sc r ->
  gamma_ival_int l x -> gamma_ival_int r y ->
  eval_crel op x y ->
  gamma_ival_int (iv_backward_comp_int_left_full sc op l r) x.
Proof.
  intros sc op l r x y Hsc Hl Hr Hx Hy Hrel.
  destruct op; unfold iv_backward_comp_int_left_full;
    try (exact (IvalUnified.iv_backward_comp_int_left_sound sc _ l r Hsc Hl Hr x y Hx Hy Hrel)).
  (* CNe case *)
  unfold eval_crel, IvalSpec.eval_rel in Hrel; simpl in Hrel.
  unfold iv_diff_if_one.
  destruct (iv_project_singleton_int r) as [v|] eqn:Hproj; [| exact Hx].
  assert (Hy_eq : y = v) by (apply (proj1 (iv_project_singleton_int_sound sc r v Hr Hproj y)); exact Hy).
  assert (Hnrx : ~ gamma_ival_int r x).
  { intro Hrx. apply (proj1 (iv_project_singleton_int_sound sc r v Hr Hproj x)) in Hrx. lia. }
  pose proof (iv_diff_if_one_sound sc l r x Hl Hr Hx Hnrx) as Hdiff.
  unfold iv_diff_if_one in Hdiff. rewrite Hproj in Hdiff. exact Hdiff.
Qed.

(** ========================================================================= *)
(** Part 4: [iv_widen_full] (size thresholds + card01 + Itv->Set demotion)    *)
(** ========================================================================= *)

Definition size_widen_hints (size : option Z) : list Z :=
  match size with
  | None => []
  | Some sz =>
      if Z.ltb 0 sz && Z.leb sz 128 then
        let smin := - (Z.shiftl 1 (sz - 1)) in
        let smax := Z.shiftl 1 (sz - 1) - 1 in
        let umax := Z.shiftl 1 sz - 1 in
        [smin; 0; 1; smax; umax]
      else []
  end.

Local Arguments iv_eqb _ _ : simpl never.
Local Arguments iv_cardinal_zero_or_one _ : simpl never.
Local Arguments IvalUnified.iv_is_included _ _ : simpl never.
Local Arguments fval_eqb _ _ _ _ : simpl never.

Definition iv_widen_full (sc : Z) (size : option Z) (hints : list Z)
  (v1 v2 : ival) : option ival :=
  match v1, v2 with
  | ISet [], v => Some v
  | v, ISet [] => Some v
  | IFloat32 f1, IFloat32 f2 =>
      if FvalLattice.is_included 24 128 f1 f2 &&
         (fval_eqb 24 128 f1 f2 || FvalExt.is_singleton 24 128 f1)
      then Some (IFloat32 f2)
      else Some (IFloat32 (FvalLattice.widen 24 128 f32_prec_gt_1 f32_prec_lt_emax [] f1 f2))
  | IFloat64 f1, IFloat64 f2 =>
      if FvalLattice.is_included 53 1024 f1 f2 &&
         (fval_eqb 53 1024 f1 f2 || FvalExt.is_singleton 53 1024 f1)
      then Some (IFloat64 f2)
      else Some (IFloat64 (FvalLattice.widen 53 1024 f64_prec_gt_1 f64_prec_lt_emax [] f1 f2))
  | (ISet _ | ITop _), (ISet _ | ITop _) =>
      if IvalUnified.iv_is_included v1 v2 &&
         (iv_eqb v1 v2 || iv_cardinal_zero_or_one v1)
      then Some v2
      else
        match iv_to_itv_opt v1, iv_to_itv_opt v2 with
        | Some t1, Some t2 =>
            let all_hints := size_widen_hints size ++ hints in
            Some (iv_of_itv sc (IvalLattice.widen all_hints t1 t2))
        | _, _ => None
        end
  | _, _ => None
  end.

Theorem iv_widen_full_wf : forall sc size hints v1 v2 v,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_widen_full sc size hints v1 v2 = Some v ->
  wf_ival sc v.
Proof.
  intros sc size hints v1 v2 v H1 H2 Heq.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    cbn [iv_widen_full] in Heq; try discriminate;
    try (inversion Heq; subst; assumption).
  - destruct (IvalUnified.iv_is_included (ISet (x1 :: xs1)) (ISet (x2 :: xs2)) &&
              (iv_eqb (ISet (x1 :: xs1)) (ISet (x2 :: xs2)) ||
               iv_cardinal_zero_or_one (ISet (x1 :: xs1))));
      inversion Heq; subst; [exact H2 |].
    apply iv_of_itv_wf. apply IvalLattice.widen_wf;
      apply is_to_itv_wf; [destruct H1; assumption | destruct H2; assumption].
  - destruct (IvalUnified.iv_is_included (ISet (x1 :: xs1)) (ITop t2) &&
              (iv_eqb (ISet (x1 :: xs1)) (ITop t2) ||
               iv_cardinal_zero_or_one (ISet (x1 :: xs1))));
      inversion Heq; subst; [exact H2 |].
    apply iv_of_itv_wf. apply IvalLattice.widen_wf;
      [apply is_to_itv_wf; destruct H1; assumption | exact H2].
  - destruct (FvalLattice.is_included 24 128 f1 f2 &&
              (fval_eqb 24 128 f1 f2 || FvalExt.is_singleton 24 128 f1));
      inversion Heq; subst; [exact H2 |].
    apply FvalLattice.widen_wf; assumption.
  - destruct (FvalLattice.is_included 53 1024 f1 f2 &&
              (fval_eqb 53 1024 f1 f2 || FvalExt.is_singleton 53 1024 f1));
      inversion Heq; subst; [exact H2 |].
    apply FvalLattice.widen_wf; assumption.
  - destruct (IvalUnified.iv_is_included (ITop t1) (ISet (x2 :: xs2)) &&
              (iv_eqb (ITop t1) (ISet (x2 :: xs2)) ||
               iv_cardinal_zero_or_one (ITop t1)));
      inversion Heq; subst; [exact H2 |].
    apply iv_of_itv_wf. apply IvalLattice.widen_wf;
      [exact H1 | apply is_to_itv_wf; destruct H2; assumption].
  - destruct (IvalUnified.iv_is_included (ITop t1) (ITop t2) &&
              (iv_eqb (ITop t1) (ITop t2) || iv_cardinal_zero_or_one (ITop t1)));
      inversion Heq; subst; [exact H2 |].
    apply iv_of_itv_wf. apply IvalLattice.widen_wf; assumption.
Qed.

Lemma widen_itv_cscalar : forall sc hs v1 v2 t1 t2 c,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_to_itv_opt v1 = Some t1 -> iv_to_itv_opt v2 = Some t2 ->
  (gamma_ival v1 c \/ gamma_ival v2 c) ->
  gamma_ival (iv_of_itv sc (IvalLattice.widen hs t1 t2)) c.
Proof.
  intros sc hs v1 v2 t1 t2 c H1 H2 E1 E2 Hc.
  pose proof (iv_to_itv_opt_wf sc v1 t1 H1 E1) as Hw1.
  pose proof (iv_to_itv_opt_wf sc v2 t2 H2 E2) as Hw2.
  rewrite iv_of_itv_sound_cscalar by (apply IvalLattice.widen_wf; assumption).
  assert (Hto : forall z, (gamma_ival_int v1 z \/ gamma_ival_int v2 z) ->
                          IvalSpec.gamma (IvalLattice.widen hs t1 t2) z).
  { intros z [Hz | Hz]; apply IvalLattice.widen_sound; try assumption.
    - left. destruct (iv_to_itv_opt_sound sc v1 z H1 Hz) as [t' [Et' Ht']].
      rewrite E1 in Et'; inversion Et'; subst; exact Ht'.
    - right. destruct (iv_to_itv_opt_sound sc v2 z H2 Hz) as [t' [Et' Ht']].
      rewrite E2 in Et'; inversion Et'; subst; exact Ht'. }
  destruct c as [z | f | f]; simpl in *.
  - apply Hto. exact Hc.
  - destruct v1 as [[| ? ?] | | | ?], v2 as [[| ? ?] | | | ?]; simpl in *; try discriminate;
      destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
      apply Hto; (left; exact H0) || (right; exact H0).
  - destruct v1 as [[| ? ?] | | | ?], v2 as [[| ? ?] | | | ?]; simpl in *; try discriminate;
      destruct Hc as [[H0 Hf] | [H0 Hf]]; split; try exact Hf;
      apply Hto; (left; exact H0) || (right; exact H0).
Qed.

Theorem iv_widen_full_sound : forall sc size hints v1 v2 v,
  wf_ival sc v1 -> wf_ival sc v2 ->
  iv_widen_full sc size hints v1 v2 = Some v ->
  forall c, (gamma_ival v1 c \/ gamma_ival v2 c) -> gamma_ival v c.
Proof.
  intros sc size hints v1 v2 v H1 H2 Heq c Hc.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    cbn [iv_widen_full] in Heq; try discriminate;
    try (inversion Heq; subst; destruct Hc as [H | H];
         [try exact H; destruct c; simpl in H; tauto | try exact H; destruct c; simpl in H; tauto]);
    try (destruct (IvalUnified.iv_is_included _ _) eqn:Hinc;
         [destruct (iv_eqb _ _ || iv_cardinal_zero_or_one _); cbn [andb orb] in Heq;
          inversion Heq; subst;
          [destruct Hc as [H | H]; [exact (IvalUnified.iv_is_included_sound sc _ _ H1 H2 Hinc c H) | exact H]
          | exact (widen_itv_cscalar sc (size_widen_hints size ++ hints) _ _ _ _ c H1 H2 eq_refl eq_refl Hc)]
         | cbn [andb orb] in Heq; inversion Heq; subst;
           exact (widen_itv_cscalar sc (size_widen_hints size ++ hints) _ _ _ _ c H1 H2 eq_refl eq_refl Hc)]).
  - destruct (FvalLattice.is_included 24 128 f1 f2) eqn:Hinc; simpl in Heq.
    + destruct (fval_eqb 24 128 f1 f2 || FvalExt.is_singleton 24 128 f1); inversion Heq; subst;
        destruct c as [z | f | f]; simpl in *; try tauto.
      * destruct Hc as [H | H]; [| exact H].
        eapply FvalLattice.is_included_sound;
          [apply f32_prec_gt_1 | apply f32_prec_lt_emax | exact H1 | exact H2 | exact Hinc | exact H].
      * apply FvalLattice.widen_sound; assumption.
    + inversion Heq; subst; destruct c as [z | f | f]; simpl in *; try tauto.
      apply FvalLattice.widen_sound; assumption.
  - destruct (FvalLattice.is_included 53 1024 f1 f2) eqn:Hinc; simpl in Heq.
    + destruct (fval_eqb 53 1024 f1 f2 || FvalExt.is_singleton 53 1024 f1); inversion Heq; subst;
        destruct c as [z | f | f]; simpl in *; try tauto.
      * destruct Hc as [H | H]; [| exact H].
        eapply FvalLattice.is_included_sound;
          [apply f64_prec_gt_1 | apply f64_prec_lt_emax | exact H1 | exact H2 | exact Hinc | exact H].
      * apply FvalLattice.widen_sound; assumption.
    + inversion Heq; subst; destruct c as [z | f | f]; simpl in *; try tauto.
      apply FvalLattice.widen_sound; assumption.
Qed.

(** ========================================================================= *)
(** Part 5: Missing Int_val operations                                        *)
(** ========================================================================= *)

(** 5.1 Cardinality & intersects *)

Definition iv_cardinal (v : ival) : option Z :=
  match v with
  | ISet s => Some (Z.of_nat (length s))
  | ITop t => IvalExtended.cardinal t
  | IFloat32 fv => if FvalExt.is_singleton 24 128 fv then Some 1 else None
  | IFloat64 fv => if FvalExt.is_singleton 53 1024 fv then Some 1 else None
  end.

Theorem iv_cardinal_int_exact : forall sc v c,
  wf_ival sc v ->
  ival_is_int_only v ->
  iv_cardinal v = Some c ->
  0 <= c /\
  exists l : list Z,
    NoDup l /\ Z.of_nat (length l) = c /\
    (forall x, In x l <-> gamma_ival_int v x).
Proof.
  intros sc [s | f | f | t] c Hwf Hint Hcard; simpl in *; try contradiction.
  - inversion Hcard; subst c. destruct Hwf as [Hsort _].
    split; [lia |].
    exists s. split; [apply sorted_strict_NoDup; exact Hsort | split; [reflexivity | intro; tauto]].
  - pose proof (IvalExtended.cardinal_bounded_exact t c Hwf Hcard) as [Hc [l [Hnd [Hlen Hg]]]].
    split; [lia | exists l; split; [exact Hnd | split; [exact Hlen | intro x; specialize (Hg x); tauto]]].
Qed.

Theorem iv_diff_wf : forall sc val rem,
  0 <= sc -> wf_ival sc val -> wf_ival sc rem ->
  wf_ival sc (iv_diff sc val rem).
Proof. intros; apply iv_diff_if_one_wf; assumption. Qed.

Theorem iv_diff_sound : forall sc val rem z,
  wf_ival sc val -> wf_ival sc rem ->
  gamma_ival_int val z ->
  ~ gamma_ival_int rem z ->
  gamma_ival_int (iv_diff sc val rem) z.
Proof. intros; apply iv_diff_if_one_sound; assumption. Qed.

Theorem iv_cardinal_float_spec : forall sc v c,
  wf_ival sc v ->
  (match v with IFloat32 _ | IFloat64 _ => Logic.True | _ => Logic.False end) ->
  (iv_cardinal v = Some c <->
   c = 1 /\ exists x, forall y, gamma_ival v y <-> y = x).
Proof.
  intros sc [s | fv | fv | t] c Hwf Hfl; simpl in *; try contradiction.
  - pose proof (FvalExt.is_singleton_sound 24 128 fv f32_prec_gt_1 f32_prec_lt_emax Hwf) as Hsing.
    destruct (FvalExt.is_singleton 24 128 fv) eqn:Es.
    + split.
      * intro H. inversion H; subst c. split; [reflexivity |].
        destruct (proj1 Hsing eq_refl) as [f Hf].
        exists (CSFloat32 f). intros [z | f' | f']; simpl;
          [split; [contradiction | discriminate]
          | rewrite Hf; split; [intro E; subst; reflexivity | intro E; inversion E; reflexivity]
          | split; [contradiction | discriminate]].
      * intros [-> _]. reflexivity.
    + split; [discriminate |].
      intros [_ [x Hx]].
      assert (Htrue : false = true).
      { apply (proj2 Hsing).
        destruct x as [z | f | f].
        - exfalso. destruct (FvalSpec.wf_nonempty 24 128 fv f32_prec_gt_1 f32_prec_lt_emax Hwf) as [f0 Hf0].
          assert (Heq : CSFloat32 f0 = CSInt z) by (apply (proj1 (Hx (CSFloat32 f0))); exact Hf0).
          discriminate.
        - exists f. intro y. split; intro Hy.
          + pose proof (proj1 (Hx (CSFloat32 y)) Hy) as E. inversion E; reflexivity.
          + subst y. apply (proj2 (Hx (CSFloat32 f))); reflexivity.
        - exfalso. destruct (FvalSpec.wf_nonempty 24 128 fv f32_prec_gt_1 f32_prec_lt_emax Hwf) as [f0 Hf0].
          assert (Heq : CSFloat32 f0 = CSFloat64 f) by (apply (proj1 (Hx (CSFloat32 f0))); exact Hf0).
          discriminate. }
      discriminate.
  - pose proof (FvalExt.is_singleton_sound 53 1024 fv f64_prec_gt_1 f64_prec_lt_emax Hwf) as Hsing.
    destruct (FvalExt.is_singleton 53 1024 fv) eqn:Es.
    + split.
      * intro H. inversion H; subst c. split; [reflexivity |].
        destruct (proj1 Hsing eq_refl) as [f Hf].
        exists (CSFloat64 f). intros [z | f' | f']; simpl;
          [split; [contradiction | discriminate]
          | split; [contradiction | discriminate]
          | rewrite Hf; split; [intro E; subst; reflexivity | intro E; inversion E; reflexivity]].
      * intros [-> _]. reflexivity.
    + split; [discriminate |].
      intros [_ [x Hx]].
      assert (Htrue : false = true).
      { apply (proj2 Hsing).
        destruct x as [z | f | f].
        - exfalso. destruct (FvalSpec.wf_nonempty 53 1024 fv f64_prec_gt_1 f64_prec_lt_emax Hwf) as [f0 Hf0].
          assert (Heq : CSFloat64 f0 = CSInt z) by (apply (proj1 (Hx (CSFloat64 f0))); exact Hf0).
          discriminate.
        - exfalso. destruct (FvalSpec.wf_nonempty 53 1024 fv f64_prec_gt_1 f64_prec_lt_emax Hwf) as [f0 Hf0].
          assert (Heq : CSFloat64 f0 = CSFloat32 f) by (apply (proj1 (Hx (CSFloat64 f0))); exact Hf0).
          discriminate.
        - exists f. intro y. split; intro Hy.
          + pose proof (proj1 (Hx (CSFloat64 y)) Hy) as E. inversion E; reflexivity.
          + subst y. apply (proj2 (Hx (CSFloat64 f))); reflexivity. }
      discriminate.
Qed.

Definition iv_intersects (v1 v2 : ival) : bool :=
  match v1, v2 with
  | ISet s1, ISet s2 => is_intersects s1 s2
  | ISet s, ITop t | ITop t, ISet s => existsb (fun z => IvalSpec.mem z t) s
  | ITop t1, ITop t2 => IvalExtended.intersects t1 t2
  | _, _ => false
  end.

Theorem iv_intersects_iff : forall sc v1 v2,
  wf_ival sc v1 -> wf_ival sc v2 ->
  ival_is_int_only v1 -> ival_is_int_only v2 ->
  (iv_intersects v1 v2 = true <-> exists z, gamma_ival_int v1 z /\ gamma_ival_int v2 z).
Proof.
  intros sc [s1 | f1 | f1 | t1] [s2 | f2 | f2 | t2] H1 H2 Hi1 Hi2;
    simpl in *; try contradiction.
  - destruct H1 as [Hs1 _], H2 as [Hs2 _]. apply is_intersects_iff; assumption.
  - rewrite existsb_exists. split; intros [z [Hz Hm]]; exists z; split;
      try exact Hz; apply IvalSpec.mem_iff; assumption.
  - rewrite existsb_exists. split; intros [z [Hz Hm]]; exists z; split;
      try exact Hm; try exact Hz; apply IvalSpec.mem_iff; assumption.
  - apply IvalExtended.intersects_iff; assumption.
Qed.

(** 5.2 Under-approximation of union: [iv_link] *)

Fixpoint move_max_up (m : Z) (cur : Z) (s : int_set) : Z :=
  match s with
  | [] => cur
  | e :: rest =>
      let cur' := if Z.eqb e (cur + m) then e else cur in
      move_max_up m cur' rest
  end.

Fixpoint move_min_down (m : Z) (s : int_set) (cur : Z) : Z :=
  match s with
  | [] => cur
  | e :: rest =>
      let cur' := move_min_down m rest cur in
      if Z.eqb e (cur' - m) then e else cur'
  end.

Lemma move_max_up_spec : forall m s cur,
  0 < m ->
  let res := move_max_up m cur s in
  cur <= res /\
  Z.modulo res m = Z.modulo cur m /\
  forall z, cur < z <= res -> Z.modulo z m = Z.modulo cur m -> In z s.
Proof.
  intros m s. induction s as [| e rest IH]; intros cur Hm; simpl.
  - repeat split; [lia | intros z H; lia].
  - destruct (Z.eqb_spec e (cur + m)) as [He | Hne].
    + specialize (IH e Hm). destruct IH as [Hle [Hmod Hin]].
      assert (He_mod : Z.modulo e m = Z.modulo cur m).
      { rewrite He. replace (cur + m) with (cur + 1 * m) by lia. apply Z.mod_add. lia. }
      repeat split; [lia | congruence |].
      intros z [Hlo Hhi] Hzm.
      destruct (Z.eq_dec z e) as [-> | Hze]; [left; reflexivity |].
      right. apply Hin; [| congruence].
      assert (Hd : Z.divide m (z - cur)) by (apply IvalSpec.mod_eq_iff_divide; [exact Hm | congruence]).
      destruct Hd as [k Hk]. assert (1 <= k) by nia. assert (k <> 1) by (intro; lia). nia.
    + specialize (IH cur Hm). destruct IH as [Hle [Hmod Hin]].
      repeat split; [exact Hle | exact Hmod |].
      intros z Hz Hzm. right. apply Hin; assumption.
Qed.

Lemma move_min_down_spec : forall m s cur,
  0 < m ->
  let res := move_min_down m s cur in
  res <= cur /\
  Z.modulo res m = Z.modulo cur m /\
  forall z, res <= z < cur -> Z.modulo z m = Z.modulo cur m -> In z s.
Proof.
  intros m s. induction s as [| e rest IH]; intros cur Hm; simpl.
  - repeat split; [lia | intros z H; lia].
  - specialize (IH cur Hm). destruct IH as [Hle [Hmod Hin]].
    set (cur' := move_min_down m rest cur) in *.
    destruct (Z.eqb_spec e (cur' - m)) as [He | Hne].
    + assert (He_mod : Z.modulo e m = Z.modulo cur m).
      { rewrite He. replace (cur' - m) with (cur' + (-1) * m) by lia.
        rewrite Z.mod_add by lia. exact Hmod. }
      repeat split; [lia | exact He_mod |].
      intros z [Hlo Hhi] Hzm.
      destruct (Z.eq_dec z e) as [-> | Hze]; [left; reflexivity |].
      right. apply Hin; [| exact Hzm].
      destruct (Z.lt_ge_cases z cur') as [Hzlt | Hzge]; [| lia].
      exfalso.
      assert (Hd : Z.divide m (cur' - z)) by (apply IvalSpec.mod_eq_iff_divide; [exact Hm | congruence]).
      destruct Hd as [k Hk]. assert (1 <= k) by nia. assert (k <> 1) by (intro; lia). nia.
    + repeat split; [exact Hle | exact Hmod |].
      intros z Hz Hzm. right. apply Hin; assumption.
Qed.

Definition link_set_and_itv (sc : Z) (s : int_set) (t : IvalSpec.itv) : ival :=
  let r := t.(IvalSpec.rem) in
  let m := t.(IvalSpec.modu) in
  let mn' := IvalSpec.option_map (fun a => move_min_down m s a) t.(IvalSpec.min) in
  let mx' := IvalSpec.option_map (fun b => move_max_up m b s) t.(IvalSpec.max) in
  iv_of_itv sc (IvalSpec.mk_itv mn' mx' r m).

Local Arguments link_set_and_itv : simpl never.

Definition iv_link (sc : Z) (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], v | v, ISet [] => v
  | ISet s1, ISet s2 =>
      let u := is_union s1 s2 in
      if Z.leb (Z.of_nat (length u)) sc then ISet u
      else
        let t := is_to_itv u in
        match IvalExtended.cardinal t with
        | Some c => if Z.eqb c (Z.of_nat (length u)) then ITop t else ISet s1
        | None => ISet s1
        end
  | ITop t1, ITop t2 => iv_of_itv sc (IvalExtended.link t1 t2)
  | ISet s, ITop t | ITop t, ISet s => link_set_and_itv sc s t
  | _, _ => iv_bottom
  end.

Lemma link_set_and_itv_wf : forall sc s t,
  IvalSpec.wf t -> wf_ival sc (link_set_and_itv sc s t).
Proof.
  intros sc s [mn mx r m] [Hm [Hr [Hmn [Hmx Hord]]]].
  unfold link_set_and_itv; simpl in *.
  apply iv_of_itv_wf. unfold IvalSpec.wf; simpl.
  repeat split; try lia.
  - destruct mn as [a|]; simpl in *; [| exact I].
    destruct (move_min_down_spec m s a Hm) as [_ [Hmd _]]. congruence.
  - destruct mx as [b|]; simpl in *; [| exact I].
    destruct (move_max_up_spec m s b Hm) as [_ [Hmd _]]. congruence.
  - destruct mn as [a|], mx as [b|]; simpl in *; try exact I.
    destruct (move_min_down_spec m s a Hm) as [H1 _].
    destruct (move_max_up_spec m s b Hm) as [H2 _]. lia.
Qed.

Lemma link_set_and_itv_sound : forall sc s t z,
  IvalSpec.wf t ->
  gamma_ival_int (link_set_and_itv sc s t) z ->
  gamma_int_set s z \/ IvalSpec.gamma t z.
Proof.
  intros sc s [mn mx r m] z Hwf Hz.
  assert (Hwf' : IvalSpec.wf (IvalSpec.mk_itv
    (IvalSpec.option_map (fun a => move_min_down m s a) mn)
    (IvalSpec.option_map (fun b => move_max_up m b s) mx) r m)).
  { pose proof (link_set_and_itv_wf sc s (IvalSpec.mk_itv mn mx r m) Hwf) as Hw.
    unfold link_set_and_itv in Hw; simpl in Hw.
    destruct Hwf as [Hm [Hr [Hmn [Hmx Hord]]]]; simpl in *.
    unfold IvalSpec.wf; simpl; repeat split; try lia.
    - destruct mn as [a|]; simpl in *; [| exact I].
      destruct (move_min_down_spec m s a Hm) as [_ [Hmd _]]. congruence.
    - destruct mx as [b|]; simpl in *; [| exact I].
      destruct (move_max_up_spec m s b Hm) as [_ [Hmd _]]. congruence.
    - destruct mn as [a|], mx as [b|]; simpl in *; try exact I.
      destruct (move_min_down_spec m s a Hm) as [H1 _].
      destruct (move_max_up_spec m s b Hm) as [H2 _]. lia. }
  unfold link_set_and_itv in Hz; simpl in Hz.
  rewrite iv_of_itv_sound in Hz by exact Hwf'.
  destruct Hwf as [Hm [Hr [Hmn [Hmx Hord]]]]; simpl in *.
  destruct Hz as [Hlo [Hhi Hzm]].
  unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
  destruct mn as [a|]; simpl in Hlo.
  - destruct (Z.lt_ge_cases z a) as [Hzlt | Hzge].
    + left. destruct (move_min_down_spec m s a Hm) as [_ [_ Hin]].
      apply Hin; [lia | congruence].
    + destruct mx as [b|]; simpl in Hhi.
      * destruct (Z.le_gt_cases z b) as [Hzle | Hzgt].
        -- right. unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
           repeat split; assumption.
        -- left. destruct (move_max_up_spec m s b Hm) as [_ [_ Hin]].
           apply Hin; [lia | congruence].
      * right. unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
        repeat split; assumption.
  - destruct mx as [b|]; simpl in Hhi.
    + destruct (Z.le_gt_cases z b) as [Hzle | Hzgt].
      * right. unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
        repeat split; assumption.
      * left. destruct (move_max_up_spec m s b Hm) as [_ [_ Hin]].
        apply Hin; [lia | congruence].
    + right. unfold IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
      repeat split; assumption.
Qed.

Lemma NoDup_incl_eq_length : forall (l1 l2 : list Z),
  NoDup l1 -> NoDup l2 ->
  (forall x, In x l1 -> In x l2) ->
  length l1 = length l2 ->
  forall x, In x l2 -> In x l1.
Proof.
  intros l1 l2 Hnd1 Hnd2 Hincl Hlen x Hx.
  destruct (in_dec Z.eq_dec x l1) as [Hin | Hnot]; [exact Hin |].
  exfalso.
  assert (Hnd_ext : NoDup (x :: l1)) by (constructor; assumption).
  assert (Hincl_ext : incl (x :: l1) l2).
  { intros y [<- | Hy]; [exact Hx | apply Hincl; exact Hy]. }
  pose proof (NoDup_incl_length Hnd_ext Hincl_ext) as Hle.
  simpl in Hle. lia.
Qed.

Theorem iv_link_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_link sc v1 v2).
Proof.
  intros sc v1 v2 Hsc H1 H2.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    simpl; try assumption; try (apply iv_bottom_wf; exact Hsc).
  - set (u := is_union (x1 :: xs1) (x2 :: xs2)).
    assert (Hu_sort : sorted_strict u).
    { apply is_union_sorted; [destruct H1; assumption | destruct H2; assumption]. }
    destruct (Z.leb_spec (Z.of_nat (length u)) sc) as [Hle | Hgt].
    + split; assumption.
    + destruct (IvalExtended.cardinal (is_to_itv u)) as [c|]; [| exact H1].
      destruct (Z.eqb c (Z.of_nat (length u))); [apply is_to_itv_wf; exact Hu_sort | exact H1].
  - apply link_set_and_itv_wf; exact H2.
  - apply link_set_and_itv_wf; exact H1.
  - apply iv_of_itv_wf. apply IvalExtended.link_wf; assumption.
Qed.

Theorem iv_link_sound : forall sc v1 v2 z,
  wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int (iv_link sc v1 v2) z ->
  gamma_ival_int v1 z \/ gamma_ival_int v2 z.
Proof.
  intros sc v1 v2 z H1 H2 Hz.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    simpl in *; try contradiction; try tauto.
  - set (u := is_union (x1 :: xs1) (x2 :: xs2)) in *.
    assert (Hu_sort : sorted_strict u).
    { apply is_union_sorted; [destruct H1; assumption | destruct H2; assumption]. }
    destruct (Z.leb_spec (Z.of_nat (length u)) sc) as [Hle | Hgt].
    + unfold gamma_ival_int, gamma_ival in Hz.
      apply is_union_In in Hz. exact Hz.
    + destruct (IvalExtended.cardinal (is_to_itv u)) as [c|] eqn:Hcard; [| left; exact Hz].
      destruct (Z.eqb_spec c (Z.of_nat (length u))) as [Hc_eq |]; [| left; exact Hz].
      pose proof (is_to_itv_wf u Hu_sort) as Htwf.
      pose proof (IvalExtended.cardinal_bounded_exact (is_to_itv u) c Htwf Hcard)
        as [_ [l [Hnd_l [Hlen_l Hl_iff]]]].
      assert (Hz_in_l : In z l) by (apply Hl_iff; exact Hz).
      assert (Hz_in_u : In z u).
      { eapply NoDup_incl_eq_length with (l2 := l);
          [apply sorted_strict_NoDup; exact Hu_sort | exact Hnd_l | | lia | exact Hz_in_l].
        intros w Hw. apply Hl_iff. apply is_to_itv_sound; assumption. }
      apply is_union_In in Hz_in_u. exact Hz_in_u.
  - apply link_set_and_itv_sound in Hz; [exact Hz | exact H2].
  - apply link_set_and_itv_sound in Hz; [tauto | exact H1].
  - rewrite iv_of_itv_sound in Hz by (apply IvalExtended.link_wf; assumption).
    apply IvalExtended.link_sound; assumption.
Qed.

(** 5.3 Under-approximation of addition: [iv_add_under] *)

Local Arguments IvalExtended.add_under : simpl never.
Local Arguments IvalExtended.scale_div : simpl never.
Local Arguments IvalExtended.scale_div_under : simpl never.
Local Arguments IvalExtended.scale_rem : simpl never.
Local Arguments IvalExtended.subdivide : simpl never.
Local Arguments IvalArith.complement_under : simpl never.
Local Arguments IvalArith.add_singleton_int : simpl never.
Local Arguments IvalArith.neg : simpl never.
Local Arguments IvalArith.abs : simpl never.
Local Arguments IvalArith.scale : simpl never.
Local Arguments IvalArith.add : simpl never.
Local Arguments IvalArith.mul : simpl never.
Local Arguments IvalArith.div : simpl never.
Local Arguments IvalArith.ediv : simpl never.
Local Arguments IvalArith.c_rem : simpl never.
Local Arguments is_map : simpl never.
Local Arguments is_map2 : simpl never.
Local Arguments is_promote_or_set : simpl never.

Definition iv_add_under (sc : Z) (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => iv_bottom
  | ISet (x1 :: xs1), ISet s2 =>
      let m2 := is_map2 Z.add (x1 :: xs1) s2 in
      if Z.leb (Z.of_nat (length m2)) sc then ISet m2
      else ISet (is_map (Z.add x1) s2)
  | ITop t1, ITop t2 => iv_of_itv_or_bottom sc (IvalExtended.add_under t1 t2)
  | ISet (x :: _), ITop t | ITop t, ISet (x :: _) =>
      iv_of_itv sc (IvalArith.add_singleton_int x t)
  | _, _ => iv_bottom
  end.

Theorem iv_add_under_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_add_under sc v1 v2).
Proof.
  intros sc v1 v2 Hsc H1 H2.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    simpl; try (apply iv_bottom_wf; exact Hsc).
  - destruct (Z.leb_spec (Z.of_nat (length (is_map2 Z.add (x1 :: xs1) (x2 :: xs2)))) sc).
    + split; [apply is_map2_sorted | exact H].
    + apply is_map_wf; exact H2.
  - apply iv_of_itv_wf. apply IvalArith.add_singleton_int_wf; exact H2.
  - apply iv_of_itv_wf. apply IvalArith.add_singleton_int_wf; exact H1.
  - apply iv_of_itv_or_bottom_wf; [exact Hsc |].
    intros t Ht. exact (IvalExtended.add_under_wf t1 t2 t H1 H2 Ht).
Qed.

Theorem iv_add_under_sound : forall sc v1 v2 z,
  wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int (iv_add_under sc v1 v2) z ->
  exists x y, gamma_ival_int v1 x /\ gamma_ival_int v2 y /\ x + y = z.
Proof.
  intros sc v1 v2 z H1 H2 Hz.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    simpl in *; try contradiction.
  - destruct (Z.leb (Z.of_nat (length (is_map2 Z.add (x1 :: xs1) (x2 :: xs2)))) sc).
    + apply is_map2_sound in Hz. exact Hz.
    + apply is_map_sound in Hz. destruct Hz as [y [Hy Heq]].
      exists x1, y. split; [left; reflexivity | split; [exact Hy | exact Heq]].
  - rewrite iv_of_itv_sound in Hz by (apply IvalArith.add_singleton_int_wf; exact H2).
    exists x1, (z - x1). split; [left; reflexivity | split; [| lia]].
    destruct H2 as [Hm [Hr [Hmn [Hmx Hord]]]].
    destruct Hz as [Hlo [Hhi Hmod]].
    unfold IvalArith.add_singleton_int, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
    repeat split.
    + destruct (IvalSpec.min t2) as [a|]; simpl in *; [lia | exact I].
    + destruct (IvalSpec.max t2) as [b|]; simpl in *; [lia | exact I].
    + apply IvalSpec.mod_eq_iff_divide in Hmod; [| exact Hm].
      assert (Hdiv : Z.divide (IvalSpec.modu t2) ((z - x1) - IvalSpec.rem t2)).
      { destruct Hmod as [k Hk]. exists k. lia. }
      apply IvalSpec.mod_eq_iff_divide in Hdiv; [| exact Hm].
      rewrite (Z.mod_small (IvalSpec.rem t2) _ Hr) in Hdiv. exact Hdiv.
  - rewrite iv_of_itv_sound in Hz by (apply IvalArith.add_singleton_int_wf; exact H1).
    exists (z - x2), x2. split; [| split; [left; reflexivity | lia]].
    destruct H1 as [Hm [Hr [Hmn [Hmx Hord]]]].
    destruct Hz as [Hlo [Hhi Hmod]].
    unfold IvalArith.add_singleton_int, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
    repeat split.
    + destruct (IvalSpec.min t1) as [a|]; simpl in *; [lia | exact I].
    + destruct (IvalSpec.max t1) as [b|]; simpl in *; [lia | exact I].
    + apply IvalSpec.mod_eq_iff_divide in Hmod; [| exact Hm].
      assert (Hdiv : Z.divide (IvalSpec.modu t1) ((z - x2) - IvalSpec.rem t1)).
      { destruct Hmod as [k Hk]. exists k. lia. }
      apply IvalSpec.mod_eq_iff_divide in Hdiv; [| exact Hm].
      rewrite (Z.mod_small (IvalSpec.rem t1) _ Hr) in Hdiv. exact Hdiv.
  - destruct (IvalExtended.add_under t1 t2) as [| res] eqn:E; unfold iv_of_itv_or_bottom in Hz; [contradiction |].
    rewrite iv_of_itv_sound in Hz by (exact (IvalExtended.add_under_wf t1 t2 res H1 H2 E)).
    exact (IvalExtended.add_under_sound t1 t2 res H1 H2 E z Hz).
Qed.

(** 5.4 Unary & scaling ops: [iv_add_singleton], [iv_neg], [iv_abs],
        [iv_scale], [iv_scale_div], [iv_scale_div_under], [iv_scale_rem] *)

Definition iv_add_singleton (sc : Z) (k : Z) (v : ival) : ival :=
  match v with
  | ISet s => ISet (is_map (Z.add k) s)
  | ITop t => iv_of_itv sc (IvalArith.add_singleton_int k t)
  | IFloat32 _ | IFloat64 _ => iv_top
  end.

Theorem iv_add_singleton_wf : forall sc k v,
  wf_ival sc v -> wf_ival sc (iv_add_singleton sc k v).
Proof.
  intros sc k [s | f | f | t] Hwf; simpl.
  - apply is_map_wf; exact Hwf.
  - apply (iv_top_wf sc).
  - apply (iv_top_wf sc).
  - apply iv_of_itv_wf; apply IvalArith.add_singleton_int_wf; exact Hwf.
Qed.

Theorem iv_add_singleton_sound : forall sc k v x,
  wf_ival sc v -> gamma_ival_int v x ->
  gamma_ival_int (iv_add_singleton sc k v) (k + x).
Proof.
  intros sc k [s | f | f | t] x Hwf Hx; simpl in *; try contradiction.
  - apply is_map_sound. exists x; split; [exact Hx | reflexivity].
  - rewrite iv_of_itv_sound by (apply IvalArith.add_singleton_int_wf; exact Hwf).
    apply IvalArith.add_singleton_int_sound; assumption.
Qed.

Definition iv_neg (sc : Z) (v : ival) : ival :=
  match v with
  | ISet s => ISet (is_map Z.opp s)
  | ITop t => iv_of_itv sc (IvalArith.neg t)
  | IFloat32 _ | IFloat64 _ => iv_top
  end.

Theorem iv_neg_wf : forall sc v,
  wf_ival sc v -> wf_ival sc (iv_neg sc v).
Proof.
  intros sc [s | f | f | t] Hwf; simpl.
  - apply is_map_wf; exact Hwf.
  - apply (iv_top_wf sc).
  - apply (iv_top_wf sc).
  - apply iv_of_itv_wf; apply IvalArith.neg_wf; exact Hwf.
Qed.

Theorem iv_neg_sound : forall sc v x,
  wf_ival sc v -> gamma_ival_int v x ->
  gamma_ival_int (iv_neg sc v) (- x).
Proof.
  intros sc [s | f | f | t] x Hwf Hx; simpl in *; try contradiction.
  - apply is_map_sound. exists x; split; [exact Hx | reflexivity].
  - rewrite iv_of_itv_sound by (apply IvalArith.neg_wf; exact Hwf).
    apply IvalArith.neg_sound; assumption.
Qed.

Definition iv_abs (sc : Z) (v : ival) : ival :=
  match v with
  | ISet s => ISet (is_map Z.abs s)
  | ITop t => iv_of_itv sc (IvalArith.abs t)
  | IFloat32 _ | IFloat64 _ => iv_top
  end.

Theorem iv_abs_wf : forall sc v,
  wf_ival sc v -> wf_ival sc (iv_abs sc v).
Proof.
  intros sc [s | f | f | t] Hwf; simpl.
  - apply is_map_wf; exact Hwf.
  - apply (iv_top_wf sc).
  - apply (iv_top_wf sc).
  - apply iv_of_itv_wf; apply IvalArith.abs_wf; exact Hwf.
Qed.

Theorem iv_abs_sound : forall sc v x,
  wf_ival sc v -> gamma_ival_int v x ->
  gamma_ival_int (iv_abs sc v) (Z.abs x).
Proof.
  intros sc [s | f | f | t] x Hwf Hx; simpl in *; try contradiction.
  - apply is_map_sound. exists x; split; [exact Hx | reflexivity].
  - rewrite iv_of_itv_sound by (apply IvalArith.abs_wf; exact Hwf).
    apply IvalArith.abs_sound; assumption.
Qed.

Definition iv_scale (sc : Z) (f : Z) (v : ival) : ival :=
  if Z.eqb f 0 then
    if iv_is_bottom v then iv_bottom else iv_inject_singleton sc 0
  else
    match v with
    | ISet s => ISet (is_map (Z.mul f) s)
    | ITop t => iv_of_itv sc (IvalArith.scale f t)
    | IFloat32 _ | IFloat64 _ => iv_top
    end.

Theorem iv_scale_wf : forall sc f v,
  0 <= sc -> wf_ival sc v -> wf_ival sc (iv_scale sc f v).
Proof.
  intros sc f v Hsc Hwf. unfold iv_scale.
  destruct (Z.eqb f 0).
  - destruct (iv_is_bottom v); [apply iv_bottom_wf; exact Hsc | apply iv_inject_singleton_wf].
  - destruct v as [s | fl | fl | t];
      [apply is_map_wf; exact Hwf | apply (iv_top_wf sc) | apply (iv_top_wf sc)
      | apply iv_of_itv_wf; apply IvalArith.scale_wf; exact Hwf].
Qed.

Theorem iv_scale_sound : forall sc f v x,
  wf_ival sc v -> gamma_ival_int v x ->
  gamma_ival_int (iv_scale sc f v) (f * x).
Proof.
  intros sc f v x Hwf Hx. unfold iv_scale.
  destruct (Z.eqb_spec f 0) as [-> | Hnz].
  - destruct (iv_is_bottom v) eqn:Eb.
    + exfalso. eapply (proj1 (iv_is_bottom_spec sc v Hwf) Eb (CSInt x)). exact Hx.
    + rewrite iv_inject_singleton_sound. lia.
  - destruct v as [s | fl | fl | t]; simpl in *; try contradiction.
    + apply is_map_sound. exists x; split; [exact Hx | reflexivity].
    + rewrite iv_of_itv_sound by (apply IvalArith.scale_wf; exact Hwf).
      apply IvalArith.scale_sound; assumption.
Qed.

Definition iv_scale_div (sc : Z) (pos : bool) (f : Z) (v : ival) : ival :=
  if Z.eqb f 0 then iv_bottom
  else
    match v with
    | ISet s => ISet (is_map (fun x => IvalExtended.div_op pos x f) s)
    | ITop t => iv_of_itv sc (IvalExtended.scale_div pos f t)
    | IFloat32 _ | IFloat64 _ => iv_top
    end.

Theorem iv_scale_div_wf : forall sc pos f v,
  0 <= sc -> wf_ival sc v -> wf_ival sc (iv_scale_div sc pos f v).
Proof.
  intros sc pos f v Hsc Hwf. unfold iv_scale_div.
  destruct (Z.eqb f 0); [apply iv_bottom_wf; exact Hsc |].
  destruct v as [s | fl | fl | t];
    [apply is_map_wf; exact Hwf | apply (iv_top_wf sc) | apply (iv_top_wf sc)
    | apply iv_of_itv_wf; apply IvalExtended.scale_div_wf; exact Hwf].
Qed.

Theorem iv_scale_div_sound : forall sc pos f v x,
  wf_ival sc v -> f <> 0 -> gamma_ival_int v x ->
  gamma_ival_int (iv_scale_div sc pos f v) (IvalExtended.div_op pos x f).
Proof.
  intros sc pos f v x Hwf Hf Hx. unfold iv_scale_div.
  destruct (Z.eqb_spec f 0); [lia |].
  destruct v as [s | fl | fl | t]; simpl in *; try contradiction.
  - apply is_map_sound. exists x; split; [exact Hx | reflexivity].
  - rewrite iv_of_itv_sound by (apply IvalExtended.scale_div_wf; exact Hwf).
    apply IvalExtended.scale_div_sound; assumption.
Qed.

Definition iv_scale_div_under (sc : Z) (pos : bool) (f : Z) (v : ival) : ival :=
  if Z.eqb f 0 then iv_bottom
  else
    match v with
    | ISet s => ISet (is_map (fun x => IvalExtended.div_op pos x f) s)
    | ITop t => iv_of_itv_or_bottom sc (IvalExtended.scale_div_under pos f t)
    | IFloat32 _ | IFloat64 _ => iv_bottom
    end.

Theorem iv_scale_div_under_wf : forall sc pos f v,
  0 <= sc -> wf_ival sc v -> wf_ival sc (iv_scale_div_under sc pos f v).
Proof.
  intros sc pos f v Hsc Hwf. unfold iv_scale_div_under.
  destruct (Z.eqb f 0); [apply iv_bottom_wf; exact Hsc |].
  destruct v as [s | fl | fl | t];
    try (apply iv_bottom_wf; exact Hsc);
    [apply is_map_wf; exact Hwf |].
  apply iv_of_itv_or_bottom_wf; [exact Hsc |].
  intros res Hres. exact (IvalExtended.scale_div_under_wf pos f t res Hwf Hres).
Qed.

Theorem iv_scale_div_under_sound : forall sc pos f v y,
  wf_ival sc v -> f <> 0 ->
  gamma_ival_int (iv_scale_div_under sc pos f v) y ->
  exists x, gamma_ival_int v x /\ IvalExtended.div_op pos x f = y.
Proof.
  intros sc pos f v y Hwf Hf Hy. unfold iv_scale_div_under in Hy.
  destruct (Z.eqb_spec f 0); [lia |].
  destruct v as [s | fl | fl | t]; simpl in *; try contradiction.
  - apply is_map_sound in Hy. exact Hy.
  - destruct (IvalExtended.scale_div_under pos f t) as [| res] eqn:E; unfold iv_of_itv_or_bottom in Hy; [contradiction |].
    rewrite iv_of_itv_sound in Hy by (exact (IvalExtended.scale_div_under_wf pos f t res Hwf E)).
    exact (IvalExtended.scale_div_under_sound pos f t res Hwf Hf E y Hy).
Qed.

Definition iv_scale_rem (sc : Z) (pos : bool) (f : Z) (v : ival) : ival :=
  if Z.eqb f 0 then iv_bottom
  else
    match v with
    | ISet s => ISet (is_map (fun x => IvalExtended.rem_op pos x f) s)
    | ITop t => iv_of_itv sc (IvalExtended.scale_rem pos f t)
    | IFloat32 _ | IFloat64 _ => iv_top
    end.

Theorem iv_scale_rem_wf : forall sc pos f v,
  0 <= sc -> wf_ival sc v -> wf_ival sc (iv_scale_rem sc pos f v).
Proof.
  intros sc pos f v Hsc Hwf. unfold iv_scale_rem.
  destruct (Z.eqb f 0); [apply iv_bottom_wf; exact Hsc |].
  destruct v as [s | fl | fl | t];
    [apply is_map_wf; exact Hwf | apply (iv_top_wf sc) | apply (iv_top_wf sc)
    | apply iv_of_itv_wf; apply IvalExtended.scale_rem_wf; exact Hwf].
Qed.

Theorem iv_scale_rem_sound : forall sc pos f v x,
  wf_ival sc v -> f <> 0 -> gamma_ival_int v x ->
  gamma_ival_int (iv_scale_rem sc pos f v) (IvalExtended.rem_op pos x f).
Proof.
  intros sc pos f v x Hwf Hf Hx. unfold iv_scale_rem.
  destruct (Z.eqb_spec f 0); [lia |].
  destruct v as [s | fl | fl | t]; simpl in *; try contradiction.
  - apply is_map_sound. exists x; split; [exact Hx | reflexivity].
  - rewrite iv_of_itv_sound by (apply IvalExtended.scale_rem_wf; exact Hwf).
    apply IvalExtended.scale_rem_sound; assumption.
Qed.

(** 5.5 Subdivision, bit extraction, create_all_values, all_values, complement_under *)

Definition iv_subdivide (sc : Z) (v : ival) : option (ival * ival) :=
  match v with
  | ISet s =>
      match is_subdivide s with
      | Some (s1, s2) => Some (ISet s1, ISet s2)
      | None => None
      end
  | ITop t =>
      match IvalExtended.subdivide t with
      | Some (t1, t2) => Some (iv_of_itv sc t1, iv_of_itv sc t2)
      | None => None
      end
  | IFloat32 _ | IFloat64 _ => None
  end.

Theorem iv_subdivide_spec : forall sc v v1 v2,
  wf_ival sc v ->
  iv_subdivide sc v = Some (v1, v2) ->
  wf_ival sc v1 /\ wf_ival sc v2 /\
  (forall z, gamma_ival_int v z <-> gamma_ival_int v1 z \/ gamma_ival_int v2 z) /\
  (forall z, ~ (gamma_ival_int v1 z /\ gamma_ival_int v2 z)).
Proof.
  intros sc [s | f | f | t] v1 v2 Hwf Hsub; simpl in Hsub; try discriminate.
  - destruct (is_subdivide s) as [[s1 s2]|] eqn:E; [| discriminate].
    inversion Hsub; subst v1 v2.
    destruct (is_subdivide_spec sc s s1 s2 Hwf E) as [H1 [H2 [Hcov [Hdisj _]]]].
    split; [exact H1 | split; [exact H2 | split; [exact Hcov | exact Hdisj]]].
  - destruct (IvalExtended.subdivide t) as [[t1 t2]|] eqn:E; [| discriminate].
    inversion Hsub; subst v1 v2.
    pose proof (IvalExtended.subdivide_wf t t1 t2 Hwf E) as [H1 H2].
    split; [| split; [| split]].
    + apply iv_of_itv_wf; exact H1.
    + apply iv_of_itv_wf; exact H2.
    + intro z. rewrite !iv_of_itv_sound by assumption.
      apply IvalExtended.subdivide_cover; assumption.
    + intros z [Hz1 Hz2].
      rewrite iv_of_itv_sound in Hz1 by exact H1.
      rewrite iv_of_itv_sound in Hz2 by exact H2.
      exact (IvalExtended.subdivide_disjoint t t1 t2 Hwf E z (conj Hz1 Hz2)).
Qed.

Definition z_extract_bits (start stop x : Z) : Z :=
  IvalExtended.rem_op true (IvalExtended.div_op true x (Z.shiftl 1 start))
                      (Z.shiftl 1 (stop - start + 1)).

Definition iv_extract_bits (sc : Z) (start stop : Z) (v : ival) : ival :=
  if Z.ltb start 0 || Z.ltb stop start then iv_top
  else if Z.ltb 4096 start || Z.ltb 4096 (stop - start + 1) then iv_top
  else
    match v with
    | ISet s => ISet (is_map (z_extract_bits start stop) s)
    | ITop _ =>
        let dived := iv_scale_div sc true (Z.shiftl 1 start) v in
        iv_scale_rem sc true (Z.shiftl 1 (stop - start + 1)) dived
    | IFloat32 _ | IFloat64 _ => iv_top
    end.

Theorem iv_extract_bits_wf : forall sc start stop v,
  0 <= sc -> wf_ival sc v -> wf_ival sc (iv_extract_bits sc start stop v).
Proof.
  intros sc start stop v Hsc Hwf. unfold iv_extract_bits.
  destruct (Z.ltb start 0 || Z.ltb stop start); [apply (iv_top_wf sc) |].
  destruct (Z.ltb 4096 start || Z.ltb 4096 (stop - start + 1)); [apply (iv_top_wf sc) |].
  destruct v as [s | f | f | t]; try apply (iv_top_wf sc).
  - apply is_map_wf; exact Hwf.
  - apply iv_scale_rem_wf; [exact Hsc | apply iv_scale_div_wf; assumption].
Qed.

Theorem iv_extract_bits_sound : forall sc start stop v x,
  0 <= sc -> wf_ival sc v ->
  0 <= start -> start <= stop ->
  gamma_ival_int v x ->
  gamma_ival_int (iv_extract_bits sc start stop v) (z_extract_bits start stop x).
Proof.
  intros sc start stop v x Hsc Hwf Hst Hle Hx. unfold iv_extract_bits.
  destruct (Z.ltb_spec start 0); [lia |].
  destruct (Z.ltb_spec stop start); [lia |]. simpl.
  destruct (Z.ltb 4096 start || Z.ltb 4096 (stop - start + 1)); [apply iv_top_sound_int |].
  destruct v as [s | f | f | t]; simpl in *; try contradiction.
  - apply is_map_sound. exists x; split; [exact Hx | reflexivity].
  - assert (Hp1 : Z.shiftl 1 start <> 0).
    { rewrite Z.shiftl_1_l. pose proof (Z.pow_pos_nonneg 2 start ltac:(lia) Hst). lia. }
    assert (Hp2 : Z.shiftl 1 (stop - start + 1) <> 0).
    { rewrite Z.shiftl_1_l. pose proof (Z.pow_pos_nonneg 2 (stop - start + 1) ltac:(lia) ltac:(lia)). lia. }
    unfold z_extract_bits.
    apply iv_scale_rem_sound; [apply iv_scale_div_wf; assumption | exact Hp2 |].
    apply iv_scale_div_sound; assumption.
Qed.

Definition iv_create_all_values (sc : Z) (signed : bool) (size : Z) : ival :=
  if Z.ltb size 0 || Z.ltb 4096 size then iv_top
  else if Z.eqb size 0 then iv_inject_singleton sc 0
  else if signed then
    let b := Z.shiftl 1 (size - 1) in
    iv_inject_range sc (Some (- b)) (Some (b - 1))
  else
    let b := Z.shiftl 1 size in
    iv_inject_range sc (Some 0) (Some (b - 1)).

Theorem iv_create_all_values_wf : forall sc signed size,
  0 <= sc -> wf_ival sc (iv_create_all_values sc signed size).
Proof.
  intros sc signed size Hsc. unfold iv_create_all_values.
  destruct (Z.ltb size 0 || Z.ltb 4096 size); [apply (iv_top_wf sc) |].
  destruct (Z.eqb size 0); [apply iv_inject_singleton_wf |].
  destruct signed; apply iv_inject_range_wf; exact Hsc.
Qed.

Theorem iv_create_all_values_sound : forall sc (signed : bool) size z,
  0 < size ->
  (if signed then - Z.pow 2 (size - 1) <= z <= Z.pow 2 (size - 1) - 1
   else 0 <= z <= Z.pow 2 size - 1) ->
  gamma_ival_int (iv_create_all_values sc signed size) z.
Proof.
  intros sc signed size z Hsz Hbd. unfold iv_create_all_values.
  destruct (Z.ltb_spec size 0); [lia |].
  destruct (Z.ltb_spec 4096 size); cbn [orb]; [apply iv_top_sound_int |].
  destruct (Z.eqb_spec size 0); [lia |].
  destruct signed; apply iv_inject_range_sound; unfold IvalSpec.bound_le, IvalSpec.bound_ge;
    try rewrite Z.shiftl_1_l; lia.
Qed.

Definition iv_all_values (sc : Z) (size : Z) (v : ival) : bool :=
  if Z.ltb size 0 || Z.ltb 64 size then false
  else if Z.eqb size 0 then negb (iv_is_bottom v) && iv_is_int v
  else
    match v with
    | ITop t =>
        Z.eqb t.(IvalSpec.modu) 1 &&
        match t.(IvalSpec.min), t.(IvalSpec.max) with
        | Some mn, Some mx => Z.leb (Z.shiftl 1 size) (mx - mn + 1)
        | _, _ => true
        end
    | ISet s =>
        Z.leb (Z.shiftl 1 size) (Z.of_nat (length s)) &&
        iv_eqb (iv_cast_int_to_int sc size false (ISet s))
               (iv_create_all_values sc false size)
    | IFloat32 _ | IFloat64 _ => false
    end.

Theorem iv_all_values_sound : forall sc size v,
  0 <= sc -> wf_ival sc v ->
  0 < size ->
  iv_all_values sc size v = true ->
  forall z, 0 <= z < Z.pow 2 size ->
    exists x, gamma_ival_int v x /\ IvalSpec.z_cast size false x = z.
Proof.
  intros sc size v Hsc Hwf Hsz Hall z Hz.
  unfold iv_all_values in Hall.
  destruct (Z.ltb_spec size 0); [lia |].
  destruct (Z.ltb_spec 64 size); cbn [orb] in Hall; [discriminate |].
  destruct (Z.eqb_spec size 0); [lia |].
  assert (Hpow_pos : 0 < Z.pow 2 size) by (apply Z.pow_pos_nonneg; lia).
  destruct v as [s | f | f | [mn mx r m]]; try discriminate.
  - (* ISet s: cast to unsigned size equals [0..2^size - 1] *)
    rewrite andb_true_iff, Z.leb_le, iv_eqb_eq in Hall.
    destruct Hall as [Hlen_ge Hcast_eq].
    assert (Hz_in : gamma_ival_int (iv_cast_int_to_int sc size false (ISet s)) z).
    { rewrite Hcast_eq. apply iv_create_all_values_sound; [exact Hsz | lia]. }
    unfold iv_cast_int_to_int in Hz_in.
    destruct s as [| a s']; [rewrite Z.shiftl_1_l in Hlen_ge; simpl in Hlen_ge; lia |].
    destruct (Z.leb_spec size 0); [lia |].
    unfold is_promote_or_set in Hz_in.
    destruct (Z.leb_spec (Z.of_nat (length (is_map (IvalSpec.z_cast size false) (a :: s')))) sc).
    + unfold gamma_ival_int, gamma_ival in Hz_in.
      apply is_map_sound in Hz_in. exact Hz_in.
    + pose proof (is_map_length_le (IvalSpec.z_cast size false) (a :: s')).
      destruct Hwf as [_ Hlen]. lia.
  - (* ITop t: modu = 1 and length >= 2^size *)
    rewrite andb_true_iff, Z.eqb_eq in Hall.
    destruct Hall as [Hm1 Hspan].
    destruct Hwf as [Hm [Hr [Hmn [Hmx Hord]]]]; simpl in *. subst m.
    assert (Hr0 : r = 0) by lia. subst r.
    set (M := Z.pow 2 size).
    destruct mn as [a|], mx as [b|]; simpl in Hspan.
    + rewrite Z.leb_le, Z.shiftl_1_l in Hspan. fold M in Hspan.
      set (x := a + Z.modulo (z - a) M).
      exists x. split.
      * unfold gamma_ival_int, gamma_ival, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
        pose proof (Z.mod_pos_bound (z - a) M Hpow_pos).
        repeat split; try lia; apply Z.mod_1_r.
      * unfold IvalSpec.z_cast. fold M.
        unfold x.
        rewrite Z.add_mod_idemp_r by lia.
        replace (a + (z - a)) with z by lia.
        apply Z.mod_small. exact Hz.
    + (* [a .. +oo] *)
      set (x := a + Z.modulo (z - a) M).
      exists x. split.
      * unfold gamma_ival_int, gamma_ival, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
        pose proof (Z.mod_pos_bound (z - a) M Hpow_pos).
        repeat split; try lia; try exact I; apply Z.mod_1_r.
      * unfold IvalSpec.z_cast. fold M.
        unfold x.
        rewrite Z.add_mod_idemp_r by lia.
        replace (a + (z - a)) with z by lia.
        apply Z.mod_small. exact Hz.
    + (* [-oo .. b] *)
      set (x := b - Z.modulo (b - z) M).
      exists x. split.
      * unfold gamma_ival_int, gamma_ival, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
        pose proof (Z.mod_pos_bound (b - z) M Hpow_pos).
        repeat split; try lia; try exact I; apply Z.mod_1_r.
      * unfold IvalSpec.z_cast. fold M.
        assert (Hdiv : Z.divide M (x - z)).
        { unfold x.
          pose proof (Z.div_mod (b - z) M ltac:(lia)) as Hdm.
          exists ((b - z) / M). nia. }
        apply IvalSpec.mod_eq_iff_divide in Hdiv; [| exact Hpow_pos].
        rewrite Hdiv. apply Z.mod_small. exact Hz.
    + (* [-oo .. +oo] *)
      exists z. split.
      * unfold gamma_ival_int, gamma_ival, IvalSpec.gamma, IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
        repeat split; apply Z.mod_1_r.
      * unfold IvalSpec.z_cast. fold M.
        apply Z.mod_small. exact Hz.
Qed.

(** Complement under-approximation: [iv_complement_under] *)

Fixpoint widest_gap_aux (cur hi : Z) (s : int_set) (best : option (Z * Z))
  : option (Z * Z) :=
  let pick (a b : Z) (acc : option (Z * Z)) : option (Z * Z) :=
    if Z.leb a b then
      match acc with
      | None => Some (a, b)
      | Some (ba, bb) => if Z.ltb (bb - ba) (b - a) then Some (a, b) else acc
      end
    else acc
  in
  match s with
  | [] => pick cur hi best
  | x :: xs =>
      if Z.ltb x cur then widest_gap_aux cur hi xs best
      else if Z.ltb hi x then pick cur hi best
      else widest_gap_aux (x + 1) hi xs (pick cur (x - 1) best)
  end.

(** Even cleaner: prove [widest_gap_aux] with a single general predicate [P : Z -> Prop]
    meaning "z is forbidden", initialized to [fun z => In z s0]! *)
Lemma widest_gap_aux_disjoint : forall (P : Z -> Prop) lo hi s cur best a b,
  lo <= cur ->
  sorted_strict s ->
  (forall z, cur <= z <= hi -> P z -> In z s) ->
  (forall u v, best = Some (u, v) ->
     lo <= u /\ u <= v /\ v <= hi /\ forall z, u <= z <= v -> ~ P z) ->
  widest_gap_aux cur hi s best = Some (a, b) ->
  lo <= a /\ a <= b /\ b <= hi /\ forall z, a <= z <= b -> ~ P z.
Proof.
  intros P lo hi s.
  induction s as [| x xs IH]; intros cur best a b Hlocur Hsort Hcov Hbest Hres; simpl in Hres.
  - destruct (Z.leb_spec cur hi) as [Hle | Hgt].
    + destruct best as [[u v]|].
      * destruct (Z.ltb (v - u) (hi - cur)).
        -- inversion Hres; subst a b.
           repeat split; try lia. intros z Hz Hp. exact (Hcov z Hz Hp).
        -- inversion Hres; subst a b. apply Hbest; reflexivity.
      * inversion Hres; subst a b.
        repeat split; try lia. intros z Hz Hp. exact (Hcov z Hz Hp).
    + destruct best as [[u v]|]; [| discriminate].
      inversion Hres; subst a b. apply Hbest; reflexivity.
  - apply sorted_strict_cons_iff in Hsort. destruct Hsort as [Hxs Hxlt].
    destruct (Z.ltb_spec x cur) as [Hxcur | Hcurx].
    + eapply IH; [exact Hlocur | exact Hxs | | exact Hbest | exact Hres].
      intros z Hz Hp. destruct (Hcov z Hz Hp) as [<- | Hin]; [lia | exact Hin].
    + destruct (Z.ltb_spec hi x) as [Hhix | Hxhi].
      * destruct (Z.leb_spec cur hi) as [Hle | Hgt].
        -- destruct best as [[u v]|].
           ++ destruct (Z.ltb (v - u) (hi - cur)).
              ** inversion Hres; subst a b. repeat split; try lia.
                 intros z Hz Hp.
                 destruct (Hcov z Hz Hp) as [<- | Hin]; [lia | specialize (Hxlt z Hin); lia].
              ** inversion Hres; subst a b. apply Hbest; reflexivity.
           ++ inversion Hres; subst a b. repeat split; try lia.
              intros z Hz Hp.
              destruct (Hcov z Hz Hp) as [<- | Hin]; [lia | specialize (Hxlt z Hin); lia].
        -- destruct best as [[u v]|]; [| discriminate].
           inversion Hres; subst a b. apply Hbest; reflexivity.
      * eapply IH with (cur := x + 1); [lia | exact Hxs | | | exact Hres].
        -- intros z Hz Hp.
           destruct (Hcov z ltac:(lia) Hp) as [<- | Hin]; [lia | exact Hin].
        -- intros u v Huv.
           destruct (Z.leb_spec cur (x - 1)) as [Hcx | Hcx].
           ++ destruct best as [[ou ov]|].
              ** destruct (Z.ltb (ov - ou) (x - 1 - cur)).
                 --- inversion Huv; subst u v. repeat split; try lia.
                     intros z Hz Hp.
                     destruct (Hcov z ltac:(lia) Hp) as [<- | Hin]; [lia | specialize (Hxlt z Hin); lia].
                 --- inversion Huv; subst u v. apply Hbest; reflexivity.
              ** inversion Huv; subst u v. repeat split; try lia.
                 intros z Hz Hp.
                 destruct (Hcov z ltac:(lia) Hp) as [<- | Hin]; [lia | specialize (Hxlt z Hin); lia].
           ++ destruct best as [[ou ov]|]; [| discriminate].
              inversion Huv; subst u v. apply Hbest; reflexivity.
Qed.

Definition iv_complement_under (sc : Z) (size : Z) (signed : bool) (v : ival) : ival :=
  if Z.ltb size 1 || Z.ltb 4096 size then iv_bottom
  else
    let b := Z.shiftl 1 (if signed then size - 1 else size) in
    let lo := if signed then - b else 0 in
    let hi := b - 1 in
    match v with
    | ISet s =>
        match widest_gap_aux lo hi s None with
        | Some (a, c) => iv_inject_range sc (Some a) (Some c)
        | None => iv_bottom
        end
    | ITop t => iv_of_itv_or_bottom sc (IvalArith.complement_under lo hi t)
    | IFloat32 _ | IFloat64 _ => iv_bottom
    end.

Theorem iv_complement_under_wf : forall sc size signed v,
  0 <= sc -> wf_ival sc v ->
  wf_ival sc (iv_complement_under sc size signed v).
Proof.
  intros sc size signed v Hsc Hwf. unfold iv_complement_under.
  destruct (Z.ltb size 1 || Z.ltb 4096 size); [apply iv_bottom_wf; exact Hsc |].
  destruct v as [s | f | f | t]; try (apply iv_bottom_wf; exact Hsc).
  - destruct (widest_gap_aux _ _ s None) as [[a c]|];
      [apply iv_inject_range_wf; exact Hsc | apply iv_bottom_wf; exact Hsc].
  - apply iv_of_itv_or_bottom_wf; [exact Hsc |].
    intros r Hr. exact (IvalArith.complement_under_wf _ _ t r Hr).
Qed.

Theorem iv_complement_under_sound : forall sc size (signed : bool) v z,
  wf_ival sc v ->
  gamma_ival_int (iv_complement_under sc size signed v) z ->
  1 <= size <= 4096 /\
  (if signed then - Z.pow 2 (size - 1) <= z <= Z.pow 2 (size - 1) - 1
   else 0 <= z <= Z.pow 2 size - 1) /\
  ~ gamma_ival_int v z.
Proof.
  intros sc size signed v z Hwf Hz. unfold iv_complement_under in Hz.
  destruct (Z.ltb_spec size 1); [simpl in Hz; contradiction |].
  destruct (Z.ltb_spec 4096 size); simpl in Hz; [contradiction |].
  set (b := Z.shiftl 1 (if signed then size - 1 else size)) in *.
  set (lo := if signed then - b else 0) in *.
  set (hi := b - 1) in *.
  assert (Hb_eq : b = Z.pow 2 (if signed then size - 1 else size))
    by (unfold b; apply Z.shiftl_1_l).
  destruct v as [s | f | f | t]; try contradiction.
  - destruct (widest_gap_aux lo hi s None) as [[a c]|] eqn:Eg; [| contradiction].
    destruct Hwf as [Hsort _].
    pose proof (widest_gap_aux_disjoint (fun w => In w s) lo hi s lo None a c
                  (Z.le_refl lo) Hsort (fun w _ Hw => Hw) (fun _ _ H => ltac:(discriminate)) Eg)
      as [Hloa [Hac [Hchi Hdisj]]].
    unfold iv_inject_range in Hz.
    destruct (Z.ltb_spec c a); [lia |].
    rewrite iv_of_itv_sound in Hz by (apply IvalSpec.inject_range_wf; lia).
    apply IvalSpec.inject_range_sound in Hz.
    destruct Hz as [Haz Hzc]. unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
    repeat split; try lia.
    + destruct signed; unfold lo, hi in *; rewrite Hb_eq in *; lia.
    + apply Hdisj. lia.
  - destruct (IvalArith.complement_under lo hi t) as [| r] eqn:Ec; unfold iv_of_itv_or_bottom in Hz; [contradiction |].
    rewrite iv_of_itv_sound in Hz by (eapply IvalArith.complement_under_wf; eassumption).
    pose proof (IvalArith.complement_under_sound lo hi t r Hwf Ec z Hz) as [[Hlo Hhi] Hnt].
    repeat split; try lia; try exact Hnt.
    destruct signed; unfold lo, hi in *; rewrite Hb_eq in *; lia.
Qed.

(** ========================================================================= *)
(** Part 6: Set-preserving arithmetic upgrades                                *)
(** ========================================================================= *)

Local Arguments iv_add_singleton : simpl never.
Local Arguments iv_scale : simpl never.
Local Arguments iv_scale_div : simpl never.
Local Arguments iv_scale_rem : simpl never.

Definition iv_add_int_v2 (sc : Z) (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => iv_bottom
  | ISet s1, ISet s2 => is_promote_or_set sc (is_map2 Z.add s1 s2)
  | ISet [x], ITop t | ITop t, ISet [x] => iv_add_singleton sc x (ITop t)
  | ISet s, ITop t => iv_of_itv sc (IvalArith.add (is_to_itv s) t)
  | ITop t, ISet s => iv_of_itv sc (IvalArith.add t (is_to_itv s))
  | ITop t1, ITop t2 => iv_of_itv sc (IvalArith.add t1 t2)
  | _, _ => iv_top
  end.

Theorem iv_add_int_v2_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_add_int_v2 sc v1 v2).
Proof.
  intros sc v1 v2 Hsc H1 H2.
  destruct v1 as [[| x1 [| y1 ys1]] | f1 | f1 | t1],
           v2 as [[| x2 [| y2 ys2]] | f2 | f2 | t2];
    simpl; try (apply iv_bottom_wf; exact Hsc); try apply (iv_top_wf sc);
    try (apply is_promote_or_set_wf; apply is_map2_sorted);
    try (apply iv_add_singleton_wf; assumption);
    try (apply iv_of_itv_wf; apply IvalArith.add_wf;
         try assumption; apply is_to_itv_wf; first [destruct H1; assumption | destruct H2; assumption]).
Qed.

Theorem iv_add_int_v2_sound : forall sc v1 v2 x y,
  wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (iv_add_int_v2 sc v1 v2) (x + y).
Proof.
  intros sc v1 v2 x y H1 H2 Hx Hy.
  destruct v1 as [[| x1 [| y1 ys1]] | f1 | f1 | t1],
           v2 as [[| x2 [| y2 ys2]] | f2 | f2 | t2];
    simpl in *; try contradiction.
  - apply is_promote_or_set_sound; [apply is_map2_sorted |].
    apply is_map2_sound. exists x, y; repeat split; assumption.
  - apply is_promote_or_set_sound; [apply is_map2_sorted |].
    apply is_map2_sound. exists x, y; repeat split; assumption.
  - destruct Hx as [<- | []].
    apply iv_add_singleton_sound; assumption.
  - apply is_promote_or_set_sound; [apply is_map2_sorted |].
    apply is_map2_sound. exists x, y; repeat split; assumption.
  - apply is_promote_or_set_sound; [apply is_map2_sorted |].
    apply is_map2_sound. exists x, y; repeat split; assumption.
  - rewrite iv_of_itv_sound by (apply IvalArith.add_wf; [apply is_to_itv_wf; destruct H1; assumption | exact H2]).
    apply IvalArith.add_sound; [apply is_to_itv_wf; destruct H1; assumption | exact H2 | | exact Hy].
    apply is_to_itv_sound; [destruct H1; assumption | exact Hx].
  - destruct Hy as [<- | []].
    replace (x + x2) with (x2 + x) by lia.
    apply iv_add_singleton_sound; assumption.
  - rewrite iv_of_itv_sound by (apply IvalArith.add_wf; [exact H1 | apply is_to_itv_wf; destruct H2; assumption]).
    apply IvalArith.add_sound; [exact H1 | apply is_to_itv_wf; destruct H2; assumption | exact Hx |].
    apply is_to_itv_sound; [destruct H2; assumption | exact Hy].
  - rewrite iv_of_itv_sound by (apply IvalArith.add_wf; assumption).
    apply IvalArith.add_sound; assumption.
Qed.

Definition iv_sub_int_v2 (sc : Z) (v1 v2 : ival) : ival :=
  iv_add_int_v2 sc v1 (iv_neg sc v2).

Theorem iv_sub_int_v2_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_sub_int_v2 sc v1 v2).
Proof.
  intros sc v1 v2 Hsc H1 H2. apply iv_add_int_v2_wf; [exact Hsc | exact H1 | apply iv_neg_wf; exact H2].
Qed.

Theorem iv_sub_int_v2_sound : forall sc v1 v2 x y,
  wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (iv_sub_int_v2 sc v1 v2) (x - y).
Proof.
  intros sc v1 v2 x y H1 H2 Hx Hy.
  replace (x - y) with (x + (- y)) by lia.
  apply iv_add_int_v2_sound; [exact H1 | apply iv_neg_wf; exact H2 | exact Hx | apply iv_neg_sound; assumption].
Qed.

Definition iv_mul_v2 (sc : Z) (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => iv_bottom
  | ISet s1, ISet s2 => is_promote_or_set sc (is_map2 Z.mul s1 s2)
  | ISet [x], ITop t | ITop t, ISet [x] => iv_scale sc x (ITop t)
  | ISet s, ITop t => iv_of_itv sc (IvalArith.mul (is_to_itv s) t)
  | ITop t, ISet s => iv_of_itv sc (IvalArith.mul t (is_to_itv s))
  | ITop t1, ITop t2 => iv_of_itv sc (IvalArith.mul t1 t2)
  | _, _ => iv_top
  end.

Theorem iv_mul_v2_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_mul_v2 sc v1 v2).
Proof.
  intros sc v1 v2 Hsc H1 H2.
  destruct v1 as [[| x1 [| y1 ys1]] | f1 | f1 | t1],
           v2 as [[| x2 [| y2 ys2]] | f2 | f2 | t2];
    simpl; try (apply iv_bottom_wf; exact Hsc); try apply (iv_top_wf sc);
    try (apply is_promote_or_set_wf; apply is_map2_sorted);
    try (apply iv_scale_wf; assumption);
    try (apply iv_of_itv_wf; apply IvalArith.mul_wf;
         try assumption; apply is_to_itv_wf; first [destruct H1; assumption | destruct H2; assumption]).
Qed.

Theorem iv_mul_v2_sound : forall sc v1 v2 x y,
  wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  gamma_ival_int (iv_mul_v2 sc v1 v2) (x * y).
Proof.
  intros sc v1 v2 x y H1 H2 Hx Hy.
  destruct v1 as [[| x1 [| y1 ys1]] | f1 | f1 | t1],
           v2 as [[| x2 [| y2 ys2]] | f2 | f2 | t2];
    simpl in *; try contradiction.
  - apply is_promote_or_set_sound; [apply is_map2_sorted |].
    apply is_map2_sound. exists x, y; repeat split; assumption.
  - apply is_promote_or_set_sound; [apply is_map2_sorted |].
    apply is_map2_sound. exists x, y; repeat split; assumption.
  - destruct Hx as [<- | []]. apply iv_scale_sound; assumption.
  - apply is_promote_or_set_sound; [apply is_map2_sorted |].
    apply is_map2_sound. exists x, y; repeat split; assumption.
  - apply is_promote_or_set_sound; [apply is_map2_sorted |].
    apply is_map2_sound. exists x, y; repeat split; assumption.
  - rewrite iv_of_itv_sound by (apply IvalArith.mul_wf; [apply is_to_itv_wf; destruct H1; assumption | exact H2]).
    apply IvalArith.mul_sound; [apply is_to_itv_wf; destruct H1; assumption | exact H2 | | exact Hy].
    apply is_to_itv_sound; [destruct H1; assumption | exact Hx].
  - destruct Hy as [<- | []].
    replace (x * x2) with (x2 * x) by lia.
    apply iv_scale_sound; assumption.
  - rewrite iv_of_itv_sound by (apply IvalArith.mul_wf; [exact H1 | apply is_to_itv_wf; destruct H2; assumption]).
    apply IvalArith.mul_sound; [exact H1 | apply is_to_itv_wf; destruct H2; assumption | exact Hx |].
    apply is_to_itv_sound; [destruct H2; assumption | exact Hy].
  - rewrite iv_of_itv_sound by (apply IvalArith.mul_wf; assumption).
    apply IvalArith.mul_sound; assumption.
Qed.

(** Fold-join helper over a list of Z *)
Fixpoint fold_join_z (sc : Z) (f : Z -> ival) (l : list Z) (acc : ival) : ival :=
  match l with
  | [] => acc
  | y :: ys => fold_join_z sc f ys (iv_join_int_v2 sc acc (f y))
  end.

Lemma fold_join_z_wf : forall sc f l acc,
  (forall y, In y l -> wf_ival sc (f y)) ->
  wf_ival sc acc ->
  wf_ival sc (fold_join_z sc f l acc).
Proof.
  intros sc f l. induction l as [| y ys IH]; intros acc Hf Hacc; simpl.
  - exact Hacc.
  - apply IH; [intros w Hw; apply Hf; right; exact Hw |].
    apply iv_join_int_v2_wf; [exact Hacc | apply Hf; left; reflexivity].
Qed.

Lemma fold_join_z_sound_acc : forall sc f l acc z,
  (forall y, In y l -> wf_ival sc (f y)) ->
  wf_ival sc acc ->
  gamma_ival_int acc z ->
  gamma_ival_int (fold_join_z sc f l acc) z.
Proof.
  intros sc f l. induction l as [| y ys IH]; intros acc z Hf Hacc Hz; simpl.
  - exact Hz.
  - apply IH; [intros w Hw; apply Hf; right; exact Hw
              | apply iv_join_int_v2_wf; [exact Hacc | apply Hf; left; reflexivity]
              | apply iv_join_int_v2_sound; [exact Hacc | apply Hf; left; reflexivity | left; exact Hz]].
Qed.

Lemma fold_join_z_sound_In : forall sc f l acc y z,
  (forall w, In w l -> wf_ival sc (f w)) ->
  wf_ival sc acc ->
  In y l ->
  gamma_ival_int (f y) z ->
  gamma_ival_int (fold_join_z sc f l acc) z.
Proof.
  intros sc f l. induction l as [| w ws IH]; intros acc y z Hf Hacc Hin Hz; simpl in *.
  - contradiction.
  - destruct Hin as [<- | Hin'].
    + apply fold_join_z_sound_acc;
        [intros u Hu; apply Hf; right; exact Hu
        | apply iv_join_int_v2_wf; [exact Hacc | apply Hf; left; reflexivity]
        | apply iv_join_int_v2_sound; [exact Hacc | apply Hf; left; reflexivity | right; exact Hz]].
    + eapply IH; [intros u Hu; apply Hf; right; exact Hu
                 | apply iv_join_int_v2_wf; [exact Hacc | apply Hf; left; reflexivity]
                 | exact Hin' | exact Hz].
Qed.

Local Arguments fold_join_z : simpl never.

Definition iv_div_generic_v2 (sc : Z) (pos : bool) (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => iv_bottom
  | IFloat32 _, _ | IFloat64 _, _ | _, IFloat32 _ | _, IFloat64 _ => iv_top
  | _, ISet s2 =>
      fold_join_z sc (fun d => iv_scale_div sc pos d v1) s2 iv_bottom
  | _, ITop t2 =>
      match iv_to_itv_opt v1 with
      | Some t1 =>
          let op := if pos then IvalArith.ediv else IvalArith.div in
          iv_of_itv_or_bottom sc (op t1 t2)
      | None => iv_bottom
      end
  end.

Definition iv_div_v2 (sc : Z) (v1 v2 : ival) : ival := iv_div_generic_v2 sc false v1 v2.
Definition iv_ediv_v2 (sc : Z) (v1 v2 : ival) : ival := iv_div_generic_v2 sc true v1 v2.

Theorem iv_div_generic_v2_wf : forall sc pos v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_div_generic_v2 sc pos v1 v2).
Proof.
  intros sc pos v1 v2 Hsc H1 H2.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    simpl; try (apply iv_bottom_wf; exact Hsc); try apply (iv_top_wf sc).
  - apply fold_join_z_wf; [intros d _; apply iv_scale_div_wf; assumption | apply iv_bottom_wf; exact Hsc].
  - apply iv_of_itv_or_bottom_wf; [exact Hsc |].
    intros r Hr. destruct pos;
      [exact (IvalArith.ediv_wf _ _ r Hr) | exact (IvalArith.div_wf _ _ r Hr)].
  - apply fold_join_z_wf; [intros d _; apply iv_scale_div_wf; assumption | apply iv_bottom_wf; exact Hsc].
  - apply iv_of_itv_or_bottom_wf; [exact Hsc |].
    intros r Hr. destruct pos;
      [exact (IvalArith.ediv_wf _ _ r Hr) | exact (IvalArith.div_wf _ _ r Hr)].
Qed.

Theorem iv_div_generic_v2_sound : forall sc pos v1 v2 x y,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  y <> 0 ->
  gamma_ival_int (iv_div_generic_v2 sc pos v1 v2) (IvalExtended.div_op pos x y).
Proof.
  intros sc pos v1 v2 x y Hsc H1 H2 Hx Hy Hynz.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    cbn [iv_div_generic_v2 iv_to_itv_opt]; unfold gamma_ival_int, gamma_ival in Hx, Hy;
    simpl in Hx, Hy; try contradiction.
  - eapply fold_join_z_sound_In with (y := y);
      [intros d _; apply iv_scale_div_wf; assumption
      | apply iv_bottom_wf; exact Hsc | exact Hy |].
    apply iv_scale_div_sound; assumption.
  - assert (Htwf1 : IvalSpec.wf (is_to_itv (x1 :: xs1)))
      by (apply is_to_itv_wf; destruct H1; assumption).
    assert (Hg1 : IvalSpec.gamma (is_to_itv (x1 :: xs1)) x)
      by (apply is_to_itv_sound; [destruct H1; assumption | exact Hx]).
    destruct pos; cbn [IvalExtended.div_op].
    + destruct (IvalArith.ediv_sound (is_to_itv (x1 :: xs1)) t2 Htwf1 H2 x y Hg1 Hy Hynz) as [r [E Hs]].
      rewrite E; unfold iv_of_itv_or_bottom.
      rewrite iv_of_itv_sound by (exact (IvalArith.ediv_wf _ _ r E)). exact Hs.
    + destruct (IvalArith.div_sound (is_to_itv (x1 :: xs1)) t2 Htwf1 H2 x y Hg1 Hy Hynz) as [r [E Hs]].
      rewrite E; unfold iv_of_itv_or_bottom.
      rewrite iv_of_itv_sound by (exact (IvalArith.div_wf _ _ r E)). exact Hs.
  - eapply fold_join_z_sound_In with (y := y);
      [intros d _; apply iv_scale_div_wf; assumption
      | apply iv_bottom_wf; exact Hsc | exact Hy |].
    apply iv_scale_div_sound; assumption.
  - destruct pos; cbn [IvalExtended.div_op].
    + destruct (IvalArith.ediv_sound t1 t2 H1 H2 x y Hx Hy Hynz) as [r [E Hs]].
      rewrite E; unfold iv_of_itv_or_bottom.
      rewrite iv_of_itv_sound by (exact (IvalArith.ediv_wf _ _ r E)). exact Hs.
    + destruct (IvalArith.div_sound t1 t2 H1 H2 x y Hx Hy Hynz) as [r [E Hs]].
      rewrite E; unfold iv_of_itv_or_bottom.
      rewrite iv_of_itv_sound by (exact (IvalArith.div_wf _ _ r E)). exact Hs.
Qed.

Theorem iv_div_v2_sound : forall sc v1 v2 x y,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  y <> 0 ->
  gamma_ival_int (iv_div_v2 sc v1 v2) (Z.quot x y).
Proof.
  intros sc v1 v2 x y Hsc H1 H2 Hx Hy Hynz.
  exact (iv_div_generic_v2_sound sc false v1 v2 x y Hsc H1 H2 Hx Hy Hynz).
Qed.

Theorem iv_ediv_v2_sound : forall sc v1 v2 x y,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  y <> 0 ->
  gamma_ival_int (iv_ediv_v2 sc v1 v2) (IvalExtended.div_op true x y).
Proof.
  intros sc v1 v2 x y Hsc H1 H2 Hx Hy Hynz.
  exact (iv_div_generic_v2_sound sc true v1 v2 x y Hsc H1 H2 Hx Hy Hynz).
Qed.

Definition iv_c_rem_v2 (sc : Z) (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => iv_bottom
  | IFloat32 _, _ | IFloat64 _, _ | _, IFloat32 _ | _, IFloat64 _ => iv_top
  | ISet s1, ISet s2 =>
      let s2_nz := is_filter (fun d => negb (Z.eqb d 0)) s2 in
      is_promote_or_set sc (is_map2 Z.rem s1 s2_nz)
  | ITop _, ISet s2 =>
      fold_join_z sc (fun d => iv_scale_rem sc false d v1) s2 iv_bottom
  | _, ITop t2 =>
      match iv_to_itv_opt v1 with
      | Some t1 => iv_of_itv_or_bottom sc (IvalArith.c_rem t1 t2)
      | None => iv_bottom
      end
  end.

Theorem iv_c_rem_v2_wf : forall sc v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_c_rem_v2 sc v1 v2).
Proof.
  intros sc v1 v2 Hsc H1 H2.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    simpl; try (apply iv_bottom_wf; exact Hsc); try apply (iv_top_wf sc).
  - apply is_promote_or_set_wf; apply is_map2_sorted.
  - apply iv_of_itv_or_bottom_wf; [exact Hsc |].
    intros r Hr. exact (IvalArith.c_rem_wf _ _ r Hr).
  - apply fold_join_z_wf; [intros d _; apply iv_scale_rem_wf; assumption | apply iv_bottom_wf; exact Hsc].
  - apply iv_of_itv_or_bottom_wf; [exact Hsc |].
    intros r Hr. exact (IvalArith.c_rem_wf _ _ r Hr).
Qed.

Theorem iv_c_rem_v2_sound : forall sc v1 v2 x y,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  y <> 0 ->
  gamma_ival_int (iv_c_rem_v2 sc v1 v2) (Z.rem x y).
Proof.
  intros sc v1 v2 x y Hsc H1 H2 Hx Hy Hynz.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    cbn [iv_c_rem_v2 iv_to_itv_opt]; unfold gamma_ival_int, gamma_ival in Hx, Hy;
    simpl in Hx, Hy; try contradiction.
  - apply is_promote_or_set_sound; [apply is_map2_sorted |].
    apply is_map2_sound. exists x, y. repeat split; try assumption.
    apply is_filter_sound. split; [exact Hy | rewrite negb_true_iff, Z.eqb_neq; exact Hynz].
  - assert (Htwf1 : IvalSpec.wf (is_to_itv (x1 :: xs1)))
      by (apply is_to_itv_wf; destruct H1; assumption).
    assert (Hg1 : IvalSpec.gamma (is_to_itv (x1 :: xs1)) x)
      by (apply is_to_itv_sound; [destruct H1; assumption | exact Hx]).
    destruct (IvalArith.c_rem_sound (is_to_itv (x1 :: xs1)) t2 Htwf1 H2 x y Hg1 Hy Hynz) as [r [E Hs]].
    rewrite E; unfold iv_of_itv_or_bottom.
    rewrite iv_of_itv_sound by (exact (IvalArith.c_rem_wf _ _ r E)). exact Hs.
  - eapply fold_join_z_sound_In with (y := y);
      [intros d _; apply iv_scale_rem_wf; assumption
      | apply iv_bottom_wf; exact Hsc | exact Hy |].
    exact (iv_scale_rem_sound sc false y (ITop t1) x H1 Hynz Hx).
  - destruct (IvalArith.c_rem_sound t1 t2 H1 H2 x y Hx Hy Hynz) as [r [E Hs]].
    rewrite E; unfold iv_of_itv_or_bottom.
    rewrite iv_of_itv_sound by (exact (IvalArith.c_rem_wf _ _ r E)). exact Hs.
Qed.

(** Set-preserving shifts: [iv_shift_left_v2] and [iv_shift_right_v2] *)

Definition iv_positive_integers : ival := ITop (IvalSpec.inject_range (Some 0) None).
Definition iv_negative_integers : ival := ITop (IvalSpec.inject_range None (Some 0)).

Definition shift_overflow_fallback (v : ival) : ival :=
  if IvalUnified.iv_is_included v iv_positive_integers then iv_positive_integers
  else if IvalUnified.iv_is_included v iv_negative_integers then iv_negative_integers
  else iv_top.

Lemma shift_overflow_fallback_wf : forall sc v,
  wf_ival sc (shift_overflow_fallback v).
Proof.
  intros sc v. unfold shift_overflow_fallback.
  destruct (IvalUnified.iv_is_included v iv_positive_integers);
    [apply IvalSpec.inject_range_wf; exact I |].
  destruct (IvalUnified.iv_is_included v iv_negative_integers);
    [apply IvalSpec.inject_range_wf; exact I | apply (iv_top_wf sc)].
Qed.

Lemma shift_overflow_fallback_sound : forall sc v x y,
  wf_ival sc v ->
  gamma_ival_int v x ->
  (0 <= x -> 0 <= y) ->
  (x <= 0 -> y <= 0) ->
  gamma_ival_int (shift_overflow_fallback v) y.
Proof.
  intros sc v x y Hwf Hx Hpos Hneg. unfold shift_overflow_fallback.
  destruct (IvalUnified.iv_is_included v iv_positive_integers) eqn:Ep.
  - assert (Hpx : gamma_ival_int iv_positive_integers x).
    { eapply IvalUnified.iv_is_included_sound with (v1 := v) (c := CSInt x);
        [exact Hwf | apply IvalSpec.inject_range_wf; exact I | exact Ep | exact Hx]. }
    unfold iv_positive_integers, gamma_ival_int, gamma_ival, IvalSpec.gamma,
           IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
    repeat split; [apply Hpos; lia | apply Z.mod_1_r].
  - destruct (IvalUnified.iv_is_included v iv_negative_integers) eqn:En.
    + assert (Hnx : gamma_ival_int iv_negative_integers x).
      { eapply IvalUnified.iv_is_included_sound with (v1 := v) (c := CSInt x);
          [exact Hwf | apply IvalSpec.inject_range_wf; exact I | exact En | exact Hx]. }
      unfold iv_negative_integers, gamma_ival_int, gamma_ival, IvalSpec.gamma,
             IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
      repeat split; [apply Hneg; lia | apply Z.mod_1_r].
    + apply iv_top_sound_int.
Qed.

Definition iv_shift_aux_v2 (sc : Z) (is_right : bool) (v1 v2 : ival) : ival :=
  match v1, v2 with
  | ISet [], _ | _, ISet [] => iv_bottom
  | IFloat32 _, _ | IFloat64 _, _ | _, IFloat32 _ | _, IFloat64 _ => iv_top
  | _, _ =>
      let y_nonneg := IvalUnified.iv_narrow sc iv_positive_integers v2 in
      match y_nonneg with
      | ISet [] => iv_bottom
      | ISet sy =>
          if existsb (fun n => Z.ltb 4096 n) sy then shift_overflow_fallback v1
          else
            let step (n : Z) :=
              let p := Z.shiftl 1 n in
              if is_right then iv_scale_div sc true p v1
              else iv_scale sc p v1
            in
            fold_join_z sc step sy iv_bottom
      | ITop ty =>
          let ok_bound (o : option Z) : bool :=
            match o with
            | None => true
            | Some n => Z.leb 0 n && Z.leb n 4096
            end in
          if ok_bound ty.(IvalSpec.min) && ok_bound ty.(IvalSpec.max) then
            let pmn := IvalSpec.option_map (fun n => Z.shiftl 1 n) ty.(IvalSpec.min) in
            let pmx := IvalSpec.option_map (fun n => Z.shiftl 1 n) ty.(IvalSpec.max) in
            let modu := match pmn with None => 1 | Some m => m end in
            let factor := iv_inject_interval sc pmn pmx 0 modu in
            if is_right then iv_ediv_v2 sc v1 factor else iv_mul_v2 sc v1 factor
          else shift_overflow_fallback v1
      | IFloat32 _ | IFloat64 _ => iv_top
      end
  end.

Definition iv_shift_left_v2 (sc : Z) (v1 v2 : ival) : ival := iv_shift_aux_v2 sc false v1 v2.
Definition iv_shift_right_v2 (sc : Z) (v1 v2 : ival) : ival := iv_shift_aux_v2 sc true v1 v2.

Theorem iv_shift_aux_v2_wf : forall sc is_right v1 v2,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  wf_ival sc (iv_shift_aux_v2 sc is_right v1 v2).
Proof.
  intros sc is_right v1 v2 Hsc H1 H2.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1],
           v2 as [[| x2 xs2] | f2 | f2 | t2];
    cbn [iv_shift_aux_v2]; try (apply iv_bottom_wf; exact Hsc); try apply (iv_top_wf sc);
    match goal with
    | |- wf_ival sc (match ?e with _ => _ end) =>
        destruct e as [[| a l] | f | f | ty]; try (apply iv_bottom_wf; exact Hsc); try apply (iv_top_wf sc)
    end;
    try (destruct (existsb (fun n => Z.ltb 4096 n) _); [apply shift_overflow_fallback_wf |];
         apply fold_join_z_wf;
         [intros n _; destruct is_right; [apply iv_scale_div_wf | apply iv_scale_wf]; assumption
         | apply iv_bottom_wf; exact Hsc]);
    (destruct (_ && _); [| apply shift_overflow_fallback_wf];
     destruct is_right;
     [apply iv_div_generic_v2_wf; [exact Hsc | assumption | apply iv_inject_interval_wf; exact Hsc]
     | apply iv_mul_v2_wf; [exact Hsc | assumption | apply iv_inject_interval_wf; exact Hsc]]).
Qed.

Lemma z_shiftl_eq_mul_pow2 : forall x n,
  0 <= n -> Z.shiftl x n = x * Z.pow 2 n.
Proof. intros x n Hn. apply Z.shiftl_mul_pow2. exact Hn. Qed.

Lemma z_shiftr_eq_ediv_pow2 : forall x n,
  0 <= n -> Z.shiftr x n = IvalExtended.div_op true x (Z.pow 2 n).
Proof.
  intros x n Hn. simpl.
  pose proof (Z.pow_pos_nonneg 2 n ltac:(lia) Hn) as Hp.
  rewrite IvalSpec.ediv_eucl_pos by exact Hp.
  apply Z.shiftr_div_pow2. exact Hn.
Qed.

Lemma pow2_divide_le : forall a b,
  0 <= a -> a <= b -> Z.divide (Z.pow 2 a) (Z.pow 2 b).
Proof.
  intros a b Ha Hab.
  replace b with (a + (b - a)) by lia.
  rewrite Z.pow_add_r by lia.
  exists (Z.pow 2 (b - a)). lia.
Qed.

Lemma iv_shift_aux_v2_int : forall sc is_right v1 v2 x y,
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  iv_shift_aux_v2 sc is_right v1 v2 =
  match IvalUnified.iv_narrow sc iv_positive_integers v2 with
  | ISet [] => iv_bottom
  | ISet sy =>
      if existsb (fun n => Z.ltb 4096 n) sy then shift_overflow_fallback v1
      else
        let step (n : Z) :=
          let p := Z.shiftl 1 n in
          if is_right then iv_scale_div sc true p v1
          else iv_scale sc p v1
        in
        fold_join_z sc step sy iv_bottom
  | ITop ty =>
      let ok_bound (o : option Z) : bool :=
        match o with
        | None => true
        | Some n => Z.leb 0 n && Z.leb n 4096
        end in
      if ok_bound ty.(IvalSpec.min) && ok_bound ty.(IvalSpec.max) then
        let pmn := IvalSpec.option_map (fun n => Z.shiftl 1 n) ty.(IvalSpec.min) in
        let pmx := IvalSpec.option_map (fun n => Z.shiftl 1 n) ty.(IvalSpec.max) in
        let modu := match pmn with None => 1 | Some m => m end in
        let factor := iv_inject_interval sc pmn pmx 0 modu in
        if is_right then iv_ediv_v2 sc v1 factor else iv_mul_v2 sc v1 factor
      else shift_overflow_fallback v1
  | IFloat32 _ | IFloat64 _ => iv_top
  end.
Proof.
  intros sc is_right v1 v2 x y Hx Hy.
  destruct v1 as [[| x1 xs1] | f1 | f1 | t1]; try contradiction;
  destruct v2 as [[| x2 xs2] | f2 | f2 | t2]; try contradiction;
  reflexivity.
Qed.

Theorem iv_shift_left_v2_sound : forall sc v1 v2 x y,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  0 <= y ->
  gamma_ival_int (iv_shift_left_v2 sc v1 v2) (Z.shiftl x y).
Proof.
  intros sc v1 v2 x y Hsc H1 H2 Hx Hy Hy0.
  assert (Hpos_wf : wf_ival sc iv_positive_integers) by (apply IvalSpec.inject_range_wf; exact I).
  assert (Hy_pos : gamma_ival_int iv_positive_integers y).
  { unfold iv_positive_integers, gamma_ival_int, gamma_ival, IvalSpec.gamma,
           IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    repeat split; [exact Hy0 | apply Z.mod_1_r]. }
  pose proof (IvalUnified.iv_narrow_wf sc iv_positive_integers v2 Hsc Hpos_wf H2) as Hny_wf.
  pose proof (IvalUnified.iv_narrow_sound sc iv_positive_integers v2 Hpos_wf H2 (CSInt y) Hy_pos Hy) as Hny_g.
  assert (Hsl_pos : 0 <= x -> 0 <= Z.shiftl x y).
  { intro Hx0. rewrite z_shiftl_eq_mul_pow2 by exact Hy0.
    pose proof (Z.pow_pos_nonneg 2 y ltac:(lia) Hy0). nia. }
  assert (Hsl_neg : x <= 0 -> Z.shiftl x y <= 0).
  { intro Hx0. rewrite z_shiftl_eq_mul_pow2 by exact Hy0.
    pose proof (Z.pow_pos_nonneg 2 y ltac:(lia) Hy0). nia. }
  unfold iv_shift_left_v2.
  rewrite (iv_shift_aux_v2_int sc false v1 v2 x y Hx Hy).
  destruct (IvalUnified.iv_narrow sc iv_positive_integers v2) as [[| a sy'] | f | f | ty];
    try contradiction.
  - destruct (existsb (fun n => Z.ltb 4096 n) (a :: sy')) eqn:Ebig.
    + apply (shift_overflow_fallback_sound sc v1 x); assumption.
    + eapply fold_join_z_sound_In with (y := y).
      * intros n _. apply iv_scale_wf; assumption.
      * apply iv_bottom_wf; exact Hsc.
      * exact Hny_g.
      * replace (Z.shiftl x y) with (Z.shiftl 1 y * x)
          by (rewrite Z.shiftl_1_l, Z.shiftl_mul_pow2 by exact Hy0; lia).
        apply iv_scale_sound; assumption.
  - cbv zeta.
    set (ok_bound := fun o : option Z => match o with None => true | Some n => (0 <=? n) && (n <=? 4096) end).
    destruct (ok_bound (IvalSpec.min ty) && ok_bound (IvalSpec.max ty)) eqn:Eok.
    + rewrite andb_true_iff in Eok. destruct Eok as [Eok1 Eok2].
      rewrite z_shiftl_eq_mul_pow2 by exact Hy0.
      apply iv_mul_v2_sound; try assumption.
      * apply iv_inject_interval_wf; exact Hsc.
      * destruct Hny_g as [Hylo [Hyhi _]].
        unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
        apply iv_inject_interval_sound.
        -- destruct (IvalSpec.min ty) as [mn|]; simpl in *; [| lia].
           unfold ok_bound in Eok1. rewrite andb_true_iff, !Z.leb_le in Eok1.
           rewrite Z.shiftl_1_l. apply Z.pow_pos_nonneg; lia.
        -- destruct (IvalSpec.min ty) as [mn|]; simpl in *; [| exact I].
           rewrite Z.shiftl_1_l. apply Z.pow_le_mono_r; lia.
        -- destruct (IvalSpec.max ty) as [mx|]; simpl in *; [| exact I].
           rewrite Z.shiftl_1_l. apply Z.pow_le_mono_r; lia.
        -- destruct (IvalSpec.min ty) as [mn|]; simpl in *.
           ++ unfold ok_bound in Eok1. rewrite andb_true_iff, !Z.leb_le in Eok1.
              assert (Hpmn : 0 < Z.pow 2 mn) by (apply Z.pow_pos_nonneg; lia).
              rewrite Z.shiftl_1_l, Z.mod_0_l by lia.
              apply Z.mod_divide; [lia | apply pow2_divide_le; lia].
           ++ rewrite !Z.mod_1_r. reflexivity.
    + apply (shift_overflow_fallback_sound sc v1 x); assumption.
Qed.

Theorem iv_shift_right_v2_sound : forall sc v1 v2 x y,
  0 <= sc -> wf_ival sc v1 -> wf_ival sc v2 ->
  gamma_ival_int v1 x -> gamma_ival_int v2 y ->
  0 <= y ->
  gamma_ival_int (iv_shift_right_v2 sc v1 v2) (Z.shiftr x y).
Proof.
  intros sc v1 v2 x y Hsc H1 H2 Hx Hy Hy0.
  assert (Hpos_wf : wf_ival sc iv_positive_integers) by (apply IvalSpec.inject_range_wf; exact I).
  assert (Hy_pos : gamma_ival_int iv_positive_integers y).
  { unfold iv_positive_integers, gamma_ival_int, gamma_ival, IvalSpec.gamma,
           IvalSpec.bound_le, IvalSpec.bound_ge; simpl.
    repeat split; [exact Hy0 | apply Z.mod_1_r]. }
  pose proof (IvalUnified.iv_narrow_wf sc iv_positive_integers v2 Hsc Hpos_wf H2) as Hny_wf.
  pose proof (IvalUnified.iv_narrow_sound sc iv_positive_integers v2 Hpos_wf H2 (CSInt y) Hy_pos Hy) as Hny_g.
  assert (Hsr_pos : 0 <= x -> 0 <= Z.shiftr x y).
  { intro Hx0. rewrite Z.shiftr_div_pow2 by exact Hy0.
    apply Z.div_pos; [exact Hx0 | apply Z.pow_pos_nonneg; lia]. }
  assert (Hsr_neg : x <= 0 -> Z.shiftr x y <= 0).
  { intro Hx0. rewrite Z.shiftr_div_pow2 by exact Hy0.
    pose proof (Z.pow_pos_nonneg 2 y ltac:(lia) Hy0) as Hp.
    pose proof (Z.div_mod x (Z.pow 2 y) ltac:(lia)).
    pose proof (Z.mod_pos_bound x (Z.pow 2 y) Hp). nia. }
  assert (Hpy_pos : 0 < Z.pow 2 y) by (apply Z.pow_pos_nonneg; lia).
  unfold iv_shift_right_v2.
  rewrite (iv_shift_aux_v2_int sc true v1 v2 x y Hx Hy).
  destruct (IvalUnified.iv_narrow sc iv_positive_integers v2) as [[| a sy'] | f | f | ty];
    try contradiction.
  - destruct (existsb (fun n => Z.ltb 4096 n) (a :: sy')) eqn:Ebig.
    + apply (shift_overflow_fallback_sound sc v1 x); assumption.
    + eapply fold_join_z_sound_In with (y := y).
      * intros n _. apply iv_scale_div_wf; assumption.
      * apply iv_bottom_wf; exact Hsc.
      * exact Hny_g.
      * replace (Z.shiftr x y) with (IvalExtended.div_op true x (Z.shiftl 1 y))
          by (rewrite Z.shiftl_1_l; symmetry; apply z_shiftr_eq_ediv_pow2; exact Hy0).
        apply iv_scale_div_sound; [exact H1 | rewrite Z.shiftl_1_l; lia | exact Hx].
  - cbv zeta.
    set (ok_bound := fun o : option Z => match o with None => true | Some n => (0 <=? n) && (n <=? 4096) end).
    destruct (ok_bound (IvalSpec.min ty) && ok_bound (IvalSpec.max ty)) eqn:Eok.
    + rewrite andb_true_iff in Eok. destruct Eok as [Eok1 Eok2].
      rewrite z_shiftr_eq_ediv_pow2 by exact Hy0.
      apply iv_div_generic_v2_sound; try assumption.
      * apply iv_inject_interval_wf; exact Hsc.
      * destruct Hny_g as [Hylo [Hyhi _]].
        unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
        apply iv_inject_interval_sound.
        -- destruct (IvalSpec.min ty) as [mn|]; simpl in *; [| lia].
           unfold ok_bound in Eok1. rewrite andb_true_iff, !Z.leb_le in Eok1.
           rewrite Z.shiftl_1_l. apply Z.pow_pos_nonneg; lia.
        -- destruct (IvalSpec.min ty) as [mn|]; simpl in *; [| exact I].
           rewrite Z.shiftl_1_l. apply Z.pow_le_mono_r; lia.
        -- destruct (IvalSpec.max ty) as [mx|]; simpl in *; [| exact I].
           rewrite Z.shiftl_1_l. apply Z.pow_le_mono_r; lia.
        -- destruct (IvalSpec.min ty) as [mn|]; simpl in *.
           ++ unfold ok_bound in Eok1. rewrite andb_true_iff, !Z.leb_le in Eok1.
              assert (Hpmn : 0 < Z.pow 2 mn) by (apply Z.pow_pos_nonneg; lia).
              rewrite Z.shiftl_1_l, Z.mod_0_l by lia.
              apply Z.mod_divide; [lia | apply pow2_divide_le; lia].
           ++ rewrite !Z.mod_1_r. reflexivity.
      * lia.
    + apply (shift_overflow_fallback_sound sc v1 x); assumption.
Qed.
