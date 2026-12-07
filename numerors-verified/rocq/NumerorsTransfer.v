From Stdlib Require Import ZArith QArith Qreals Reals Lra Lia Bool List.
From Flocq Require Import Core.Core.
From IvalVerified Require IvalSpec.
From NumerorsVerified Require Import NumScalar FieldInterval ErrorModel NumerorsValue.
Import ListNotations.

(** * Numerors casts, builtins, backward comparisons, lattice and widening.

    - [cast_v]: [IEEE754.Make.forward_cast] (IEEE754.ml:621-640).  Fixed: the
      binary64 to binary32 cast of a singleton rounds the float value, never
      the real value (#138); every narrowing cast adds the elementary error
      of the target format.
    - [int_cast_v]: [Reduce_Cast.cast] (domain.ml:127-140) with the Cvalue
      integer range given as an [IvalVerified] interval ([Ival.min_and_max]).
      Fixed: the zero error is kept only when every integer of the range is
      representable (#133).
    - [double_interval_v]: the [Frama_C_double_interval] builtin
      (value.ml:41-42).  Fixed: the bounds are the float values of the
      arguments (#136).
    - [constant_v]: [IEEE754.Make.constant] / [represents] (IEEE754.ml:558-583).
      The verified constant adds the elementary error of the format to the
      exact rational: no rounding through binary64 (#137).
    - [backward_le_v] / [backward_eq_v]: [backward_binop] (IEEE754.ml:651-671).
      Fixed: the comparison constrains the float values; the real values are
      reduced through [x = f - (f - x)] only (#132).
    - [join_v], [is_included_v], [narrow_v], [widen_v]: the lattice
      (IEEE754.ml:505-554, value.ml:90-137).  [narrow_v] keeps the
      representation against [False] instead of [Self.fatal]. *)

Open Scope R_scope.

(** ------------------------------------------------------------------------- *)
(** Casts.                                                                    *)
(** ------------------------------------------------------------------------- *)

Definition cast_v (dst : fmt) (v : value) : value :=
  match v with
  | VRepr a =>
      match format a, dst with
      | F64, F32 => make (exact a) (add (absolute a) (elementary_abs F32 (approx a))) F32
      | _, _ => VRepr (mk_repr (exact a) (absolute a) (relative a) dst)
      end
  | VFalse => VRepr (mk_repr zero zero zero dst)
  | VTop => VTop
  end.

(** The C semantics of the cast: exact widening, rounding when narrowing. *)
Definition cast_float (src dst : fmt) (f : R) : R :=
  match src, dst with F64, F32 => rnd F32 f | _, _ => f end.

Theorem cast_v_sound : forall src dst v x f,
  fmt_ok src v -> is_float src f -> gamma_value v x f ->
  gamma_value (cast_v dst v) x (cast_float src dst f).
Proof.
  intros src dst [| | a] x f F Hf H; simpl in *; try exact I.
  - destruct H as [-> ->].
    assert (C : cast_float src dst 0 = 0) by (destruct src, dst; simpl; try reflexivity; apply rnd_0).
    rewrite C. split; [apply gamma_zero |]. split; [rewrite Rminus_0_r; apply gamma_zero |].
    split; [intros X; lra | apply generic_format_0].
  - subst src. pose proof (approx_sound a x f H) as A. destruct H as [Hx [Ha [Hr Hfl]]].
    destruct (format a) eqn:Fa, dst; simpl.
    + split; [exact Hx | split; [exact Ha | split; [exact Hr | exact Hfl]]].
    + split; [exact Hx | split; [exact Ha | split; [exact Hr | apply float32_is_float64; exact Hfl]]].
    + apply make_sound; [exact Hx | | apply rnd_is_float].
      replace (rnd F32 f - x) with ((f - x) + (rnd F32 f - f)) by ring.
      apply add_sound; [exact Ha | apply elementary_abs_sound; exact A].
    + split; [exact Hx | split; [exact Ha | split; [exact Hr | exact Hfl]]].
Qed.

(** ------------------------------------------------------------------------- *)
(** Integer to float casts (reduced product with Cvalue).                     *)
(** ------------------------------------------------------------------------- *)

Definition qopt (o : option Z) : option Q := option_map inject_Z o.

Definition small_int (fm : fmt) (o : option Z) : bool :=
  match o with Some n => Z.ltb (Z.abs n) (2 ^ prec_of fm) | None => false end.

Definition int_cast_v (fm : fmt) (iv : IvalSpec.itv) : value :=
  let ex := mk_itv (qopt (IvalSpec.min iv)) (qopt (IvalSpec.max iv)) in
  let ab := if small_int fm (IvalSpec.min iv) && small_int fm (IvalSpec.max iv) then zero
            else elementary_abs fm ex in
  make ex ab fm.

Lemma Q2R_inject_Z : forall z, Q2R (inject_Z z) = IZR z.
Proof. intros z. unfold Q2R, inject_Z. simpl. field. Qed.

Lemma int_cast_exact_sound : forall iv n,
  IvalSpec.gamma iv n -> gamma (mk_itv (qopt (IvalSpec.min iv)) (qopt (IvalSpec.max iv))) (IZR n).
Proof.
  intros [mn mx r m] n [H1 [H2 _]]. simpl in *. split.
  - destruct mn as [a |]; simpl in *; [| exact I]. rewrite Q2R_inject_Z. apply IZR_le. exact H1.
  - destruct mx as [b |]; simpl in *; [| exact I]. rewrite Q2R_inject_Z. apply IZR_le. exact H2.
Qed.

Theorem int_cast_v_sound : forall fm iv n, IvalSpec.gamma iv n ->
  gamma_value (int_cast_v fm iv) (IZR n) (rnd fm (IZR n)).
Proof.
  intros fm iv n H. pose proof (int_cast_exact_sound iv n H) as E. unfold int_cast_v.
  apply make_sound; [exact E | | apply rnd_is_float].
  destruct (small_int fm (IvalSpec.min iv) && small_int fm (IvalSpec.max iv)) eqn:S.
  - apply andb_true_iff in S. destruct S as [S1 S2].
    destruct iv as [[a |] [b |] r m]; simpl in S1, S2; try discriminate.
    apply Z.ltb_lt in S1. apply Z.ltb_lt in S2. destruct H as [H1 [H2 _]]. simpl in H1, H2.
    rewrite rnd_generic; [rewrite Rminus_diag; apply gamma_zero |].
    apply int_is_float. lia.
  - apply elementary_abs_sound. exact E.
Qed.

(** ------------------------------------------------------------------------- *)
(** [Frama_C_double_interval] and constants.                                  *)
(** ------------------------------------------------------------------------- *)

Definition double_interval_v (a b : value) : value :=
  match a, b with
  | VRepr p, VRepr q => make (mk_itv (lo (approx p)) (hi (approx q))) zero F64
  | _, _ => VTop
  end.

Lemma lo_ok_le : forall l a b, lo_ok l a -> a <= b -> lo_ok l b.
Proof. intros [l |] a b H L; simpl in *; [lra | exact I]. Qed.

Lemma hi_ok_le : forall h a b, hi_ok h b -> a <= b -> hi_ok h a.
Proof. intros [h |] a b H L; simpl in *; [lra | exact I]. Qed.

(** The builtin returns a double [f] between the float values of its
    arguments; its real value is [f] itself (an input). *)
Theorem double_interval_v_sound : forall a b xa fa xb fb f,
  gamma_value a xa fa -> gamma_value b xb fb -> fa <= f <= fb -> is_float F64 f ->
  gamma_value (double_interval_v a b) f f.
Proof.
  intros [| | p] [| | q] xa fa xb fb f Ha Hb [L U] Hf; simpl; try exact I.
  pose proof (approx_sound p xa fa Ha) as [A1 _]. pose proof (approx_sound q xb fb Hb) as [_ B2].
  apply make_sound; [| rewrite Rminus_diag; apply gamma_zero | exact Hf].
  split; [apply (lo_ok_le _ fa); assumption | apply (hi_ok_le _ f fb); assumption].
Qed.

Definition constant_v (fm : fmt) (q : Q) : value :=
  make (singleton q) (elementary_abs fm (singleton q)) fm.

Theorem constant_v_sound : forall fm q, gamma_value (constant_v fm q) (Q2R q) (rnd fm (Q2R q)).
Proof.
  intros fm q. unfold constant_v. apply make_sound; [apply singleton_sound | | apply rnd_is_float].
  apply elementary_abs_sound. apply singleton_sound.
Qed.

(** ------------------------------------------------------------------------- *)
(** Backward comparisons.                                                     *)
(** ------------------------------------------------------------------------- *)

Definition with_exact (a : repr) (e : itv) : repr :=
  mk_repr e (absolute a) (relative a) (format a).

(** Reduction under [f_l <= f_r] (also used for [<], soundly). *)
Definition backward_le_v (l r : value) : option (value * value) :=
  match l, r with
  | VRepr a, VRepr b =>
      match backward_le (approx a) (approx b), backward_ge (approx b) (approx a) with
      | Some apl, Some apr =>
          match narrow (exact a) (sub apl (absolute a)), narrow (exact b) (sub apr (absolute b)) with
          | Some ea, Some eb => Some (VRepr (with_exact a ea), VRepr (with_exact b eb))
          | _, _ => None
          end
      | _, _ => None
      end
  | _, _ => Some (l, r)
  end.

(** Reduction under [f_l = f_r] (the false branch of [!=]). *)
Definition backward_eq_v (l r : value) : option (value * value) :=
  match l, r with
  | VRepr a, VRepr b =>
      match narrow (approx a) (approx b) with
      | Some ap =>
          match narrow (exact a) (sub ap (absolute a)), narrow (exact b) (sub ap (absolute b)) with
          | Some ea, Some eb => Some (VRepr (with_exact a ea), VRepr (with_exact b eb))
          | _, _ => None
          end
      | None => None
      end
  | _, _ => Some (l, r)
  end.

Lemma with_exact_sound : forall a e x f, gamma_repr a x f -> gamma e x ->
  gamma_value (VRepr (with_exact a e)) x f.
Proof. intros a e x f [_ H] He. split; [exact He | exact H]. Qed.

Lemma reduce_exact : forall a ap x f, gamma_repr a x f -> gamma ap f ->
  exists e, narrow (exact a) (sub ap (absolute a)) = Some e /\ gamma e x.
Proof.
  intros a ap x f H Hap. destruct H as [Hx [Ha _]]. apply narrow_sound; [exact Hx |].
  replace x with (f - (f - x)) by ring. apply sub_sound; assumption.
Qed.

Theorem backward_le_v_sound : forall l r xl fl xr fr,
  gamma_value l xl fl -> gamma_value r xr fr -> fl <= fr ->
  exists l' r', backward_le_v l r = Some (l', r') /\ gamma_value l' xl fl /\ gamma_value r' xr fr.
Proof.
  intros [| | a] [| | b] xl fl xr fr Hl Hr Hle;
    try (exists VTop; eexists; split; [reflexivity | split; assumption]);
    try (exists VFalse; eexists; split; [reflexivity | split; assumption]);
    try (eexists; eexists; split; [reflexivity | split; assumption]).
  simpl. pose proof (approx_sound a xl fl Hl) as Al. pose proof (approx_sound b xr fr Hr) as Ar.
  destruct (backward_le_sound (approx a) (approx b) fl fr Al Ar Hle) as [apl [E1 G1]].
  destruct (backward_ge_sound (approx b) (approx a) fr fl Ar Al Hle) as [apr [E2 G2]].
  rewrite E1, E2.
  destruct (reduce_exact a apl xl fl Hl G1) as [ea [N1 Ga]].
  destruct (reduce_exact b apr xr fr Hr G2) as [eb [N2 Gb]].
  rewrite N1, N2. do 2 eexists. split; [reflexivity |].
  split; apply with_exact_sound; assumption.
Qed.

Theorem backward_eq_v_sound : forall l r xl fl xr fr,
  gamma_value l xl fl -> gamma_value r xr fr -> fl = fr ->
  exists l' r', backward_eq_v l r = Some (l', r') /\ gamma_value l' xl fl /\ gamma_value r' xr fr.
Proof.
  intros [| | a] [| | b] xl fl xr fr Hl Hr Heq;
    try (exists VTop; eexists; split; [reflexivity | split; assumption]);
    try (exists VFalse; eexists; split; [reflexivity | split; assumption]);
    try (eexists; eexists; split; [reflexivity | split; assumption]).
  simpl. pose proof (approx_sound a xl fl Hl) as Al. pose proof (approx_sound b xr fr Hr) as Ar.
  subst fr. destruct (narrow_sound (approx a) (approx b) fl Al Ar) as [ap [E G]]. rewrite E.
  destruct (reduce_exact a ap xl fl Hl G) as [ea [N1 Ga]].
  destruct (reduce_exact b ap xr fl Hr G) as [eb [N2 Gb]].
  rewrite N1, N2. do 2 eexists. split; [reflexivity |].
  split; apply with_exact_sound; assumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** Lattice.                                                                  *)
(** ------------------------------------------------------------------------- *)

Definition join_v (v1 v2 : value) : value :=
  match v1, v2 with
  | VFalse, VFalse => VFalse
  | VRepr a, VRepr b =>
      if fmt_eqb (format a) (format b)
      then VRepr (mk_repr (join (exact a) (exact b)) (join (absolute a) (absolute b))
                          (join (relative a) (relative b)) (format a))
      else VTop
  | _, _ => VTop
  end.

Theorem join_v_sound_l : forall v1 v2 x f, gamma_value v1 x f -> gamma_value (join_v v1 v2) x f.
Proof.
  intros [| | a] [| | b] x f H; simpl; try exact I; try exact H.
  destruct (fmt_eqb (format a) (format b)); [| exact I].
  destruct H as [Hx [Ha [Hr Hf]]]. split; [apply join_sound_l; exact Hx |].
  split; [apply join_sound_l; exact Ha |]. split; [| exact Hf].
  intros X. apply join_sound_l. apply Hr. exact X.
Qed.

Theorem join_v_sound_r : forall v1 v2 x f, gamma_value v2 x f -> gamma_value (join_v v1 v2) x f.
Proof.
  intros [| | a] [| | b] x f H; simpl; try exact I; try exact H.
  destruct (fmt_eqb (format a) (format b)) eqn:E; [| exact I].
  apply fmt_eqb_spec in E. destruct H as [Hx [Ha [Hr Hf]]].
  split; [apply join_sound_r; exact Hx |].
  split; [apply join_sound_r; exact Ha |]. split; [| rewrite E; exact Hf].
  intros X. apply join_sound_r. apply Hr. exact X.
Qed.

Definition is_included_v (v1 v2 : value) : bool :=
  match v1, v2 with
  | _, VTop => true
  | VFalse, VFalse => true
  | VRepr a, VRepr b =>
      fmt_eqb (format a) (format b) && is_included (exact a) (exact b) &&
      is_included (absolute a) (absolute b) && is_included (relative a) (relative b)
  | _, _ => false
  end.

Theorem is_included_v_sound : forall v1 v2 x f,
  is_included_v v1 v2 = true -> gamma_value v1 x f -> gamma_value v2 x f.
Proof.
  intros [| | a] [| | b] x f Hi H; simpl in *; try exact I; try exact H; try discriminate.
  apply andb_true_iff in Hi. destruct Hi as [Hi I3]. apply andb_true_iff in Hi. destruct Hi as [Hi I2].
  apply andb_true_iff in Hi. destruct Hi as [E I1]. apply fmt_eqb_spec in E.
  destruct H as [Hx [Ha [Hr Hf]]].
  split; [apply (is_included_sound _ _ _ I1 Hx) |].
  split; [apply (is_included_sound _ _ _ I2 Ha) |].
  split; [intros X; apply (is_included_sound _ _ _ I3); apply Hr; exact X | rewrite <- E; exact Hf].
Qed.

(** Meet of two abstractions of the same concrete pair ([None] = bottom).
    The relative errors constrain nothing at [x = 0]: an empty meet of the
    relative intervals keeps [top] instead of returning bottom. *)
Definition narrow_v (v1 v2 : value) : option value :=
  match v1, v2 with
  | VTop, v | v, VTop => Some v
  | VFalse, VFalse => Some VFalse
  | VFalse, VRepr p | VRepr p, VFalse => Some (VRepr p)
  | VRepr a, VRepr b =>
      if fmt_eqb (format a) (format b) then
        match narrow (exact a) (exact b), narrow (absolute a) (absolute b) with
        | Some e, Some ab =>
            let r := match narrow (relative a) (relative b) with Some r => r | None => top end in
            Some (VRepr (mk_repr e ab r (format a)))
        | _, _ => None
        end
      else Some (VRepr a)
  end.

Theorem narrow_v_sound : forall v1 v2 x f, gamma_value v1 x f -> gamma_value v2 x f ->
  exists v, narrow_v v1 v2 = Some v /\ gamma_value v x f.
Proof.
  intros [| | a] [| | b] x f H1 H2; simpl;
    try (eexists; split; [reflexivity | assumption]).
  destruct (fmt_eqb (format a) (format b)); [| eexists; split; [reflexivity | exact H1]].
  destruct H1 as [Hx [Ha [Hr Hf]]]. destruct H2 as [Hx' [Ha' [Hr' Hf']]].
  destruct (narrow_sound _ _ _ Hx Hx') as [e [E1 G1]].
  destruct (narrow_sound _ _ _ Ha Ha') as [ab [E2 G2]].
  rewrite E1, E2. eexists. split; [reflexivity |].
  split; [exact G1 | split; [exact G2 | split; [| exact Hf]]].
  intros Z. destruct (narrow_sound _ _ _ (Hr Z) (Hr' Z)) as [r [E3 G3]]. simpl. rewrite E3. exact G3.
Qed.

(** ------------------------------------------------------------------------- *)
(** Widening with thresholds ([Value.widen], value.ml:90-137).                *)
(** ------------------------------------------------------------------------- *)

(** Largest hint [<= m] / smallest hint [>= m]. *)
Fixpoint last_le (hints : list Q) (m : Q) (acc : option Q) : option Q :=
  match hints with
  | [] => acc
  | h :: t =>
      last_le t m (if qle h m then match acc with Some a => Some (qmax a h) | None => Some h end else acc)
  end.

Fixpoint first_ge (hints : list Q) (m : Q) (acc : option Q) : option Q :=
  match hints with
  | [] => acc
  | h :: t =>
      first_ge t m (if qle m h then match acc with Some a => Some (qmin a h) | None => Some h end else acc)
  end.

Lemma last_le_spec : forall hints m acc h,
  (forall a, acc = Some a -> Q2R a <= Q2R m) -> last_le hints m acc = Some h -> Q2R h <= Q2R m.
Proof.
  induction hints as [| x t IH]; intros m acc h Hacc E; simpl in E.
  - apply Hacc. exact E.
  - eapply IH; [| exact E]. intros a Ea.
    destruct (qle x m) eqn:L; [| apply Hacc; exact Ea].
    apply qle_spec in L. destruct acc as [c |].
    + inversion Ea; subst. rewrite qmax_R. apply Rmax_lub; [apply Hacc; reflexivity | exact L].
    + inversion Ea; subst. exact L.
Qed.

Lemma first_ge_spec : forall hints m acc h,
  (forall a, acc = Some a -> Q2R m <= Q2R a) -> first_ge hints m acc = Some h -> Q2R m <= Q2R h.
Proof.
  induction hints as [| x t IH]; intros m acc h Hacc E; simpl in E.
  - apply Hacc. exact E.
  - eapply IH; [| exact E]. intros a Ea.
    destruct (qle m x) eqn:L; [| apply Hacc; exact Ea].
    apply qle_spec in L. destruct acc as [c |].
    + inversion Ea; subst. rewrite qmin_R. apply Rmin_glb; [apply Hacc; reflexivity | exact L].
    + inversion Ea; subst. exact L.
Qed.

Definition opt_eqb (a b : option Q) : bool :=
  match a, b with None, None => true | Some x, Some y => qeq x y | _, _ => false end.

Definition widen_itv (hints : list Q) (before after : itv) : itv :=
  let l := if opt_eqb (lo before) (lo after) then lo after
           else match lo_min (lo before) (lo after) with
                | None => None | Some m => last_le hints m None end in
  let h := if opt_eqb (hi before) (hi after) then hi after
           else match hi_max (hi before) (hi after) with
                | None => None | Some m => first_ge hints m None end in
  mk_itv l h.

Lemma widen_lo_ok : forall hints b a x, lo_ok b x \/ lo_ok a x ->
  lo_ok (if opt_eqb b a then a else match lo_min b a with
                                   | None => None | Some m => last_le hints m None end) x.
Proof.
  intros hints [b |] [a |] x H; simpl in *; try exact I.
  - destruct (qeq b a) eqn:E.
    + simpl. apply qeq_spec in E. destruct H; lra.
    + destruct (last_le hints (qmin b a) None) as [h |] eqn:L; simpl; [| exact I].
      apply last_le_spec in L; [| intros c Hc; discriminate Hc]. rewrite qmin_R in L.
      destruct H as [H | H]; [eapply Rle_trans; [exact L | eapply Rle_trans; [apply Rmin_l | exact H]] |
                               eapply Rle_trans; [exact L | eapply Rle_trans; [apply Rmin_r | exact H]]].
Qed.

Lemma widen_hi_ok : forall hints b a x, hi_ok b x \/ hi_ok a x ->
  hi_ok (if opt_eqb b a then a else match hi_max b a with
                                   | None => None | Some m => first_ge hints m None end) x.
Proof.
  intros hints [b |] [a |] x H; simpl in *; try exact I.
  - destruct (qeq b a) eqn:E.
    + simpl. apply qeq_spec in E. destruct H; lra.
    + destruct (first_ge hints (qmax b a) None) as [h |] eqn:L; simpl; [| exact I].
      apply first_ge_spec in L; [| intros c Hc; discriminate Hc]. rewrite qmax_R in L.
      destruct H as [H | H]; [eapply Rle_trans; [exact H | eapply Rle_trans; [apply Rmax_l | exact L]] |
                               eapply Rle_trans; [exact H | eapply Rle_trans; [apply Rmax_r | exact L]]].
Qed.

Theorem widen_itv_sound : forall hints before after x,
  gamma before x \/ gamma after x -> gamma (widen_itv hints before after) x.
Proof.
  intros hints before after x H. unfold widen_itv. split; simpl.
  - apply widen_lo_ok. destruct H as [[H _] | [H _]]; [left | right]; exact H.
  - apply widen_hi_ok. destruct H as [[_ H] | [_ H]]; [left | right]; exact H.
Qed.

Definition widen_v (hints ehints : list Q) (before after : value) : value :=
  match before, after with
  | VRepr b, VRepr a =>
      if fmt_eqb (format b) (format a) then
        if is_included (exact a) (exact b) then
          VRepr (mk_repr (exact b) (widen_itv ehints (absolute b) (absolute a))
                         (widen_itv ehints (relative b) (relative a)) (format a))
        else join_v after (make (widen_itv hints (exact b) (exact a)) zero (format a))
      else VTop
  | _, _ => VTop
  end.

Theorem widen_v_sound_after : forall hints ehints before after x f,
  gamma_value after x f -> gamma_value (widen_v hints ehints before after) x f.
Proof.
  intros hints ehints before after x f H. unfold widen_v.
  destruct before as [| | b]; [exact I | exact I |].
  destruct after as [| | a]; [exact I | exact I |].
  destruct (fmt_eqb (format b) (format a)); [| exact I].
  destruct (is_included (exact a) (exact b)) eqn:Hi.
  - destruct H as [Hx [Ha [Hr Hf]]]. split; [apply (is_included_sound _ _ _ Hi Hx) |].
    split; [apply widen_itv_sound; right; exact Ha |].
    split; [intros X; apply widen_itv_sound; right; apply Hr; exact X | exact Hf].
  - apply join_v_sound_l. exact H.
Qed.

(** Eva widens [widen prev (join prev curr)] (trace_partitioning.ml:304): the
    first argument is included in the second, which the theorem assumes. *)
Theorem widen_v_sound_before : forall hints ehints before after x f,
  is_included_v before after = true -> gamma_value before x f ->
  gamma_value (widen_v hints ehints before after) x f.
Proof.
  intros hints ehints before after x f I H. apply widen_v_sound_after.
  apply (is_included_v_sound before after x f I H).
Qed.
