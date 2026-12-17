(** * LmapBitwise: verified model of Frama-C [Lmap_bitwise.Make_bitwise].

    Mirrors [lmap_bitwise.ml] (Frama-C 34.0~beta) and the bitwise
    offsetmaps of [offsetmap.ml] ([Offsetmap.Make_bitwise]) over a generic
    join-semilattice [V] given by explicit operations [ops : lat_ops V] and
    laws [lat_laws ops vle].

    Layers:
    - bit offsetmaps ([bit_offsetmap V]): contiguous inclusive intervals
      covering [0 .. size - 1], specified pointwise through [bo_get];
    - whole maps ([lmap_bitwise V]): sorted association maps from bases to
      bit offsetmaps, unbound bases being bound to the default offsetmap;
    - the boolean instantiation used by extraction and differential tests.

    Concretization: a concrete object is [f : base_id -> Z -> V] (one
    lattice value per bit); see [gamma_lmb]. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Bit offsetmaps                                                 *)
(** ========================================================================= *)

(** [wf_bo_from start size bo]: [bo] covers exactly [start .. size - 1] with
    contiguous non-empty intervals in increasing order. *)
Fixpoint wf_bo_from {V : Type} (start size : Z) (bo : bit_offsetmap V) : Prop :=
  match bo with
  | [] => start = size
  | (lo, hi, _) :: r => lo = start /\ lo <= hi /\ wf_bo_from (hi + 1) size r
  end.

Definition wf_bo {V : Type} (size : Z) (bo : bit_offsetmap V) : Prop :=
  0 <= size /\ wf_bo_from 0 size bo.

(** Pointwise reading: the value bound to bit [p] (first matching interval). *)
Fixpoint bo_get {V : Type} (p : Z) (bo : bit_offsetmap V) : option V :=
  match bo with
  | [] => None
  | (lo, hi, v) :: r => if (lo <=? p) && (p <=? hi) then Some v else bo_get p r
  end.

Ltac zcase :=
  repeat match goal with
         | |- context [Z.leb ?x ?y] => destruct (Z.leb_spec x y)
         | |- context [Z.ltb ?x ?y] => destruct (Z.ltb_spec x y)
         end.

Lemma wf_bo_from_le : forall V (bo : bit_offsetmap V) s e,
  wf_bo_from s e bo -> s <= e.
Proof.
  intros V bo. induction bo as [| [[lo hi] v] r IH]; intros s e H; simpl in H.
  - lia.
  - destruct H as (-> & Hle & Hr). specialize (IH _ _ Hr). lia.
Qed.

Lemma bo_get_outside : forall V (bo : bit_offsetmap V) s e p,
  wf_bo_from s e bo -> (p < s \/ e <= p) -> bo_get p bo = None.
Proof.
  intros V bo. induction bo as [| [[lo hi] v] r IH]; intros s e p H Hp; simpl in *.
  - reflexivity.
  - destruct H as (-> & Hle & Hr). pose proof (wf_bo_from_le _ _ _ _ Hr).
    destruct (Z.leb_spec s p), (Z.leb_spec p hi); simpl;
      try (exfalso; lia); apply (IH _ _ _ Hr); lia.
Qed.

Lemma bo_get_range : forall V (bo : bit_offsetmap V) s e p x,
  wf_bo_from s e bo -> bo_get p bo = Some x -> s <= p < e.
Proof.
  intros V bo s e p x H Hg.
  destruct (Z_lt_le_dec p s) as [L | L].
  - rewrite (bo_get_outside _ _ _ _ _ H (or_introl L)) in Hg. discriminate.
  - destruct (Z_lt_le_dec p e) as [L2 | L2]; [lia |].
    rewrite (bo_get_outside _ _ _ _ _ H (or_intror L2)) in Hg. discriminate.
Qed.

Lemma bo_get_cover : forall V (bo : bit_offsetmap V) s e p,
  wf_bo_from s e bo -> s <= p < e -> exists x, bo_get p bo = Some x.
Proof.
  intros V bo. induction bo as [| [[lo hi] v] r IH]; intros s e p H Hp; simpl in *.
  - lia.
  - destruct H as (-> & Hle & Hr).
    destruct (Z.leb_spec s p), (Z.leb_spec p hi); simpl;
      try (exists v; reflexivity); try lia.
    apply (IH _ _ _ Hr). lia.
Qed.

Lemma bo_get_In : forall V (bo : bit_offsetmap V) p x,
  bo_get p bo = Some x -> exists lo hi, In (lo, hi, x) bo /\ lo <= p <= hi.
Proof.
  intros V bo. induction bo as [| [[lo hi] v] r IH]; intros p x H; simpl in *.
  - discriminate.
  - destruct (Z.leb_spec lo p), (Z.leb_spec p hi); simpl in H.
    + inversion H; subst. exists lo, hi. split; [left; reflexivity | lia].
    + destruct (IH _ _ H) as (a & b & Hin & Hab). exists a, b. split; [right; exact Hin | exact Hab].
    + destruct (IH _ _ H) as (a & b & Hin & Hab). exists a, b. split; [right; exact Hin | exact Hab].
    + destruct (IH _ _ H) as (a & b & Hin & Hab). exists a, b. split; [right; exact Hin | exact Hab].
Qed.

Lemma bo_get_app : forall V (l1 l2 : bit_offsetmap V) p,
  bo_get p (l1 ++ l2) = match bo_get p l1 with Some x => Some x | None => bo_get p l2 end.
Proof.
  intros V l1. induction l1 as [| [[lo hi] v] r IH]; intros l2 p; simpl.
  - reflexivity.
  - destruct ((lo <=? p) && (p <=? hi)); [reflexivity | apply IH].
Qed.

Lemma wf_bo_from_app : forall V (l1 l2 : bit_offsetmap V) s m e,
  wf_bo_from s m l1 -> wf_bo_from m e l2 -> wf_bo_from s e (l1 ++ l2).
Proof.
  intros V l1. induction l1 as [| [[lo hi] v] r IH]; intros l2 s m e H1 H2; simpl in *.
  - subst. exact H2.
  - destruct H1 as (-> & Hle & Hr). split; [reflexivity | split; [exact Hle |]].
    eapply IH; eassumption.
Qed.

(** Elements of a well-formed offsetmap lie in its range. *)
Lemma wf_bo_from_In : forall V (bo : bit_offsetmap V) s e lo hi x,
  wf_bo_from s e bo -> In (lo, hi, x) bo -> s <= lo /\ lo <= hi /\ hi < e.
Proof.
  intros V bo. induction bo as [| [[a b] v] r IH]; intros s e lo hi x H Hin; simpl in *.
  - contradiction.
  - destruct H as (-> & Hle & Hr). pose proof (wf_bo_from_le _ _ _ _ Hr).
    destruct Hin as [Heq | Hin].
    + inversion Heq; subst. lia.
    + specialize (IH _ _ _ _ _ Hr Hin). lia.
Qed.

(** Two overlapping intervals of a well-formed offsetmap are the same one. *)
Lemma wf_bo_from_overlap : forall V (bo : bit_offsetmap V) s e a1 b1 v1 a2 b2 v2,
  wf_bo_from s e bo -> In (a1, b1, v1) bo -> In (a2, b2, v2) bo ->
  Z.max a1 a2 <= Z.min b1 b2 -> v1 = v2.
Proof.
  intros V bo. induction bo as [| [[a b] v] r IH];
    intros s e a1 b1 v1 a2 b2 v2 H H1 H2 Hov; simpl in *.
  - contradiction.
  - destruct H as (-> & Hle & Hr).
    destruct H1 as [E1 | H1]; destruct H2 as [E2 | H2].
    + inversion E1; inversion E2; subst. reflexivity.
    + inversion E1; subst. pose proof (wf_bo_from_In _ _ _ _ _ _ _ Hr H2). lia.
    + inversion E2; subst. pose proof (wf_bo_from_In _ _ _ _ _ _ _ Hr H1). lia.
    + eapply IH; eassumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** [bo_create]                                                               *)
(** ------------------------------------------------------------------------- *)

(** [Offsetmap.create_isotropic ~size v] ([Empty] when [size = 0]). *)
Definition bo_create {V : Type} (size : Z) (v : V) : bit_offsetmap V :=
  if size <=? 0 then [] else [(0, size - 1, v)].

Theorem bo_create_wf : forall V size (v : V), 0 <= size -> wf_bo size (bo_create size v).
Proof.
  intros V size v H. unfold wf_bo, bo_create. split; [exact H |].
  destruct (Z.leb_spec size 0); simpl; lia.
Qed.

Theorem bo_get_create : forall V size (v : V) p,
  bo_get p (bo_create size v) = if (0 <=? p) && (p <? size) then Some v else None.
Proof.
  intros V size v p. unfold bo_create.
  destruct (Z.leb_spec size 0); simpl; zcase; simpl; try reflexivity; lia.
Qed.

(** ------------------------------------------------------------------------- *)
(** [bo_map]                                                                  *)
(** ------------------------------------------------------------------------- *)

(** [Offsetmap.map_on_values]. *)
Fixpoint bo_map {V : Type} (g : V -> V) (bo : bit_offsetmap V) : bit_offsetmap V :=
  match bo with
  | [] => []
  | (lo, hi, v) :: r => (lo, hi, g v) :: bo_map g r
  end.

Theorem bo_get_map : forall V (g : V -> V) bo p,
  bo_get p (bo_map g bo) = option_map g (bo_get p bo).
Proof.
  intros V g bo p. induction bo as [| [[lo hi] v] r IH]; simpl; [reflexivity |].
  destruct ((lo <=? p) && (p <=? hi)); [reflexivity | exact IH].
Qed.

Lemma bo_map_wf_from : forall V (g : V -> V) bo s e,
  wf_bo_from s e bo -> wf_bo_from s e (bo_map g bo).
Proof.
  intros V g bo. induction bo as [| [[lo hi] v] r IH]; intros s e H; simpl in *; [exact H |].
  destruct H as (H1 & H2 & H3). split; [exact H1 | split; [exact H2 | apply IH; exact H3]].
Qed.

Theorem bo_map_wf : forall V (g : V -> V) size bo, wf_bo size bo -> wf_bo size (bo_map g bo).
Proof.
  intros V g size bo [H1 H2]. split; [exact H1 | apply bo_map_wf_from; exact H2].
Qed.

(** ------------------------------------------------------------------------- *)
(** [bo_add]: exact (overwrite) or weak (join) binding of [lo .. hi]        *)
(** ------------------------------------------------------------------------- *)

Definition bo_newval {V : Type} (ops : lat_ops V) (exact : bool) (v w : V) : V :=
  if exact then v else lo_join ops w v.

(** Update of one interval [a .. b] bound to [w]: split into at most three
    pieces. *)
Definition seg_add {V : Type} (ops : lat_ops V) (exact : bool) (lo hi : Z) (v : V)
  (a b : Z) (w : V) : bit_offsetmap V :=
  if Z.max a lo <=? Z.min b hi then
    (if a <? lo then [(a, lo - 1, w)] else []) ++
    (Z.max a lo, Z.min b hi, bo_newval ops exact v w) ::
    (if hi <? b then [(hi + 1, b, w)] else [])
  else [(a, b, w)].

(** [Offsetmap.add ~exact (lo, hi) v] on bitwise offsetmaps. *)
Fixpoint bo_add {V : Type} (ops : lat_ops V) (exact : bool) (lo hi : Z) (v : V)
  (bo : bit_offsetmap V) : bit_offsetmap V :=
  match bo with
  | [] => []
  | (a, b, w) :: r => seg_add ops exact lo hi v a b w ++ bo_add ops exact lo hi v r
  end.

Lemma seg_add_get : forall V (ops : lat_ops V) exact lo hi v a b w p,
  bo_get p (seg_add ops exact lo hi v a b w) =
  if (a <=? p) && (p <=? b) then
    Some (if (lo <=? p) && (p <=? hi) then bo_newval ops exact v w else w)
  else None.
Proof.
  intros V ops exact lo hi v a b w p. unfold seg_add.
  destruct (Z.leb_spec (Z.max a lo) (Z.min b hi)) as [Hov | Hov].
  - rewrite bo_get_app.
    destruct (Z.ltb_spec a lo); destruct (Z.ltb_spec hi b); cbn [bo_get app];
      zcase; cbn [andb]; try reflexivity; lia.
  - cbn [bo_get]. zcase; cbn [andb]; try reflexivity; lia.
Qed.

Lemma seg_add_wf : forall V (ops : lat_ops V) exact lo hi v a b w,
  a <= b -> wf_bo_from a (b + 1) (seg_add ops exact lo hi v a b w).
Proof.
  intros V ops exact lo hi v a b w Hab. unfold seg_add.
  destruct (Z.leb_spec (Z.max a lo) (Z.min b hi)) as [Hov | Hov].
  - destruct (Z.ltb_spec a lo); destruct (Z.ltb_spec hi b); cbn [app wf_bo_from];
      repeat split; lia.
  - cbn [wf_bo_from]. repeat split; lia.
Qed.

Theorem bo_get_add : forall V (ops : lat_ops V) exact lo hi v bo p,
  bo_get p (bo_add ops exact lo hi v bo) =
  match bo_get p bo with
  | Some w => Some (if (lo <=? p) && (p <=? hi) then bo_newval ops exact v w else w)
  | None => None
  end.
Proof.
  intros V ops exact lo hi v bo p. induction bo as [| [[a b] w] r IH]; simpl; [reflexivity |].
  rewrite bo_get_app, seg_add_get.
  destruct ((a <=? p) && (p <=? b)); [reflexivity | exact IH].
Qed.

Lemma bo_add_wf_from : forall V (ops : lat_ops V) exact lo hi v bo s e,
  wf_bo_from s e bo -> wf_bo_from s e (bo_add ops exact lo hi v bo).
Proof.
  intros V ops exact lo hi v bo. induction bo as [| [[a b] w] r IH]; intros s e H; simpl in *.
  - exact H.
  - destruct H as (-> & Hle & Hr). eapply wf_bo_from_app.
    + apply seg_add_wf. exact Hle.
    + apply IH. exact Hr.
Qed.

Theorem bo_add_wf : forall V (ops : lat_ops V) exact lo hi v size bo,
  wf_bo size bo -> wf_bo size (bo_add ops exact lo hi v bo).
Proof.
  intros V ops exact lo hi v size bo [H1 H2]. split; [exact H1 | apply bo_add_wf_from; exact H2].
Qed.

(** ------------------------------------------------------------------------- *)
(** Optional joins ([Bottom.join V.join])                                     *)
(** ------------------------------------------------------------------------- *)

Definition opt_join {V : Type} (ops : lat_ops V) (o1 o2 : option V) : option V :=
  match o1, o2 with
  | Some x, Some y => Some (lo_join ops x y)
  | Some x, None => Some x
  | None, o => o
  end.

Lemma opt_join_l : forall V (ops : lat_ops V) vle o1 o2 x,
  lat_laws ops vle -> o1 = Some x ->
  exists y, opt_join ops o1 o2 = Some y /\ vle x y.
Proof.
  intros V ops vle o1 o2 x HL ->. destruct o2 as [y |]; simpl.
  - eexists; split; [reflexivity | apply (ll_join_l _ _ HL)].
  - eexists; split; [reflexivity | apply (ll_refl _ _ HL)].
Qed.

Lemma opt_join_r : forall V (ops : lat_ops V) vle o1 o2 x,
  lat_laws ops vle -> o2 = Some x ->
  exists y, opt_join ops o1 o2 = Some y /\ vle x y.
Proof.
  intros V ops vle o1 o2 x HL ->. destruct o1 as [y |]; simpl.
  - eexists; split; [reflexivity | apply (ll_join_r _ _ HL)].
  - eexists; split; [reflexivity | apply (ll_refl _ _ HL)].
Qed.

(** ------------------------------------------------------------------------- *)
(** [bo_find_itv], [bo_join_all], [bo_find_iset]                              *)
(** ------------------------------------------------------------------------- *)

(** [Offsetmap.find_imprecise_between (lo, hi)]: join of the values of the
    intervals meeting [lo .. hi]; [None] (Frama-C [`Bottom]) if none. *)
Fixpoint bo_find_itv {V : Type} (ops : lat_ops V) (lo hi : Z) (bo : bit_offsetmap V)
  : option V :=
  match bo with
  | [] => None
  | (a, b, w) :: r =>
      if Z.max a lo <=? Z.min b hi then opt_join ops (Some w) (bo_find_itv ops lo hi r)
      else bo_find_itv ops lo hi r
  end.

Theorem bo_find_itv_sound : forall V (ops : lat_ops V) vle lo hi bo p x,
  lat_laws ops vle -> lo <= p <= hi -> bo_get p bo = Some x ->
  exists y, bo_find_itv ops lo hi bo = Some y /\ vle x y.
Proof.
  intros V ops vle lo hi bo p x HL Hp. induction bo as [| [[a b] w] r IH]; simpl; intros Hg.
  - discriminate.
  - destruct (Z.leb_spec a p), (Z.leb_spec p b); simpl in Hg.
    + inversion Hg; subst x. destruct (Z.leb_spec (Z.max a lo) (Z.min b hi)); [| lia].
      apply (opt_join_l _ _ _ _ _ _ HL eq_refl).
    + destruct (IH Hg) as (y & Hy & Hxy).
      destruct (Z.max a lo <=? Z.min b hi); [| exists y; split; assumption].
      destruct (opt_join_r _ _ _ (Some w) _ _ HL Hy) as (z & Hz & Hyz).
      exists z. split; [exact Hz | apply (ll_trans _ _ HL _ _ _ Hxy Hyz)].
    + destruct (IH Hg) as (y & Hy & Hxy).
      destruct (Z.max a lo <=? Z.min b hi); [| exists y; split; assumption].
      destruct (opt_join_r _ _ _ (Some w) _ _ HL Hy) as (z & Hz & Hyz).
      exists z. split; [exact Hz | apply (ll_trans _ _ HL _ _ _ Hxy Hyz)].
    + destruct (IH Hg) as (y & Hy & Hxy).
      destruct (Z.max a lo <=? Z.min b hi); [| exists y; split; assumption].
      destruct (opt_join_r _ _ _ (Some w) _ _ HL Hy) as (z & Hz & Hyz).
      exists z. split; [exact Hz | apply (ll_trans _ _ HL _ _ _ Hxy Hyz)].
Qed.

(** Join of every value of the offsetmap ([find_imprecise_everywhere]). *)
Fixpoint bo_join_all {V : Type} (ops : lat_ops V) (bo : bit_offsetmap V) : option V :=
  match bo with
  | [] => None
  | (_, _, w) :: r => opt_join ops (Some w) (bo_join_all ops r)
  end.

Theorem bo_join_all_sound : forall V (ops : lat_ops V) vle bo p x,
  lat_laws ops vle -> bo_get p bo = Some x ->
  exists y, bo_join_all ops bo = Some y /\ vle x y.
Proof.
  intros V ops vle bo p x HL. induction bo as [| [[a b] w] r IH]; simpl; intros Hg.
  - discriminate.
  - destruct ((a <=? p) && (p <=? b)).
    + inversion Hg; subst x. apply (opt_join_l _ _ _ _ _ _ HL eq_refl).
    + destruct (IH Hg) as (y & Hy & Hxy).
      destruct (opt_join_r _ _ _ (Some w) _ _ HL Hy) as (z & Hz & Hyz).
      exists z. split; [exact Hz | apply (ll_trans _ _ HL _ _ _ Hxy Hyz)].
Qed.

Fixpoint bo_find_list {V : Type} (ops : lat_ops V) (l : list (Z * Z)) (bo : bit_offsetmap V)
  : option V :=
  match l with
  | [] => None
  | (lo, hi) :: r => opt_join ops (bo_find_itv ops lo hi bo) (bo_find_list ops r bo)
  end.

(** [Offsetmap.Make_bitwise.find_iset]: [Int_Intervals.Top] raises
    [Error_Top] in Frama-C and falls back to a join over the whole
    offsetmap. *)
Definition bo_find_iset {V : Type} (ops : lat_ops V) (s : int_intervals)
  (bo : bit_offsetmap V) : option V :=
  match s with
  | IItvBot => None
  | IItvTop => bo_join_all ops bo
  | IItvList l => bo_find_list ops l bo
  end.

Theorem bo_find_iset_sound : forall V (ops : lat_ops V) vle s bo p x,
  lat_laws ops vle -> gamma_itvs s p -> bo_get p bo = Some x ->
  exists y, bo_find_iset ops s bo = Some y /\ vle x y.
Proof.
  intros V ops vle s bo p x HL Hs Hg. destruct s as [| | l]; simpl in *.
  - contradiction.
  - apply (bo_join_all_sound _ _ _ _ _ _ HL Hg).
  - induction l as [| [lo hi] r IH]; simpl in *; [contradiction |].
    destruct Hs as [Hin | Hin].
    + destruct (bo_find_itv_sound _ _ _ _ _ _ _ _ HL Hin Hg) as (y & Hy & Hxy).
      destruct (opt_join_l _ _ _ _ (bo_find_list ops r bo) _ HL Hy) as (z & Hz & Hyz).
      exists z. split; [exact Hz | apply (ll_trans _ _ HL _ _ _ Hxy Hyz)].
    + destruct (IH Hin) as (y & Hy & Hxy).
      destruct (opt_join_r _ _ _ (bo_find_itv ops lo hi bo) _ _ HL Hy) as (z & Hz & Hyz).
      exists z. split; [exact Hz | apply (ll_trans _ _ HL _ _ _ Hxy Hyz)].
Qed.

(** ------------------------------------------------------------------------- *)
(** Interval-set membership                                                   *)
(** ------------------------------------------------------------------------- *)

Fixpoint itvl_memb (l : list (Z * Z)) (p : Z) : bool :=
  match l with
  | [] => false
  | (lo, hi) :: r => ((lo <=? p) && (p <=? hi)) || itvl_memb r p
  end.

Definition itvs_memb (s : int_intervals) (p : Z) : bool :=
  match s with
  | IItvBot => false
  | IItvTop => true
  | IItvList l => itvl_memb l p
  end.

Theorem itvs_memb_spec : forall s p, itvs_memb s p = true <-> gamma_itvs s p.
Proof.
  intros [| | l] p; simpl.
  - split; [discriminate | contradiction].
  - tauto.
  - induction l as [| [lo hi] r IH]; simpl.
    + split; [discriminate | contradiction].
    + rewrite orb_true_iff, andb_true_iff, Z.leb_le, Z.leb_le, IH. tauto.
Qed.

(** ------------------------------------------------------------------------- *)
(** [bo_add_iset]: [add_binding_intervals]                                    *)
(** ------------------------------------------------------------------------- *)

Fixpoint bo_add_list {V : Type} (ops : lat_ops V) (exact : bool) (l : list (Z * Z)) (v : V)
  (bo : bit_offsetmap V) : bit_offsetmap V :=
  match l with
  | [] => bo
  | (lo, hi) :: r => bo_add_list ops exact r v (bo_add ops exact lo hi v bo)
  end.

(** [Int_Intervals.Top] raises [Error_Top] in Frama-C and falls back to a
    weak update of the whole offsetmap ([update_imprecise_everywhere]). *)
Definition bo_add_iset {V : Type} (ops : lat_ops V) (exact : bool) (s : int_intervals)
  (v : V) (bo : bit_offsetmap V) : bit_offsetmap V :=
  match s with
  | IItvBot => bo
  | IItvTop => bo_map (fun w => lo_join ops w v) bo
  | IItvList l => bo_add_list ops exact l v bo
  end.

Lemma bo_add_list_wf_from : forall V (ops : lat_ops V) exact l v bo s e,
  wf_bo_from s e bo -> wf_bo_from s e (bo_add_list ops exact l v bo).
Proof.
  intros V ops exact l v. induction l as [| [lo hi] r IH]; intros bo s e H; simpl; [exact H |].
  apply IH. apply bo_add_wf_from. exact H.
Qed.

Theorem bo_add_iset_wf : forall V (ops : lat_ops V) exact s v size bo,
  wf_bo size bo -> wf_bo size (bo_add_iset ops exact s v bo).
Proof.
  intros V ops exact s v size bo [H1 H2]. split; [exact H1 |].
  destruct s as [| | l]; simpl.
  - exact H2.
  - apply bo_map_wf_from. exact H2.
  - apply bo_add_list_wf_from. exact H2.
Qed.

Lemma bo_get_add_list : forall V (ops : lat_ops V) vle exact l v p,
  lat_laws ops vle ->
  forall bo w, bo_get p bo = Some w ->
  exists y, bo_get p (bo_add_list ops exact l v bo) = Some y /\
    (itvl_memb l p = true -> vle v y) /\
    (itvl_memb l p = false -> y = w) /\
    (exact = false -> vle w y).
Proof.
  intros V ops vle exact l v p HL. induction l as [| [lo hi] r IH]; intros bo w Hg; simpl.
  - exists w. split; [exact Hg |]. split; [discriminate |].
    split; [reflexivity | intros _; apply (ll_refl _ _ HL)].
  - pose proof (bo_get_add V ops exact lo hi v bo p) as Ha. rewrite Hg in Ha.
    set (y1 := if (lo <=? p) && (p <=? hi) then bo_newval ops exact v w else w) in Ha.
    destruct (IH _ _ Ha) as (y & Hy & H1 & H2 & H3).
    exists y. split; [exact Hy |].
    assert (Hwy1 : exact = false -> vle w y1).
    { intros Hex. unfold y1, bo_newval. rewrite Hex.
      destruct ((lo <=? p) && (p <=? hi));
        [apply (ll_join_l _ _ HL) | apply (ll_refl _ _ HL)]. }
    split; [| split].
    + intros Hm. destruct (itvl_memb r p) eqn:Er; [apply H1; reflexivity |].
      rewrite (H2 eq_refl). rewrite orb_false_r in Hm. unfold y1. rewrite Hm.
      unfold bo_newval. destruct exact; [apply (ll_refl _ _ HL) | apply (ll_join_r _ _ HL)].
    + intros Hm. apply orb_false_iff in Hm. destruct Hm as [Hm1 Hm2].
      rewrite (H2 Hm2). unfold y1. rewrite Hm1. reflexivity.
    + intros Hex. apply (ll_trans _ _ HL _ y1); [apply Hwy1; exact Hex | apply H3; exact Hex].
Qed.

Theorem bo_get_add_iset : forall V (ops : lat_ops V) vle exact s v bo p w,
  lat_laws ops vle -> bo_get p bo = Some w ->
  exists y, bo_get p (bo_add_iset ops exact s v bo) = Some y /\
    (itvs_memb s p = true -> vle v y) /\
    (itvs_memb s p = false -> y = w) /\
    (exact = false -> vle w y).
Proof.
  intros V ops vle exact s v bo p w HL Hg. destruct s as [| | l]; simpl.
  - exists w. split; [exact Hg |]. split; [discriminate |].
    split; [reflexivity | intros _; apply (ll_refl _ _ HL)].
  - rewrite bo_get_map, Hg. simpl. eexists. split; [reflexivity |].
    split; [intros _; apply (ll_join_r _ _ HL) |].
    split; [discriminate | intros _; apply (ll_join_l _ _ HL)].
  - apply bo_get_add_list; assumption.
Qed.

(** [Offsetmap.Make_bitwise.add_binding_intervals]: checks [Base.valid_range],
    weakens [exact] on weak variable validity ([Base.is_weak_validity]),
    restricts [s] to the valid bit range via [itv_narrow], and delegates to
    [bo_add_iset]. *)
Definition bo_add_iset_valid {V : Type} (ops : lat_ops V) (exact : bool)
  (val : base_validity) (s : int_intervals) (v : V) (bo : bit_offsetmap V)
  : or_bottom (bit_offsetmap V) :=
  match val with
  | VInvalid => Bottom
  | VEmpty => Value bo
  | VKnown vlo vhi | VUnknown vlo _ vhi =>
      let restricted :=
        if vlo <=? vhi then itv_narrow s (IItvList [(vlo, vhi)]) else IItvBot in
      Value (bo_add_iset ops exact restricted v bo)
  | VVariable weak _ vhi =>
      let exact' := exact && negb weak in
      let restricted :=
        if 0 <=? vhi then itv_narrow s (IItvList [(0, vhi)]) else IItvBot in
      Value (bo_add_iset ops exact' restricted v bo)
  end.

Definition valid_bit_val (val : base_validity) (p : Z) : Prop :=
  match validity_bounds val with
  | None => False
  | Some (vlo, vhi) => vlo <= p <= vhi
  end.

Theorem bo_add_iset_valid_invalid : forall V (ops : lat_ops V) exact s v bo,
  bo_add_iset_valid ops exact VInvalid s v bo = Bottom.
Proof. reflexivity. Qed.

Theorem bo_add_iset_valid_wf : forall V (ops : lat_ops V) exact val s v size bo bo',
  wf_bo size bo ->
  bo_add_iset_valid ops exact val s v bo = Value bo' ->
  wf_bo size bo'.
Proof.
  intros V ops exact [| | vlo vhi | vlo kh vhi | weak mn vhi] s v size bo bo' Hwf H;
    simpl in H; try discriminate; inversion H; subst;
    try exact Hwf;
    apply bo_add_iset_wf; exact Hwf.
Qed.

Lemma bo_add_iset_restricted_sound : forall V (ops : lat_ops V) vle exact vlo vhi s v bo p w,
  lat_laws ops vle ->
  wf_itvs s ->
  vlo <= vhi ->
  bo_get p bo = Some w ->
  exists y,
    bo_get p (bo_add_iset ops exact (itv_narrow s (IItvList [(vlo, vhi)])) v bo) = Some y /\
    (gamma_itvs s p /\ vlo <= p <= vhi -> vle v y) /\
    (~ (gamma_itvs s p /\ vlo <= p <= vhi) -> y = w) /\
    (exact = false -> vle w y).
Proof.
  intros V ops vle exact vlo vhi s v bo p w HL Hwf Hle Hg.
  set (r := itv_narrow s (IItvList [(vlo, vhi)])).
  assert (Hwf_b : wf_itvs (IItvList [(vlo, vhi)])).
  { simpl. split; [discriminate | split; [exact Hle | exact I]]. }
  assert (Hr_iff : itvs_memb r p = true <-> gamma_itvs s p /\ vlo <= p <= vhi).
  { rewrite itvs_memb_spec. unfold r. rewrite (itv_narrow_iff s (IItvList [(vlo, vhi)]) p Hwf Hwf_b).
    simpl. tauto. }
  destruct (bo_get_add_iset V ops vle exact r v bo p w HL Hg) as (y & Hy & Hin & Hout & Hweak).
  exists y. split; [exact Hy |]. split; [| split].
  - intros Hp. apply Hin. apply Hr_iff. exact Hp.
  - intros Hnot. apply Hout. destruct (itvs_memb r p) eqn:Em; [| reflexivity].
    exfalso. apply Hnot. apply Hr_iff. reflexivity.
  - exact Hweak.
Qed.

Theorem bo_add_iset_valid_sound : forall V (ops : lat_ops V) vle exact val s v bo p w,
  lat_laws ops vle ->
  wf_itvs s ->
  val <> VInvalid ->
  bo_get p bo = Some w ->
  exists bo',
    bo_add_iset_valid ops exact val s v bo = Value bo' /\
    exists y, bo_get p bo' = Some y /\
      (gamma_itvs s p /\ valid_bit_val val p -> vle v y) /\
      (~ (gamma_itvs s p /\ valid_bit_val val p) -> y = w) /\
      (exact = false \/ is_weak_validity val = true -> vle w y).
Proof.
  intros V ops vle exact [| | vlo vhi | vlo kh vhi | weak mn vhi] s v bo p w HL Hwf Hne Hg.
  - contradiction.
  - eexists. split; [reflexivity |]. exists w. split; [exact Hg |].
    split; [intros [_ []] |]. split; [intros _; reflexivity | intros _; apply (ll_refl _ _ HL)].
  - unfold bo_add_iset_valid, valid_bit_val, validity_bounds, is_weak_validity.
    destruct (vlo <=? vhi) eqn:Hle.
    + apply Z.leb_le in Hle.
      destruct (bo_add_iset_restricted_sound V ops vle exact vlo vhi s v bo p w HL Hwf Hle Hg)
        as (y & Hy & H1 & H2 & H3).
      eexists. split; [reflexivity |]. exists y. split; [exact Hy |].
      split; [exact H1 |]. split; [exact H2 |].
      intros [Hex | Hw]; [apply H3; exact Hex | discriminate].
    + simpl. eexists. split; [reflexivity |]. exists w. split; [exact Hg |].
      split; [intros [_ []] |]. split; [intros _; reflexivity | intros _; apply (ll_refl _ _ HL)].
  - unfold bo_add_iset_valid, valid_bit_val, validity_bounds, is_weak_validity.
    destruct (vlo <=? vhi) eqn:Hle.
    + apply Z.leb_le in Hle.
      destruct (bo_add_iset_restricted_sound V ops vle exact vlo vhi s v bo p w HL Hwf Hle Hg)
        as (y & Hy & H1 & H2 & H3).
      eexists. split; [reflexivity |]. exists y. split; [exact Hy |].
      split; [exact H1 |]. split; [exact H2 |].
      intros [Hex | Hw]; [apply H3; exact Hex | discriminate].
    + simpl. eexists. split; [reflexivity |]. exists w. split; [exact Hg |].
      split; [intros [_ []] |]. split; [intros _; reflexivity | intros _; apply (ll_refl _ _ HL)].
  - unfold bo_add_iset_valid, valid_bit_val, validity_bounds, is_weak_validity.
    destruct (0 <=? vhi) eqn:Hle.
    + apply Z.leb_le in Hle.
      destruct (bo_add_iset_restricted_sound V ops vle (exact && negb weak) 0 vhi s v bo p w HL Hwf Hle Hg)
        as (y & Hy & H1 & H2 & H3).
      eexists. split; [reflexivity |]. exists y. split; [exact Hy |].
      split; [exact H1 |]. split; [exact H2 |].
      intros [Hex | Hw]; apply H3; [rewrite Hex; reflexivity | rewrite Hw, andb_false_r; reflexivity].
    + simpl. eexists. split; [reflexivity |]. exists w. split; [exact Hg |].
      split; [intros [_ []] |]. split; [intros _; reflexivity | intros _; apply (ll_refl _ _ HL)].
Qed.

(** ------------------------------------------------------------------------- *)
(** [bo_join]                                                                 *)
(** ------------------------------------------------------------------------- *)

Fixpoint bo_join_aux {V : Type} (ops : lat_ops V) (acc bo2 : bit_offsetmap V)
  : bit_offsetmap V :=
  match bo2 with
  | [] => acc
  | (a, b, w) :: r => bo_join_aux ops (bo_add ops false a b w acc) r
  end.

(** [Offsetmap.join] on offsetmaps of the same size: weak addition of every
    interval of [bo2] into [bo1]. *)
Definition bo_join {V : Type} (ops : lat_ops V) (bo1 bo2 : bit_offsetmap V)
  : bit_offsetmap V :=
  bo_join_aux ops bo1 bo2.

Lemma bo_join_aux_wf_from : forall V (ops : lat_ops V) bo2 acc s e,
  wf_bo_from s e acc -> wf_bo_from s e (bo_join_aux ops acc bo2).
Proof.
  intros V ops bo2. induction bo2 as [| [[a b] w] r IH]; intros acc s e H; simpl; [exact H |].
  apply IH. apply bo_add_wf_from. exact H.
Qed.

Theorem bo_join_wf : forall V (ops : lat_ops V) size bo1 bo2,
  wf_bo size bo1 -> wf_bo size (bo_join ops bo1 bo2).
Proof.
  intros V ops size bo1 bo2 [H1 H2]. split; [exact H1 | apply bo_join_aux_wf_from; exact H2].
Qed.

Lemma bo_join_aux_notin : forall V (ops : lat_ops V) bo2 acc p,
  bo_get p bo2 = None -> bo_get p (bo_join_aux ops acc bo2) = bo_get p acc.
Proof.
  intros V ops bo2. induction bo2 as [| [[a b] w] r IH]; intros acc p H; simpl in *; [reflexivity |].
  destruct ((a <=? p) && (p <=? b)) eqn:E; [discriminate |].
  rewrite IH by exact H. rewrite bo_get_add, E.
  destruct (bo_get p acc); reflexivity.
Qed.

Lemma bo_join_aux_get : forall V (ops : lat_ops V) bo2 acc s e p x y,
  wf_bo_from s e bo2 -> bo_get p acc = Some x -> bo_get p bo2 = Some y ->
  bo_get p (bo_join_aux ops acc bo2) = Some (lo_join ops x y).
Proof.
  intros V ops bo2. induction bo2 as [| [[a b] w] r IH]; intros acc s e p x y Hwf Hx Hy;
    simpl in *; [discriminate |].
  destruct Hwf as (-> & Hle & Hr).
  destruct ((s <=? p) && (p <=? b)) eqn:E.
  - inversion Hy; subst w.
    rewrite bo_join_aux_notin.
    + rewrite bo_get_add, Hx, E. reflexivity.
    + apply (bo_get_outside _ _ _ _ _ Hr). left.
      apply andb_true_iff in E. destruct E as [_ E]. apply Z.leb_le in E. lia.
  - apply (IH _ _ _ _ _ _ Hr); [| exact Hy].
    rewrite bo_get_add, Hx, E. reflexivity.
Qed.

Theorem bo_get_join : forall V (ops : lat_ops V) size bo1 bo2 p x y,
  wf_bo size bo2 -> bo_get p bo1 = Some x -> bo_get p bo2 = Some y ->
  bo_get p (bo_join ops bo1 bo2) = Some (lo_join ops x y).
Proof.
  intros V ops size bo1 bo2 p x y [_ Hwf] Hx Hy. eapply bo_join_aux_get; eassumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** [bo_is_included]                                                          *)
(** ------------------------------------------------------------------------- *)

Definition seg_overlap {V : Type} (s1 s2 : Z * Z * V) : bool :=
  Z.max (fst (fst s1)) (fst (fst s2)) <=? Z.min (snd (fst s1)) (snd (fst s2)).

(** [Offsetmap.is_included]: every pair of overlapping intervals is
    ordered. *)
Definition bo_is_included {V : Type} (ops : lat_ops V) (bo1 bo2 : bit_offsetmap V) : bool :=
  forallb (fun s1 =>
    forallb (fun s2 => if seg_overlap s1 s2 then lo_is_included ops (snd s1) (snd s2) else true)
      bo2) bo1.

Theorem bo_is_included_sound : forall V (ops : lat_ops V) vle bo1 bo2 p x y,
  lat_laws ops vle -> bo_is_included ops bo1 bo2 = true ->
  bo_get p bo1 = Some x -> bo_get p bo2 = Some y -> vle x y.
Proof.
  intros V ops vle bo1 bo2 p x y HL Hi Hx Hy.
  destruct (bo_get_In _ _ _ _ Hx) as (a1 & b1 & Hin1 & Hp1).
  destruct (bo_get_In _ _ _ _ Hy) as (a2 & b2 & Hin2 & Hp2).
  unfold bo_is_included in Hi. rewrite forallb_forall in Hi.
  specialize (Hi _ Hin1). rewrite forallb_forall in Hi. specialize (Hi _ Hin2).
  unfold seg_overlap in Hi. cbn [fst snd] in Hi.
  destruct (Z.leb_spec (Z.max a1 a2) (Z.min b1 b2)); [| lia].
  apply (ll_incl_sound _ _ HL). exact Hi.
Qed.

(** Reflexivity needs the boolean test to be reflexive, which [lat_laws]
    does not provide ([lo_is_included] is only required to be sound). *)
Theorem bo_is_included_refl : forall V (ops : lat_ops V) size bo,
  (forall x, lo_is_included ops x x = true) -> wf_bo size bo ->
  bo_is_included ops bo bo = true.
Proof.
  intros V ops size bo Hrefl [_ Hwf]. unfold bo_is_included.
  apply forallb_forall. intros [[a1 b1] v1] Hin1.
  apply forallb_forall. intros [[a2 b2] v2] Hin2.
  unfold seg_overlap. cbn [fst snd].
  destruct (Z.leb_spec (Z.max a1 a2) (Z.min b1 b2)) as [Hov | Hov]; [| reflexivity].
  rewrite (wf_bo_from_overlap _ _ _ _ _ _ _ _ _ _ Hwf Hin1 Hin2 Hov). apply Hrefl.
Qed.

(** ------------------------------------------------------------------------- *)
(** Default test ([is_same_value o V.default], fragmentation-independent)    *)
(** ------------------------------------------------------------------------- *)

Definition bo_is_default {V : Type} (ops : lat_ops V) (bo : bit_offsetmap V) : bool :=
  forallb (fun s => lo_eqb ops (snd s) (lo_default ops)) bo.

Lemma bo_is_default_get : forall V (ops : lat_ops V) vle bo p x,
  lat_laws ops vle -> bo_is_default ops bo = true -> bo_get p bo = Some x ->
  x = lo_default ops.
Proof.
  intros V ops vle bo p x HL Hd Hg.
  destruct (bo_get_In _ _ _ _ Hg) as (a & b & Hin & _).
  unfold bo_is_default in Hd. rewrite forallb_forall in Hd.
  apply (ll_eqb_sound _ _ HL). exact (Hd _ Hin).
Qed.

(** ========================================================================= *)
(** Section 2: Whole maps ([Lmap_bitwise.Make_bitwise])                       *)
(** ========================================================================= *)

Lemma am_find_some_In : forall A k (v : A) m, am_find k m = Some v -> In (k, v) m.
Proof.
  intros A k v m. induction m as [| [k' v'] r IH]; simpl; [discriminate |].
  destruct (Z.eqb_spec k' k) as [E | E].
  - intros H. inversion H; subst. left. reflexivity.
  - destruct (Z.ltb k k'); [discriminate |]. intros H. right. apply IH. exact H.
Qed.

(** Bit [p] of base [b] lies within the offsetmap size of [b]. *)
Definition in_range (env : model_env) (b : base_id) (p : Z) : Prop :=
  exists sz, size_from_validity (bi_validity (env b)) = Value sz /\ 0 <= p < sz.

(** [LOffset.default_or_bottom b] (no offsetmap for an invalid base). *)
Definition lmb_default_bo {V : Type} (ops : lat_ops V) (env : model_env) (b : base_id)
  : option (bit_offsetmap V) :=
  match size_from_validity (bi_validity (env b)) with
  | Bottom => None
  | Value sz => Some (bo_create sz (lo_default ops))
  end.

(** [LBase.find]: the bound offsetmap, or the default one. *)
Definition lmb_find_bo {V : Type} (ops : lat_ops V) (env : model_env) (b : base_id)
  (mm : list (base_id * bit_offsetmap V)) : option (bit_offsetmap V) :=
  match am_find b mm with
  | Some bo => Some bo
  | None => lmb_default_bo ops env b
  end.

(** Value of bit [p] of base [b]. *)
Definition lmb_get {V : Type} (ops : lat_ops V) (env : model_env)
  (mm : list (base_id * bit_offsetmap V)) (b : base_id) (p : Z) : option V :=
  match lmb_find_bo ops env b mm with
  | Some bo => bo_get p bo
  | None => None
  end.

(** THE concretization of [Lmap_bitwise] states. *)
Definition gamma_lmb {V : Type} (ops : lat_ops V) (vle : V -> V -> Prop) (env : model_env)
  (m : lmap_bitwise V) (f : base_id -> Z -> V) : Prop :=
  match m with
  | LMBBottom => False
  | LMBTop => True
  | LMBMap mm =>
      forall b p, 0 <= b -> in_range env b p ->
        exists x, lmb_get ops env mm b p = Some x /\ vle (f b p) x
  end.

Definition wf_bound {V : Type} (env : model_env) (b : base_id) (bo : bit_offsetmap V) : Prop :=
  exists sz, size_from_validity (bi_validity (env b)) = Value sz /\ wf_bo sz bo.

(** Well-formed states: sorted keys, every bound offsetmap well formed for
    the size of its base (hence no invalid base is bound). *)
Definition wf_lmb {V : Type} (ops : lat_ops V) (env : model_env) (m : lmap_bitwise V) : Prop :=
  match m with
  | LMBMap mm => sorted_keys mm /\ forall b bo, am_find b mm = Some bo -> wf_bound env b bo
  | LMBBottom | LMBTop => True
  end.

Lemma wf_bound_get : forall V env b (bo : bit_offsetmap V) p,
  wf_bound env b bo -> in_range env b p -> exists x, bo_get p bo = Some x.
Proof.
  intros V env b bo p (sz & Hsz & _ & Hwf) (sz' & Hsz' & Hp).
  rewrite Hsz in Hsz'. inversion Hsz'; subst sz'.
  eapply bo_get_cover; [exact Hwf | lia].
Qed.

Lemma lmb_default_wf : forall V (ops : lat_ops V) env b d,
  lmb_default_bo ops env b = Some d -> wf_bound env b d.
Proof.
  intros V ops env b d H. unfold lmb_default_bo in H.
  destruct (size_from_validity (bi_validity (env b))) as [| sz] eqn:E; [discriminate |].
  inversion H; subst d. exists sz. split; [exact E |].
  apply bo_create_wf. eapply size_from_validity_nonneg. exact E.
Qed.

Lemma lmb_default_in_range : forall V (ops : lat_ops V) env b p,
  in_range env b p ->
  exists d, lmb_default_bo ops env b = Some d /\ bo_get p d = Some (lo_default ops).
Proof.
  intros V ops env b p (sz & Hsz & Hp). unfold lmb_default_bo. rewrite Hsz.
  eexists. split; [reflexivity |]. rewrite bo_get_create.
  destruct (Z.leb_spec 0 p), (Z.ltb_spec p sz); simpl; try reflexivity; lia.
Qed.

Lemma lmb_find_bo_wf : forall V (ops : lat_ops V) env mm b bo,
  wf_lmb ops env (LMBMap mm) -> lmb_find_bo ops env b mm = Some bo -> wf_bound env b bo.
Proof.
  intros V ops env mm b bo [_ Hwf] H. unfold lmb_find_bo in H.
  destruct (am_find b mm) as [bo' |] eqn:E.
  - inversion H; subst bo'. exact (Hwf _ _ E).
  - eapply lmb_default_wf. exact H.
Qed.

Lemma lmb_get_bound : forall V (ops : lat_ops V) env mm b bo p,
  am_find b mm = Some bo -> lmb_get ops env mm b p = bo_get p bo.
Proof.
  intros V ops env mm b bo p H. unfold lmb_get, lmb_find_bo. rewrite H. reflexivity.
Qed.

Lemma lmb_get_unbound : forall V (ops : lat_ops V) env mm b p,
  am_find b mm = None -> in_range env b p ->
  lmb_get ops env mm b p = Some (lo_default ops).
Proof.
  intros V ops env mm b p H Hr. unfold lmb_get, lmb_find_bo. rewrite H.
  destruct (lmb_default_in_range V ops env b p Hr) as (d & Hd & Hg). rewrite Hd. exact Hg.
Qed.

Lemma lmb_get_cover : forall V (ops : lat_ops V) env mm b p,
  wf_lmb ops env (LMBMap mm) -> in_range env b p ->
  exists x, lmb_get ops env mm b p = Some x.
Proof.
  intros V ops env mm b p Hwf Hr.
  destruct (am_find b mm) as [bo |] eqn:E.
  - rewrite (lmb_get_bound _ _ _ _ _ _ _ E). eapply wf_bound_get; [| exact Hr].
    exact (proj2 Hwf _ _ E).
  - rewrite (lmb_get_unbound _ _ _ _ _ _ E Hr). eexists. reflexivity.
Qed.

(** Canonical binding: offsetmaps equal to the default one are not stored
    (the override of [LBase.add] in [lmap_bitwise.ml]). *)
Definition bo_canon {V : Type} (ops : lat_ops V) (bo : bit_offsetmap V)
  : option (bit_offsetmap V) :=
  if bo_is_default ops bo then None else Some bo.

Lemma bo_canon_some : forall V (ops : lat_ops V) bo bo',
  bo_canon ops bo = Some bo' -> bo' = bo.
Proof.
  intros V ops bo bo' H. unfold bo_canon in H.
  destruct (bo_is_default ops bo); [discriminate | inversion H; reflexivity].
Qed.

Lemma lmb_get_canon : forall V (ops : lat_ops V) vle env mm b bo p,
  lat_laws ops vle -> wf_bound env b bo -> in_range env b p ->
  am_find b mm = bo_canon ops bo -> lmb_get ops env mm b p = bo_get p bo.
Proof.
  intros V ops vle env mm b bo p HL Hwf Hr H.
  unfold bo_canon in H. destruct (bo_is_default ops bo) eqn:Ed.
  - rewrite (lmb_get_unbound _ _ _ _ _ _ H Hr).
    destruct (wf_bound_get _ _ _ _ _ Hwf Hr) as (x & Hx). rewrite Hx.
    rewrite (bo_is_default_get _ _ _ _ _ _ HL Ed Hx). reflexivity.
  - apply lmb_get_bound. exact H.
Qed.

(** ------------------------------------------------------------------------- *)
(** Constants and tests                                                       *)
(** ------------------------------------------------------------------------- *)

Definition lmb_bottom {V : Type} : lmap_bitwise V := LMBBottom.
Definition lmb_top {V : Type} : lmap_bitwise V := LMBTop.
Definition lmb_empty {V : Type} : lmap_bitwise V := LMBMap [].

Definition lmb_is_bottom {V : Type} (m : lmap_bitwise V) : bool :=
  match m with LMBBottom => true | _ => false end.

Definition lmb_is_empty {V : Type} (m : lmap_bitwise V) : bool :=
  match m with LMBMap [] => true | _ => false end.

Theorem lmb_bottom_wf : forall V (ops : lat_ops V) env, wf_lmb ops env lmb_bottom.
Proof. intros. exact I. Qed.

Theorem lmb_top_wf : forall V (ops : lat_ops V) env, wf_lmb ops env lmb_top.
Proof. intros. exact I. Qed.

Theorem lmb_empty_wf : forall V (ops : lat_ops V) env, wf_lmb ops env lmb_empty.
Proof. intros. split; [exact I | intros b bo H; discriminate]. Qed.

Theorem gamma_lmb_bottom : forall V (ops : lat_ops V) vle env f,
  ~ gamma_lmb ops vle env lmb_bottom f.
Proof. intros V ops vle env f H. exact H. Qed.

Theorem gamma_lmb_top : forall V (ops : lat_ops V) vle env f,
  gamma_lmb ops vle env lmb_top f.
Proof. intros. exact I. Qed.

Theorem gamma_lmb_empty : forall V (ops : lat_ops V) vle env f,
  gamma_lmb ops vle env lmb_empty f <->
  (forall b p, 0 <= b -> in_range env b p -> vle (f b p) (lo_default ops)).
Proof.
  intros V ops vle env f. simpl. split.
  - intros H b p Hb Hr. destruct (H b p Hb Hr) as (x & Hx & Hle).
    rewrite (lmb_get_unbound _ _ _ [] _ _ eq_refl Hr) in Hx. inversion Hx; subst. exact Hle.
  - intros H b p Hb Hr. exists (lo_default ops). split; [| apply H; assumption].
    apply lmb_get_unbound; [reflexivity | exact Hr].
Qed.

Theorem lmb_is_bottom_spec : forall V (m : lmap_bitwise V),
  lmb_is_bottom m = true <-> m = lmb_bottom.
Proof.
  intros V [| | mm]; simpl; split; intros H; try reflexivity; try discriminate.
Qed.

Theorem lmb_is_empty_spec : forall V (m : lmap_bitwise V),
  lmb_is_empty m = true <-> m = lmb_empty.
Proof.
  intros V [| | [| x r]]; simpl; split; intros H; try reflexivity; try discriminate.
Qed.

(** ------------------------------------------------------------------------- *)
(** Zones: decidable membership                                               *)
(** ------------------------------------------------------------------------- *)

Definition zm_memb (zm : list (base_id * int_intervals)) (b : base_id) (p : Z) : bool :=
  match am_find b zm with
  | Some s => itvs_memb s p
  | None => false
  end.

Definition zone_memb (z : zone) (b : base_id) (p : Z) : bool :=
  match z with
  | ZTop bs _ => bs_memb b bs
  | ZMap zm => zm_memb zm b p
  end.

Theorem zone_memb_spec : forall z b p, zone_memb z b p = true <-> gamma_zone z b p.
Proof.
  intros [bs org | zm] b p; simpl.
  - apply bs_memb_spec.
  - unfold zm_memb. destruct (am_find b zm) as [s |].
    + rewrite itvs_memb_spec. split.
      * intros H. exists s. split; [reflexivity | exact H].
      * intros (s' & Hs & H). inversion Hs; subst. exact H.
    + split; [discriminate | intros (s' & Hs & _); discriminate].
Qed.

(** Zone as a sorted map of interval sets ([None]: every base). *)
Definition zone_zm (z : zone) : option (list (base_id * int_intervals)) :=
  match z with
  | ZTop CvalTypes.BSTop _ => None
  | ZTop (CvalTypes.BSFin l) _ => Some (map (fun b => (b, IItvTop)) l)
  | ZMap zm => Some zm
  end.

Lemma map_fst_top : forall l : list Z, map fst (map (fun b => (b, IItvTop)) l) = l.
Proof. intros l. induction l as [| x r IH]; simpl; [reflexivity | rewrite IH; reflexivity]. Qed.

Lemma am_find_lin_top : forall l b,
  am_find_lin b (map (fun b => (b, IItvTop)) l) =
  if existsb (Z.eqb b) l then Some IItvTop else None.
Proof.
  intros l b. induction l as [| x r IH]; simpl; [reflexivity |].
  rewrite (Z.eqb_sym b x). destruct (Z.eqb x b); simpl; [reflexivity | exact IH].
Qed.

Lemma zone_zm_spec : forall z zm,
  wf_zone z -> zone_zm z = Some zm ->
  sorted_keys zm /\ forall b p, zm_memb zm b p = zone_memb z b p.
Proof.
  intros [[| l] org | zm0] zm Hwf H; simpl in H; try discriminate; inversion H; subst zm.
  - simpl in Hwf. destruct Hwf as [Hs _].
    assert (Hsk : sorted_keys (map (fun b => (b, IItvTop)) l)).
    { unfold sorted_keys. rewrite map_fst_top. exact Hs. }
    split; [exact Hsk |]. intros b p. unfold zm_memb. simpl.
    rewrite (am_find_lin_eq _ _ _ Hsk), am_find_lin_top.
    destruct (existsb (Z.eqb b) l); reflexivity.
  - split; [exact (proj1 Hwf) | reflexivity].
Qed.

(** ------------------------------------------------------------------------- *)
(** [lmb_add_binding]                                                         *)
(** ------------------------------------------------------------------------- *)

(** Pointwise update of every base of the zone map ([add_base_offset]
    folded over the zone).  Bases of the zone that are not bound start from
    their default offsetmap; invalid bases are skipped. *)
Definition lmb_add_zm {V : Type} (ops : lat_ops V) (env : model_env) (exact : bool)
  (zm : list (base_id * int_intervals)) (v : V) (mm : list (base_id * bit_offsetmap V))
  : list (base_id * bit_offsetmap V) :=
  am_merge (fun _ bo s => bo_canon ops (bo_add_iset ops exact s v bo))
    (fun _ bo => Some bo)
    (fun b s => match lmb_default_bo ops env b with
                | Some d => bo_canon ops (bo_add_iset ops exact s v d)
                | None => None
                end)
    mm zm.

(** [Lmap_bitwise.add_binding ~exact m z v].  Unlike Frama-C, a bottom state
    stays bottom even for a [Top] zone. *)
Definition lmb_add_binding {V : Type} (ops : lat_ops V) (env : model_env) (exact : bool)
  (m : lmap_bitwise V) (z : zone) (v : V) : lmap_bitwise V :=
  match m with
  | LMBBottom => LMBBottom
  | LMBTop => LMBTop
  | LMBMap mm =>
      match zone_zm z with
      | None => LMBTop
      | Some zm => LMBMap (lmb_add_zm ops env exact zm v mm)
      end
  end.

Lemma am_find_add_zm : forall V (ops : lat_ops V) env exact zm v mm b,
  sorted_keys mm -> sorted_keys zm ->
  am_find b (lmb_add_zm ops env exact zm v mm) =
  match am_find b zm with
  | None => am_find b mm
  | Some s =>
      match lmb_find_bo ops env b mm with
      | Some bo => bo_canon ops (bo_add_iset ops exact s v bo)
      | None => None
      end
  end.
Proof.
  intros V ops env exact zm v mm b Hs1 Hs2. unfold lmb_add_zm.
  rewrite am_find_merge by assumption. unfold merge_opt, lmb_find_bo.
  destruct (am_find b mm), (am_find b zm); reflexivity.
Qed.

Lemma lmb_add_zm_wf : forall V (ops : lat_ops V) env exact zm v mm,
  wf_lmb ops env (LMBMap mm) -> sorted_keys zm ->
  wf_lmb ops env (LMBMap (lmb_add_zm ops env exact zm v mm)).
Proof.
  intros V ops env exact zm v mm Hwf Hz. pose proof Hwf as [Hs Hb]. split.
  - apply am_merge_sorted; assumption.
  - intros b bo H. rewrite am_find_add_zm in H by assumption.
    destruct (am_find b zm) as [s |]; [| exact (Hb _ _ H)].
    destruct (lmb_find_bo ops env b mm) as [bo0 |] eqn:E; [| discriminate].
    apply bo_canon_some in H. subst bo.
    destruct (lmb_find_bo_wf _ _ _ _ _ _ Hwf E) as (sz & Hsz & Hw).
    exists sz. split; [exact Hsz | apply bo_add_iset_wf; exact Hw].
Qed.

Lemma lmb_get_add_zm : forall V (ops : lat_ops V) vle env exact zm v mm b p w,
  lat_laws ops vle -> wf_lmb ops env (LMBMap mm) -> sorted_keys zm -> in_range env b p ->
  lmb_get ops env mm b p = Some w ->
  exists y, lmb_get ops env (lmb_add_zm ops env exact zm v mm) b p = Some y /\
    (zm_memb zm b p = true -> vle v y) /\
    (zm_memb zm b p = false -> y = w) /\
    (exact = false -> vle w y).
Proof.
  intros V ops vle env exact zm v mm b p w HL Hwf Hz Hr Hw.
  pose proof (am_find_add_zm V ops env exact zm v mm b (proj1 Hwf) Hz) as Hf.
  unfold zm_memb. destruct (am_find b zm) as [s |] eqn:Ez.
  - unfold lmb_get in Hw. destruct (lmb_find_bo ops env b mm) as [bo |] eqn:Eb; [| discriminate].
    destruct (lmb_find_bo_wf _ _ _ _ _ _ Hwf Eb) as (sz & Hsz & Hwb).
    assert (Hwb' : wf_bound env b (bo_add_iset ops exact s v bo)).
    { exists sz. split; [exact Hsz | apply bo_add_iset_wf; exact Hwb]. }
    rewrite (lmb_get_canon _ _ _ _ _ _ _ _ HL Hwb' Hr Hf).
    apply bo_get_add_iset; assumption.
  - exists w. split.
    + unfold lmb_get, lmb_find_bo in *. rewrite Hf. exact Hw.
    + split; [discriminate |]. split; [reflexivity | intros _; apply (ll_refl _ _ HL)].
Qed.

Theorem lmb_add_binding_wf : forall V (ops : lat_ops V) env exact m z v,
  wf_lmb ops env m -> wf_zone z -> wf_lmb ops env (lmb_add_binding ops env exact m z v).
Proof.
  intros V ops env exact [| | mm] z v Hwf Hz; simpl; try exact I.
  destruct (zone_zm z) as [zm |] eqn:E; [| exact I].
  destruct (zone_zm_spec z zm Hz E) as [Hs _].
  apply lmb_add_zm_wf; assumption.
Qed.

(** Weak update: every bit either keeps (an approximation of) its old
    value, or lies in the zone and receives (an approximation of) [v]. *)
Theorem lmb_add_binding_weak_sound : forall V (ops : lat_ops V) vle env m z v f f',
  lat_laws ops vle -> wf_lmb ops env m -> wf_zone z ->
  gamma_lmb ops vle env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     vle (f' b p) (f b p) \/ (gamma_zone z b p /\ vle (f' b p) v)) ->
  gamma_lmb ops vle env (lmb_add_binding ops env false m z v) f'.
Proof.
  intros V ops vle env [| | mm] z v f f' HL Hwf Hz Hg Hf; simpl in *; try exact I; try contradiction.
  destruct (zone_zm z) as [zm |] eqn:E; [| exact I].
  destruct (zone_zm_spec z zm Hz E) as [Hs Hm]. simpl.
  intros b p Hb Hr. destruct (Hg b p Hb Hr) as (w & Hw & Hfw).
  destruct (lmb_get_add_zm _ _ _ _ false _ v _ _ _ _ HL Hwf Hs Hr Hw) as (y & Hy & H1 & H2 & H3).
  exists y. split; [exact Hy |].
  destruct (Hf b p Hb Hr) as [Hle | [Hin Hle]].
  - apply (ll_trans _ _ HL _ _ _ Hle). apply (ll_trans _ _ HL _ _ _ Hfw). apply H3. reflexivity.
  - apply (ll_trans _ _ HL _ _ _ Hle). apply H1. rewrite Hm. apply zone_memb_spec. exact Hin.
Qed.

(** Exact update: bits of the zone hold (an approximation of) [v], the
    other bits keep their old value. *)
Theorem lmb_add_binding_exact_sound : forall V (ops : lat_ops V) vle env m z v f f',
  lat_laws ops vle -> wf_lmb ops env m -> wf_zone z ->
  gamma_lmb ops vle env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     if zone_memb z b p then vle (f' b p) v else vle (f' b p) (f b p)) ->
  gamma_lmb ops vle env (lmb_add_binding ops env true m z v) f'.
Proof.
  intros V ops vle env [| | mm] z v f f' HL Hwf Hz Hg Hf; simpl in *; try exact I; try contradiction.
  destruct (zone_zm z) as [zm |] eqn:E; [| exact I].
  destruct (zone_zm_spec z zm Hz E) as [Hs Hm]. simpl.
  intros b p Hb Hr. destruct (Hg b p Hb Hr) as (w & Hw & Hfw).
  destruct (lmb_get_add_zm _ _ _ _ true _ v _ _ _ _ HL Hwf Hs Hr Hw) as (y & Hy & H1 & H2 & H3).
  exists y. split; [exact Hy |].
  specialize (Hf b p Hb Hr). rewrite <- Hm in Hf.
  destruct (zm_memb zm b p) eqn:Em.
  - apply (ll_trans _ _ HL _ _ _ Hf). apply H1. reflexivity.
  - rewrite (H2 eq_refl). apply (ll_trans _ _ HL _ _ _ Hf Hfw).
Qed.

(** ------------------------------------------------------------------------- *)
(** [lmb_find]                                                                *)
(** ------------------------------------------------------------------------- *)

Fixpoint lmb_find_zm {V : Type} (ops : lat_ops V) (env : model_env)
  (mm : list (base_id * bit_offsetmap V)) (zm : list (base_id * int_intervals)) : option V :=
  match zm with
  | [] => None
  | (b, s) :: r =>
      opt_join ops
        (match lmb_find_bo ops env b mm with
         | Some bo => bo_find_iset ops s bo
         | None => None
         end)
        (lmb_find_zm ops env mm r)
  end.

(** [Lmap_bitwise.find m z]; [None] is Frama-C [`Bottom].  Unlike Frama-C,
    a bottom state yields [None] even for a [Top] zone. *)
Definition lmb_find {V : Type} (ops : lat_ops V) (env : model_env) (m : lmap_bitwise V)
  (z : zone) : option V :=
  match m with
  | LMBBottom => None
  | LMBTop => Some (lo_top ops)
  | LMBMap mm =>
      match z with
      | ZTop _ _ => Some (lo_top ops)
      | ZMap zm => lmb_find_zm ops env mm zm
      end
  end.

Lemma lmb_find_zm_In : forall V (ops : lat_ops V) vle env mm zm b s bo y0,
  lat_laws ops vle -> In (b, s) zm -> lmb_find_bo ops env b mm = Some bo ->
  bo_find_iset ops s bo = Some y0 ->
  exists y, lmb_find_zm ops env mm zm = Some y /\ vle y0 y.
Proof.
  intros V ops vle env mm zm b s bo y0 HL. induction zm as [| [b' s'] r IH]; intros Hin Hb Hy;
    simpl in *; [contradiction |].
  destruct Hin as [E | Hin].
  - inversion E; subst b' s'. rewrite Hb. apply (opt_join_l _ _ _ _ _ _ HL Hy).
  - destruct (IH Hin Hb Hy) as (y & Hy' & Hle).
    destruct (opt_join_r _ _ _ (match lmb_find_bo ops env b' mm with
                                 | Some bo => bo_find_iset ops s' bo
                                 | None => None end) _ _ HL Hy') as (z & Hz & Hle2).
    exists z. split; [exact Hz | apply (ll_trans _ _ HL _ _ _ Hle Hle2)].
Qed.

Theorem lmb_find_sound : forall V (ops : lat_ops V) vle env m z f b p,
  lat_laws ops vle -> gamma_lmb ops vle env m f -> gamma_zone z b p ->
  0 <= b -> in_range env b p ->
  exists x, lmb_find ops env m z = Some x /\ vle (f b p) x.
Proof.
  intros V ops vle env [| | mm] z f b p HL Hg Hz Hb Hr; simpl in *.
  - contradiction.
  - exists (lo_top ops). split; [reflexivity | apply (ll_top _ _ HL)].
  - destruct z as [bs org | zm].
    + exists (lo_top ops). split; [reflexivity | apply (ll_top _ _ HL)].
    + destruct Hz as (s & Hs & Hp). apply am_find_some_In in Hs.
      destruct (Hg b p Hb Hr) as (w & Hw & Hfw).
      unfold lmb_get in Hw. destruct (lmb_find_bo ops env b mm) as [bo |] eqn:Eb; [| discriminate].
      destruct (bo_find_iset_sound _ _ _ _ _ _ _ HL Hp Hw) as (y0 & Hy0 & Hwy0).
      destruct (lmb_find_zm_In _ _ _ _ _ _ _ _ _ _ HL Hs Eb Hy0) as (y & Hy & Hle).
      exists y. split; [exact Hy |].
      apply (ll_trans _ _ HL _ _ _ Hfw). apply (ll_trans _ _ HL _ _ _ Hwy0 Hle).
Qed.

Theorem lmb_find_top_state : forall V (ops : lat_ops V) env z,
  lmb_find ops env lmb_top z = Some (lo_top ops).
Proof. reflexivity. Qed.

Theorem lmb_find_top_zone : forall V (ops : lat_ops V) env m bs org,
  m <> lmb_bottom -> lmb_find ops env m (ZTop bs org) = Some (lo_top ops).
Proof.
  intros V ops env [| | mm] bs org H; simpl; try reflexivity. exfalso. apply H. reflexivity.
Qed.

Theorem lmb_find_bottom : forall V (ops : lat_ops V) env z,
  lmb_find ops env lmb_bottom z = None.
Proof. reflexivity. Qed.

(** ------------------------------------------------------------------------- *)
(** [lmb_join]                                                                *)
(** ------------------------------------------------------------------------- *)

(** A base bound on one side only: with [default_is_bottom] the binding is
    kept; otherwise it is joined with the default offsetmap. *)
Definition lmb_join_one {V : Type} (ops : lat_ops V) (env : model_env) (b : base_id)
  (bo : bit_offsetmap V) : bit_offsetmap V :=
  if lo_default_is_bottom ops then bo
  else match lmb_default_bo ops env b with
       | Some d => bo_join ops bo d
       | None => bo
       end.

Definition lmb_join_map {V : Type} (ops : lat_ops V) (env : model_env)
  (mm1 mm2 : list (base_id * bit_offsetmap V)) : list (base_id * bit_offsetmap V) :=
  am_merge (fun _ x y => Some (bo_join ops x y))
    (fun b x => Some (lmb_join_one ops env b x))
    (fun b y => Some (lmb_join_one ops env b y))
    mm1 mm2.

(** [Lmap_bitwise.join]. *)
Definition lmb_join {V : Type} (ops : lat_ops V) (env : model_env)
  (m1 m2 : lmap_bitwise V) : lmap_bitwise V :=
  match m1, m2 with
  | LMBTop, _ => LMBTop
  | _, LMBTop => LMBTop
  | LMBBottom, m => m
  | m, LMBBottom => m
  | LMBMap mm1, LMBMap mm2 => LMBMap (lmb_join_map ops env mm1 mm2)
  end.

Lemma lmb_join_one_wf : forall V (ops : lat_ops V) env b bo,
  wf_bound env b bo -> wf_bound env b (lmb_join_one ops env b bo).
Proof.
  intros V ops env b bo (sz & Hsz & Hw). unfold lmb_join_one.
  destruct (lo_default_is_bottom ops); [exists sz; split; assumption |].
  destruct (lmb_default_bo ops env b); [| exists sz; split; assumption].
  exists sz. split; [exact Hsz | apply bo_join_wf; exact Hw].
Qed.

Theorem lmb_join_wf : forall V (ops : lat_ops V) env m1 m2,
  wf_lmb ops env m1 -> wf_lmb ops env m2 -> wf_lmb ops env (lmb_join ops env m1 m2).
Proof.
  intros V ops env [| | mm1] [| | mm2] H1 H2; simpl; try exact I; try assumption.
  destruct H1 as [Hs1 Hb1], H2 as [Hs2 Hb2]. split.
  - apply am_merge_sorted; assumption.
  - intros b bo H. unfold lmb_join_map in H. rewrite am_find_merge in H by assumption.
    unfold merge_opt in H.
    destruct (am_find b mm1) as [x |] eqn:E1, (am_find b mm2) as [y |] eqn:E2;
      try discriminate; inversion H; subst bo.
    + destruct (Hb1 _ _ E1) as (sz & Hsz & Hw).
      exists sz. split; [exact Hsz | apply bo_join_wf; exact Hw].
    + apply lmb_join_one_wf. exact (Hb1 _ _ E1).
    + apply lmb_join_one_wf. exact (Hb2 _ _ E2).
Qed.

Lemma lmb_join_one_get : forall V (ops : lat_ops V) vle env b bo p w,
  lat_laws ops vle -> in_range env b p -> bo_get p bo = Some w ->
  exists y, bo_get p (lmb_join_one ops env b bo) = Some y /\
    vle w y /\ vle (lo_default ops) y.
Proof.
  intros V ops vle env b bo p w HL Hr Hw. unfold lmb_join_one.
  destruct (lo_default_is_bottom ops) eqn:Edb.
  - exists w. split; [exact Hw |]. split; [apply (ll_refl _ _ HL) |].
    apply (ll_default_bottom _ _ HL Edb).
  - destruct (lmb_default_in_range V ops env b p Hr) as (d & Hd & Hgd). rewrite Hd.
    destruct (lmb_default_wf _ _ _ _ _ Hd) as (sz & _ & Hwd).
    rewrite (bo_get_join _ _ _ _ _ _ _ _ Hwd Hw Hgd).
    eexists. split; [reflexivity |]. split; [apply (ll_join_l _ _ HL) | apply (ll_join_r _ _ HL)].
Qed.

Lemma lmb_get_join_map : forall V (ops : lat_ops V) vle env mm1 mm2 b p,
  lat_laws ops vle -> wf_lmb ops env (LMBMap mm1) -> wf_lmb ops env (LMBMap mm2) ->
  in_range env b p ->
  exists w1 w2 y,
    lmb_get ops env mm1 b p = Some w1 /\ lmb_get ops env mm2 b p = Some w2 /\
    lmb_get ops env (lmb_join_map ops env mm1 mm2) b p = Some y /\ vle w1 y /\ vle w2 y.
Proof.
  intros V ops vle env mm1 mm2 b p HL Hw1 Hw2 Hr.
  pose proof Hw1 as [Hs1 Hb1]. pose proof Hw2 as [Hs2 Hb2].
  assert (Hf : am_find b (lmb_join_map ops env mm1 mm2) =
               merge_opt (fun _ x y => Some (bo_join ops x y))
                 (fun b x => Some (lmb_join_one ops env b x))
                 (fun b y => Some (lmb_join_one ops env b y)) b
                 (am_find b mm1) (am_find b mm2))
    by (apply am_find_merge; assumption).
  unfold merge_opt in Hf.
  destruct (am_find b mm1) as [x |] eqn:E1, (am_find b mm2) as [y |] eqn:E2.
  - destruct (wf_bound_get _ _ _ _ _ (Hb1 _ _ E1) Hr) as (w1 & Hx).
    destruct (wf_bound_get _ _ _ _ _ (Hb2 _ _ E2) Hr) as (w2 & Hy).
    destruct (Hb2 _ _ E2) as (sz & _ & Hwy).
    exists w1, w2, (lo_join ops w1 w2).
    rewrite (lmb_get_bound _ _ _ _ _ _ _ E1), (lmb_get_bound _ _ _ _ _ _ _ E2),
      (lmb_get_bound _ _ _ _ _ _ _ Hf).
    rewrite (bo_get_join _ _ _ _ _ _ _ _ Hwy Hx Hy).
    repeat split; try assumption; [apply (ll_join_l _ _ HL) | apply (ll_join_r _ _ HL)].
  - destruct (wf_bound_get _ _ _ _ _ (Hb1 _ _ E1) Hr) as (w1 & Hx).
    destruct (lmb_join_one_get _ _ _ _ _ _ _ _ HL Hr Hx) as (y0 & Hy0 & H1 & H2).
    exists w1, (lo_default ops), y0.
    rewrite (lmb_get_bound _ _ _ _ _ _ _ E1), (lmb_get_unbound _ _ _ _ _ _ E2 Hr),
      (lmb_get_bound _ _ _ _ _ _ _ Hf).
    repeat split; assumption.
  - destruct (wf_bound_get _ _ _ _ _ (Hb2 _ _ E2) Hr) as (w2 & Hy).
    destruct (lmb_join_one_get _ _ _ _ _ _ _ _ HL Hr Hy) as (y0 & Hy0 & H1 & H2).
    exists (lo_default ops), w2, y0.
    rewrite (lmb_get_unbound _ _ _ _ _ _ E1 Hr), (lmb_get_bound _ _ _ _ _ _ _ E2),
      (lmb_get_bound _ _ _ _ _ _ _ Hf).
    repeat split; assumption.
  - exists (lo_default ops), (lo_default ops), (lo_default ops).
    rewrite (lmb_get_unbound _ _ _ _ _ _ E1 Hr), (lmb_get_unbound _ _ _ _ _ _ E2 Hr),
      (lmb_get_unbound _ _ _ _ _ _ Hf Hr).
    repeat split; apply (ll_refl _ _ HL).
Qed.

Theorem lmb_join_sound_l : forall V (ops : lat_ops V) vle env m1 m2 f,
  lat_laws ops vle -> wf_lmb ops env m1 -> wf_lmb ops env m2 ->
  gamma_lmb ops vle env m1 f -> gamma_lmb ops vle env (lmb_join ops env m1 m2) f.
Proof.
  intros V ops vle env [| | mm1] [| | mm2] f HL H1 H2 Hg; simpl in *; try exact I;
    try contradiction; try exact Hg.
  intros b p Hb Hr. destruct (Hg b p Hb Hr) as (w & Hw & Hfw).
  destruct (lmb_get_join_map _ _ _ _ _ _ _ _ HL H1 H2 Hr) as (w1 & w2 & y & E1 & E2 & Ey & L1 & L2).
  rewrite Hw in E1. inversion E1; subst w1.
  exists y. split; [exact Ey | apply (ll_trans _ _ HL _ _ _ Hfw L1)].
Qed.

Theorem lmb_join_sound_r : forall V (ops : lat_ops V) vle env m1 m2 f,
  lat_laws ops vle -> wf_lmb ops env m1 -> wf_lmb ops env m2 ->
  gamma_lmb ops vle env m2 f -> gamma_lmb ops vle env (lmb_join ops env m1 m2) f.
Proof.
  intros V ops vle env [| | mm1] [| | mm2] f HL H1 H2 Hg; simpl in *; try exact I;
    try contradiction; try exact Hg.
  intros b p Hb Hr. destruct (Hg b p Hb Hr) as (w & Hw & Hfw).
  destruct (lmb_get_join_map _ _ _ _ _ _ _ _ HL H1 H2 Hr) as (w1 & w2 & y & E1 & E2 & Ey & L1 & L2).
  rewrite Hw in E2. inversion E2; subst w2.
  exists y. split; [exact Ey | apply (ll_trans _ _ HL _ _ _ Hfw L2)].
Qed.

(** ------------------------------------------------------------------------- *)
(** [lmb_is_included]                                                         *)
(** ------------------------------------------------------------------------- *)

Definition lmb_incl_left {V : Type} (ops : lat_ops V) (env : model_env) (b : base_id)
  (bo : bit_offsetmap V) : bool :=
  match lmb_default_bo ops env b with
  | Some d => bo_is_included ops bo d
  | None => true
  end.

Definition lmb_incl_right {V : Type} (ops : lat_ops V) (env : model_env) (b : base_id)
  (bo : bit_offsetmap V) : bool :=
  match lmb_default_bo ops env b with
  | Some d => bo_is_included ops d bo
  | None => true
  end.

Definition lmb_is_included_map {V : Type} (ops : lat_ops V) (env : model_env)
  (mm1 mm2 : list (base_id * bit_offsetmap V)) : bool :=
  am_forall2 (fun _ x y => bo_is_included ops x y)
    (lmb_incl_left ops env) (lmb_incl_right ops env) mm1 mm2.

Definition am_is_nil {A : Type} (m : list (Z * A)) : bool :=
  match m with [] => true | _ => false end.

(** [Lmap_bitwise.is_included].  The fast path "left map empty => included"
    ([LBase.decide_fast_inclusion]) is only taken when the default is
    bottom: otherwise it is unsound. *)
Definition lmb_is_included {V : Type} (ops : lat_ops V) (env : model_env)
  (m1 m2 : lmap_bitwise V) : bool :=
  match m1, m2 with
  | _, LMBTop => true
  | LMBTop, _ => false
  | LMBBottom, _ => true
  | _, LMBBottom => false
  | LMBMap mm1, LMBMap mm2 =>
      (lo_default_is_bottom ops && am_is_nil mm1) || lmb_is_included_map ops env mm1 mm2
  end.

Theorem lmb_is_included_sound : forall V (ops : lat_ops V) vle env m1 m2 f,
  lat_laws ops vle -> wf_lmb ops env m1 -> wf_lmb ops env m2 ->
  lmb_is_included ops env m1 m2 = true ->
  gamma_lmb ops vle env m1 f -> gamma_lmb ops vle env m2 f.
Proof.
  intros V ops vle env [| | mm1] [| | mm2] f HL H1 H2 Hi Hg; simpl in *; try exact I;
    try contradiction; try discriminate.
  pose proof H1 as [Hs1 Hb1]. pose proof H2 as [Hs2 Hb2].
  intros b p Hb Hr. destruct (Hg b p Hb Hr) as (w1 & Hw1 & Hfw1).
  apply orb_true_iff in Hi. destruct Hi as [Hi | Hi].
  - apply andb_true_iff in Hi. destruct Hi as [Hdb Hnil].
    destruct mm1; [| discriminate].
    rewrite (lmb_get_unbound _ _ _ [] _ _ eq_refl Hr) in Hw1. inversion Hw1; subst w1.
    destruct (lmb_get_cover V ops env mm2 b p H2 Hr) as (w2 & Hw2).
    exists w2. split; [exact Hw2 |].
    apply (ll_trans _ _ HL _ _ _ Hfw1). apply (ll_default_bottom _ _ HL Hdb).
  - unfold lmb_is_included_map in Hi. rewrite am_forall2_spec in Hi by assumption.
    specialize (Hi b). unfold forall2_prop in Hi.
    destruct (am_find b mm1) as [x |] eqn:E1, (am_find b mm2) as [y |] eqn:E2.
    + rewrite (lmb_get_bound _ _ _ _ _ _ _ E1) in Hw1.
      destruct (wf_bound_get _ _ _ _ _ (Hb2 _ _ E2) Hr) as (w2 & Hy).
      exists w2. rewrite (lmb_get_bound _ _ _ _ _ _ _ E2). split; [exact Hy |].
      apply (ll_trans _ _ HL _ _ _ Hfw1). eapply bo_is_included_sound; eassumption.
    + rewrite (lmb_get_bound _ _ _ _ _ _ _ E1) in Hw1.
      exists (lo_default ops). rewrite (lmb_get_unbound _ _ _ _ _ _ E2 Hr). split; [reflexivity |].
      unfold lmb_incl_left in Hi.
      destruct (lmb_default_in_range V ops env b p Hr) as (d & Hd & Hgd). rewrite Hd in Hi.
      apply (ll_trans _ _ HL _ _ _ Hfw1). eapply bo_is_included_sound; eassumption.
    + rewrite (lmb_get_unbound _ _ _ _ _ _ E1 Hr) in Hw1. inversion Hw1; subst w1.
      destruct (wf_bound_get _ _ _ _ _ (Hb2 _ _ E2) Hr) as (w2 & Hy).
      exists w2. rewrite (lmb_get_bound _ _ _ _ _ _ _ E2). split; [exact Hy |].
      unfold lmb_incl_right in Hi.
      destruct (lmb_default_in_range V ops env b p Hr) as (d & Hd & Hgd). rewrite Hd in Hi.
      apply (ll_trans _ _ HL _ _ _ Hfw1). eapply bo_is_included_sound; eassumption.
    + exists w1. split; [| exact Hfw1].
      rewrite (lmb_get_unbound _ _ _ _ _ _ E2 Hr).
      rewrite (lmb_get_unbound _ _ _ _ _ _ E1 Hr) in Hw1. exact Hw1.
Qed.

(** Reflexivity, under reflexivity of the value test (not part of
    [lat_laws]). *)
Theorem lmb_is_included_refl : forall V (ops : lat_ops V) env m,
  (forall x, lo_is_included ops x x = true) -> wf_lmb ops env m ->
  lmb_is_included ops env m m = true.
Proof.
  intros V ops env [| | mm] Hrefl Hwf; simpl; try reflexivity.
  destruct Hwf as [Hs Hb]. apply orb_true_iff. right.
  unfold lmb_is_included_map. apply am_forall2_spec; [exact Hs | exact Hs |].
  intros k. unfold forall2_prop. destruct (am_find k mm) as [bo |] eqn:E; [| exact I].
  destruct (Hb _ _ E) as (sz & _ & Hw). eapply bo_is_included_refl; eassumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** [lmb_add_base], [lmb_remove_base], [lmb_filter_base], [lmb_map]           *)
(** ------------------------------------------------------------------------- *)

(** [Lmap_bitwise.add_base b offsm m] (binding stored as given). *)
Definition lmb_add_base {V : Type} (b : base_id) (bo : bit_offsetmap V) (m : lmap_bitwise V)
  : lmap_bitwise V :=
  match m with
  | LMBMap mm => LMBMap (am_add b bo mm)
  | LMBBottom | LMBTop => m
  end.

Definition lmb_remove_base {V : Type} (b : base_id) (m : lmap_bitwise V) : lmap_bitwise V :=
  match m with
  | LMBMap mm => LMBMap (am_remove b mm)
  | LMBBottom | LMBTop => m
  end.

Definition lmb_filter_base {V : Type} (fb : base_id -> bool) (m : lmap_bitwise V)
  : lmap_bitwise V :=
  match m with
  | LMBMap mm => LMBMap (am_filter (fun k _ => fb k) mm)
  | LMBBottom | LMBTop => m
  end.

(** [Lmap_bitwise.map g]: only bound offsetmaps are mapped; unbound bases
    keep the default value. *)
Definition lmb_map {V : Type} (g : V -> V) (m : lmap_bitwise V) : lmap_bitwise V :=
  match m with
  | LMBMap mm => LMBMap (am_map (fun _ bo => bo_map g bo) mm)
  | LMBBottom | LMBTop => m
  end.

Theorem lmb_add_base_wf : forall V (ops : lat_ops V) env b bo m,
  wf_lmb ops env m -> wf_bound env b bo -> wf_lmb ops env (lmb_add_base b bo m).
Proof.
  intros V ops env b bo [| | mm] Hwf Hbo; simpl; try exact I.
  destruct Hwf as [Hs Hb]. split; [apply am_add_sorted; exact Hs |].
  intros k bo' H. rewrite am_find_add in H by exact Hs.
  destruct (Z.eqb_spec b k) as [E | E]; [inversion H; subst; exact Hbo | exact (Hb _ _ H)].
Qed.

Theorem lmb_add_base_sound : forall V (ops : lat_ops V) vle env b bo m f f',
  lat_laws ops vle -> wf_lmb ops env m -> gamma_lmb ops vle env m f ->
  (forall p, in_range env b p -> exists x, bo_get p bo = Some x /\ vle (f' b p) x) ->
  (forall b' p, b' <> b -> 0 <= b' -> in_range env b' p -> vle (f' b' p) (f b' p)) ->
  gamma_lmb ops vle env (lmb_add_base b bo m) f'.
Proof.
  intros V ops vle env b bo [| | mm] f f' HL Hwf Hg Hnew Hold; simpl in *; try exact I;
    try contradiction.
  intros k p Hk Hr. unfold lmb_get, lmb_find_bo.
  rewrite am_find_add by exact (proj1 Hwf).
  destruct (Z.eqb_spec b k) as [E | E].
  - subst k. apply Hnew. exact Hr.
  - destruct (Hg k p Hk Hr) as (w & Hw & Hfw). exists w.
    unfold lmb_get, lmb_find_bo in Hw. split; [exact Hw |].
    apply (ll_trans _ _ HL _ _ _ (Hold k p (not_eq_sym E) Hk Hr) Hfw).
Qed.

Theorem lmb_remove_base_wf : forall V (ops : lat_ops V) env b m,
  wf_lmb ops env m -> wf_lmb ops env (lmb_remove_base b m).
Proof.
  intros V ops env b [| | mm] Hwf; simpl; try exact I.
  destruct Hwf as [Hs Hb]. split; [apply am_remove_sorted; exact Hs |].
  intros k bo' H. rewrite am_find_remove in H by exact Hs.
  destruct (Z.eqb b k); [discriminate | exact (Hb _ _ H)].
Qed.

Theorem lmb_remove_base_sound : forall V (ops : lat_ops V) vle env b m f f',
  lat_laws ops vle -> wf_lmb ops env m -> gamma_lmb ops vle env m f ->
  (forall p, in_range env b p -> vle (f' b p) (lo_default ops)) ->
  (forall b' p, b' <> b -> 0 <= b' -> in_range env b' p -> vle (f' b' p) (f b' p)) ->
  gamma_lmb ops vle env (lmb_remove_base b m) f'.
Proof.
  intros V ops vle env b [| | mm] f f' HL Hwf Hg Hnew Hold; simpl in *; try exact I;
    try contradiction.
  intros k p Hk Hr.
  destruct (Z.eqb_spec b k) as [E | E].
  - subst k. exists (lo_default ops). split; [| apply Hnew; exact Hr].
    apply lmb_get_unbound; [| exact Hr].
    rewrite am_find_remove by exact (proj1 Hwf). rewrite Z.eqb_refl. reflexivity.
  - destruct (Hg k p Hk Hr) as (w & Hw & Hfw). exists w. split.
    + unfold lmb_get, lmb_find_bo in *. rewrite am_find_remove by exact (proj1 Hwf).
      destruct (Z.eqb_spec b k); [contradiction | exact Hw].
    + apply (ll_trans _ _ HL _ _ _ (Hold k p (not_eq_sym E) Hk Hr) Hfw).
Qed.

Theorem lmb_filter_base_wf : forall V (ops : lat_ops V) env fb m,
  wf_lmb ops env m -> wf_lmb ops env (lmb_filter_base fb m).
Proof.
  intros V ops env fb [| | mm] Hwf; simpl; try exact I.
  destruct Hwf as [Hs Hb]. split; [apply am_filter_sorted; exact Hs |].
  intros k bo' H. rewrite am_find_filter in H by exact Hs.
  destruct (am_find k mm) as [bo |] eqn:E; [| discriminate].
  destruct (fb k); [inversion H; subst; exact (Hb _ _ E) | discriminate].
Qed.

Theorem lmb_filter_base_sound : forall V (ops : lat_ops V) vle env (fb : base_id -> bool) m f f',
  lat_laws ops vle -> wf_lmb ops env m -> gamma_lmb ops vle env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     if fb b then vle (f' b p) (f b p) else vle (f' b p) (lo_default ops)) ->
  gamma_lmb ops vle env (lmb_filter_base fb m) f'.
Proof.
  intros V ops vle env fb [| | mm] f f' HL Hwf Hg Hf; simpl in *; try exact I;
    try contradiction.
  intros k p Hk Hr. specialize (Hf k p Hk Hr).
  assert (Hfind : am_find k (am_filter (fun k _ => fb k) mm) =
                  match am_find k mm with
                  | Some v => if fb k then Some v else None
                  | None => None end)
    by (apply am_find_filter; exact (proj1 Hwf)).
  destruct (fb k) eqn:Efb.
  - destruct (Hg k p Hk Hr) as (w & Hw & Hfw). exists w. split.
    + unfold lmb_get, lmb_find_bo in *. rewrite Hfind.
      destruct (am_find k mm); exact Hw.
    + apply (ll_trans _ _ HL _ _ _ Hf Hfw).
  - exists (lo_default ops). split; [| exact Hf].
    apply lmb_get_unbound; [| exact Hr]. rewrite Hfind.
    destruct (am_find k mm); reflexivity.
Qed.

Theorem lmb_map_wf : forall V (ops : lat_ops V) env g m,
  wf_lmb ops env m -> wf_lmb ops env (lmb_map g m).
Proof.
  intros V ops env g [| | mm] Hwf; simpl; try exact I.
  destruct Hwf as [Hs Hb]. split; [apply am_map_sorted; exact Hs |].
  intros k bo' H. rewrite am_find_map in H by exact Hs.
  destruct (am_find k mm) as [bo |] eqn:E; [| discriminate].
  inversion H; subst bo'. destruct (Hb _ _ E) as (sz & Hsz & Hw).
  exists sz. split; [exact Hsz | apply bo_map_wf; exact Hw].
Qed.

(** Soundness for a monotone [g].  Since unbound bases keep the default
    value (as in Frama-C), [g] must not increase the default. *)
Theorem lmb_map_sound : forall V (ops : lat_ops V) vle env g m f,
  lat_laws ops vle -> wf_lmb ops env m ->
  (forall x y, vle x y -> vle (g x) (g y)) ->
  vle (g (lo_default ops)) (lo_default ops) ->
  gamma_lmb ops vle env m f ->
  gamma_lmb ops vle env (lmb_map g m) (fun b p => g (f b p)).
Proof.
  intros V ops vle env g [| | mm] f HL Hwf Hmono Hdef Hg; simpl in *; try exact I;
    try contradiction.
  intros k p Hk Hr. destruct (Hg k p Hk Hr) as (w & Hw & Hfw).
  assert (Hfind : am_find k (am_map (fun _ bo => bo_map g bo) mm) =
                  match am_find k mm with Some bo => Some (bo_map g bo) | None => None end)
    by (apply am_find_map; exact (proj1 Hwf)).
  destruct (am_find k mm) as [bo |] eqn:E.
  - rewrite (lmb_get_bound _ _ _ _ _ _ _ E) in Hw.
    exists (g w). rewrite (lmb_get_bound _ _ _ _ _ _ _ Hfind), bo_get_map, Hw.
    split; [reflexivity | apply Hmono; exact Hfw].
  - rewrite (lmb_get_unbound _ _ _ _ _ _ E Hr) in Hw. inversion Hw; subst w.
    exists (lo_default ops). rewrite (lmb_get_unbound _ _ _ _ _ _ Hfind Hr).
    split; [reflexivity |]. apply (ll_trans _ _ HL _ _ _ (Hmono _ _ Hfw) Hdef).
Qed.

(** Unconditional form (monotone [g] only): bound bases are mapped through
    [g], unbound bases keep the default value. *)
Theorem lmb_map_sound_frame : forall V (ops : lat_ops V) vle env g mm f f',
  lat_laws ops vle -> wf_lmb ops env (LMBMap mm) ->
  (forall x y, vle x y -> vle (g x) (g y)) ->
  gamma_lmb ops vle env (LMBMap mm) f ->
  (forall b p, 0 <= b -> in_range env b p ->
     match am_find b mm with
     | Some _ => vle (f' b p) (g (f b p))
     | None => vle (f' b p) (lo_default ops)
     end) ->
  gamma_lmb ops vle env (lmb_map g (LMBMap mm)) f'.
Proof.
  intros V ops vle env g mm f f' HL Hwf Hmono Hg Hf. simpl in *.
  intros k p Hk Hr. specialize (Hf k p Hk Hr).
  assert (Hfind : am_find k (am_map (fun _ bo => bo_map g bo) mm) =
                  match am_find k mm with Some bo => Some (bo_map g bo) | None => None end)
    by (apply am_find_map; exact (proj1 Hwf)).
  destruct (am_find k mm) as [bo |] eqn:E.
  - destruct (Hg k p Hk Hr) as (w & Hw & Hfw).
    rewrite (lmb_get_bound _ _ _ _ _ _ _ E) in Hw.
    exists (g w). rewrite (lmb_get_bound _ _ _ _ _ _ _ Hfind), bo_get_map, Hw.
    split; [reflexivity | apply (ll_trans _ _ HL _ _ _ Hf (Hmono _ _ Hfw))].
  - exists (lo_default ops). rewrite (lmb_get_unbound _ _ _ _ _ _ Hfind Hr).
    split; [reflexivity | exact Hf].
Qed.

(** ------------------------------------------------------------------------- *)
(** [lmb_add_binding_loc]                                                     *)
(** ------------------------------------------------------------------------- *)

(** Bits [p] possibly written by an access through [loc]: [[o, o + n)] for a
    target [(b, o)] of size [n]; the whole base for a [Top] size. *)
Definition loc_covers (loc : location) (b : base_id) (p : Z) : Prop :=
  match loc_size loc with
  | SValue n => exists o, gamma_loc loc b o /\ o <= p < o + n
  | STop => exists o, gamma_loc loc b o
  end.

(** Does [iv] contain an offset in [a .. c]? *)
Definition ival_meets (iv : ival_in) (a c : Z) : bool :=
  match iv with
  | IBot => false
  | IRange lo hi rem modu =>
      let a' := match lo with Some x => Z.max a x | None => a end in
      let c' := match hi with Some y => Z.min c y | None => c end in
      a' + (rem - a') mod modu <=? c'
  end.

Lemma ival_meets_spec : forall iv a c, wf_ival_in iv ->
  (ival_meets iv a c = true <-> exists o, gamma_ival_in iv o /\ a <= o <= c).
Proof.
  intros [| lo hi rem modu] a c Hwf.
  - simpl. split; [discriminate | intros (o & [] & _)].
  - destruct Hwf as (Hm & Hr & _ & _ & _). unfold ival_meets, gamma_ival_in.
    set (a' := match lo with Some x => Z.max a x | None => a end).
    set (c' := match hi with Some y => Z.min c y | None => c end).
    assert (Ha : forall o, (bound_le lo o /\ a <= o) <-> a' <= o).
    { intros o. unfold a', bound_le. destruct lo as [x |]; [lia |].
      split; [intros [_ H]; exact H | intros H; split; [exact I | exact H]]. }
    assert (Hc : forall o, (bound_ge hi o /\ o <= c) <-> o <= c').
    { intros o. unfold c', bound_ge. destruct hi as [y |]; [lia |].
      split; [intros [_ H]; exact H | intros H; split; [exact I | exact H]]. }
    pose proof (Z.mod_pos_bound (rem - a') modu Hm) as Hx.
    assert (Hmod : (a' + (rem - a') mod modu) mod modu = rem).
    { rewrite Z.add_mod_idemp_r by lia. replace (a' + (rem - a')) with rem by lia.
      apply Z.mod_small. lia. }
    rewrite Z.leb_le. split.
    + intros Hle. exists (a' + (rem - a') mod modu).
      assert (H1 : a' <= a' + (rem - a') mod modu) by lia.
      apply Ha in H1. apply Hc in Hle. destruct H1 as [H1 H1']. destruct Hle as [H2 H2'].
      split; [split; [exact H1 | split; [exact H2 | exact Hmod]] | lia].
    + intros (o & (Hlo & Hhi & Ho) & Hac).
      assert (H1 : a' <= o) by (apply Ha; split; [exact Hlo | lia]).
      assert (H2 : o <= c') by (apply Hc; split; [exact Hhi | lia]).
      assert (Hd : (o - a') mod modu = (rem - a') mod modu).
      { pose proof (Z.div_mod o modu ltac:(lia)) as Hdm. rewrite Ho in Hdm.
        replace (o - a') with ((rem - a') + (o / modu) * modu) by lia.
        apply Z.mod_add. lia. }
      pose proof (Z.mod_le (o - a') modu ltac:(lia) Hm) as Hle. lia.
Qed.

(** Decidable membership in [loc_covers]. *)
Definition loc_memb (loc : location) (b : base_id) (p : Z) : bool :=
  match loc_addr loc with
  | ABTop bs _ =>
      bs_memb b bs && match loc_size loc with SValue n => 0 <? n | STop => true end
  | ABMap am =>
      match am_find b am with
      | None => false
      | Some iv =>
          match loc_size loc with
          | STop => negb (ival_in_is_bottom iv)
          | SValue n => ival_meets iv (p - n + 1) p
          end
      end
  end.

Lemma wf_addr_find : forall am b iv,
  wf_addr (ABMap am) -> am_find b am = Some iv -> 0 <= b /\ wf_ival_in iv /\ iv <> IBot.
Proof.
  intros am b iv [_ Hf] H. apply am_find_some_In in H.
  rewrite Forall_forall in Hf. exact (Hf _ H).
Qed.

Theorem loc_memb_spec : forall loc b p,
  wf_loc loc -> (loc_memb loc b p = true <-> loc_covers loc b p).
Proof.
  intros [[bs org | am] [n |]] b p [Hwa Hn]; unfold loc_memb, loc_covers, gamma_loc;
    cbn [loc_addr loc_size gamma_addr].
  - rewrite andb_true_iff, bs_memb_spec, Z.ltb_lt. split.
    + intros [H1 H2]. exists p. split; [exact H1 | lia].
    + intros (o & H1 & H2). split; [exact H1 | lia].
  - rewrite andb_true_r, bs_memb_spec. split.
    + intros H. exists 0. exact H.
    + intros (o & H). exact H.
  - destruct (am_find b am) as [iv |] eqn:E.
    + destruct (wf_addr_find _ _ _ Hwa E) as (_ & Hwiv & _).
      rewrite ival_meets_spec by exact Hwiv. split.
      * intros (o & Hg & Ho). exists o. split; [exists iv; split; [reflexivity | exact Hg] | lia].
      * intros (o & (iv' & Hiv & Hg) & Ho). inversion Hiv; subst iv'.
        exists o. split; [exact Hg | lia].
    + split; [discriminate | intros (o & (iv' & Hiv & _) & _); discriminate].
  - destruct (am_find b am) as [iv |] eqn:E.
    + destruct (wf_addr_find _ _ _ Hwa E) as (_ & Hwiv & _).
      destruct iv as [| lo hi rem modu].
      * simpl. split; [discriminate |].
        intros (o & iv' & Hiv & Hg). inversion Hiv; subst iv'. contradiction.
      * simpl. split; [| reflexivity]. intros _.
        destruct (wf_ival_in_inhabited lo hi rem modu Hwiv) as (o & Ho).
        exists o, (IRange lo hi rem modu). split; [reflexivity | exact Ho].
    + split; [discriminate | intros (o & iv' & Hiv & _); discriminate].
Qed.

(** Interval set written through one target of a location. *)
Definition loc_itvs (sz : size_or_top) (iv : ival_in) : int_intervals :=
  match sz with
  | STop => IItvTop
  | SValue n => itv_from_ival_size iv n
  end.

(** Zone written through a location (semantically [Locations.enumerate_bits]:
    a [Top] base set gives a [Top] zone over the same bases). *)
Definition loc_zone (loc : location) : zone :=
  match loc_addr loc with
  | ABTop bs org => ZTop bs org
  | ABMap am =>
      ZMap (am_filter_map (fun _ iv =>
              let s := loc_itvs (loc_size loc) iv in
              if itv_is_bottom s then None else Some s) am)
  end.

Lemma Forall_am_filter_map : forall A B (g : Z -> A -> option B)
  (P : Z * A -> Prop) (Q : Z * B -> Prop) m,
  Forall P m -> (forall k a b, P (k, a) -> g k a = Some b -> Q (k, b)) ->
  Forall Q (am_filter_map g m).
Proof.
  intros A B g P Q m Hm Hg. induction m as [| [k a] r IH]; simpl; [constructor |].
  inversion Hm; subst. destruct (g k a) as [b |] eqn:E.
  - constructor; [eapply Hg; eassumption | apply IH; assumption].
  - apply IH. assumption.
Qed.

Theorem loc_zone_wf : forall loc, wf_loc loc -> wf_zone (loc_zone loc).
Proof.
  intros [[bs org | am] sz] [Hwa Hn]; simpl in *; [exact Hwa |].
  destruct Hwa as [Hs Hf]. split; [apply am_filter_map_sorted; exact Hs |].
  eapply Forall_am_filter_map; [exact Hf |].
  intros k iv s (Hk & Hwiv & Hnb) H. cbn [fst snd].
  destruct (itv_is_bottom (loc_itvs sz iv)) eqn:Eb; [discriminate |].
  inversion H; subst s. split; [exact Hk | split].
  - destruct sz as [n |]; simpl; [apply itv_from_ival_size_wf; exact Hwiv | exact I].
  - intros E. rewrite E in Eb. discriminate.
Qed.

Lemma loc_covers_zone : forall loc b p,
  wf_loc loc -> loc_covers loc b p -> gamma_zone (loc_zone loc) b p.
Proof.
  intros [[bs org | am] sz] b p [Hwa Hn] Hc; unfold loc_covers, gamma_loc in Hc;
    cbn [loc_addr loc_size gamma_addr] in Hc; simpl.
  - destruct sz; destruct Hc as (o & Hc); [exact (proj1 Hc) | exact Hc].
  - assert (Hcov : exists iv, am_find b am = Some iv /\ gamma_itvs (loc_itvs sz iv) p).
    { destruct sz as [n |].
      - destruct Hc as (o & (iv & Hiv & Hg) & Ho). exists iv. split; [exact Hiv |].
        simpl. eapply itv_from_ival_size_sound; [| exact Hg | exact Ho].
        exact (proj1 (proj2 (wf_addr_find _ _ _ Hwa Hiv))).
      - destruct Hc as (o & iv & Hiv & Hg). exists iv. split; [exact Hiv | exact I]. }
    destruct Hcov as (iv & Hiv & Hg).
    exists (loc_itvs sz iv). split; [| exact Hg].
    rewrite am_find_filter_map by exact (proj1 Hwa). rewrite Hiv.
    destruct (itv_is_bottom (loc_itvs sz iv)) eqn:Eb; [| reflexivity].
    destruct (loc_itvs sz iv); try discriminate. contradiction.
Qed.

(** The location designates a single bit offset in a single base, with a
    known size. *)
Definition loc_is_single (loc : location) : bool :=
  match loc_addr loc, loc_size loc with
  | ABMap [(_, iv)], SValue _ =>
      match ival_in_project_singleton iv with Some _ => true | None => false end
  | _, _ => false
  end.

(** Exact updates through a location: single target, and (as in
    [Offsetmap.update_aux]) the base is not weak. *)
Definition lmb_loc_exact (env : model_env) (loc : location) : bool :=
  match loc_addr loc with
  | ABMap [(b, _)] => loc_is_single loc && negb (is_weak_validity (bi_validity (env b)))
  | _ => false
  end.

(** [Lmap_bitwise.add_binding_loc ~exact m loc v]. *)
Definition lmb_add_binding_loc {V : Type} (ops : lat_ops V) (env : model_env) (exact : bool)
  (m : lmap_bitwise V) (loc : location) (v : V) : lmap_bitwise V :=
  lmb_add_binding ops env (exact && lmb_loc_exact env loc) m (loc_zone loc) v.

Lemma lmb_loc_exact_single : forall env loc,
  lmb_loc_exact env loc = true -> loc_is_single loc = true.
Proof.
  intros env [[bs org | [| [b iv] [| x r]]] sz]; unfold lmb_loc_exact; simpl; try discriminate.
  intros H. apply andb_true_iff in H. exact (proj1 H).
Qed.

Theorem lmb_loc_exact_spec : forall env loc,
  lmb_loc_exact env loc = true <->
  exists b iv, loc_addr loc = ABMap [(b, iv)] /\
    loc_is_single loc = true /\ is_weak_validity (bi_validity (env b)) = false.
Proof.
  intros env [[bs org | [| [b iv] [| x r]]] sz]; unfold lmb_loc_exact; simpl;
    split; intro H; try discriminate;
    try (destruct H as (b0 & iv0 & E & _); discriminate).
  - apply andb_true_iff in H as [Hs Hw]. apply negb_true_iff in Hw.
    exists b, iv. auto.
  - destruct H as (b0 & iv0 & E & Hs & Hw). inversion E; subst b0 iv0.
    apply andb_true_iff; split; [exact Hs | apply negb_true_iff; exact Hw].
Qed.

Lemma itv_from_singleton : forall lo rem modu n p,
  0 < modu -> gamma_itvs (itv_from_ival_size (IRange (Some lo) (Some lo) rem modu) n) p ->
  lo <= p < lo + n.
Proof.
  intros lo rem modu n p Hm H. unfold itv_from_ival_size in H.
  destruct (n <=? 0) eqn:En; [contradiction |]. apply Z.leb_gt in En.
  destruct (modu <=? n).
  - simpl in H. lia.
  - rewrite Z.sub_diag, Z.div_0_l in H by lia. simpl in H. lia.
Qed.

Lemma single_zone_covers : forall loc b p,
  wf_loc loc -> loc_is_single loc = true ->
  gamma_zone (loc_zone loc) b p -> loc_covers loc b p.
Proof.
  intros [[bs org | [| [b0 iv] [| x r]]] [n |]] b p [Hwa Hn] Hs Hz;
    unfold loc_is_single in Hs; simpl in Hs; try discriminate.
  destruct (ival_in_project_singleton iv) as [o0 |] eqn:Ep; [| discriminate].
  destruct (wf_addr_find [(b0, iv)] b0 iv Hwa) as (_ & Hwiv & _).
  { simpl. rewrite Z.eqb_refl. reflexivity. }
  destruct iv as [| [lo |] [hi |] rem modu]; simpl in Ep; try discriminate.
  destruct (Z.eqb_spec lo hi) as [E | E]; [subst hi | discriminate].
  inversion Ep; subst o0.
  unfold loc_zone in Hz. cbn [loc_addr loc_size] in Hz. destruct Hz as (s & Hs' & Hg).
  assert (Hb : b = b0).
  { pose proof (am_find_some_In _ _ _ _ Hs') as Hin.
    assert (Hk : In b (map fst (am_filter_map (fun _ iv =>
              let s := loc_itvs (SValue n) iv in
              if itv_is_bottom s then None else Some s)
              [(b0, IRange (Some lo) (Some lo) rem modu)])))
      by (apply in_map_iff; exists (b, s); split; [reflexivity | exact Hin]).
    apply am_filter_map_keys in Hk. simpl in Hk. destruct Hk as [Hk | []]. symmetry. exact Hk. }
  subst b0.
  rewrite am_find_filter_map in Hs' by exact I. simpl in Hs'. rewrite Z.eqb_refl in Hs'.
  destruct (itv_is_bottom (itv_from_ival_size (IRange (Some lo) (Some lo) rem modu) n));
    [discriminate |].
  inversion Hs'; subst s.
  destruct Hwiv as (Hm & Hr & Hlo & _ & _).
  unfold loc_covers, gamma_loc. cbn [loc_addr loc_size gamma_addr].
  exists lo. split.
  - exists (IRange (Some lo) (Some lo) rem modu). split; [simpl; rewrite Z.eqb_refl; reflexivity |].
    simpl. split; [lia | split; [lia | exact Hlo]].
  - eapply itv_from_singleton; eassumption.
Qed.

Theorem lmb_add_binding_loc_wf : forall V (ops : lat_ops V) env exact m loc v,
  wf_lmb ops env m -> wf_loc loc -> wf_lmb ops env (lmb_add_binding_loc ops env exact m loc v).
Proof.
  intros. unfold lmb_add_binding_loc. apply lmb_add_binding_wf; [assumption |].
  apply loc_zone_wf. assumption.
Qed.

(** Weak update through a location. *)
Theorem lmb_add_binding_loc_weak_sound : forall V (ops : lat_ops V) vle env m loc v f f',
  lat_laws ops vle -> wf_lmb ops env m -> wf_loc loc ->
  gamma_lmb ops vle env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     vle (f' b p) (f b p) \/ (loc_covers loc b p /\ vle (f' b p) v)) ->
  gamma_lmb ops vle env (lmb_add_binding_loc ops env false m loc v) f'.
Proof.
  intros V ops vle env m loc v f f' HL Hwf Hl Hg Hf. unfold lmb_add_binding_loc. simpl andb.
  apply (lmb_add_binding_weak_sound _ _ _ _ _ _ _ f); try assumption.
  - apply loc_zone_wf. exact Hl.
  - intros b p Hb Hr. destruct (Hf b p Hb Hr) as [H | [Hc H]]; [left; exact H |].
    right. split; [apply loc_covers_zone; assumption | exact H].
Qed.

(** Exact update through a location (the result is the weak one unless
    [lmb_loc_exact]; the statement covers both cases). *)
Theorem lmb_add_binding_loc_exact_sound : forall V (ops : lat_ops V) vle env m loc v f f',
  lat_laws ops vle -> wf_lmb ops env m -> wf_loc loc ->
  gamma_lmb ops vle env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     if loc_memb loc b p then vle (f' b p) v else vle (f' b p) (f b p)) ->
  gamma_lmb ops vle env (lmb_add_binding_loc ops env true m loc v) f'.
Proof.
  intros V ops vle env m loc v f f' HL Hwf Hl Hg Hf. unfold lmb_add_binding_loc. simpl andb.
  destruct (lmb_loc_exact env loc) eqn:Ex.
  - apply (lmb_add_binding_exact_sound _ _ _ _ _ _ _ f); try assumption.
    + apply loc_zone_wf. exact Hl.
    + intros b p Hb Hr. specialize (Hf b p Hb Hr).
      assert (Heq : zone_memb (loc_zone loc) b p = loc_memb loc b p).
      { apply eq_true_iff_eq. rewrite zone_memb_spec, (loc_memb_spec _ _ _ Hl). split.
        - apply single_zone_covers; [exact Hl | apply (lmb_loc_exact_single env); exact Ex].
        - apply loc_covers_zone. exact Hl. }
      rewrite Heq. exact Hf.
  - apply (lmb_add_binding_weak_sound _ _ _ _ _ _ _ f); try assumption.
    + apply loc_zone_wf. exact Hl.
    + intros b p Hb Hr. specialize (Hf b p Hb Hr).
      destruct (loc_memb loc b p) eqn:Em; [right | left; exact Hf].
      split; [| exact Hf]. apply loc_covers_zone; [exact Hl |].
      apply (loc_memb_spec _ _ _ Hl). exact Em.
Qed.

(** Not a single non-weak target: the exact update is the weak one. *)
Theorem lmb_add_binding_loc_not_exact : forall V (ops : lat_ops V) env m loc v,
  lmb_loc_exact env loc = false ->
  lmb_add_binding_loc ops env true m loc v = lmb_add_binding_loc ops env false m loc v.
Proof.
  intros V ops env m loc v H. unfold lmb_add_binding_loc. rewrite H. reflexivity.
Qed.

Theorem lmb_add_binding_loc_not_single : forall V (ops : lat_ops V) env m loc v,
  loc_is_single loc = false ->
  lmb_add_binding_loc ops env true m loc v = lmb_add_binding_loc ops env false m loc v.
Proof.
  intros V ops env m loc v H. apply lmb_add_binding_loc_not_exact.
  destruct (lmb_loc_exact env loc) eqn:E; [| reflexivity].
  rewrite (lmb_loc_exact_single _ _ E) in H. discriminate.
Qed.

(** ========================================================================= *)
(** Section 3: Boolean instantiation                                          *)
(** ========================================================================= *)

Definition bool_lat_ops (default_is_bottom : bool) : lat_ops bool :=
  mk_lat_ops orb implb Bool.eqb true false (negb default_is_bottom) default_is_bottom.

Definition bool_vle (x y : bool) : Prop := implb x y = true.

Theorem bool_lat_laws : forall dib, lat_laws (bool_lat_ops dib) bool_vle.
Proof.
  intros dib. constructor; unfold bool_vle; simpl; intros;
    repeat match goal with b : bool |- _ => destruct b end;
    simpl in *; try reflexivity; try discriminate.
Qed.

Theorem bool_incl_refl : forall dib x, lo_is_included (bool_lat_ops dib) x x = true.
Proof. intros dib [|]; reflexivity. Qed.

Theorem bool_lmb_join_sound_l : forall dib env m1 m2 f,
  wf_lmb (bool_lat_ops dib) env m1 -> wf_lmb (bool_lat_ops dib) env m2 ->
  gamma_lmb (bool_lat_ops dib) bool_vle env m1 f ->
  gamma_lmb (bool_lat_ops dib) bool_vle env (lmb_join (bool_lat_ops dib) env m1 m2) f.
Proof. intros. apply lmb_join_sound_l; [apply bool_lat_laws | assumption..]. Qed.

Theorem bool_lmb_join_sound_r : forall dib env m1 m2 f,
  wf_lmb (bool_lat_ops dib) env m1 -> wf_lmb (bool_lat_ops dib) env m2 ->
  gamma_lmb (bool_lat_ops dib) bool_vle env m2 f ->
  gamma_lmb (bool_lat_ops dib) bool_vle env (lmb_join (bool_lat_ops dib) env m1 m2) f.
Proof. intros. apply lmb_join_sound_r; [apply bool_lat_laws | assumption..]. Qed.

Theorem bool_lmb_is_included_sound : forall dib env m1 m2 f,
  wf_lmb (bool_lat_ops dib) env m1 -> wf_lmb (bool_lat_ops dib) env m2 ->
  lmb_is_included (bool_lat_ops dib) env m1 m2 = true ->
  gamma_lmb (bool_lat_ops dib) bool_vle env m1 f ->
  gamma_lmb (bool_lat_ops dib) bool_vle env m2 f.
Proof. intros dib env m1 m2 f H1 H2 Hi Hg. exact (lmb_is_included_sound _ _ _ _ _ _ _ (bool_lat_laws dib) H1 H2 Hi Hg). Qed.

Theorem bool_lmb_is_included_refl : forall dib env m,
  wf_lmb (bool_lat_ops dib) env m -> lmb_is_included (bool_lat_ops dib) env m m = true.
Proof. intros. apply lmb_is_included_refl; [apply bool_incl_refl | assumption]. Qed.

Theorem bool_lmb_find_sound : forall dib env m z f b p,
  gamma_lmb (bool_lat_ops dib) bool_vle env m f -> gamma_zone z b p ->
  0 <= b -> in_range env b p ->
  exists x, lmb_find (bool_lat_ops dib) env m z = Some x /\ bool_vle (f b p) x.
Proof. intros dib env m z f b p Hg Hz Hb Hr. exact (lmb_find_sound _ _ _ _ _ _ _ _ _ (bool_lat_laws dib) Hg Hz Hb Hr). Qed.

Theorem bool_lmb_add_binding_weak_sound : forall dib env m z v f f',
  wf_lmb (bool_lat_ops dib) env m -> wf_zone z ->
  gamma_lmb (bool_lat_ops dib) bool_vle env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     bool_vle (f' b p) (f b p) \/ (gamma_zone z b p /\ bool_vle (f' b p) v)) ->
  gamma_lmb (bool_lat_ops dib) bool_vle env (lmb_add_binding (bool_lat_ops dib) env false m z v) f'.
Proof. intros dib env m z v f f' H1 H2 Hg Hf. exact (lmb_add_binding_weak_sound _ _ _ _ _ _ _ _ _ (bool_lat_laws dib) H1 H2 Hg Hf). Qed.

Theorem bool_lmb_add_binding_exact_sound : forall dib env m z v f f',
  wf_lmb (bool_lat_ops dib) env m -> wf_zone z ->
  gamma_lmb (bool_lat_ops dib) bool_vle env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     if zone_memb z b p then bool_vle (f' b p) v else bool_vle (f' b p) (f b p)) ->
  gamma_lmb (bool_lat_ops dib) bool_vle env (lmb_add_binding (bool_lat_ops dib) env true m z v) f'.
Proof. intros dib env m z v f f' H1 H2 Hg Hf. exact (lmb_add_binding_exact_sound _ _ _ _ _ _ _ _ _ (bool_lat_laws dib) H1 H2 Hg Hf). Qed.

Theorem bool_lmb_add_binding_loc_weak_sound : forall dib env m loc v f f',
  wf_lmb (bool_lat_ops dib) env m -> wf_loc loc ->
  gamma_lmb (bool_lat_ops dib) bool_vle env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     bool_vle (f' b p) (f b p) \/ (loc_covers loc b p /\ bool_vle (f' b p) v)) ->
  gamma_lmb (bool_lat_ops dib) bool_vle env
    (lmb_add_binding_loc (bool_lat_ops dib) env false m loc v) f'.
Proof. intros dib env m loc v f f' H1 H2 Hg Hf. exact (lmb_add_binding_loc_weak_sound _ _ _ _ _ _ _ _ _ (bool_lat_laws dib) H1 H2 Hg Hf). Qed.

Theorem bool_lmb_add_binding_loc_exact_sound : forall dib env m loc v f f',
  wf_lmb (bool_lat_ops dib) env m -> wf_loc loc ->
  gamma_lmb (bool_lat_ops dib) bool_vle env m f ->
  (forall b p, 0 <= b -> in_range env b p ->
     if loc_memb loc b p then bool_vle (f' b p) v else bool_vle (f' b p) (f b p)) ->
  gamma_lmb (bool_lat_ops dib) bool_vle env
    (lmb_add_binding_loc (bool_lat_ops dib) env true m loc v) f'.
Proof. intros dib env m loc v f f' H1 H2 Hg Hf. exact (lmb_add_binding_loc_exact_sound _ _ _ _ _ _ _ _ _ (bool_lat_laws dib) H1 H2 Hg Hf). Qed.

Theorem bool_lmb_map_sound : forall dib env g m f,
  wf_lmb (bool_lat_ops dib) env m ->
  (forall x y, bool_vle x y -> bool_vle (g x) (g y)) ->
  bool_vle (g (negb dib)) (negb dib) ->
  gamma_lmb (bool_lat_ops dib) bool_vle env m f ->
  gamma_lmb (bool_lat_ops dib) bool_vle env (lmb_map g m) (fun b p => g (f b p)).
Proof. intros dib env g m f H1 Hm Hd Hg. exact (lmb_map_sound _ _ _ _ _ _ _ (bool_lat_laws dib) H1 Hm Hd Hg). Qed.
