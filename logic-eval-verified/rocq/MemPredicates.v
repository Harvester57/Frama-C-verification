(** * MemPredicates: abstract values, abstract states and the memory predicates.

    Abstract integers are the intervals with congruence of [IvalVerified];
    an abstract pointer is a list of bases with an interval of byte offsets.
    An abstract state binds cells [(base, offset)] to an abstract value or
    to "uninitialized"; an unbound cell is unknown.  This file gives the
    three-valued statuses of [\valid], [\valid_read], [\separated] and
    [\initialized] on abstract arguments, with their soundness against the
    concrete semantics of [LogicTypes] (eval_terms.ml:2359-2372, 2513-2530,
    2660-2700). *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice IvalArith IvalBackward IvalBitwise.
From OffsetmapVerified Require Import BitVal TrOffset.
From ModelVerified Require Import ModelTypes.
From LogicEvalVerified Require Import LogicTypes.
Import ListNotations.
Open Scope Z_scope.

Abbreviation itv := IvalSpec.itv.
Abbreviation igamma := IvalSpec.gamma.
Abbreviation iwf := IvalSpec.wf.
Abbreviation isingle := IvalSpec.inject_singleton.

(** ========================================================================= *)
(** Three-valued statuses                                                     *)
(** ========================================================================= *)

Inductive status : Type :=
| STrue
| SFalse
| SUnknown.

(** A status is sound for a concrete truth value when [STrue] and [SFalse]
    are only given to defined predicates with that value. *)
Definition status_sound (s : status) (c : option bool) : Prop :=
  match s with
  | STrue => c = Some true
  | SFalse => c = Some false
  | SUnknown => Logic.True
  end.

Definition status_of_bool (b : bool) : status := if b then STrue else SFalse.

Definition status_of_truth (t : IvalSpec.truth) : status :=
  match t with
  | IvalSpec.True => STrue
  | IvalSpec.False => SFalse
  | IvalSpec.Unknown => SUnknown
  end.

Definition snot (s : status) : status :=
  match s with
  | STrue => SFalse
  | SFalse => STrue
  | SUnknown => SUnknown
  end.

Definition sand (a b : status) : status :=
  match a, b with
  | SFalse, _ => SFalse
  | _, SFalse => SFalse
  | STrue, STrue => STrue
  | _, _ => SUnknown
  end.

Definition sor (a b : status) : status :=
  match a, b with
  | STrue, _ => STrue
  | _, STrue => STrue
  | SFalse, SFalse => SFalse
  | _, _ => SUnknown
  end.

(** Both statuses agree, otherwise unknown: status of a property that must
    hold for every element of an abstract set. *)
Definition smerge (a b : status) : status :=
  match a, b with
  | STrue, STrue => STrue
  | SFalse, SFalse => SFalse
  | _, _ => SUnknown
  end.

Definition sall {A : Type} (f : A -> status) (l : list A) : status :=
  match l with
  | [] => SUnknown
  | x :: r => fold_left (fun acc y => smerge acc (f y)) r (f x)
  end.

Lemma snot_sound : forall s c, status_sound s c -> status_sound (snot s) (knot c).
Proof. intros [] c H; simpl in *; subst; reflexivity || exact I. Qed.

Lemma sand_sound : forall a b ca cb,
  status_sound a ca -> status_sound b cb -> status_sound (sand a b) (kand ca cb).
Proof.
  intros [] [] ca cb Ha Hb; simpl in *; subst; try reflexivity; try exact I;
    try (destruct ca as [[|]|]; reflexivity); try (destruct cb as [[|]|]; reflexivity).
Qed.

Lemma sor_sound : forall a b ca cb,
  status_sound a ca -> status_sound b cb -> status_sound (sor a b) (kor ca cb).
Proof.
  intros [] [] ca cb Ha Hb; simpl in *; subst; try reflexivity; try exact I;
    try (destruct ca as [[|]|]; reflexivity); try (destruct cb as [[|]|]; reflexivity).
Qed.

Lemma smerge_fold : forall (A : Type) (f : A -> status) r acc s,
  fold_left (fun a y => smerge a (f y)) r acc = s -> s <> SUnknown ->
  acc = s /\ forall x, In x r -> f x = s.
Proof.
  intros A f r. induction r as [|y r IH]; intros acc s H Hs; simpl in H.
  - split; [exact H | intros x []].
  - destruct (IH _ _ H Hs) as [Hacc Hr].
    assert (acc = s /\ f y = s) as [H1 H2].
    { destruct acc, (f y), s; simpl in Hacc; try discriminate; try (split; reflexivity);
        exfalso; apply Hs; reflexivity. }
    split; [exact H1|]. intros x [->|Hin]; [exact H2 | apply Hr; exact Hin].
Qed.

Lemma sall_spec : forall (A : Type) (f : A -> status) l s,
  sall f l = s -> s <> SUnknown -> forall x, In x l -> f x = s.
Proof.
  intros A f l s H Hs x Hin. destruct l as [|y r]; [destruct Hin|].
  simpl in H. destruct (smerge_fold A f r (f y) s H Hs) as [H1 H2].
  destruct Hin as [->|Hin]; [exact H1 | apply H2; exact Hin].
Qed.

Lemma status_of_bool_sound : forall b, status_sound (status_of_bool b) (Some b).
Proof. intros []; reflexivity. Qed.

(** ========================================================================= *)
(** Abstract values                                                           *)
(** ========================================================================= *)

Inductive aval : Type :=
| AInt (i : itv)
| APtr (l : list (base_id * itv)).

Definition gamma_aval (a : aval) (v : lval) : Prop :=
  match a, v with
  | AInt i, VInt z => igamma i z
  | APtr l, VPtr b o => exists i, In (b, i) l /\ igamma i o
  | _, _ => Logic.False
  end.

Definition wf_ptr (l : list (base_id * itv)) : Prop :=
  forall b i, In (b, i) l -> iwf i.

Definition wf_aval (a : aval) : Prop :=
  match a with
  | AInt i => iwf i
  | APtr l => wf_ptr l
  end.

Definition aval_join (a b : aval) : option aval :=
  match a, b with
  | AInt i, AInt j => Some (AInt (IvalLattice.join i j))
  | APtr l1, APtr l2 => Some (APtr (l1 ++ l2))
  | _, _ => None
  end.

Theorem aval_join_wf : forall a b c,
  wf_aval a -> wf_aval b -> aval_join a b = Some c -> wf_aval c.
Proof.
  intros [i|l1] [j|l2] c Ha Hb H; simpl in H; inversion H; subst; simpl in *.
  - apply IvalLattice.join_wf; assumption.
  - intros b i Hin. apply in_app_or in Hin. destruct Hin; [eapply Ha | eapply Hb]; eassumption.
Qed.

Theorem aval_join_sound : forall a b c v,
  wf_aval a -> wf_aval b -> aval_join a b = Some c ->
  gamma_aval a v \/ gamma_aval b v -> gamma_aval c v.
Proof.
  intros [i|l1] [j|l2] c v Ha Hb H Hg; simpl in H; inversion H; subst; simpl in *.
  - destruct v as [z|b o]; [|destruct Hg as [[]|[]]].
    apply IvalLattice.join_sound; assumption.
  - destruct v as [z|b o]; [destruct Hg as [[]|[]]|].
    destruct Hg as [[i [Hin Hg]]|[i [Hin Hg]]]; exists i; split; auto;
      apply in_or_app; auto.
Qed.

Lemma g_min : forall i x a, igamma i x -> IvalSpec.min i = Some a -> a <= x.
Proof.
  intros i x a [H _] E. unfold IvalSpec.bound_le in H. rewrite E in H. exact H.
Qed.

Lemma g_max : forall i x a, igamma i x -> IvalSpec.max i = Some a -> x <= a.
Proof.
  intros i x a [_ [H _]] E. unfold IvalSpec.bound_ge in H. rewrite E in H. exact H.
Qed.

Definition truth_is_true (t : IvalSpec.truth) : bool :=
  match t with
  | IvalSpec.True => true
  | _ => false
  end.

Lemma surely_rel : forall op i j x y,
  iwf i -> iwf j -> igamma i x -> igamma j y ->
  truth_is_true (IvalBackward.forward_comp op i j) = true -> IvalSpec.eval_rel op x y.
Proof.
  intros op i j x y Hi Hj Hx Hy H.
  destruct (IvalBackward.forward_comp_sound op i j Hi Hj x y Hx Hy) as [Ht _].
  apply Ht. destruct (IvalBackward.forward_comp op i j); simpl in H; try discriminate.
  reflexivity.
Qed.

(** ========================================================================= *)
(** Abstract states                                                           *)
(** ========================================================================= *)

Inductive acell : Type :=
| ACVal (v : aval)
| ACUninit.

Definition astate : Type := list (base_id * Z * acell).

Fixpoint afind (b : base_id) (o : Z) (s : astate) : option acell :=
  match s with
  | [] => None
  | (b', o', c) :: r => if (b' =? b) && (o' =? o) then Some c else afind b o r
  end.

Definition cell_holds (c : acell) (v : option lval) : Prop :=
  match c with
  | ACVal av => exists x, v = Some x /\ gamma_aval av x
  | ACUninit => v = None
  end.

Definition gamma_state (s : astate) (m : cmem) : Prop :=
  forall b o c, afind b o s = Some c -> cell_holds c (m b o).

Definition wf_cell (c : acell) : Prop :=
  match c with
  | ACVal av => wf_aval av
  | ACUninit => Logic.True
  end.

Definition wf_state (s : astate) : Prop :=
  forall b o c, afind b o s = Some c -> wf_cell c.

Theorem gamma_state_nil : forall m, gamma_state [] m.
Proof. intros m b o c H. discriminate. Qed.

Theorem wf_state_nil : wf_state [].
Proof. intros b o c H. discriminate. Qed.

Definition aset (b : base_id) (o : Z) (c : acell) (s : astate) : astate :=
  (b, o, c) :: s.

Lemma afind_aset : forall b o c s b' o',
  afind b' o' (aset b o c s) =
  if (b =? b') && (o =? o') then Some c else afind b' o' s.
Proof. reflexivity. Qed.

Theorem aset_wf : forall b o c s, wf_cell c -> wf_state s -> wf_state (aset b o c s).
Proof.
  intros b o c s Hc Hs b' o' c' H. rewrite afind_aset in H.
  destruct ((b =? b') && (o =? o')); [inversion H; subst; exact Hc | eapply Hs; exact H].
Qed.

(** Refining the binding of a cell that holds in the concrete memory. *)
Theorem aset_sound : forall b o c s m,
  gamma_state s m -> cell_holds c (m b o) -> gamma_state (aset b o c s) m.
Proof.
  intros b o c s m Hs Hc b' o' c' H. rewrite afind_aset in H.
  destruct ((b =? b') && (o =? o')) eqn:E.
  - inversion H; subst. apply andb_true_iff in E. destruct E as [E1 E2].
    apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst. exact Hc.
  - apply Hs. exact H.
Qed.

(** Dropping the cells selected by [k]. *)
Fixpoint akill (k : base_id -> Z -> bool) (s : astate) : astate :=
  match s with
  | [] => []
  | (b, o, c) :: r => if k b o then akill k r else (b, o, c) :: akill k r
  end.

Lemma afind_akill : forall k s b o c,
  afind b o (akill k s) = Some c -> afind b o s = Some c /\ k b o = false.
Proof.
  intros k s. induction s as [|[[b' o'] c'] r IH]; intros b o c H; simpl in *.
  - discriminate.
  - destruct (k b' o') eqn:Ek.
    + destruct (IH _ _ _ H) as [H1 H2]. split; [|exact H2].
      destruct ((b' =? b) && (o' =? o)) eqn:E; [|exact H1].
      apply andb_true_iff in E. destruct E as [E1 E2].
      apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst. congruence.
    + simpl in H. destruct ((b' =? b) && (o' =? o)) eqn:E.
      * split; [exact H|].
        apply andb_true_iff in E. destruct E as [E1 E2].
        apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst. exact Ek.
      * apply IH. exact H.
Qed.

Theorem akill_wf : forall k s, wf_state s -> wf_state (akill k s).
Proof.
  intros k s Hs b o c H. destruct (afind_akill _ _ _ _ _ H) as [H1 _].
  eapply Hs. exact H1.
Qed.

(** Frame: the abstract state without the killed cells holds in every
    memory that agrees with the old one outside the killed cells. *)
Theorem akill_sound : forall k s m m',
  gamma_state s m ->
  (forall b o, k b o = false -> m' b o = m b o) ->
  gamma_state (akill k s) m'.
Proof.
  intros k s m m' Hs Hfr b o c H. destruct (afind_akill _ _ _ _ _ H) as [H1 H2].
  rewrite (Hfr b o H2). apply Hs. exact H1.
Qed.

(** ========================================================================= *)
(** Reading through an abstract pointer                                       *)
(** ========================================================================= *)

Fixpoint a_load (st : astate) (l : list (base_id * itv)) : option aval :=
  match l with
  | [] => None
  | (b, i) :: r =>
      match IvalBitwise.is_singleton_val i with
      | Some o =>
          match afind b o st with
          | Some (ACVal v) =>
              match r with
              | [] => Some v
              | _ :: _ =>
                  match a_load st r with
                  | Some v' => aval_join v v'
                  | None => None
                  end
              end
          | _ => None
          end
      | None => None
      end
  end.

Theorem a_load_wf : forall st l av,
  wf_state st -> a_load st l = Some av -> wf_aval av.
Proof.
  intros st l. induction l as [|[b i] r IH]; intros av Hst H; simpl in H; [discriminate|].
  destruct (IvalBitwise.is_singleton_val i) as [o|]; [|discriminate].
  destruct (afind b o st) as [[v|]|] eqn:Ef; try discriminate.
  assert (Hv : wf_aval v) by (apply (Hst _ _ _ Ef)).
  destruct r as [|x r'].
  - inversion H; subst. exact Hv.
  - destruct (a_load st (x :: r')) as [v'|] eqn:El; [|discriminate].
    eapply aval_join_wf; [exact Hv | apply IH; [exact Hst | reflexivity] | exact H].
Qed.

Theorem a_load_sound : forall st m l av b o,
  wf_state st -> gamma_state st m -> a_load st l = Some av ->
  (exists i, In (b, i) l /\ igamma i o) ->
  exists v, m b o = Some v /\ gamma_aval av v.
Proof.
  intros st m l. induction l as [|[b' i'] r IH]; intros av b o Hwf Hst H [i [Hin Hg]];
    simpl in H; [discriminate|].
  destruct (IvalBitwise.is_singleton_val i') as [o'|] eqn:Es; [|discriminate].
  destruct (afind b' o' st) as [[v|]|] eqn:Ef; try discriminate.
  assert (Hv : wf_aval v) by (apply (Hwf _ _ _ Ef)).
  pose proof (Hst _ _ _ Ef) as Hc. simpl in Hc. destruct Hc as [x [Hx Hgx]].
  destruct r as [|y r'].
  - inversion H; subst. destruct Hin as [Heq|[]]. inversion Heq; subst.
    pose proof (IvalBitwise.is_singleton_val_spec _ _ Es _ Hg). subst.
    exists x. split; assumption.
  - destruct (a_load st (y :: r')) as [v'|] eqn:El; [|discriminate].
    assert (Hv' : wf_aval v') by (eapply a_load_wf; eassumption).
    destruct Hin as [Heq|Hin].
    + inversion Heq; subst.
      pose proof (IvalBitwise.is_singleton_val_spec _ _ Es _ Hg). subst.
      exists x. split; [exact Hx|].
      eapply aval_join_sound; [exact Hv | exact Hv' | exact H | left; exact Hgx].
    + destruct (IH v' b o Hwf Hst eq_refl (ex_intro _ i (conj Hin Hg))) as [z [Hz Hgz]].
      exists z. split; [exact Hz|].
      eapply aval_join_sound; [exact Hv | exact Hv' | exact H | right; exact Hgz].
Qed.

(** ========================================================================= *)
(** [\valid] and [\valid_read]                                                *)
(** ========================================================================= *)

Definition opt_add (a b : option Z) : option Z :=
  match a, b with
  | Some x, Some y => Some (x + y)
  | _, _ => None
  end.

Definition opt_scale (es : Z) (a : option Z) : option Z :=
  option_map (fun x => x * es) a.

(** Lowest first byte and highest end byte (exclusive) of [p + (l .. h)]. *)
Definition hull_lo (es : Z) (io il : itv) : option Z :=
  opt_add (IvalSpec.min io) (opt_scale es (IvalSpec.min il)).

Definition hull_first_hi (es : Z) (io il : itv) : option Z :=
  opt_add (IvalSpec.max io) (opt_scale es (IvalSpec.max il)).

Definition hull_hi (es : Z) (io ih : itv) : option Z :=
  opt_add (IvalSpec.max io)
    (opt_scale es (option_map (fun x => x + 1) (IvalSpec.max ih))).

Lemma hull_lo_sound : forall es io il o l,
  0 < es -> igamma io o -> igamma il l ->
  IvalSpec.bound_le (hull_lo es io il) (o + l * es).
Proof.
  intros es io il o l Hes Ho Hl. unfold hull_lo, opt_add, opt_scale.
  destruct (IvalSpec.min io) as [a|] eqn:Ea; simpl; [|exact I].
  destruct (IvalSpec.min il) as [c|] eqn:Ec; simpl; [|exact I].
  pose proof (g_min _ _ _ Ho Ea). pose proof (g_min _ _ _ Hl Ec). nia.
Qed.

Lemma hull_first_hi_sound : forall es io il o l,
  0 < es -> igamma io o -> igamma il l ->
  IvalSpec.bound_ge (hull_first_hi es io il) (o + l * es).
Proof.
  intros es io il o l Hes Ho Hl. unfold hull_first_hi, opt_add, opt_scale.
  destruct (IvalSpec.max io) as [a|] eqn:Ea; simpl; [|exact I].
  destruct (IvalSpec.max il) as [c|] eqn:Ec; simpl; [|exact I].
  pose proof (g_max _ _ _ Ho Ea). pose proof (g_max _ _ _ Hl Ec). nia.
Qed.

Lemma hull_hi_sound : forall es io ih o h,
  0 < es -> igamma io o -> igamma ih h ->
  IvalSpec.bound_ge (hull_hi es io ih) (o + (h + 1) * es).
Proof.
  intros es io ih o h Hes Ho Hh. unfold hull_hi, opt_add, opt_scale.
  destruct (IvalSpec.max io) as [a|] eqn:Ea; simpl; [|exact I].
  destruct (IvalSpec.max ih) as [c|] eqn:Ec; simpl; [|exact I].
  pose proof (g_max _ _ _ Ho Ea). pose proof (g_max _ _ _ Hh Ec). nia.
Qed.

(** The whole hull of the range is valid. *)
Definition hull_valid (env : model_env) (w : bool) (es : Z) (b : base_id)
    (io il ih : itv) : bool :=
  match hull_lo es io il, hull_hi es io ih with
  | Some s, Some e => (0 <? es) && range_valid env w b s (e - s)
  | _, _ => false
  end.

(** No first element of the range can be valid. *)
Definition never_valid (env : model_env) (w : bool) (es : Z) (b : base_id)
    (io il : itv) : bool :=
  (es <=? 0) || (w && bi_read_only (env b)) ||
  match validity_bounds (env_validity env b) with
  | None => true
  | Some (vmin, vmax) =>
      match hull_first_hi es io il with
      | Some sm => 8 * sm <? vmin
      | None => false
      end ||
      match hull_lo es io il with
      | Some sm => vmax <? 8 * sm + 8 * es - 1
      | None => false
      end
  end.

Definition a_valid_base (env : model_env) (w : bool) (es : Z) (nonempty : bool)
    (il ih : itv) (bi : base_id * itv) : status :=
  if hull_valid env w es (fst bi) (snd bi) il ih then STrue
  else if nonempty && never_valid env w es (fst bi) (snd bi) il then SFalse
  else SUnknown.

Definition a_valid (env : model_env) (w : bool) (es : Z)
    (l : list (base_id * itv)) (il ih : itv) : status :=
  if truth_is_true (IvalBackward.forward_comp IvalSpec.Lt ih il) then STrue
  else
    sall (a_valid_base env w es
            (truth_is_true (IvalBackward.forward_comp IvalSpec.Le il ih)) il ih) l.

Lemma hull_valid_sound : forall env w es b io il ih o l h,
  hull_valid env w es b io il ih = true ->
  igamma io o -> igamma il l -> igamma ih h ->
  c_valid env w es b o l h = true.
Proof.
  intros env w es b io il ih o l h H Ho Hl Hh. unfold hull_valid in H.
  destruct (hull_lo es io il) as [s|] eqn:Es; [|discriminate].
  destruct (hull_hi es io ih) as [e|] eqn:Ee; [|discriminate].
  apply andb_true_iff in H. destruct H as [Hes Hv]. apply Z.ltb_lt in Hes.
  pose proof (hull_lo_sound es io il o l Hes Ho Hl) as H1. rewrite Es in H1. simpl in H1.
  pose proof (hull_hi_sound es io ih o h Hes Ho Hh) as H2. rewrite Ee in H2. simpl in H2.
  unfold c_valid. destruct (h <? l) eqn:Ehl; [reflexivity|]. apply Z.ltb_ge in Ehl.
  eapply range_valid_sub; [exact Hv | lia | nia | nia].
Qed.

Lemma never_valid_sound : forall env w es b io il ih o l h,
  never_valid env w es b io il = true ->
  igamma io o -> igamma il l -> igamma ih h -> l <= h ->
  c_valid env w es b o l h = false.
Proof.
  intros env w es b io il ih o l h H Ho Hl Hh Hlh.
  unfold c_valid. destruct (h <? l) eqn:Ehl; [apply Z.ltb_lt in Ehl; lia|].
  unfold never_valid in H. unfold range_valid.
  destruct (es <=? 0) eqn:Ees.
  - apply Z.leb_le in Ees.
    assert (E0 : (0 <? (h - l + 1) * es) = false) by (apply Z.ltb_ge; nia).
    rewrite E0. reflexivity.
  - apply Z.leb_gt in Ees. cbn [orb] in H.
    destruct (w && bi_read_only (env b)) eqn:Ew.
    + apply andb_true_iff in Ew. destruct Ew as [-> ->]. simpl.
      rewrite andb_false_r. reflexivity.
    + cbn [orb] in H.
      destruct (validity_bounds (env_validity env b)) as [[vmin vmax]|];
        [|rewrite andb_false_r; reflexivity].
      pose proof (hull_lo_sound es io il o l Ees Ho Hl) as H1.
      pose proof (hull_first_hi_sound es io il o l Ees Ho Hl) as H2.
      apply orb_true_iff in H. destruct H as [H|H].
      * destruct (hull_first_hi es io il) as [sm|]; [|discriminate].
        unfold IvalSpec.bound_ge in H2. apply Z.ltb_lt in H.
        assert (E1 : (vmin <=? 8 * (o + l * es)) = false) by (apply Z.leb_gt; lia).
        rewrite E1. simpl. rewrite andb_false_r. reflexivity.
      * destruct (hull_lo es io il) as [sm|]; [|discriminate].
        unfold IvalSpec.bound_le in H1. apply Z.ltb_lt in H.
        assert (E1 : (8 * (o + l * es) + 8 * ((h - l + 1) * es) - 1 <=? vmax) = false)
          by (apply Z.leb_gt; nia).
        rewrite E1. rewrite andb_false_r. simpl. rewrite andb_false_r. reflexivity.
Qed.

Theorem a_valid_sound : forall env w es pl il ih b o l h,
  iwf il -> iwf ih ->
  (exists i, In (b, i) pl /\ igamma i o) -> igamma il l -> igamma ih h ->
  status_sound (a_valid env w es pl il ih) (Some (c_valid env w es b o l h)).
Proof.
  intros env w es pl il ih b o l h Wl Wh [i [Hin Ho]] Hl Hh. unfold a_valid.
  destruct (truth_is_true (IvalBackward.forward_comp IvalSpec.Lt ih il)) eqn:Eempty.
  - pose proof (surely_rel _ _ _ _ _ Wh Wl Hh Hl Eempty) as Hlt. simpl in Hlt.
    simpl. rewrite valid_empty_range by exact Hlt. reflexivity.
  - set (ne := truth_is_true (IvalBackward.forward_comp IvalSpec.Le il ih)).
    destruct (sall (a_valid_base env w es ne il ih) pl) eqn:Es; simpl; [| |exact I].
    + pose proof (sall_spec _ _ _ _ Es ltac:(discriminate) _ Hin) as Hb.
      unfold a_valid_base in Hb. simpl in Hb.
      destruct (hull_valid env w es b i il ih) eqn:Ehv.
      * rewrite (hull_valid_sound _ _ _ _ _ _ _ _ _ _ Ehv Ho Hl Hh). reflexivity.
      * destruct (ne && never_valid env w es b i il); discriminate.
    + pose proof (sall_spec _ _ _ _ Es ltac:(discriminate) _ Hin) as Hb.
      unfold a_valid_base in Hb. simpl in Hb.
      destruct (hull_valid env w es b i il ih); [discriminate|].
      destruct (ne && never_valid env w es b i il) eqn:En; [|discriminate].
      apply andb_true_iff in En. destruct En as [Hne Hnv].
      pose proof (surely_rel _ _ _ _ _ Wl Wh Hl Hh Hne) as Hle. simpl in Hle.
      rewrite (never_valid_sound _ _ _ _ _ _ ih _ _ _ Hnv Ho Hl Hh Hle). reflexivity.
Qed.

(** ========================================================================= *)
(** [\separated]                                                              *)
(** ========================================================================= *)

Definition hull (es : Z) (io il ih : itv) : option (Z * Z) :=
  match hull_lo es io il, hull_hi es io ih with
  | Some s, Some e => Some (s, e)
  | _, _ => None
  end.

Definition a_sep_pair (es1 : Z) (il1 ih1 : itv) (es2 : Z) (il2 ih2 : itv)
    (x y : base_id * itv) : bool :=
  negb (fst x =? fst y) ||
  ((0 <? es1) && (0 <? es2) &&
   match hull es1 (snd x) il1 ih1, hull es2 (snd y) il2 ih2 with
   | Some (s1, e1), Some (s2, e2) => (e1 <=? s2) || (e2 <=? s1)
   | _, _ => false
   end).

(** Every interval is a singleton: the concrete answer is computed. *)
Definition a_sep_exact (es1 : Z) (l1 : list (base_id * itv)) (il1 ih1 : itv)
    (es2 : Z) (l2 : list (base_id * itv)) (il2 ih2 : itv) : option bool :=
  match l1, l2 with
  | [(b1, i1)], [(b2, i2)] =>
      match IvalBitwise.is_singleton_val i1, IvalBitwise.is_singleton_val il1,
            IvalBitwise.is_singleton_val ih1, IvalBitwise.is_singleton_val i2,
            IvalBitwise.is_singleton_val il2, IvalBitwise.is_singleton_val ih2 with
      | Some o1, Some a1, Some h1, Some o2, Some a2, Some h2 =>
          Some (c_separated es1 b1 o1 a1 h1 es2 b2 o2 a2 h2)
      | _, _, _, _, _, _ => None
      end
  | _, _ => None
  end.

Definition a_separated (es1 : Z) (l1 : list (base_id * itv)) (il1 ih1 : itv)
    (es2 : Z) (l2 : list (base_id * itv)) (il2 ih2 : itv) : status :=
  if truth_is_true (IvalBackward.forward_comp IvalSpec.Lt ih1 il1)
     || truth_is_true (IvalBackward.forward_comp IvalSpec.Lt ih2 il2)
  then STrue
  else if forallb (fun x => forallb (a_sep_pair es1 il1 ih1 es2 il2 ih2 x) l2) l1
  then STrue
  else
    match a_sep_exact es1 l1 il1 ih1 es2 l2 il2 ih2 with
    | Some r => status_of_bool r
    | None => SUnknown
    end.

Lemma a_sep_pair_sound : forall es1 il1 ih1 es2 il2 ih2 b1 i1 b2 i2 o1 a1 h1 o2 a2 h2,
  a_sep_pair es1 il1 ih1 es2 il2 ih2 (b1, i1) (b2, i2) = true ->
  igamma i1 o1 -> igamma il1 a1 -> igamma ih1 h1 ->
  igamma i2 o2 -> igamma il2 a2 -> igamma ih2 h2 ->
  c_separated es1 b1 o1 a1 h1 es2 b2 o2 a2 h2 = true.
Proof.
  intros es1 il1 ih1 es2 il2 ih2 b1 i1 b2 i2 o1 a1 h1 o2 a2 h2 H Go1 Ga1 Gh1 Go2 Ga2 Gh2.
  unfold c_separated.
  destruct ((h1 <? a1) || (h2 <? a2)) eqn:Eempty; [reflexivity|].
  apply orb_false_iff in Eempty. destruct Eempty as [E1 E2].
  apply Z.ltb_ge in E1. apply Z.ltb_ge in E2.
  unfold a_sep_pair in H. simpl in H.
  destruct (negb (b1 =? b2)) eqn:Eb; [reflexivity|]. simpl in H.
  apply andb_true_iff in H. destruct H as [Hes H].
  apply andb_true_iff in Hes. destruct Hes as [Hes1 Hes2].
  apply Z.ltb_lt in Hes1. apply Z.ltb_lt in Hes2.
  unfold hull in H.
  pose proof (hull_lo_sound es1 i1 il1 o1 a1 Hes1 Go1 Ga1) as L1.
  pose proof (hull_hi_sound es1 i1 ih1 o1 h1 Hes1 Go1 Gh1) as U1.
  pose proof (hull_lo_sound es2 i2 il2 o2 a2 Hes2 Go2 Ga2) as L2.
  pose proof (hull_hi_sound es2 i2 ih2 o2 h2 Hes2 Go2 Gh2) as U2.
  destruct (hull_lo es1 i1 il1) as [s1|]; [|discriminate].
  destruct (hull_hi es1 i1 ih1) as [e1|]; [|discriminate].
  destruct (hull_lo es2 i2 il2) as [s2|]; [|discriminate].
  destruct (hull_hi es2 i2 ih2) as [e2|]; [|discriminate].
  simpl in L1, U1, L2, U2. unfold bytes_disjoint.
  apply orb_true_iff in H. apply orb_true_iff.
  assert (Q1 : o1 + a1 * es1 + (h1 - a1 + 1) * es1 = o1 + (h1 + 1) * es1) by ring.
  assert (Q2 : o2 + a2 * es2 + (h2 - a2 + 1) * es2 = o2 + (h2 + 1) * es2) by ring.
  destruct H as [H|H]; apply Z.leb_le in H; [left | right]; apply Z.leb_le;
    [rewrite Q1 | rewrite Q2]; lia.
Qed.

Theorem a_separated_sound : forall es1 l1 il1 ih1 es2 l2 il2 ih2 b1 o1 a1 h1 b2 o2 a2 h2,
  iwf il1 -> iwf ih1 -> iwf il2 -> iwf ih2 ->
  (exists i, In (b1, i) l1 /\ igamma i o1) -> igamma il1 a1 -> igamma ih1 h1 ->
  (exists i, In (b2, i) l2 /\ igamma i o2) -> igamma il2 a2 -> igamma ih2 h2 ->
  status_sound (a_separated es1 l1 il1 ih1 es2 l2 il2 ih2)
    (Some (c_separated es1 b1 o1 a1 h1 es2 b2 o2 a2 h2)).
Proof.
  intros es1 l1 il1 ih1 es2 l2 il2 ih2 b1 o1 a1 h1 b2 o2 a2 h2 W1 W2 W3 W4
    [i1 [In1 Go1]] Ga1 Gh1 [i2 [In2 Go2]] Ga2 Gh2.
  unfold a_separated.
  destruct (truth_is_true (IvalBackward.forward_comp IvalSpec.Lt ih1 il1)
            || truth_is_true (IvalBackward.forward_comp IvalSpec.Lt ih2 il2)) eqn:Ee.
  - simpl. f_equal. unfold c_separated.
    apply orb_true_iff in Ee. destruct Ee as [Ee|Ee].
    + pose proof (surely_rel _ _ _ _ _ W2 W1 Gh1 Ga1 Ee) as Hlt. simpl in Hlt.
      apply Z.ltb_lt in Hlt. rewrite Hlt. reflexivity.
    + pose proof (surely_rel _ _ _ _ _ W4 W3 Gh2 Ga2 Ee) as Hlt. simpl in Hlt.
      apply Z.ltb_lt in Hlt. rewrite Hlt. rewrite orb_true_r. reflexivity.
  - destruct (forallb (fun x => forallb (a_sep_pair es1 il1 ih1 es2 il2 ih2 x) l2) l1) eqn:Ef.
    + simpl. f_equal. rewrite forallb_forall in Ef. pose proof (Ef _ In1) as Ef1.
      rewrite forallb_forall in Ef1. pose proof (Ef1 _ In2) as Hp.
      eapply a_sep_pair_sound; eassumption.
    + destruct (a_sep_exact es1 l1 il1 ih1 es2 l2 il2 ih2) as [r|] eqn:Ex; [|exact I].
      unfold a_sep_exact in Ex.
      destruct l1 as [|[c1 j1] [|? ?]]; try discriminate.
      destruct l2 as [|[c2 j2] [|? ?]]; try discriminate.
      destruct In1 as [Q1|[]]. destruct In2 as [Q2|[]].
      inversion Q1; subst. inversion Q2; subst.
      destruct (IvalBitwise.is_singleton_val i1) as [x1|] eqn:S1; [|discriminate].
      destruct (IvalBitwise.is_singleton_val il1) as [x2|] eqn:S2; [|discriminate].
      destruct (IvalBitwise.is_singleton_val ih1) as [x3|] eqn:S3; [|discriminate].
      destruct (IvalBitwise.is_singleton_val i2) as [x4|] eqn:S4; [|discriminate].
      destruct (IvalBitwise.is_singleton_val il2) as [x5|] eqn:S5; [|discriminate].
      destruct (IvalBitwise.is_singleton_val ih2) as [x6|] eqn:S6; [|discriminate].
      inversion Ex; subst.
      rewrite (IvalBitwise.is_singleton_val_spec _ _ S1 _ Go1).
      rewrite (IvalBitwise.is_singleton_val_spec _ _ S2 _ Ga1).
      rewrite (IvalBitwise.is_singleton_val_spec _ _ S3 _ Gh1).
      rewrite (IvalBitwise.is_singleton_val_spec _ _ S4 _ Go2).
      rewrite (IvalBitwise.is_singleton_val_spec _ _ S5 _ Ga2).
      rewrite (IvalBitwise.is_singleton_val_spec _ _ S6 _ Gh2).
      apply status_of_bool_sound.
Qed.

(** ========================================================================= *)
(** [\initialized]                                                            *)
(** ========================================================================= *)

Definition a_init_base (st : astate) (bi : base_id * itv) : status :=
  match IvalBitwise.is_singleton_val (snd bi) with
  | Some o =>
      match afind (fst bi) o st with
      | Some (ACVal _) => STrue
      | Some ACUninit => SFalse
      | None => SUnknown
      end
  | None => SUnknown
  end.

Definition a_initialized (st : astate) (l : list (base_id * itv)) : status :=
  sall (a_init_base st) l.

Theorem a_initialized_sound : forall st m l b o,
  gamma_state st m -> (exists i, In (b, i) l /\ igamma i o) ->
  status_sound (a_initialized st l)
    (Some (match m b o with Some _ => true | None => false end)).
Proof.
  intros st m l b o Hst [i [Hin Hg]]. unfold a_initialized.
  destruct (sall (a_init_base st) l) eqn:Es; simpl; [| |exact I].
  - pose proof (sall_spec _ _ _ _ Es ltac:(discriminate) _ Hin) as Hb.
    unfold a_init_base in Hb. simpl in Hb.
    destruct (IvalBitwise.is_singleton_val i) as [o'|] eqn:S; [|discriminate].
    pose proof (IvalBitwise.is_singleton_val_spec _ _ S _ Hg). subst.
    destruct (afind b o' st) as [[v|]|] eqn:Ef; try discriminate.
    pose proof (Hst _ _ _ Ef) as Hc. simpl in Hc. destruct Hc as [x [-> _]]. reflexivity.
  - pose proof (sall_spec _ _ _ _ Es ltac:(discriminate) _ Hin) as Hb.
    unfold a_init_base in Hb. simpl in Hb.
    destruct (IvalBitwise.is_singleton_val i) as [o'|] eqn:S; [|discriminate].
    pose proof (IvalBitwise.is_singleton_val_spec _ _ S _ Hg). subst.
    destruct (afind b o' st) as [[v|]|] eqn:Ef; try discriminate.
    pose proof (Hst _ _ _ Ef) as Hc. simpl in Hc. rewrite Hc. reflexivity.
Qed.
