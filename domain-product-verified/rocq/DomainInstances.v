(** * DomainInstances: concrete leaf domains combined by the product.

    Three leaf domains over the cvalue integer values [vd_ival]:
    - [cvd]: the cvalue store model (bindings base -> interval; reading an
      unbound base answers bottom, as [Cvalue_domain] does for a variable
      that never entered the scope: [dbound] is "is bound");
    - [eqd]: an equality domain (pairs of bases holding equal values; it
      answers top values and only kills facts, like
      [equality_domain.ml:522-528]);
    - [taint_dom]: the taint domain (may-tainted bases,
      [taint_domain.ml]); its [dhavoc] is the verified
      [logic_assign None] ([taint_havoc_fixed], adds the base), the
      upstream identity is [taint_havoc_upstream] (issue #104).

    Each instance is proved to satisfy [DomOk]; [eqd] and [taint_dom] are
    [AbsentTop], [cvd] is not. *)

From Stdlib Require Import ZArith List Bool Lia.
From IvalVerified Require IvalSpec IvalLattice.
From ModelVerified Require Import ModelTypes.
From DomainProductVerified Require Import ProductTypes ValueProduct.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Association-list helpers                                       *)
(** ========================================================================= *)

Definition drop_base {A : Type} (b : base_id) (s : list (base_id * A)) : list (base_id * A) :=
  filter (fun p => negb (Z.eqb (fst p) b)) s.

Definition drop_bases {A : Type} (vs : list base_id) (s : list (base_id * A)) : list (base_id * A) :=
  filter (fun p => negb (zmem vs (fst p))) s.

Definition keep_bases {A : Type} (vs : list base_id) (s : list (base_id * A)) : list (base_id * A) :=
  filter (fun p => zmem vs (fst p)) s.

Fixpoint lookup {A : Type} (s : list (base_id * A)) (b : base_id) : option A :=
  match s with
  | [] => None
  | (x, t) :: rest => if Z.eqb x b then Some t else lookup rest b
  end.

Lemma lookup_in : forall (A : Type) s b (t : A), lookup s b = Some t -> In (b, t) s.
Proof.
  intros A s b t. induction s as [| [x u] rest IH]; simpl; [discriminate |].
  destruct (Z.eqb_spec x b) as [E | E]; intro H.
  - inversion H; subst. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma lookup_none : forall (A : Type) s b, lookup (A := A) s b = None -> forall t, ~ In (b, t) s.
Proof.
  intros A s b. induction s as [| [x u] rest IH]; simpl; intros H t Hin; [exact Hin |].
  destruct (Z.eqb_spec x b) as [E | E]; [discriminate |].
  destruct Hin as [Hin | Hin]; [inversion Hin; subst; contradiction | exact (IH H t Hin)].
Qed.

Lemma in_drop_base : forall (A : Type) b s x (t : A),
  In (x, t) (drop_base b s) <-> In (x, t) s /\ x <> b.
Proof.
  intros A b s x t. unfold drop_base. rewrite filter_In. simpl.
  rewrite negb_true_iff. split.
  - intros [H E]. split; [exact H |]. intro F. subst. rewrite Z.eqb_refl in E. discriminate.
  - intros [H E]. split; [exact H |]. apply Z.eqb_neq. exact E.
Qed.

Lemma in_drop_bases : forall (A : Type) vs s x (t : A),
  In (x, t) (drop_bases vs s) <-> In (x, t) s /\ ~ In x vs.
Proof.
  intros A vs s x t. unfold drop_bases. rewrite filter_In. simpl.
  rewrite negb_true_iff, zmem_false. tauto.
Qed.

Lemma in_keep_bases : forall (A : Type) vs s x (t : A),
  In (x, t) (keep_bases vs s) <-> In (x, t) s /\ In x vs.
Proof.
  intros A vs s x t. unfold keep_bases. rewrite filter_In. simpl.
  rewrite zmem_spec. tauto.
Qed.

(** ========================================================================= *)
(** Section 2: [cvd]: the cvalue store model                                  *)
(** ========================================================================= *)

Definition cv_state : Type := list (base_id * itv).

Definition cv_g (s : cv_state) (c : cst) : Prop :=
  forall x t, In (x, t) s -> ival_g t (cval c x).

Definition cv_join (a b : cv_state) : cv_state :=
  fold_right (fun p acc =>
    match lookup b (fst p) with
    | Some u => (fst p, ival_join (snd p) u) :: acc
    | None => acc
    end) [] a.

Definition cv_narrow (a b : cv_state) : option cv_state := Some (a ++ b).

Definition cv_incl (a b : cv_state) : bool :=
  forallb (fun q => existsb (fun p => Z.eqb (fst p) (fst q) && ival_incl (snd p) (snd q)) a) b.

Definition cv_bound (s : cv_state) (b : base_id) : bool :=
  match lookup s b with Some _ => true | None => false end.

(** Status of the alarm "the value is non-zero" for an interval. *)
Definition itv_nz_status (t : itv) : status :=
  match IvalSpec.min t, IvalSpec.max t with
  | Some a, Some b =>
    if 0 <? a then STrue else if b <? 0 then STrue
    else if (a =? 0) && (b =? 0) then SFalse else SUnknown
  | Some a, None => if 0 <? a then STrue else SUnknown
  | None, Some b => if b <? 0 then STrue else SUnknown
  | None, None => SUnknown
  end.

Lemma itv_nz_status_sound : forall t x, ival_g t x -> status_sound (itv_nz_status t) (x <> 0).
Proof.
  intros [mn mx r m] x [_ [Hl [Hh _]]].
  unfold itv_nz_status, IvalSpec.bound_le, IvalSpec.bound_ge in *; simpl in *.
  destruct mn as [a|], mx as [b|]; simpl;
    repeat match goal with
    | |- context [if ?c then _ else _] => let E := fresh "E" in destruct c eqn:E
    end; simpl; try exact I;
    rewrite ?Z.ltb_lt, ?Z.ltb_ge, ?andb_true_iff, ?Z.eqb_eq in *; try lia.
Qed.

Definition cv_extract (s : cv_state) (b : base_id) : option itv * status :=
  match lookup s b with
  | Some t => (Some t, itv_nz_status t)
  | None => (None, SUnknown)
  end.

Definition cv_assign (b : base_id) (srcs : list base_id) (a : itv) (s : cv_state) : option cv_state :=
  Some ((b, a) :: drop_base b s).

Definition cv_havoc (b : base_id) (s : cv_state) : cv_state :=
  (b, IvalSpec.top) :: drop_base b s.

Definition cv_assume (b : base_id) (a : itv) (s : cv_state) : option cv_state :=
  match lookup s b with
  | Some t =>
    match ival_narrow t a with
    | Some r => Some ((b, r) :: drop_base b s)
    | None => None
    end
  | None => Some ((b, a) :: s)
  end.

Definition cv_enter (vs : list base_id) (s : cv_state) : cv_state :=
  map (fun v => (v, IvalSpec.top)) vs ++ drop_bases vs s.

Definition cv_leave (vs : list base_id) (s : cv_state) : cv_state := drop_bases vs s.

Definition cv_finalize (pre post : cv_state) : option cv_state := Some post.

Definition cv_relate (bs : list base_id) (s : cv_state) : option (list base_id) := Some [].

Definition cv_filter (bs : list base_id) (s : cv_state) : cv_state := keep_bases bs s.

Definition cv_reuse (bs : list base_id) (cur out : cv_state) : cv_state :=
  keep_bases bs out ++ drop_bases bs cur.

Definition cvd : Dom vd_ival :=
  mk_dom vd_ival cv_state cv_g [] cv_join cv_join cv_narrow cv_incl cv_bound cv_extract
    cv_assign cv_havoc cv_assume cv_enter cv_leave cv_finalize cv_relate cv_filter cv_reuse.

Lemma cv_g_cons : forall x t s c, cv_g ((x, t) :: s) c <-> ival_g t (cval c x) /\ cv_g s c.
Proof.
  intros x t s c. unfold cv_g. simpl. split.
  - intros H. split; [apply H; left; reflexivity | intros y u Hin; apply H; right; exact Hin].
  - intros [H1 H2] y u [E | Hin]; [inversion E; subst; exact H1 | exact (H2 y u Hin)].
Qed.

Lemma cv_g_app : forall s1 s2 c, cv_g (s1 ++ s2) c <-> cv_g s1 c /\ cv_g s2 c.
Proof.
  intros s1 s2 c. unfold cv_g. split.
  - intros H. split; intros x t Hin; apply H; apply in_or_app; [left | right]; exact Hin.
  - intros [H1 H2] x t Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin];
      [exact (H1 x t Hin) | exact (H2 x t Hin)].
Qed.

Lemma cv_g_drop_upd : forall s c b cl, cv_g s c -> cv_g (drop_base b s) (upd c b cl).
Proof.
  intros s c b cl H x t Hin. apply in_drop_base in Hin. destruct Hin as [Hin Hne].
  unfold cval. rewrite upd_other by exact Hne. exact (H x t Hin).
Qed.

Lemma cv_join_in : forall a b x t, In (x, t) (cv_join a b) ->
  exists t0 u, In (x, t0) a /\ lookup b x = Some u /\ t = ival_join t0 u.
Proof.
  intros a b. induction a as [| [y t0] rest IH]; simpl; intros x t Hin; [contradiction |].
  destruct (lookup b y) as [u|] eqn:E.
  - destruct Hin as [Heq | Hin].
    + inversion Heq; subst. exists t0, u. split; [left; reflexivity | split; [exact E | reflexivity]].
    + destruct (IH x t Hin) as [t1 [u1 [H1 [H2 H3]]]].
      exists t1, u1. split; [right; exact H1 | split; assumption].
  - destruct (IH x t Hin) as [t1 [u1 [H1 [H2 H3]]]].
    exists t1, u1. split; [right; exact H1 | split; assumption].
Qed.

Theorem cvd_ok : DomOk cvd.
Proof.
  constructor; simpl.
  - intros c x t Hin. contradiction.
  - intros a b c Ha x t Hin. destruct (cv_join_in a b x t Hin) as [t0 [u [H1 [_ H3]]]].
    subst. apply ival_join_g. left. exact (Ha x t0 H1).
  - intros a b c Hb x t Hin. destruct (cv_join_in a b x t Hin) as [t0 [u [_ [H2 H3]]]].
    subst. apply ival_join_g. right. exact (Hb x u (lookup_in _ b x u H2)).
  - intros a b c Ha x t Hin. destruct (cv_join_in a b x t Hin) as [t0 [u [H1 [_ H3]]]].
    subst. apply ival_join_g. left. exact (Ha x t0 H1).
  - intros a b c Hb x t Hin. destruct (cv_join_in a b x t Hin) as [t0 [u [_ [H2 H3]]]].
    subst. apply ival_join_g. right. exact (Hb x u (lookup_in _ b x u H2)).
  - intros a b c Ha Hb. exists (a ++ b). split; [reflexivity |]. apply cv_g_app. split; assumption.
  - intros a b E c Ha x u Hin. unfold cv_incl in E. rewrite forallb_forall in E.
    specialize (E (x, u) Hin). apply existsb_exists in E.
    destruct E as [[y t] [Hy E]]. simpl in E. apply andb_true_iff in E. destruct E as [E1 E2].
    apply Z.eqb_eq in E1. subst y.
    exact (vok_incl vd_ival vd_ival_ok t u _ E2 (Ha x t Hy)).
  - intros s c b Hs Hb. unfold cv_bound in Hb. unfold cv_extract.
    destruct (lookup s b) as [t|] eqn:E; [| discriminate].
    exists t. simpl. split; [reflexivity |].
    pose proof (Hs b t (lookup_in _ s b t E)) as Ht.
    split; [exact Ht | exact (itv_nz_status_sound t _ Ht)].
  - intros s c b srcs a v Hs Hv. eexists. split; [reflexivity |].
    unfold cassign. apply cv_g_cons. split.
    + unfold cval. rewrite upd_same. exact Hv.
    + apply cv_g_drop_upd. exact Hs.
  - intros s c b cl Hs. unfold cv_havoc. apply cv_g_cons. split; [apply ival_top_g |].
    apply cv_g_drop_upd. exact Hs.
  - intros s c b a Hs Ha. unfold cv_assume.
    destruct (lookup s b) as [t|] eqn:E.
    + pose proof (Hs b t (lookup_in _ s b t E)) as Ht.
      destruct (vok_narrow vd_ival vd_ival_ok t a _ Ht Ha) as [r [En Hr]].
      simpl in En. rewrite En. eexists. split; [reflexivity |].
      apply cv_g_cons. split; [exact Hr |].
      intros x u Hin. apply in_drop_base in Hin. exact (Hs x u (proj1 Hin)).
    + eexists. split; [reflexivity |]. apply cv_g_cons. split; assumption.
  - intros vs s c c' Hs Hag. unfold cv_enter. apply cv_g_app. split.
    + intros x t Hin. apply in_map_iff in Hin. destruct Hin as [v [E _]].
      inversion E; subst. apply ival_top_g.
    + intros x t Hin. apply in_drop_bases in Hin. destruct Hin as [Hin Hx].
      unfold cval. rewrite <- (Hag x Hx). exact (Hs x t Hin).
  - intros vs s c c' Hs Hag x t Hin. unfold cv_leave in Hin.
    apply in_drop_bases in Hin. destruct Hin as [Hin Hx].
    unfold cval. rewrite <- (Hag x Hx). exact (Hs x t Hin).
  - intros pre post c0 c1 _ Hp. exists post. split; [reflexivity | exact Hp].
  - intros bs s c Hs x t Hin. apply in_keep_bases in Hin. exact (Hs x t (proj1 Hin)).
  - intros bs cur out ci co Hcur Hout Hag. unfold cv_reuse. apply cv_g_app. split.
    + intros x t Hin. apply in_keep_bases in Hin. exact (Hout x t (proj1 Hin)).
    + intros x t Hin. apply in_drop_bases in Hin. destruct Hin as [Hin Hx].
      unfold cval. rewrite <- (Hag x Hx). exact (Hcur x t Hin).
  - intros s c c' E Hs x t Hin. unfold cval. rewrite <- (E x). exact (Hs x t Hin).
Qed.

(** [cvd] is not [AbsentTop]: an unbound base is not readable. *)
Theorem cvd_not_absent_top : ~ AbsentTop cvd.
Proof. intros H. specialize (H [] 0). simpl in H. discriminate. Qed.

(** ========================================================================= *)
(** Section 3: [eqd]: equality domain                                         *)
(** ========================================================================= *)

Definition eq_state : Type := list (base_id * base_id).

Definition eq_g (s : eq_state) (c : cst) : Prop :=
  forall x y, In (x, y) s -> cval c x = cval c y.

Definition eq_mentions (vs : list base_id) (p : base_id * base_id) : bool :=
  zmem vs (fst p) || zmem vs (snd p).

Definition eq_kill (vs : list base_id) (s : eq_state) : eq_state :=
  filter (fun p => negb (eq_mentions vs p)) s.

Definition eq_inside (vs : list base_id) (s : eq_state) : eq_state :=
  filter (fun p => zmem vs (fst p) && zmem vs (snd p)) s.

Definition pair_eqb (p q : base_id * base_id) : bool :=
  Z.eqb (fst p) (fst q) && Z.eqb (snd p) (snd q).

Definition eq_join (a b : eq_state) : eq_state :=
  filter (fun p => existsb (pair_eqb p) b) a.

Definition eq_narrow (a b : eq_state) : option eq_state := Some (a ++ b).

Definition eq_incl (a b : eq_state) : bool :=
  forallb (fun q => existsb (pair_eqb q) a) b.

Definition eq_extract (s : eq_state) (b : base_id) : option itv * status :=
  (Some IvalSpec.top, SUnknown).

Definition eq_assign (b : base_id) (srcs : list base_id) (a : itv) (s : eq_state) : option eq_state :=
  Some (eq_kill [b] s).

Definition eq_havoc (b : base_id) (s : eq_state) : eq_state := eq_kill [b] s.

Definition eq_assume (b : base_id) (a : itv) (s : eq_state) : option eq_state := Some s.

Definition eq_finalize (pre post : eq_state) : option eq_state := Some post.

Definition eq_relate (bs : list base_id) (s : eq_state) : option (list base_id) :=
  Some (flat_map (fun p => [fst p; snd p]) (filter (eq_mentions bs) s)).

Definition eq_filter (bs : list base_id) (s : eq_state) : eq_state := eq_inside bs s.

Definition eq_reuse (bs : list base_id) (cur out : eq_state) : eq_state :=
  eq_inside bs out ++
  filter (fun p => negb (zmem bs (fst p)) && negb (zmem bs (snd p))) cur.

(** [x := y]: the equality created by a copy (the only fact [eqd] infers). *)
Definition eq_copy (x y : base_id) (s : eq_state) : eq_state :=
  if Z.eqb x y then s else (x, y) :: eq_kill [x] s.

Definition eqd : Dom vd_ival :=
  mk_dom vd_ival eq_state eq_g [] eq_join eq_join eq_narrow eq_incl (fun _ _ => true)
    eq_extract eq_assign eq_havoc eq_assume eq_kill eq_kill eq_finalize eq_relate eq_filter eq_reuse.

Lemma pair_eqb_eq : forall p q, pair_eqb p q = true -> p = q.
Proof.
  intros [a b] [c d] H. unfold pair_eqb in H. simpl in H.
  apply andb_true_iff in H. destruct H as [H1 H2].
  apply Z.eqb_eq in H1, H2. subst. reflexivity.
Qed.

Lemma eq_kill_in : forall vs s x y, In (x, y) (eq_kill vs s) ->
  In (x, y) s /\ ~ In x vs /\ ~ In y vs.
Proof.
  intros vs s x y Hin. unfold eq_kill in Hin. apply filter_In in Hin.
  destruct Hin as [Hin E]. unfold eq_mentions in E. simpl in E.
  apply negb_true_iff, orb_false_iff in E. destruct E as [E1 E2].
  apply zmem_false in E1, E2. tauto.
Qed.

Lemma eq_kill_agree : forall vs s c c', eq_g s c -> agree_out vs c c' -> eq_g (eq_kill vs s) c'.
Proof.
  intros vs s c c' Hs Hag x y Hin. apply eq_kill_in in Hin. destruct Hin as [Hin [Hx Hy]].
  unfold cval. rewrite <- (Hag x Hx), <- (Hag y Hy). exact (Hs x y Hin).
Qed.

Theorem eqd_ok : DomOk eqd.
Proof.
  constructor; simpl.
  - intros c x y Hin. contradiction.
  - intros a b c Ha x y Hin. unfold eq_join in Hin. apply filter_In in Hin. exact (Ha x y (proj1 Hin)).
  - intros a b c Hb x y Hin. unfold eq_join in Hin. apply filter_In in Hin.
    destruct Hin as [_ E]. apply existsb_exists in E. destruct E as [q [Hq E]].
    apply pair_eqb_eq in E. subst q. exact (Hb x y Hq).
  - intros a b c Ha x y Hin. unfold eq_join in Hin. apply filter_In in Hin. exact (Ha x y (proj1 Hin)).
  - intros a b c Hb x y Hin. unfold eq_join in Hin. apply filter_In in Hin.
    destruct Hin as [_ E]. apply existsb_exists in E. destruct E as [q [Hq E]].
    apply pair_eqb_eq in E. subst q. exact (Hb x y Hq).
  - intros a b c Ha Hb. exists (a ++ b). split; [reflexivity |].
    intros x y Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin];
      [exact (Ha x y Hin) | exact (Hb x y Hin)].
  - intros a b E c Ha x y Hin. unfold eq_incl in E. rewrite forallb_forall in E.
    specialize (E (x, y) Hin). apply existsb_exists in E. destruct E as [q [Hq E]].
    apply pair_eqb_eq in E. subst q. exact (Ha x y Hq).
  - intros s c b _ _. exists IvalSpec.top. simpl. split; [reflexivity |].
    split; [apply ival_top_g | exact I].
  - intros s c b srcs a v Hs Hv. eexists. split; [reflexivity |].
    apply (eq_kill_agree [b] s c); [exact Hs |].
    unfold cassign. apply agree_out_upd. left. reflexivity.
  - intros s c b cl Hs. apply (eq_kill_agree [b] s c); [exact Hs |].
    apply agree_out_upd. left. reflexivity.
  - intros s c b a Hs _. exists s. split; [reflexivity | exact Hs].
  - intros vs s c c' Hs Hag. exact (eq_kill_agree vs s c c' Hs Hag).
  - intros vs s c c' Hs Hag. exact (eq_kill_agree vs s c c' Hs Hag).
  - intros pre post c0 c1 _ Hp. exists post. split; [reflexivity | exact Hp].
  - intros bs s c Hs x y Hin. unfold eq_filter, eq_inside in Hin. apply filter_In in Hin.
    exact (Hs x y (proj1 Hin)).
  - intros bs cur out ci co Hcur Hout Hag x y Hin. unfold eq_reuse in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + unfold eq_inside in Hin. apply filter_In in Hin. exact (Hout x y (proj1 Hin)).
    + apply filter_In in Hin. destruct Hin as [Hin E]. simpl in E.
      apply andb_true_iff in E. destruct E as [E1 E2].
      apply negb_true_iff, zmem_false in E1, E2.
      unfold cval. rewrite <- (Hag x E1), <- (Hag y E2). exact (Hcur x y Hin).
  - intros s c c' E Hs x y Hin. unfold cval. rewrite <- (E x), <- (E y). exact (Hs x y Hin).
Qed.

Theorem eqd_absent_top : AbsentTop eqd.
Proof. intros s b. reflexivity. Qed.

Theorem eq_copy_sound : forall s c x y,
  eq_g s c -> eq_g (eq_copy x y s) (cassign c x [y] (cval c y)).
Proof.
  intros s c x y Hs. unfold eq_copy. destruct (Z.eqb_spec x y) as [E | E].
  - subst y. intros a b Hin. unfold cassign, cval, upd.
    destruct (Z.eqb_spec a x), (Z.eqb_spec b x); subst; simpl;
      [reflexivity | | | exact (Hs a b Hin)];
      pose proof (Hs _ _ Hin) as H; unfold cval in H; rewrite H; reflexivity.
  - intros a b [Heq | Hin].
    + inversion Heq; subst. unfold cassign, cval. rewrite upd_same, upd_other by congruence.
      reflexivity.
    + apply (eq_kill_agree [x] s c); [exact Hs | | exact Hin].
      apply agree_out_upd. left. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 4: [taint_dom]: may-taint domain                                  *)
(** ========================================================================= *)

Record taint_state : Type := mk_taint { t_all : bool; t_set : list base_id }.

Definition taint_g (s : taint_state) (c : cst) : Prop :=
  t_all s = true \/ (forall b, ctaint c b = true -> In b (t_set s)).

Definition taint_top : taint_state := mk_taint true [].
Definition taint_empty : taint_state := mk_taint false [].

Definition taint_mem (s : taint_state) (b : base_id) : bool := t_all s || zmem (t_set s) b.

Definition taint_add (vs : list base_id) (s : taint_state) : taint_state :=
  mk_taint (t_all s) (vs ++ t_set s).

Definition taint_remove (b : base_id) (s : taint_state) : taint_state :=
  mk_taint (t_all s) (filter (fun x => negb (Z.eqb x b)) (t_set s)).

Definition taint_join (a b : taint_state) : taint_state :=
  mk_taint (t_all a || t_all b) (t_set a ++ t_set b).

Definition taint_narrow (a b : taint_state) : option taint_state :=
  Some (if t_all a then b else a).

Definition taint_incl (a b : taint_state) : bool :=
  t_all b || (negb (t_all a) && forallb (zmem (t_set b)) (t_set a)).

Definition taint_extract (s : taint_state) (b : base_id) : option itv * status :=
  (Some IvalSpec.top, SUnknown).

Definition taint_assign (b : base_id) (srcs : list base_id) (a : itv) (s : taint_state)
    : option taint_state :=
  Some (if existsb (taint_mem s) srcs then taint_add [b] s else taint_remove b s).

(** [logic_assign None]: verified (#104) and upstream ([taint_domain.ml:734]). *)
Definition taint_havoc_fixed (b : base_id) (s : taint_state) : taint_state := taint_add [b] s.
Definition taint_havoc_upstream (b : base_id) (s : taint_state) : taint_state := s.

Definition taint_assume (b : base_id) (a : itv) (s : taint_state) : option taint_state := Some s.
Definition taint_finalize (pre post : taint_state) : option taint_state := Some post.
Definition taint_relate (bs : list base_id) (s : taint_state) : option (list base_id) := Some [].
Definition taint_filter (bs : list base_id) (s : taint_state) : taint_state := s.
Definition taint_reuse (bs : list base_id) (cur out : taint_state) : taint_state := out.

Definition taint_dom_with (hv : base_id -> taint_state -> taint_state) : Dom vd_ival :=
  mk_dom vd_ival taint_state taint_g taint_top taint_join taint_join taint_narrow taint_incl
    (fun _ _ => true) taint_extract taint_assign hv taint_assume taint_add taint_add
    taint_finalize taint_relate taint_filter taint_reuse.

Definition taint_dom : Dom vd_ival := taint_dom_with taint_havoc_fixed.
Definition taint_dom_upstream : Dom vd_ival := taint_dom_with taint_havoc_upstream.

Lemma taint_mem_sound : forall s c b, taint_g s c -> ctaint c b = true -> taint_mem s b = true.
Proof.
  intros s c b [Ha | Hs] Ht; unfold taint_mem; [rewrite Ha; reflexivity |].
  apply orb_true_iff. right. apply zmem_spec. exact (Hs b Ht).
Qed.

Lemma taint_add_g : forall vs s c c',
  taint_g s c -> agree_out vs c c' -> taint_g (taint_add vs s) c'.
Proof.
  intros vs s c c' [Ha | Hs] Hag; [left; exact Ha |]. right. intros b Hb. simpl.
  apply in_or_app. destruct (in_dec Z.eq_dec b vs) as [Hin | Hout]; [left; exact Hin |].
  right. apply Hs. unfold ctaint in *. rewrite (Hag b Hout). exact Hb.
Qed.

Theorem taint_dom_ok : DomOk taint_dom.
Proof.
  constructor; simpl.
  - intros c. left. reflexivity.
  - intros a b c [Ha | Ha]; [left; simpl; rewrite Ha; reflexivity |].
    right. intros x Hx. simpl. apply in_or_app. left. exact (Ha x Hx).
  - intros a b c [Hb | Hb]; [left; simpl; rewrite Hb; apply orb_true_r |].
    right. intros x Hx. simpl. apply in_or_app. right. exact (Hb x Hx).
  - intros a b c [Ha | Ha]; [left; simpl; rewrite Ha; reflexivity |].
    right. intros x Hx. simpl. apply in_or_app. left. exact (Ha x Hx).
  - intros a b c [Hb | Hb]; [left; simpl; rewrite Hb; apply orb_true_r |].
    right. intros x Hx. simpl. apply in_or_app. right. exact (Hb x Hx).
  - intros a b c Ha Hb. eexists. split; [reflexivity |].
    destruct (t_all a) eqn:E; [exact Hb | exact Ha].
  - intros a b E c Ha. unfold taint_incl in E. apply orb_true_iff in E.
    destruct E as [E | E]; [left; exact E |].
    apply andb_true_iff in E. destruct E as [E1 E2]. apply negb_true_iff in E1.
    destruct Ha as [Ha | Ha]; [congruence |]. right. intros x Hx.
    rewrite forallb_forall in E2. apply zmem_spec. exact (E2 x (Ha x Hx)).
  - intros s c b _ _. exists IvalSpec.top. simpl. split; [reflexivity |].
    split; [apply ival_top_g | exact I].
  - intros s c b srcs a v Hs _. eexists. split; [reflexivity |].
    destruct (existsb (taint_mem s) srcs) eqn:E.
    + apply (taint_add_g [b] s c); [exact Hs |]. unfold cassign. apply agree_out_upd. left. reflexivity.
    + destruct Hs as [Ha | Hs]; [left; simpl; exact Ha |]. right. intros x Hx. simpl.
      apply filter_In. unfold cassign, ctaint, upd in Hx.
      destruct (Z.eqb_spec x b) as [Exb | Exb].
      * exfalso. subst x. simpl in Hx. unfold srcs_taint in Hx.
        apply existsb_exists in Hx. destruct Hx as [y [Hy Ty]].
        assert (Hm : existsb (taint_mem s) srcs = true).
        { apply existsb_exists. exists y. split; [exact Hy |].
          apply (taint_mem_sound s c y); [right; exact Hs | exact Ty]. }
        congruence.
      * split; [exact (Hs x Hx) |].
        destruct (Z.eqb_spec x b); [contradiction | reflexivity].
  - intros s c b cl Hs. unfold taint_havoc_fixed.
    apply (taint_add_g [b] s c); [exact Hs |]. apply agree_out_upd. left. reflexivity.
  - intros s c b a Hs _. exists s. split; [reflexivity | exact Hs].
  - intros vs s c c' Hs Hag. exact (taint_add_g vs s c c' Hs Hag).
  - intros vs s c c' Hs Hag. exact (taint_add_g vs s c c' Hs Hag).
  - intros pre post c0 c1 _ Hp. exists post. split; [reflexivity | exact Hp].
  - intros bs s c Hs. exact Hs.
  - intros bs cur out ci co _ Hout _. exact Hout.
  - intros s c c' E [Ha | Hs]; [left; exact Ha |]. right. intros b Hb.
    apply Hs. unfold ctaint in *. rewrite (E b). exact Hb.
Qed.

Theorem taint_dom_absent_top : AbsentTop taint_dom.
Proof. intros s b. reflexivity. Qed.

(** The verified [logic_assign None] of the taint domain is a sound havoc. *)
Theorem taint_havoc_fixed_sound : forall s c b cl,
  taint_g s c -> taint_g (taint_havoc_fixed b s) (upd c b cl).
Proof. intros s c b cl Hs. exact (ok_havoc taint_dom taint_dom_ok s c b cl Hs). Qed.
