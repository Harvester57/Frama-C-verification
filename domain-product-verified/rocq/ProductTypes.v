(** * ProductTypes: concrete states, alarm statuses, and the abstract
    value / abstract domain contracts of the Eva domain product layer.

    Upstream (Frama-C 34.0~beta, plugins/eva/src):
    - [domains/abstract_domain.ml]: the [Abstract_domain.S] signature
      (lattice, [extract_expr]/[extract_lval], [assign], [assume],
      [logic_assign None], [enter_scope]/[leave_scope], [finalize_call],
      [relate]/[filter]/[reuse]);
    - [values/abstract_value.ml]: the [Abstract_value.S] signature;
    - [Alarmset.Status.inter] used by [Domain_product.merge].

    A concrete state maps every base to a cell [(value, tainted)]: the
    taint bit is the concrete semantics of the taint domain and is ignored
    by every other domain.  The contracts below are records of operations
    ([ValDom], [Dom]) and records of soundness obligations ([ValDomOk],
    [DomOk]); they are proof-only, the extracted code uses the monomorphic
    instances of [DomainInstances]. *)

From Stdlib Require Import ZArith List Bool Lia.
From ModelVerified Require Import ModelTypes.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Concrete cells, states, updates and agreement                  *)
(** ========================================================================= *)

Definition cell : Type := (Z * bool)%type.
Definition cst : Type := base_id -> cell.

Definition cval (c : cst) (b : base_id) : Z := fst (c b).
Definition ctaint (c : cst) (b : base_id) : bool := snd (c b).

Definition upd (c : cst) (b : base_id) (v : cell) : cst :=
  fun x => if Z.eqb x b then v else c x.

Lemma upd_same : forall c b v, upd c b v b = v.
Proof. intros c b v. unfold upd. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma upd_other : forall c b v x, x <> b -> upd c b v x = c x.
Proof.
  intros c b v x H. unfold upd. destruct (Z.eqb_spec x b); [contradiction | reflexivity].
Qed.

(** Taint of a right-hand side reading the bases [srcs]. *)
Definition srcs_taint (c : cst) (srcs : list base_id) : bool :=
  existsb (fun s => ctaint c s) srcs.

(** Concrete assignment [b := e] where [e] reads [srcs] and evaluates to [v]. *)
Definition cassign (c : cst) (b : base_id) (srcs : list base_id) (v : Z) : cst :=
  upd c b (v, srcs_taint c srcs).

Definition zmem (l : list base_id) (b : base_id) : bool := existsb (Z.eqb b) l.

Lemma zmem_spec : forall l b, zmem l b = true <-> In b l.
Proof.
  intros l b. unfold zmem. rewrite existsb_exists. split.
  - intros [x [Hin Heq]]. apply Z.eqb_eq in Heq. subst. exact Hin.
  - intros Hin. exists b. split; [exact Hin | apply Z.eqb_refl].
Qed.

Lemma zmem_false : forall l b, zmem l b = false <-> ~ In b l.
Proof.
  intros l b. split.
  - intros H Hin. apply zmem_spec in Hin. congruence.
  - intros H. destruct (zmem l b) eqn:E; [| reflexivity].
    apply zmem_spec in E. contradiction.
Qed.

(** [c] and [c'] agree on every base outside [vs]. *)
Definition agree_out (vs : list base_id) (c c' : cst) : Prop :=
  forall b, ~ In b vs -> c b = c' b.

Lemma agree_out_refl : forall vs c, agree_out vs c c.
Proof. intros vs c b _. reflexivity. Qed.

Lemma agree_out_sym : forall vs c c', agree_out vs c c' -> agree_out vs c' c.
Proof. intros vs c c' H b Hb. symmetry. exact (H b Hb). Qed.

Lemma agree_out_upd : forall vs c b v, In b vs -> agree_out vs c (upd c b v).
Proof.
  intros vs c b v Hin x Hx. rewrite upd_other; [reflexivity |].
  intro E. subst. contradiction.
Qed.

Lemma agree_out_mono : forall vs ws c c',
  (forall b, In b vs -> In b ws) -> agree_out vs c c' -> agree_out ws c c'.
Proof.
  intros vs ws c c' Hsub H b Hb. apply H. intro Hin. exact (Hb (Hsub b Hin)).
Qed.

(** ========================================================================= *)
(** Section 2: Alarm statuses ([Alarmset.Status]) and [inter]                 *)
(** ========================================================================= *)

Inductive status : Type :=
| STrue
| SFalse
| SUnknown.

(** [status_sound st P]: the status [st] is a sound verdict about [P]. *)
Definition status_sound (st : status) (P : Prop) : Prop :=
  match st with
  | STrue => P
  | SFalse => ~ P
  | SUnknown => True
  end.

(** [Alarmset.Status.inter]: [None] is [`Inconsistent]. *)
Definition status_inter (s1 s2 : status) : option status :=
  match s1, s2 with
  | SUnknown, s | s, SUnknown => Some s
  | STrue, STrue => Some STrue
  | SFalse, SFalse => Some SFalse
  | STrue, SFalse | SFalse, STrue => None
  end.

Definition status_eqb (s1 s2 : status) : bool :=
  match s1, s2 with
  | STrue, STrue | SFalse, SFalse | SUnknown, SUnknown => true
  | _, _ => false
  end.

Lemma status_eqb_eq : forall s1 s2, status_eqb s1 s2 = true <-> s1 = s2.
Proof. intros [] []; simpl; split; intro H; try reflexivity; try discriminate. Qed.

Theorem status_inter_sound : forall s1 s2 (P : Prop),
  status_sound s1 P -> status_sound s2 P ->
  exists r, status_inter s1 s2 = Some r /\ status_sound r P.
Proof.
  intros [] [] P H1 H2; simpl in *;
    first [ exists STrue; split; [reflexivity | exact H1]
          | exists STrue; split; [reflexivity | exact H2]
          | exists SFalse; split; [reflexivity | exact H1]
          | exists SFalse; split; [reflexivity | exact H2]
          | exists SUnknown; split; [reflexivity | exact I]
          | exfalso; tauto ].
Qed.

Theorem status_inter_comm : forall s1 s2, status_inter s1 s2 = status_inter s2 s1.
Proof. intros [] []; reflexivity. Qed.

Theorem status_inter_unknown_l : forall s, status_inter SUnknown s = Some s.
Proof. intros []; reflexivity. Qed.

(** ========================================================================= *)
(** Section 3: Reductness of a product evaluation ([Eval.reductness])        *)
(** ========================================================================= *)

Inductive reductness : Type :=
| Unreduced
| Reduced
| Created.

Definition reductness_eqb (r1 r2 : reductness) : bool :=
  match r1, r2 with
  | Unreduced, Unreduced | Reduced, Reduced | Created, Created => true
  | _, _ => false
  end.

(** ========================================================================= *)
(** Section 4: Abstract value contract ([Abstract_value.S], lattice part)     *)
(** ========================================================================= *)

Record ValDom : Type := mk_valdom {
  vt : Type;
  vg : vt -> Z -> Prop;
  vtop : vt;
  vjoin : vt -> vt -> vt;
  vnarrow : vt -> vt -> option vt;
  veqb : vt -> vt -> bool;
  vincl : vt -> vt -> bool
}.

Record ValDomOk (V : ValDom) : Prop := mk_valdom_ok {
  vok_top : forall x, vg V (vtop V) x;
  vok_join_l : forall a b x, vg V a x -> vg V (vjoin V a b) x;
  vok_join_r : forall a b x, vg V b x -> vg V (vjoin V a b) x;
  vok_narrow : forall a b x, vg V a x -> vg V b x ->
    exists r, vnarrow V a b = Some r /\ vg V r x;
  vok_eqb : forall a b, veqb V a b = true -> a = b;
  vok_incl : forall a b x, vincl V a b = true -> vg V a x -> vg V b x
}.

(** ========================================================================= *)
(** Section 5: Abstract domain contract ([Abstract_domain.S])                 *)
(** ========================================================================= *)

Record Dom (V : ValDom) : Type := mk_dom {
  ds : Type;
  dg : ds -> cst -> Prop;
  dtop : ds;
  djoin : ds -> ds -> ds;
  dwiden : ds -> ds -> ds;
  dnarrow : ds -> ds -> option ds;
  dincl : ds -> ds -> bool;
  dbound : ds -> base_id -> bool;
  dextract : ds -> base_id -> option (vt V) * status;
  dassign : base_id -> list base_id -> vt V -> ds -> option ds;
  dhavoc : base_id -> ds -> ds;
  dassume : base_id -> vt V -> ds -> option ds;
  denter : list base_id -> ds -> ds;
  dleave : list base_id -> ds -> ds;
  dfinalize : ds -> ds -> option ds;
  drelate : list base_id -> ds -> option (list base_id);
  dfilter : list base_id -> ds -> ds;
  dreuse : list base_id -> ds -> ds -> ds
}.

Arguments ds {V} _.
Arguments dg {V} _ _ _.
Arguments dtop {V} _.
Arguments djoin {V} _ _ _.
Arguments dwiden {V} _ _ _.
Arguments dnarrow {V} _ _ _.
Arguments dincl {V} _ _ _.
Arguments dbound {V} _ _ _.
Arguments dextract {V} _ _ _.
Arguments dassign {V} _ _ _ _ _.
Arguments dhavoc {V} _ _ _.
Arguments dassume {V} _ _ _ _.
Arguments denter {V} _ _ _.
Arguments dleave {V} _ _ _.
Arguments dfinalize {V} _ _ _.
Arguments drelate {V} _ _ _.
Arguments dfilter {V} _ _ _.
Arguments dreuse {V} _ _ _ _.

(** The read alarm carried by [dextract]: "the value of the base is
    non-zero" (the [division_by_zero] alarm of an expression [1 / b]). *)
Definition read_prop (c : cst) (b : base_id) : Prop := cval c b <> 0.

(** Soundness of one extraction answer for base [b] in concrete state [c]. *)
Definition extract_ok {V : ValDom} (ans : option (vt V) * status)
    (c : cst) (b : base_id) : Prop :=
  exists a, fst ans = Some a /\ vg V a (cval c b) /\ status_sound (snd ans) (read_prop c b).

Record DomOk {V : ValDom} (D : Dom V) : Prop := mk_dom_ok {
  ok_top : forall c, dg D (dtop D) c;
  ok_join_l : forall a b c, dg D a c -> dg D (djoin D a b) c;
  ok_join_r : forall a b c, dg D b c -> dg D (djoin D a b) c;
  ok_widen_l : forall a b c, dg D a c -> dg D (dwiden D a b) c;
  ok_widen_r : forall a b c, dg D b c -> dg D (dwiden D a b) c;
  ok_narrow : forall a b c, dg D a c -> dg D b c ->
    exists r, dnarrow D a b = Some r /\ dg D r c;
  ok_incl : forall a b, dincl D a b = true -> forall c, dg D a c -> dg D b c;
  ok_extract : forall s c b, dg D s c -> dbound D s b = true ->
    extract_ok (dextract D s b) c b;
  ok_assign : forall s c b srcs a v, dg D s c -> vg V a v ->
    exists s', dassign D b srcs a s = Some s' /\ dg D s' (cassign c b srcs v);
  ok_havoc : forall s c b cl, dg D s c -> dg D (dhavoc D b s) (upd c b cl);
  ok_assume : forall s c b a, dg D s c -> vg V a (cval c b) ->
    exists s', dassume D b a s = Some s' /\ dg D s' c;
  ok_enter : forall vs s c c', dg D s c -> agree_out vs c c' -> dg D (denter D vs s) c';
  ok_leave : forall vs s c c', dg D s c -> agree_out vs c c' -> dg D (dleave D vs s) c';
  ok_finalize : forall pre post c0 c1, dg D pre c0 -> dg D post c1 ->
    exists r, dfinalize D pre post = Some r /\ dg D r c1;
  ok_filter : forall bs s c, dg D s c -> dg D (dfilter D bs s) c;
  ok_reuse : forall bs cur out c_in c_out,
    dg D cur c_in -> dg D out c_out -> agree_out bs c_in c_out ->
    dg D (dreuse D bs cur out) c_out;
  ok_ext : forall s c c', (forall b, c b = c' b) -> dg D s c -> dg D s c'
}.

(** A domain in which every base is [bound]: an absent base carries no
    information, so reading it answers a sound (top) value.  This is the
    condition [Domain_builder.Restrict] needs (issue #105). *)
Definition AbsentTop {V : ValDom} (D : Dom V) : Prop :=
  forall s b, dbound D s b = true.

(** ========================================================================= *)
(** Section 6: Base-set lattice for [relate] ([Base.SetLattice])              *)
(** ========================================================================= *)

(** [None] is [Base.SetLattice.Top]. *)
Definition bsl_join (a b : option (list base_id)) : option (list base_id) :=
  match a, b with
  | None, _ | _, None => None
  | Some l1, Some l2 => Some (l1 ++ l2)
  end.

Definition bsl_covers (a : option (list base_id)) (x : base_id) : Prop :=
  match a with
  | None => True
  | Some l => In x l
  end.

Theorem bsl_join_covers_l : forall a b x, bsl_covers a x -> bsl_covers (bsl_join a b) x.
Proof.
  intros [l1|] [l2|] x H; simpl in *; try exact I.
  apply in_or_app. left. exact H.
Qed.

Theorem bsl_join_covers_r : forall a b x, bsl_covers b x -> bsl_covers (bsl_join a b) x.
Proof.
  intros [l1|] [l2|] x H; simpl in *; try exact I.
  apply in_or_app. right. exact H.
Qed.

Theorem bsl_join_top : forall a, bsl_join a None = None /\ bsl_join None a = None.
Proof. intros [l|]; split; reflexivity. Qed.
