(** * DomainProduct: the reduced product functor [Domain_product.Make]
    and the per-statement store combination of [Domain_store].

    Upstream (Frama-C 34.0~beta, plugins/eva/src/domains/domain_product.ml):
    - lines 45-56: [top], [is_included], [join], [widen], [narrow];
    - lines 59-87: [merge] of two [extract_expr]/[extract_lval] answers
      ([Alarmset.inter], [Value.narrow], reductness of each side);
    - lines 136-165: [update], [assign], [assume], [start_call],
      [finalize_call] threaded through both sides with bottom propagation;
    - lines 225-262: [logic_assign], [evaluate_predicate] ([`Inconsistent]
      answers [True]), [reduce_by_predicate];
    - lines 264-304: scoping, [relate] (join of base sets), [filter],
      [reuse], [overwrite];
    - lines 306-327: [Store.get_state] combining the per-side stores
      ([domain_store.ml:103-113]).

    Every operator is first defined polymorphically over the component
    operations (these are the extracted functions), then packaged as the
    [Dom] record [prod_dom D1 D2]; [prod_dom_ok] proves the whole domain
    contract of the product from the contracts of the two sides. *)

From Stdlib Require Import ZArith List Bool Lia.
From ModelVerified Require Import ModelTypes.
From DomainProductVerified Require Import ProductTypes ValueProduct.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Polymorphic product operators                                  *)
(** ========================================================================= *)

Definition dp_incl {A B : Type} (i1 : A -> A -> bool) (i2 : B -> B -> bool)
    (x y : A * B) : bool :=
  i1 (fst x) (fst y) && i2 (snd x) (snd y).

Definition dp_pair {A B : Type} (f1 : A -> A) (f2 : B -> B) (x : A * B) : A * B :=
  (f1 (fst x), f2 (snd x)).

Definition dp_opt_pair {A B : Type} (o1 : option A) (o2 : option B) : option (A * B) :=
  match o1, o2 with
  | Some l, Some r => Some (l, r)
  | _, _ => None
  end.

(** [Domain_product.merge]: [narrow] of the two values, [inter] of the two
    alarm sets, and the reductness of each side
    ([Unreduced] if the result equals that side, [Created] if that side was
    top, [Reduced] otherwise). *)
Definition dp_merge {A : Type} (narrow : A -> A -> option A) (eqb : A -> A -> bool) (top : A)
    (e1 e2 : option A * status) : option (A * (reductness * reductness)) * status :=
  match status_inter (snd e1) (snd e2) with
  | None => (None, STrue)
  | Some st =>
    match fst e1, fst e2 with
    | Some v1, Some v2 =>
      match narrow v1 v2 with
      | Some v =>
        let left := if eqb v v1 then Unreduced else if eqb v1 top then Created else Reduced in
        let right := if eqb v v2 then Unreduced else if eqb v2 top then Created else Reduced in
        (Some (v, (left, right)), st)
      | None => (None, st)
      end
    | _, _ => (None, st)
    end
  end.

Definition dp_drop_origin {A : Type} (r : option (A * (reductness * reductness)) * status)
    : option A * status :=
  (match fst r with Some (v, _) => Some v | None => None end, snd r).

Definition dp_extract {A S1 S2 : Type} (narrow : A -> A -> option A) (eqb : A -> A -> bool) (top : A)
    (ex1 : S1 -> base_id -> option A * status) (ex2 : S2 -> base_id -> option A * status)
    (s : S1 * S2) (b : base_id) : option (A * (reductness * reductness)) * status :=
  dp_merge narrow eqb top (ex1 (fst s) b) (ex2 (snd s) b).

Definition dp_assign {A S1 S2 : Type}
    (a1 : base_id -> list base_id -> A -> S1 -> option S1)
    (a2 : base_id -> list base_id -> A -> S2 -> option S2)
    (b : base_id) (srcs : list base_id) (v : A) (s : S1 * S2) : option (S1 * S2) :=
  match a1 b srcs v (fst s) with
  | None => None
  | Some l =>
    match a2 b srcs v (snd s) with
    | None => None
    | Some r => Some (l, r)
    end
  end.

Definition dp_assume {A S1 S2 : Type}
    (a1 : base_id -> A -> S1 -> option S1) (a2 : base_id -> A -> S2 -> option S2)
    (b : base_id) (v : A) (s : S1 * S2) : option (S1 * S2) :=
  dp_opt_pair (a1 b v (fst s)) (a2 b v (snd s)).

Definition dp_finalize {S1 S2 : Type}
    (f1 : S1 -> S1 -> option S1) (f2 : S2 -> S2 -> option S2)
    (pre post : S1 * S2) : option (S1 * S2) :=
  dp_opt_pair (f1 (fst pre) (fst post)) (f2 (snd pre) (snd post)).

Definition dp_relate {S1 S2 : Type}
    (r1 : list base_id -> S1 -> option (list base_id))
    (r2 : list base_id -> S2 -> option (list base_id))
    (bs : list base_id) (s : S1 * S2) : option (list base_id) :=
  bsl_join (r1 bs (fst s)) (r2 bs (snd s)).

Definition dp_reuse {S1 S2 : Type}
    (u1 : list base_id -> S1 -> S1 -> S1) (u2 : list base_id -> S2 -> S2 -> S2)
    (bs : list base_id) (cur out : S1 * S2) : S1 * S2 :=
  (u1 bs (fst cur) (fst out), u2 bs (snd cur) (snd out)).

(** [Domain_product.evaluate_predicate]: [`Inconsistent] answers [True]. *)
Definition dp_eval_pred (s1 s2 : status) : status :=
  match status_inter s1 s2 with
  | None => STrue
  | Some s => s
  end.

(** ========================================================================= *)
(** Section 2: The product domain record                                      *)
(** ========================================================================= *)

Definition prod_dom {V : ValDom} (D1 D2 : Dom V) : Dom V :=
  mk_dom V (ds D1 * ds D2)
    (fun s c => dg D1 (fst s) c /\ dg D2 (snd s) c)
    (dtop D1, dtop D2)
    (vp_join (djoin D1) (djoin D2))
    (vp_join (dwiden D1) (dwiden D2))
    (vp_narrow (dnarrow D1) (dnarrow D2))
    (dp_incl (dincl D1) (dincl D2))
    (fun s b => dbound D1 (fst s) b && dbound D2 (snd s) b)
    (fun s b => dp_drop_origin (dp_extract (vnarrow V) (veqb V) (vtop V) (dextract D1) (dextract D2) s b))
    (dp_assign (dassign D1) (dassign D2))
    (fun b => dp_pair (dhavoc D1 b) (dhavoc D2 b))
    (dp_assume (dassume D1) (dassume D2))
    (fun vs => dp_pair (denter D1 vs) (denter D2 vs))
    (fun vs => dp_pair (dleave D1 vs) (dleave D2 vs))
    (dp_finalize (dfinalize D1) (dfinalize D2))
    (dp_relate (drelate D1) (drelate D2))
    (fun bs => dp_pair (dfilter D1 bs) (dfilter D2 bs))
    (dp_reuse (dreuse D1) (dreuse D2)).

(** ========================================================================= *)
(** Section 3: Soundness of [merge] (bidirectional reduction)                 *)
(** ========================================================================= *)

Theorem dp_merge_sound : forall (V : ValDom), ValDomOk V ->
  forall e1 e2 c b,
  extract_ok (V := V) e1 c b -> extract_ok (V := V) e2 c b ->
  exists v lr st,
    dp_merge (vnarrow V) (veqb V) (vtop V) e1 e2 = (Some (v, lr), st) /\
    vg V v (cval c b) /\ status_sound st (read_prop c b).
Proof.
  intros V HV [o1 st1] [o2 st2] c b [a1 [E1 [Ha1 Hs1]]] [a2 [E2 [Ha2 Hs2]]].
  simpl in *. subst o1 o2.
  destruct (status_inter_sound st1 st2 _ Hs1 Hs2) as [st [Est Hst]].
  destruct (vok_narrow V HV a1 a2 _ Ha1 Ha2) as [v [En Hv]].
  unfold dp_merge. simpl. rewrite Est, En.
  eexists v, _, st. split; [reflexivity | split; assumption].
Qed.

Theorem dp_merge_unreduced_left : forall (V : ValDom), ValDomOk V ->
  forall e1 e2 v l r st,
  dp_merge (vnarrow V) (veqb V) (vtop V) e1 e2 = (Some (v, (l, r)), st) ->
  l = Unreduced -> fst e1 = Some v.
Proof.
  intros V HV [o1 st1] [o2 st2] v l r st E Hl. unfold dp_merge in E. simpl in *.
  destruct (status_inter st1 st2); [| discriminate].
  destruct o1 as [v1|], o2 as [v2|]; try discriminate.
  destruct (vnarrow V v1 v2) as [w|] eqn:En; [| discriminate].
  destruct (veqb V w v1) eqn:Eq.
  - inversion E; subst. rewrite (vok_eqb V HV _ _ Eq). reflexivity.
  - destruct (veqb V v1 (vtop V)); inversion E; subst; discriminate.
Qed.

Theorem dp_merge_unreduced_right : forall (V : ValDom), ValDomOk V ->
  forall e1 e2 v l r st,
  dp_merge (vnarrow V) (veqb V) (vtop V) e1 e2 = (Some (v, (l, r)), st) ->
  r = Unreduced -> fst e2 = Some v.
Proof.
  intros V HV [o1 st1] [o2 st2] v l r st E Hr. unfold dp_merge in E. simpl in *.
  destruct (status_inter st1 st2); [| discriminate].
  destruct o1 as [v1|], o2 as [v2|]; try discriminate.
  destruct (vnarrow V v1 v2) as [w|] eqn:En; [| discriminate].
  destruct (veqb V w v2) eqn:Eq.
  - inversion E; subst. rewrite (vok_eqb V HV _ _ Eq). reflexivity.
  - destruct (veqb V v2 (vtop V)); inversion E; subst; discriminate.
Qed.

(** The alarms of the product are never more numerous than those of one
    side: a side that proves the read safe makes the product prove it. *)
Theorem dp_merge_keeps_proof : forall (V : ValDom) e1 e2,
  snd e1 = STrue -> snd e2 <> SFalse ->
  snd (dp_merge (vnarrow V) (veqb V) (vtop V) e1 e2) = STrue.
Proof.
  intros V [o1 st1] [o2 st2] H1 H2. simpl in *. subst st1. unfold dp_merge. simpl.
  destruct st2; [| congruence |]; simpl;
    destruct o1, o2; try reflexivity; destruct (vnarrow V _ _); reflexivity.
Qed.

Theorem dp_eval_pred_sound : forall s1 s2 (P : Prop),
  status_sound s1 P -> status_sound s2 P -> status_sound (dp_eval_pred s1 s2) P.
Proof.
  intros s1 s2 P H1 H2. unfold dp_eval_pred.
  destruct (status_inter_sound s1 s2 P H1 H2) as [r [E Hr]]. rewrite E. exact Hr.
Qed.

(** ========================================================================= *)
(** Section 4: The product preserves the domain contract                      *)
(** ========================================================================= *)

Theorem prod_dom_ok : forall (V : ValDom) (D1 D2 : Dom V),
  ValDomOk V -> DomOk D1 -> DomOk D2 -> DomOk (prod_dom D1 D2).
Proof.
  intros V D1 D2 HV H1 H2. constructor; simpl.
  - intros c. split; [apply (ok_top D1 H1) | apply (ok_top D2 H2)].
  - intros [a1 a2] [b1 b2] c [Ha Hb]. simpl in *.
    split; [apply (ok_join_l D1 H1); exact Ha | apply (ok_join_l D2 H2); exact Hb].
  - intros [a1 a2] [b1 b2] c [Ha Hb]. simpl in *.
    split; [apply (ok_join_r D1 H1); exact Ha | apply (ok_join_r D2 H2); exact Hb].
  - intros [a1 a2] [b1 b2] c [Ha Hb]. simpl in *.
    split; [apply (ok_widen_l D1 H1); exact Ha | apply (ok_widen_l D2 H2); exact Hb].
  - intros [a1 a2] [b1 b2] c [Ha Hb]. simpl in *.
    split; [apply (ok_widen_r D1 H1); exact Ha | apply (ok_widen_r D2 H2); exact Hb].
  - intros [a1 a2] [b1 b2] c [Ha1 Ha2] [Hb1 Hb2]. simpl in *. unfold vp_narrow. simpl.
    destruct (ok_narrow D1 H1 a1 b1 c Ha1 Hb1) as [r1 [E1 Hr1]].
    destruct (ok_narrow D2 H2 a2 b2 c Ha2 Hb2) as [r2 [E2 Hr2]].
    rewrite E1, E2. exists (r1, r2). split; [reflexivity | split; assumption].
  - intros [a1 a2] [b1 b2] E c [Ha1 Ha2]. unfold dp_incl in E. simpl in *.
    apply andb_true_iff in E. destruct E as [E1 E2].
    split; [exact (ok_incl D1 H1 _ _ E1 c Ha1) | exact (ok_incl D2 H2 _ _ E2 c Ha2)].
  - intros [s1 s2] c b [Hs1 Hs2] Hb. simpl in *. apply andb_true_iff in Hb.
    destruct Hb as [Hb1 Hb2].
    destruct (dp_merge_sound V HV _ _ c b (ok_extract D1 H1 s1 c b Hs1 Hb1)
                (ok_extract D2 H2 s2 c b Hs2 Hb2)) as [v [lr [st [E [Hv Hst]]]]].
    unfold dp_drop_origin, dp_extract. simpl. rewrite E. simpl.
    exists v. split; [reflexivity | split; assumption].
  - intros [s1 s2] c b srcs a v [Hs1 Hs2] Hv. simpl in *. unfold dp_assign. simpl.
    destruct (ok_assign D1 H1 s1 c b srcs a v Hs1 Hv) as [l [E1 Hl]].
    destruct (ok_assign D2 H2 s2 c b srcs a v Hs2 Hv) as [r [E2 Hr]].
    rewrite E1, E2. exists (l, r). split; [reflexivity | split; assumption].
  - intros [s1 s2] c b cl [Hs1 Hs2]. simpl in *.
    split; [apply (ok_havoc D1 H1); exact Hs1 | apply (ok_havoc D2 H2); exact Hs2].
  - intros [s1 s2] c b a [Hs1 Hs2] Ha. simpl in *. unfold dp_assume, dp_opt_pair. simpl.
    destruct (ok_assume D1 H1 s1 c b a Hs1 Ha) as [l [E1 Hl]].
    destruct (ok_assume D2 H2 s2 c b a Hs2 Ha) as [r [E2 Hr]].
    rewrite E1, E2. exists (l, r). split; [reflexivity | split; assumption].
  - intros vs [s1 s2] c c' [Hs1 Hs2] Hag. simpl in *.
    split; [exact (ok_enter D1 H1 vs s1 c c' Hs1 Hag) | exact (ok_enter D2 H2 vs s2 c c' Hs2 Hag)].
  - intros vs [s1 s2] c c' [Hs1 Hs2] Hag. simpl in *.
    split; [exact (ok_leave D1 H1 vs s1 c c' Hs1 Hag) | exact (ok_leave D2 H2 vs s2 c c' Hs2 Hag)].
  - intros [p1 p2] [q1 q2] c0 c1 [Hp1 Hp2] [Hq1 Hq2]. simpl in *.
    unfold dp_finalize, dp_opt_pair. simpl.
    destruct (ok_finalize D1 H1 p1 q1 c0 c1 Hp1 Hq1) as [l [E1 Hl]].
    destruct (ok_finalize D2 H2 p2 q2 c0 c1 Hp2 Hq2) as [r [E2 Hr]].
    rewrite E1, E2. exists (l, r). split; [reflexivity | split; assumption].
  - intros bs [s1 s2] c [Hs1 Hs2]. simpl in *.
    split; [exact (ok_filter D1 H1 bs s1 c Hs1) | exact (ok_filter D2 H2 bs s2 c Hs2)].
  - intros bs [u1 u2] [o1 o2] ci co [Hu1 Hu2] [Ho1 Ho2] Hag. simpl in *.
    split; [exact (ok_reuse D1 H1 bs u1 o1 ci co Hu1 Ho1 Hag)
           | exact (ok_reuse D2 H2 bs u2 o2 ci co Hu2 Ho2 Hag)].
  - intros [s1 s2] c c' E [Hs1 Hs2]. simpl in *.
    split; [exact (ok_ext D1 H1 s1 c c' E Hs1) | exact (ok_ext D2 H2 s2 c c' E Hs2)].
Qed.

(** [relate] of the product covers the bases related by each side. *)
Theorem prod_relate_covers : forall (V : ValDom) (D1 D2 : Dom V) bs s x,
  (bsl_covers (drelate D1 bs (fst s)) x \/ bsl_covers (drelate D2 bs (snd s)) x) ->
  bsl_covers (drelate (prod_dom D1 D2) bs s) x.
Proof.
  intros V D1 D2 bs s x [H | H]; simpl; unfold dp_relate;
    [apply bsl_join_covers_l | apply bsl_join_covers_r]; exact H.
Qed.

(** The product is [AbsentTop] as soon as both sides are. *)
Theorem prod_absent_top : forall (V : ValDom) (D1 D2 : Dom V),
  AbsentTop D1 -> AbsentTop D2 -> AbsentTop (prod_dom D1 D2).
Proof.
  intros V D1 D2 H1 H2 s b. simpl. rewrite (H1 (fst s) b), (H2 (snd s) b). reflexivity.
Qed.

(** A bottom [narrow] of the product means the two states share no
    concrete state (lattice law of [Domain_product.narrow]). *)
Theorem prod_narrow_none_disjoint : forall (V : ValDom) (D1 D2 : Dom V),
  DomOk D1 -> DomOk D2 ->
  forall a b, dnarrow (prod_dom D1 D2) a b = None ->
  forall c, dg (prod_dom D1 D2) a c -> dg (prod_dom D1 D2) b c -> False.
Proof.
  intros V D1 D2 H1 H2 [a1 a2] [b1 b2] Hn c [Ha1 Ha2] [Hb1 Hb2]. simpl in *.
  unfold vp_narrow in Hn. simpl in Hn.
  destruct (ok_narrow D1 H1 a1 b1 c Ha1 Hb1) as [r1 [E1 _]].
  destruct (ok_narrow D2 H2 a2 b2 c Ha2 Hb2) as [r2 [E2 _]].
  rewrite E1, E2 in Hn. discriminate.
Qed.

(** ========================================================================= *)
(** Section 5: [Domain_store] combination ([Domain_product.Store.get_state])  *)
(** ========================================================================= *)

Inductive tb (A : Type) : Type :=
| TBTop : tb A
| TBBot : tb A
| TBVal : A -> tb A.

Arguments TBTop {A}.
Arguments TBBot {A}.
Arguments TBVal {A} _.

Definition tb_g {S : Type} (g : S -> cst -> Prop) (x : tb S) (c : cst) : Prop :=
  match x with
  | TBTop => True
  | TBBot => False
  | TBVal s => g s c
  end.

Definition store_get_prod {S1 S2 : Type} (top1 : S1) (top2 : S2)
    (l : tb S1) (r : tb S2) : tb (S1 * S2) :=
  match l, r with
  | TBBot, _ | _, TBBot => TBBot
  | TBVal a, TBVal b => TBVal (a, b)
  | TBVal a, TBTop => TBVal (a, top2)
  | TBTop, TBVal b => TBVal (top1, b)
  | TBTop, TBTop => TBTop
  end.

Theorem store_get_prod_sound : forall (V : ValDom) (D1 D2 : Dom V),
  DomOk D1 -> DomOk D2 ->
  forall l r c, tb_g (dg D1) l c -> tb_g (dg D2) r c ->
  tb_g (dg (prod_dom D1 D2)) (store_get_prod (dtop D1) (dtop D2) l r) c.
Proof.
  intros V D1 D2 H1 H2 [| | a] [| | b] c Hl Hr; simpl in *; try contradiction; try exact I.
  - split; [apply (ok_top D1 H1) | exact Hr].
  - split; [exact Hl | apply (ok_top D2 H2)].
  - split; assumption.
Qed.

(** [Store.callstacks]: the left store answers unless it is [`Top]. *)
Definition store_callstacks_prod {K : Type} (l r : option (list K)) : option (list K) :=
  match l with
  | None => r
  | Some _ => l
  end.

Theorem store_callstacks_prod_left : forall (K : Type) (l r : list K),
  store_callstacks_prod (Some l) (Some r) = Some l.
Proof. reflexivity. Qed.

(** The per-control-point table of [Domain_store.Make]: last [set_state]
    wins, a missing key answers [`Bottom], an uncomputed store [`Top]. *)
Fixpoint store_find {S : Type} (tbl : list (Z * S)) (k : Z) : option S :=
  match tbl with
  | [] => None
  | (k', s) :: rest => if Z.eqb k k' then Some s else store_find rest k
  end.

Definition store_get {S : Type} (computed : bool) (tbl : list (Z * S)) (k : Z) : tb S :=
  if computed then
    match store_find tbl k with
    | Some s => TBVal s
    | None => TBBot
    end
  else TBTop.

Definition store_set {S : Type} (tbl : list (Z * S)) (k : Z) (s : S) : list (Z * S) :=
  (k, s) :: tbl.

Theorem store_set_get : forall (S : Type) tbl k (s : S),
  store_get true (store_set tbl k s) k = TBVal s.
Proof. intros S tbl k s. unfold store_get, store_set. simpl. rewrite Z.eqb_refl. reflexivity. Qed.

Theorem store_set_get_other : forall (S : Type) tbl k k' (s : S), k <> k' ->
  store_get true (store_set tbl k' s) k = store_get true tbl k.
Proof.
  intros S tbl k k' s H. unfold store_get, store_set. simpl.
  destruct (Z.eqb_spec k k'); [contradiction | reflexivity].
Qed.

(** Product store and component stores agree: storing a pair in two
    tables and reading both back gives the pair. *)
Theorem store_prod_roundtrip : forall (S1 S2 : Type) (t1 : list (Z * S1)) (t2 : list (Z * S2))
    k (a : S1) (b : S2) (top1 : S1) (top2 : S2),
  store_get_prod top1 top2 (store_get true (store_set t1 k a) k)
    (store_get true (store_set t2 k b) k) = TBVal (a, b).
Proof. intros. rewrite !store_set_get. reflexivity. Qed.
