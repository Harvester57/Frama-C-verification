From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require Import IvalSpec IvalLattice IvalArith.
Open Scope Z_scope.

(** Wave 1 extended [Int_interval] operations:
    - [wf_bool] (computable well-formedness check for [Int_interval.check])
    - [make_or_bottom] well-formedness and soundness
    - [cardinal], [cardinal_zero_or_one] (exact concrete cardinality)
    - [intersects] (exact non-empty intersection test)
    - [link] (gap-checked sound under-approximation of union)
    - [add_under] (exact under-approximation of addition when [modu1 = modu2])
    - [scale_div], [scale_div_under] (C99 truncating and Euclidean division by constant)
    - [scale_rem] (C99 truncating and Euclidean remainder by constant)
    - [subdivide] (midpoint split preserving congruence, covering, and disjointness) *)

(** ========================================================================= *)
(** 1. Computable well-formedness check [wf_bool] and [make_or_bottom].       *)
(** ========================================================================= *)

Definition wf_bool (t : itv) : bool :=
  Z.ltb 0 t.(modu) &&
  Z.leb 0 t.(rem) &&
  Z.ltb t.(rem) t.(modu) &&
  (match t.(min) with
   | None => true
   | Some a => Z.eqb (Z.modulo a t.(modu)) t.(rem)
   end) &&
  (match t.(max) with
   | None => true
   | Some b => Z.eqb (Z.modulo b t.(modu)) t.(rem)
   end) &&
  (match t.(min), t.(max) with
   | Some a, Some b => Z.leb a b
   | _, _ => true
   end).

Theorem wf_bool_iff : forall t, wf_bool t = true <-> wf t.
Proof.
  intros [mn mx r m].
  unfold wf_bool, wf; simpl.
  rewrite !andb_true_iff.
  rewrite Z.ltb_lt, Z.leb_le, Z.ltb_lt.
  destruct mn as [a|], mx as [b|]; simpl;
    rewrite ?Z.eqb_eq, ?Z.leb_le; intuition lia.
Qed.

Theorem make_or_bottom_wf : forall mn mx r m t,
  0 < m ->
  0 <= r < m ->
  (match mn with None => Logic.True | Some a => Z.modulo a m = r end) ->
  (match mx with None => Logic.True | Some b => Z.modulo b m = r end) ->
  make_or_bottom mn mx r m = Value t ->
  wf t.
Proof.
  intros mn mx r m t Hm Hr Hmn Hmx Heq.
  unfold make_or_bottom in Heq.
  destruct mn as [a|], mx as [b|].
  - destruct (Z.gtb_spec a b) as [Hgt | Hle]; [discriminate |].
    inversion Heq; subst; clear Heq.
    unfold wf; simpl. repeat split; try lia; assumption.
  - inversion Heq; subst; clear Heq.
    unfold wf; simpl. repeat split; try lia; try exact I; assumption.
  - inversion Heq; subst; clear Heq.
    unfold wf; simpl. repeat split; try lia; try exact I; assumption.
  - inversion Heq; subst; clear Heq.
    unfold wf; simpl. repeat split; try lia; exact I.
Qed.

Theorem make_or_bottom_sound : forall mn mx r m x,
  0 < m ->
  0 <= r < m ->
  (match mn with None => Logic.True | Some a => Z.modulo a m = r end) ->
  (match mx with None => Logic.True | Some b => Z.modulo b m = r end) ->
  ((bound_le mn x /\ bound_ge mx x /\ Z.modulo x m = r) <->
   match make_or_bottom mn mx r m with
   | Bottom => Logic.False
   | Value t => gamma t x
   end).
Proof.
  intros mn mx r m x Hm Hr Hmn Hmx.
  unfold make_or_bottom, gamma, bound_le, bound_ge; simpl.
  destruct mn as [a|], mx as [b|]; simpl.
  - destruct (Z.gtb_spec a b) as [Hgt | Hle]; simpl; intuition lia.
  - simpl; tauto.
  - simpl; tauto.
  - simpl; tauto.
Qed.

(** ========================================================================= *)
(** 2. Exact cardinality: [cardinal] and [cardinal_zero_or_one].              *)
(** ========================================================================= *)

Definition cardinal (t : itv) : option Z :=
  match t.(min), t.(max) with
  | Some mn, Some mx => Some (ediv_eucl (mx - mn) t.(modu) + 1)
  | _, _ => None
  end.

Definition cardinal_zero_or_one (t : itv) : bool :=
  match t.(min), t.(max) with
  | Some mn, Some mx => Z.eqb mn mx
  | _, _ => false
  end.

Lemma nodup_map_inj : forall {A B : Type} (f : A -> B) (l : list A),
  (forall x y, f x = f y -> x = y) ->
  NoDup l ->
  NoDup (map f l).
Proof.
  intros A B f l Hinj Hnd. induction Hnd as [| a l' Hnotin _ IH]; simpl.
  - constructor.
  - constructor; [| exact IH].
    intros Hin. apply in_map_iff in Hin.
    destruct Hin as [y [Heq Hy]]. apply Hinj in Heq. subst. exact (Hnotin Hy).
Qed.

Lemma nodup_map_arith_prog : forall a m n,
  0 < m ->
  NoDup (map (fun k => a + Z.of_nat k * m) (seq 0 n)).
Proof.
  intros a m n Hm.
  apply nodup_map_inj.
  - intros i j Hij. nia.
  - apply seq_NoDup.
Qed.

Theorem cardinal_bounded_exact : forall t c,
  wf t ->
  cardinal t = Some c ->
  1 <= c /\
  exists l : list Z,
    NoDup l /\
    Z.of_nat (length l) = c /\
    (forall x, In x l <-> gamma t x).
Proof.
  intros [mn mx r m] c [Hm [Hr [Hmn [Hmx Hord]]]] Hcard.
  unfold cardinal in Hcard; simpl in *.
  destruct mn as [a|]; [| discriminate].
  destruct mx as [b|]; [| discriminate].
  inversion Hcard; subst c; clear Hcard.
  rewrite ediv_eucl_pos by exact Hm.
  assert (Hdiv_ba : Z.divide m (b - a)).
  { apply mod_eq_iff_divide; [exact Hm |]. congruence. }
  destruct Hdiv_ba as [q Hq].
  assert (Hq0 : 0 <= q) by nia.
  assert (Hdiv_eq : (b - a) / m = q).
  { rewrite Hq, Z.div_mul by lia. reflexivity. }
  rewrite Hdiv_eq.
  split; [lia |].
  exists (map (fun k => a + Z.of_nat k * m) (seq 0 (Z.to_nat (q + 1)))).
  split; [apply nodup_map_arith_prog; exact Hm |].
  split; [rewrite length_map, length_seq, Z2Nat.id by lia; reflexivity |].
  intros x; split.
  - intros Hin.
    apply in_map_iff in Hin.
    destruct Hin as [k [Hx Hk]].
    apply in_seq in Hk.
    unfold gamma, bound_le, bound_ge; simpl.
    assert (HkZ : 0 <= Z.of_nat k <= q) by lia.
    repeat split; try nia.
    rewrite <- Hx, Z.mod_add by lia. exact Hmn.
  - intros [Hax [Hxb Hxm]].
    unfold bound_le, bound_ge in Hax, Hxb; simpl in Hax, Hxb, Hxm.
    apply in_map_iff.
    assert (Hdiv_xa : Z.divide m (x - a)).
    { apply mod_eq_iff_divide; [exact Hm |]. congruence. }
    destruct Hdiv_xa as [k Hk].
    assert (Hk0 : 0 <= k <= q) by nia.
    exists (Z.to_nat k).
    split.
    + rewrite Z2Nat.id by lia. lia.
    + apply in_seq. lia.
Qed.

Theorem cardinal_none_unbounded : forall t,
  wf t ->
  cardinal t = None ->
  forall n : nat,
    exists l : list Z,
      NoDup l /\
      length l = n /\
      (forall x, In x l -> gamma t x).
Proof.
  intros [mn mx r m] [Hm [Hr [Hmn [Hmx Hord]]]] Hcard n.
  unfold cardinal in Hcard; simpl in *.
  destruct mn as [a|], mx as [b|]; try discriminate.
  - (* [a .. +oo] *)
    exists (map (fun k => a + Z.of_nat k * m) (seq 0 n)).
    split; [apply nodup_map_arith_prog; exact Hm |].
    split; [rewrite length_map, length_seq; reflexivity |].
    intros x Hin. apply in_map_iff in Hin.
    destruct Hin as [k [Hx _]].
    unfold gamma, bound_le, bound_ge; simpl.
    repeat split; try nia.
    rewrite <- Hx, Z.mod_add by lia. exact Hmn.
  - (* [-oo .. b] *)
    exists (map (fun k => b - Z.of_nat k * m) (seq 0 n)).
    split; [apply nodup_map_inj; [intros i j Hij; nia | apply seq_NoDup] |].
    split; [rewrite length_map, length_seq; reflexivity |].
    intros x Hin. apply in_map_iff in Hin.
    destruct Hin as [k [Hx _]].
    unfold gamma, bound_le, bound_ge; simpl.
    repeat split; try nia.
    rewrite <- Hx.
    replace (b - Z.of_nat k * m) with (b + (- Z.of_nat k) * m) by lia.
    rewrite Z.mod_add by lia. exact Hmx.
  - (* [-oo .. +oo] *)
    exists (map (fun k => r + Z.of_nat k * m) (seq 0 n)).
    split; [apply nodup_map_arith_prog; exact Hm |].
    split; [rewrite length_map, length_seq; reflexivity |].
    intros x Hin. apply in_map_iff in Hin.
    destruct Hin as [k [Hx _]].
    unfold gamma, bound_le, bound_ge; simpl.
    repeat split.
    rewrite <- Hx, Z.mod_add by lia. apply Z.mod_small. exact Hr.
Qed.

Theorem cardinal_zero_or_one_spec : forall t,
  wf t ->
  (cardinal_zero_or_one t = true <->
   forall x y, gamma t x -> gamma t y -> x = y).
Proof.
  intros [mn mx r m] [Hm [Hr [Hmn [Hmx Hord]]]].
  unfold cardinal_zero_or_one; simpl.
  destruct mn as [a|], mx as [b|]; simpl in *.
  - rewrite Z.eqb_eq. split.
    + intros -> x y [Hax [Hxb _]] [Hay [Hyb _]].
      unfold bound_le, bound_ge in *; simpl in *. lia.
    + intros Huniq.
      apply Huniq; unfold gamma, bound_le, bound_ge; simpl; repeat split; lia.
  - split; [discriminate | intros Huniq].
    assert (H1 : gamma (mk_itv (Some a) None r m) a).
    { unfold gamma, bound_le, bound_ge; simpl. repeat split; try lia; exact I. }
    assert (H2 : gamma (mk_itv (Some a) None r m) (a + m)).
    { unfold gamma, bound_le, bound_ge; simpl.
      repeat split; try lia; try exact I.
      replace (a + m) with (a + 1 * m) by lia.
      rewrite Z.mod_add by lia. exact Hmn. }
    specialize (Huniq a (a + m) H1 H2). lia.
  - split; [discriminate | intros Huniq].
    assert (H1 : gamma (mk_itv None (Some b) r m) b).
    { unfold gamma, bound_le, bound_ge; simpl. repeat split; try lia; exact I. }
    assert (H2 : gamma (mk_itv None (Some b) r m) (b - m)).
    { unfold gamma, bound_le, bound_ge; simpl.
      repeat split; try lia; try exact I.
      replace (b - m) with (b + (-1) * m) by lia.
      rewrite Z.mod_add by lia. exact Hmx. }
    specialize (Huniq b (b - m) H1 H2). lia.
  - split; [discriminate | intros Huniq].
    assert (H1 : gamma (mk_itv None None r m) r).
    { unfold gamma, bound_le, bound_ge; simpl.
      repeat split; try exact I. apply Z.mod_small. exact Hr. }
    assert (H2 : gamma (mk_itv None None r m) (r + m)).
    { unfold gamma, bound_le, bound_ge; simpl.
      repeat split; try exact I.
      replace (r + m) with (r + 1 * m) by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. exact Hr. }
    specialize (Huniq r (r + m) H1 H2). lia.
Qed.

Theorem cardinal_zero_or_one_iff_cardinal_one : forall t,
  wf t ->
  (cardinal_zero_or_one t = true <-> cardinal t = Some 1).
Proof.
  intros [mn mx r m] [Hm [Hr [Hmn [Hmx Hord]]]].
  unfold cardinal_zero_or_one, cardinal; simpl in *.
  destruct mn as [a|], mx as [b|]; simpl in *; try (split; discriminate).
  rewrite Z.eqb_eq, ediv_eucl_pos by exact Hm.
  assert (Hdiv : Z.divide m (b - a)).
  { apply mod_eq_iff_divide; [exact Hm |]. congruence. }
  destruct Hdiv as [q Hq].
  rewrite Hq, Z.div_mul by lia.
  split; intros H.
  - subst b. f_equal. nia.
  - inversion H. nia.
Qed.

(** ========================================================================= *)
(** 3. Exact intersection test [intersects].                                  *)
(** ========================================================================= *)

Definition intersects (t1 t2 : itv) : bool :=
  match narrow t1 t2 with
  | Bottom => false
  | Value _ => true
  end.

Theorem intersects_iff : forall t1 t2,
  wf t1 -> wf t2 ->
  (intersects t1 t2 = true <-> exists x, gamma t1 x /\ gamma t2 x).
Proof.
  intros t1 t2 Hwf1 Hwf2.
  unfold intersects.
  destruct (narrow t1 t2) as [| r] eqn:Hnar.
  - split; [discriminate |].
    intros [x [Hx1 Hx2]].
    pose proof (narrow_sound t1 t2 Hwf1 Hwf2 x Hx1 Hx2) as Hs.
    rewrite Hnar in Hs. destruct Hs as [t [Ht _]]. discriminate.
  - split; [intros _ | intros _; reflexivity].
    pose proof (narrow_wf t1 t2 r Hwf1 Hwf2 Hnar) as Hwfr.
    destruct (wf_nonempty r Hwfr) as [x Hxr].
    exists x. exact (narrow_complete t1 t2 r Hwf1 Hwf2 Hnar x Hxr).
Qed.

(** ========================================================================= *)
(** 4. Under-approximation of union [link] (gap-checked).                     *)
(** ========================================================================= *)

Definition no_gap_bound (mx mn : option Z) (m : Z) : bool :=
  match mx, mn with
  | Some b, Some a => Z.leb a (b + m)
  | _, _ => true
  end.

Definition link (t1 t2 : itv) : itv :=
  if Z.eqb t1.(rem) t2.(rem) &&
     Z.eqb t1.(modu) t2.(modu) &&
     no_gap_bound t1.(max) t2.(min) t1.(modu) &&
     no_gap_bound t2.(max) t1.(min) t1.(modu)
  then
    mk_itv
      (min_min t1.(min) t2.(min))
      (max_max t1.(max) t2.(max))
      t1.(rem)
      t1.(modu)
  else t1.

Theorem link_wf : forall t1 t2,
  wf t1 -> wf t2 -> wf (link t1 t2).
Proof.
  intros [mn1 mx1 r1 m1] [mn2 mx2 r2 m2] Hwf1 Hwf2.
  unfold link; simpl.
  destruct (Z.eqb r1 r2 && Z.eqb m1 m2 &&
            no_gap_bound mx1 mn2 m1 && no_gap_bound mx2 mn1 m1) eqn:Hcond;
    [| exact Hwf1].
  rewrite !andb_true_iff in Hcond.
  destruct Hcond as [[[Hr_eq Hm_eq] _] _].
  apply Z.eqb_eq in Hr_eq. apply Z.eqb_eq in Hm_eq.
  subst r2 m2.
  destruct Hwf1 as [Hm1 [Hr1 [Hmn1 [Hmx1 Hord1]]]].
  destruct Hwf2 as [_ [_ [Hmn2 [Hmx2 Hord2]]]].
  simpl in *.
  unfold wf, min_min, max_max; simpl.
  repeat split; try lia.
  - destruct mn1 as [a1|], mn2 as [a2|]; simpl in *; try exact I.
    destruct (Z.min_spec a1 a2) as [[_ ->] | [_ ->]]; assumption.
  - destruct mx1 as [b1|], mx2 as [b2|]; simpl in *; try exact I.
    destruct (Z.max_spec b1 b2) as [[_ ->] | [_ ->]]; assumption.
  - destruct mn1 as [a1|], mn2 as [a2|], mx1 as [b1|], mx2 as [b2|];
      simpl in *; try exact I; lia.
Qed.

Lemma no_strict_between_mod : forall m r u x v,
  0 < m ->
  Z.modulo u m = r ->
  Z.modulo x m = r ->
  Z.modulo v m = r ->
  u < x -> x < v -> v <= u + m ->
  Logic.False.
Proof.
  intros m r u x v Hm Hu Hx Hv Hux Hxv Hvu.
  assert (Hd1 : Z.divide m (x - u)) by (apply mod_eq_iff_divide; [exact Hm | congruence]).
  assert (Hd2 : Z.divide m (v - x)) by (apply mod_eq_iff_divide; [exact Hm | congruence]).
  destruct Hd1 as [k1 Hk1], Hd2 as [k2 Hk2].
  assert (Hk1_ge : 1 <= k1) by nia.
  assert (Hk2_ge : 1 <= k2) by nia.
  nia.
Qed.

Theorem link_sound : forall t1 t2,
  wf t1 -> wf t2 ->
  forall x, gamma (link t1 t2) x -> gamma t1 x \/ gamma t2 x.
Proof.
  intros [mn1 mx1 r1 m1] [mn2 mx2 r2 m2] Hwf1 Hwf2 x Hx.
  unfold link in Hx; simpl in Hx.
  destruct (Z.eqb r1 r2 && Z.eqb m1 m2 &&
            no_gap_bound mx1 mn2 m1 && no_gap_bound mx2 mn1 m1) eqn:Hcond.
  - rewrite !andb_true_iff in Hcond.
    destruct Hcond as [[[Hr_eq Hm_eq] Hg12] Hg21].
    apply Z.eqb_eq in Hr_eq. apply Z.eqb_eq in Hm_eq.
    subst r2 m2.
    destruct Hwf1 as [Hm1 [Hr1 [Hmn1 [Hmx1 Hord1]]]].
    destruct Hwf2 as [_ [_ [Hmn2 [Hmx2 Hord2]]]].
    destruct Hx as [Hlo [Hhi Hmod]].
    unfold min_min, max_max, bound_le, bound_ge, no_gap_bound in *; simpl in *.
    unfold gamma, bound_le, bound_ge; simpl.
    (* Check if x lies in t1; otherwise no-gap forces x into t2. *)
    destruct mn1 as [a1|].
    + destruct (Z.lt_ge_cases x a1) as [Hlt | Hge].
      * (* x < a1: must be in t2 *)
        right. repeat split; [| | exact Hmod].
        -- destruct mn2 as [a2|]; [lia | exact I].
        -- destruct mx2 as [b2|]; [| exact I].
           apply Z.leb_le in Hg21.
           destruct (Z.le_gt_cases x b2) as [Hle | Hgt]; [exact Hle |].
           exfalso. apply (no_strict_between_mod m1 r1 b2 x a1); try assumption; lia.
      * (* a1 <= x: check mx1 *)
        destruct mx1 as [b1|].
        -- destruct (Z.le_gt_cases x b1) as [Hle | Hgt].
           ++ left. repeat split; assumption.
           ++ (* b1 < x: must be in t2 *)
              right. repeat split; [| | exact Hmod].
              ** destruct mn2 as [a2|]; [| exact I].
                 apply Z.leb_le in Hg12.
                 destruct (Z.le_gt_cases a2 x) as [Hle2 | Hgt2]; [exact Hle2 |].
                 exfalso. apply (no_strict_between_mod m1 r1 b1 x a2); try assumption; lia.
              ** destruct mx2 as [b2|]; [lia | exact I].
        -- left. repeat split; [exact Hge | exact Hmod].
    + (* mn1 = None *)
      destruct mx1 as [b1|].
      * destruct (Z.le_gt_cases x b1) as [Hle | Hgt].
        -- left. repeat split; [exact Hle | exact Hmod].
        -- right. repeat split; [| | exact Hmod].
           ++ destruct mn2 as [a2|]; [| exact I].
              apply Z.leb_le in Hg12.
              destruct (Z.le_gt_cases a2 x) as [Hle2 | Hgt2]; [exact Hle2 |].
              exfalso. apply (no_strict_between_mod m1 r1 b1 x a2); try assumption; lia.
           ++ destruct mx2 as [b2|]; [lia | exact I].
      * left. repeat split; exact Hmod.
  - left. exact Hx.
Qed.

(** ========================================================================= *)
(** 5. Under-approximation of addition [add_under].                           *)
(** ========================================================================= *)

Definition add_under (t1 t2 : itv) : or_bottom itv :=
  if Z.eqb t1.(modu) t2.(modu) then
    let m := t1.(modu) in
    let r := Z.modulo (t1.(rem) + t2.(rem)) m in
    let mn := opt_map2 Z.add t1.(min) t2.(min) in
    let mx := opt_map2 Z.add t1.(max) t2.(max) in
    Value (mk_itv mn mx r m)
  else
    Bottom.

Theorem add_under_wf : forall t1 t2 res,
  wf t1 -> wf t2 ->
  add_under t1 t2 = Value res ->
  wf res.
Proof.
  intros [mn1 mx1 r1 m1] [mn2 mx2 r2 m2] res
         [Hm1 [Hr1 [Hmn1 [Hmx1 Hord1]]]]
         [Hm2 [Hr2 [Hmn2 [Hmx2 Hord2]]]] Hres.
  unfold add_under in Hres; simpl in *.
  destruct (Z.eqb_spec m1 m2) as [<- | Hneq]; [| discriminate].
  inversion Hres; subst res; clear Hres.
  pose proof (Z.mod_pos_bound (r1 + r2) m1 Hm1) as Hr.
  unfold wf, opt_map2; simpl.
  repeat split; try lia.
  - destruct mn1 as [a1|], mn2 as [a2|]; simpl in *; try exact I.
    rewrite <- Zplus_mod_idemp_l, <- Zplus_mod_idemp_r, Hmn1, Hmn2. reflexivity.
  - destruct mx1 as [b1|], mx2 as [b2|]; simpl in *; try exact I.
    rewrite <- Zplus_mod_idemp_l, <- Zplus_mod_idemp_r, Hmx1, Hmx2. reflexivity.
  - destruct mn1 as [a1|], mn2 as [a2|], mx1 as [b1|], mx2 as [b2|];
      simpl in *; try exact I; lia.
Qed.

Theorem add_under_sound : forall t1 t2 res,
  wf t1 -> wf t2 ->
  add_under t1 t2 = Value res ->
  forall z, gamma res z ->
  exists x y, gamma t1 x /\ gamma t2 y /\ x + y = z.
Proof.
  intros [mn1 mx1 r1 m1] [mn2 mx2 r2 m2] res
         [Hm1 [Hr1 [Hmn1 [Hmx1 Hord1]]]]
         [Hm2 [Hr2 [Hmn2 [Hmx2 Hord2]]]] Hres z Hz.
  unfold add_under in Hres; simpl in *.
  destruct (Z.eqb_spec m1 m2) as [<- | Hneq]; [| discriminate].
  inversion Hres; subst res; clear Hres.
  destruct Hz as [Hzlo [Hzhi Hzmod]].
  unfold opt_map2, bound_le, bound_ge in *; simpl in *.
  (* Helper: for any x with x mod m1 = r1, (z - x) mod m1 = r2. *)
  assert (Hy_mod : forall x, Z.modulo x m1 = r1 -> Z.modulo (z - x) m1 = r2).
  { intros x Hxm.
    rewrite <- (Z.mod_small r2 m1 Hr2).
    apply mod_eq_iff_divide; [exact Hm1 |].
    pose proof (Z.div_mod x m1 ltac:(lia)) as Hdx.
    pose proof (Z.div_mod z m1 ltac:(lia)) as Hdz.
    pose proof (Z.div_mod (r1 + r2) m1 ltac:(lia)) as Hdr.
    rewrite Hxm in Hdx. rewrite Hzmod in Hdz.
    exists (Z.div z m1 - Z.div (r1 + r2) m1 - Z.div x m1). lia. }
  assert (Hx_from_y : forall y, Z.modulo y m1 = r2 -> Z.modulo (z - y) m1 = r1).
  { intros y Hym.
    rewrite <- (Z.mod_small r1 m1 Hr1).
    apply mod_eq_iff_divide; [exact Hm1 |].
    pose proof (Z.div_mod y m1 ltac:(lia)) as Hdy.
    pose proof (Z.div_mod z m1 ltac:(lia)) as Hdz.
    pose proof (Z.div_mod (r1 + r2) m1 ltac:(lia)) as Hdr.
    rewrite Hym in Hdy. rewrite Hzmod in Hdz.
    exists (Z.div z m1 - Z.div (r1 + r2) m1 - Z.div y m1). lia. }
  assert (Hzm_eq : forall u, Z.modulo u m1 = r1 ->
    Z.modulo (z - u) m1 = r2 /\ u + (z - u) = z).
  { intros u Hu. split; [apply Hy_mod; exact Hu | lia]. }
  (* Uniform case analysis on the four optional bounds. *)
  destruct mn1 as [a1|], mx1 as [b1|], mn2 as [a2|], mx2 as [b2|]; simpl in *;
    try (exists a1, (z - a1); unfold gamma, bound_le, bound_ge; simpl;
         repeat split; try lia; try exact Hmn1; apply Hy_mod; exact Hmn1);
    try (exists b1, (z - b1); unfold gamma, bound_le, bound_ge; simpl;
         repeat split; try lia; try exact Hmx1; apply Hy_mod; exact Hmx1);
    try (exists (z - a2), a2; unfold gamma, bound_le, bound_ge; simpl;
         repeat split; try lia; try exact Hmn2; apply Hx_from_y; exact Hmn2);
    try (exists (z - b2), b2; unfold gamma, bound_le, bound_ge; simpl;
         repeat split; try lia; try exact Hmx2; apply Hx_from_y; exact Hmx2).
  - (* [a1..b1] + [a2..b2]: pick x = Z.max a1 (z - b2) *)
    set (x := Z.max a1 (z - b2)).
    assert (Hxm : Z.modulo x m1 = r1).
    { unfold x. destruct (Z.max_spec a1 (z - b2)) as [[_ ->] | [_ ->]];
        [apply Hx_from_y; exact Hmx2 | exact Hmn1]. }
    exists x, (z - x). unfold gamma, bound_le, bound_ge; simpl.
    repeat split; try lia; try exact Hxm; apply Hy_mod; exact Hxm.
  - (* [a1..+oo] + [-oo..b2]: pick x = Z.max a1 (z - b2) *)
    set (x := Z.max a1 (z - b2)).
    assert (Hxm : Z.modulo x m1 = r1).
    { unfold x. destruct (Z.max_spec a1 (z - b2)) as [[_ ->] | [_ ->]];
        [apply Hx_from_y; exact Hmx2 | exact Hmn1]. }
    exists x, (z - x). unfold gamma, bound_le, bound_ge; simpl.
    repeat split; try lia; try exact Hxm; apply Hy_mod; exact Hxm.
  - (* [-oo..b1] + [a2..+oo]: pick x = Z.min b1 (z - a2) *)
    set (x := Z.min b1 (z - a2)).
    assert (Hxm : Z.modulo x m1 = r1).
    { unfold x. destruct (Z.min_spec b1 (z - a2)) as [[_ ->] | [_ ->]];
        [exact Hmx1 | apply Hx_from_y; exact Hmn2]. }
    exists x, (z - x). unfold gamma, bound_le, bound_ge; simpl.
    repeat split; try lia; try exact Hxm; apply Hy_mod; exact Hxm.
  - (* [-oo..+oo] + [-oo..+oo]: pick x = r1 *)
    exists r1, (z - r1). unfold gamma, bound_le, bound_ge; simpl.
    assert (Hr1m : Z.modulo r1 m1 = r1) by (apply Z.mod_small; exact Hr1).
    repeat split; try lia; try exact Hr1m; apply Hy_mod; exact Hr1m.
Qed.

(** ========================================================================= *)
(** 6. Constant division: [scale_div] and [scale_div_under].                  *)
(** ========================================================================= *)

Definition all_positives (t : itv) : bool :=
  match t.(min) with
  | None => false
  | Some m => Z.geb m 0
  end.

Definition all_negatives (t : itv) : bool :=
  match t.(max) with
  | None => false
  | Some m => Z.leb m 0
  end.

Definition div_op (pos : bool) (a f : Z) : Z :=
  if pos then ediv_eucl a f else Z.quot a f.

Definition scale_div_exact_cond (pos : bool) (f : Z) (t : itv) : bool :=
  (all_negatives t || pos || all_positives t || Z.eqb (erem_eucl t.(rem) f) 0) &&
  Z.eqb (erem_eucl t.(modu) f) 0.

Definition scale_div (pos : bool) (f : Z) (t : itv) : itv :=
  if Z.eqb f 0 then top
  else
    let div_f a := div_op pos a f in
    let '(r', m') :=
      if scale_div_exact_cond pos f t then
        let m' := Z.abs (div_f t.(modu)) in
        let r0 := if all_negatives t then t.(rem) - t.(modu) else t.(rem) in
        (Z.modulo (div_f r0) m', m')
      else (0, 1)
    in
    let dmn := option_map div_f t.(min) in
    let dmx := option_map div_f t.(max) in
    let '(mn', mx') := if Z.gtb f 0 then (dmn, dmx) else (dmx, dmn) in
    mk_itv mn' mx' r' m'.

Definition scale_div_under (pos : bool) (f : Z) (t : itv) : or_bottom itv :=
  if Z.eqb f 0 then Bottom
  else if scale_div_exact_cond pos f t then
    let div_f a := div_op pos a f in
    let m' := Z.abs (div_f t.(modu)) in
    let r0 := if all_negatives t then t.(rem) - t.(modu) else t.(rem) in
    let r' := Z.modulo (div_f r0) m' in
    let dmn := option_map div_f t.(min) in
    let dmx := option_map div_f t.(max) in
    let '(mn', mx') := if Z.gtb f 0 then (dmn, dmx) else (dmx, dmn) in
    Value (mk_itv mn' mx' r' m')
  else Bottom.

(** Helper lemmas for [div_op] monotonicity and exact affine behavior. *)

Lemma ediv_eucl_mono_pos : forall a b f,
  0 < f -> a <= b -> ediv_eucl a f <= ediv_eucl b f.
Proof.
  intros a b f Hf Hab.
  rewrite !ediv_eucl_pos by exact Hf.
  apply Z.div_le_mono; assumption.
Qed.

Lemma ediv_eucl_anti_neg : forall a b f,
  f < 0 -> a <= b -> ediv_eucl b f <= ediv_eucl a f.
Proof.
  intros a b f Hf Hab.
  rewrite !ediv_eucl_neg by exact Hf.
  assert (H : Z.div a (- f) <= Z.div b (- f)) by (apply Z.div_le_mono; lia).
  lia.
Qed.

Lemma quot_mono_pos : forall a b f,
  0 < f -> a <= b -> Z.quot a f <= Z.quot b f.
Proof.
  intros a b f Hf Hab.
  apply Z.quot_le_mono; assumption.
Qed.

Lemma quot_anti_neg : forall a b f,
  f < 0 -> a <= b -> Z.quot b f <= Z.quot a f.
Proof.
  intros a b f Hf Hab.
  set (g := - f).
  replace f with (- g) by (unfold g; lia).
  rewrite !Z.quot_opp_r by (unfold g; lia).
  assert (H : Z.quot a g <= Z.quot b g) by (apply Z.quot_le_mono; unfold g; lia).
  lia.
Qed.

Lemma div_op_mono_pos : forall pos a b f,
  0 < f -> a <= b -> div_op pos a f <= div_op pos b f.
Proof.
  intros [] a b f Hf Hab; simpl.
  - apply ediv_eucl_mono_pos; assumption.
  - apply quot_mono_pos; assumption.
Qed.

Lemma div_op_anti_neg : forall pos a b f,
  f < 0 -> a <= b -> div_op pos b f <= div_op pos a f.
Proof.
  intros [] a b f Hf Hab; simpl.
  - apply ediv_eucl_anti_neg; assumption.
  - apply quot_anti_neg; assumption.
Qed.

Lemma erem_eucl_zero_divide : forall a f,
  f <> 0 -> erem_eucl a f = 0 -> Z.divide f a.
Proof.
  intros a f Hf Hrem.
  pose proof (ediv_eucl_spec a f Hf) as [Hdm _].
  rewrite Hrem in Hdm.
  exists (ediv_eucl a f). lia.
Qed.

Lemma div_op_mul_exact : forall pos k f,
  f <> 0 -> div_op pos (k * f) f = k.
Proof.
  intros [] k f Hf; simpl.
  - destruct (Z.lt_ge_cases 0 f) as [Hpos | Hneg].
    + rewrite ediv_eucl_pos by exact Hpos. apply Z.div_mul; lia.
    + assert (Hfn : f < 0) by lia.
      rewrite ediv_eucl_neg by exact Hfn.
      replace (k * f) with ((- k) * (- f)) by lia.
      rewrite Z.div_mul by lia. lia.
  - apply Z.quot_mul; exact Hf.
Qed.

Lemma div_op_ediv_add_mul : forall x k f,
  f <> 0 -> ediv_eucl (x + k * f) f = ediv_eucl x f + k.
Proof.
  intros x k f Hf.
  destruct (Z.lt_ge_cases 0 f) as [Hpos | Hneg].
  - rewrite !ediv_eucl_pos by exact Hpos. apply Z.div_add; lia.
  - assert (Hfn : f < 0) by lia.
    rewrite !ediv_eucl_neg by exact Hfn.
    replace (x + k * f) with (x + (- k) * (- f)) by lia.
    rewrite Z.div_add by lia. lia.
Qed.

Lemma quot_add_mul_nonneg : forall a b k f,
  f <> 0 ->
  0 <= a -> 0 <= b -> a = k * f ->
  Z.quot (a + b) f = k + Z.quot b f.
Proof.
  intros a b k f Hf Ha Hb Hkf.
  destruct (Z.lt_ge_cases 0 f) as [Hpos | Hneg].
  - rewrite !Z.quot_div_nonneg by lia.
    rewrite Hkf, Z.add_comm, Z.div_add by lia. lia.
  - assert (Hfn : f < 0) by lia.
    set (g := - f).
    replace f with (- g) by (unfold g; lia).
    rewrite !Z.quot_opp_r by (unfold g; lia).
    rewrite !Z.quot_div_nonneg by (unfold g; lia).
    replace a with ((- k) * g) by (unfold g; lia).
    rewrite Z.add_comm, Z.div_add by (unfold g; lia). lia.
Qed.

Lemma quot_add_mul_nonpos : forall a b k f,
  f <> 0 ->
  a <= 0 -> b <= 0 -> a = k * f ->
  Z.quot (a + b) f = k + Z.quot b f.
Proof.
  intros a b k f Hf Ha Hb Hkf.
  assert (Hopp : Z.quot (- (a + b)) f = (- k) + Z.quot (- b) f).
  { replace (- (a + b)) with ((- a) + (- b)) by lia.
    apply quot_add_mul_nonneg; lia. }
  rewrite !Z.quot_opp_l in Hopp by exact Hf.
  lia.
Qed.

(** Key exact-affine lemma for [scale_div_exact_cond]:
    whenever [scale_div_exact_cond pos f t = true] and [f <> 0],
    writing [s := div_op pos t.(modu) f] (so [|s| = m' > 0] and [t.(modu) = s * f]),
    for EVERY [x] in [gamma t], writing [x = q * t.(modu) + r0] (where [r0] is
    [rem - modu] if [all_negatives t] else [rem]), we have:
      [div_op pos x f = q * s + div_op pos r0 f]. *)

Lemma scale_div_affine : forall pos f t,
  wf t -> f <> 0 ->
  scale_div_exact_cond pos f t = true ->
  let m := t.(modu) in
  let r := t.(rem) in
  let r0 := if all_negatives t then r - m else r in
  let s := div_op pos m f in
  let m' := Z.abs s in
  0 < m' /\
  m = s * f /\
  (forall x, gamma t x ->
    exists q, x = q * m + r0 /\ div_op pos x f = q * s + div_op pos r0 f) /\
  (forall q,
    let x := q * m + r0 in
    bound_le t.(min) x -> bound_ge t.(max) x ->
    gamma t x /\ div_op pos x f = q * s + div_op pos r0 f).
Proof.
  intros pos f [mn mx r m] [Hm [Hr [Hmn [Hmx Hord]]]] Hf Hcond.
  simpl in *.
  unfold scale_div_exact_cond in Hcond; simpl in Hcond.
  rewrite andb_true_iff, Z.eqb_eq in Hcond.
  destruct Hcond as [Hsign Hdivm_rem].
  pose proof (erem_eucl_zero_divide m f Hf Hdivm_rem) as [s0 Hs0].
  set (r0 := if all_negatives (mk_itv mn mx r m) then r - m else r).
  set (s := div_op pos m f).
  assert (Hs_eq : s = s0).
  { unfold s. rewrite Hs0. apply div_op_mul_exact. exact Hf. }
  assert (Hm_sf : m = s * f) by (rewrite Hs_eq; exact Hs0).
  assert (Hm'_pos : 0 < Z.abs s) by nia.
  (* Helper: for any x with gamma t x, x = q * m + r0 for a unique q. *)
  assert (Hdecomp : forall x, Z.modulo x m = r -> exists q, x = q * m + r0).
  { intros x Hxm.
    pose proof (Z.div_mod x m ltac:(lia)) as Hdm. rewrite Hxm in Hdm.
    unfold r0. destruct (all_negatives (mk_itv mn mx r m)).
    - exists (Z.div x m + 1). lia.
    - exists (Z.div x m). lia. }
  assert (Hr0_mod : forall q, Z.modulo (q * m + r0) m = r).
  { intros q. unfold r0.
    destruct (all_negatives (mk_itv mn mx r m)).
    - replace (q * m + (r - m)) with (r + (q - 1) * m) by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. exact Hr.
    - replace (q * m + r) with (r + q * m) by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. exact Hr. }
  (* Core affine equality for any q such that x = q * m + r0 lies in [mn..mx]. *)
  assert (Haff : forall q,
    bound_le mn (q * m + r0) -> bound_ge mx (q * m + r0) ->
    div_op pos (q * m + r0) f = q * s + div_op pos r0 f).
  { intros q Hlo Hhi.
    rewrite !orb_true_iff in Hsign.
    destruct Hsign as [[[Hneg | Hpos] | Hallpos] | Hexact].
    - (* all_negatives t = true *)
      unfold r0 in *. rewrite Hneg in *.
      unfold all_negatives in Hneg; simpl in Hneg.
      destruct mx as [b|]; [| discriminate].
      apply Z.leb_le in Hneg.
      unfold bound_ge in Hhi; simpl in Hhi.
      destruct pos; simpl.
      + replace (q * m + (r - m)) with ((r - m) + (q * s) * f) by nia.
        rewrite div_op_ediv_add_mul by exact Hf. lia.
      + (* x = q * m + (r - m) <= b <= 0.
           If r = 0: r - m = -m, q * m <= m, so x = (q - 1) * m is exact multiple of f!
           If r > 0: since b <= 0 and b mod m = r > 0, b <= r - m < 0, so q * m <= 0 and r - m < 0! *)
        destruct (Z.eq_dec r 0) as [-> | Hrnz].
        * replace (q * m + (0 - m)) with (((q - 1) * s) * f) by nia.
          replace (0 - m) with ((- s) * f) by nia.
          rewrite !Z.quot_mul by exact Hf. lia.
        * assert (Hb_neg : b < 0).
          { destruct (Z.eq_dec b 0) as [-> | Hbnz]; [rewrite Z.mod_0_l in Hmx; lia | lia]. }
          assert (Hq_le : q <= 0) by nia.
          assert (Hqm_le : q * m <= 0) by nia.
          apply quot_add_mul_nonpos; nia.
    - (* pos = true *)
      subst pos. simpl.
      replace (q * m + r0) with (r0 + (q * s) * f) by nia.
      rewrite div_op_ediv_add_mul by exact Hf. lia.
    - (* all_positives t = true *)
      unfold all_positives in Hallpos; simpl in Hallpos.
      destruct mn as [a|]; [| discriminate].
      apply Z.geb_le in Hallpos.
      unfold bound_le in Hlo; simpl in Hlo.
      (* Note: all_negatives could still be true if t = [0..0], in which case r = 0. *)
      destruct (all_negatives (mk_itv (Some a) mx r m)) eqn:Hneg.
      + unfold all_negatives in Hneg; simpl in Hneg.
        destruct mx as [b|]; [| discriminate].
        apply Z.leb_le in Hneg.
        assert (Ha0 : a = 0) by lia. subst a.
        assert (Hb0 : b = 0) by lia. subst b.
        assert (Hr0 : r = 0) by (rewrite Z.mod_0_l in Hmn; lia).
        unfold r0. change (all_negatives (mk_itv (Some 0) (Some 0) r m)) with true. cbv iota.
        rewrite Hr0.
        replace (q * m + (0 - m)) with (((q - 1) * s) * f) by nia.
        replace (0 - m) with ((- s) * f) by nia.
        rewrite !div_op_mul_exact by exact Hf. lia.
      + assert (Hr0_eq : r0 = r).
        { unfold r0, all_negatives in *; simpl in *.
          destruct mx as [b|]; [try rewrite Hneg |]; reflexivity. }
        rewrite Hr0_eq in Hlo, Hhi |- *.
        destruct pos; simpl.
        * replace (q * m + r) with (r + (q * s) * f) by nia.
          rewrite div_op_ediv_add_mul by exact Hf. lia.
        * assert (Hq_ge : 0 <= q) by nia.
          assert (Hqm_ge : 0 <= q * m) by nia.
          apply quot_add_mul_nonneg; nia.
    - (* exact: erem_eucl r f = 0 *)
      apply Z.eqb_eq in Hexact.
      pose proof (erem_eucl_zero_divide r f Hf Hexact) as [t0 Ht0].
      unfold r0. destruct (all_negatives (mk_itv mn mx r m)).
      + replace (q * m + (r - m)) with ((q * s + (t0 - s)) * f) by nia.
        replace (r - m) with ((t0 - s) * f) by nia.
        rewrite !div_op_mul_exact by exact Hf. lia.
      + replace (q * m + r) with ((q * s + t0) * f) by nia.
        replace r with (t0 * f) by lia.
        rewrite !div_op_mul_exact by exact Hf. lia. }
  split; [exact Hm'_pos |].
  split; [exact Hm_sf |].
  split.
  - intros x [Hlo [Hhi Hxm]].
    destruct (Hdecomp x Hxm) as [q ->].
    exists q. split; [reflexivity | apply Haff; assumption].
  - intros q Hlo Hhi. split.
    + unfold gamma; simpl. repeat split; [exact Hlo | exact Hhi | apply Hr0_mod].
    + apply Haff; assumption.
Qed.

Lemma mod_add_abs_s : forall q s a,
  s <> 0 -> Z.modulo (q * s + a) (Z.abs s) = Z.modulo a (Z.abs s).
Proof.
  intros q s a Hs.
  destruct (Z.lt_ge_cases 0 s) as [Hpos | Hneg].
  - replace (q * s + a) with (a + q * Z.abs s) by lia.
    apply Z.mod_add. lia.
  - replace (q * s + a) with (a + (- q) * Z.abs s) by lia.
    apply Z.mod_add. lia.
Qed.

Theorem scale_div_wf : forall pos f t,
  wf t -> wf (scale_div pos f t).
Proof.
  intros pos f t Hwf.
  unfold scale_div.
  destruct (Z.eqb_spec f 0) as [-> | Hf]; [apply top_wf |].
  destruct (scale_div_exact_cond pos f t) eqn:Hcond.
  - pose proof (scale_div_affine pos f t Hwf Hf Hcond)
      as [Hm'_pos [Hm_sf [Hto _]]].
    assert (Hmod_ok : forall x, gamma t x ->
      Z.modulo (div_op pos x f) (Z.abs (div_op pos t.(modu) f)) =
      Z.modulo (div_op pos (if all_negatives t then t.(rem) - t.(modu) else t.(rem)) f)
               (Z.abs (div_op pos t.(modu) f))).
    { intros x Hx.
      destruct (Hto x Hx) as [q [_ Hdiv]].
      rewrite Hdiv. apply mod_add_abs_s. lia. }
    destruct t as [mn mx r m]; destruct Hwf as [Hm [Hr [Hmn [Hmx Hord]]]]; simpl in *.
    pose proof (Z.mod_pos_bound
      (div_op pos (if all_negatives (mk_itv mn mx r m) then r - m else r) f)
      (Z.abs (div_op pos m f)) Hm'_pos) as Hr'.
    destruct (Z.gtb_spec f 0) as [Hfpos | Hfneg]; unfold wf; simpl;
      repeat split; try lia.
    + destruct mn as [a|]; simpl; [| exact I].
      apply Hmod_ok. unfold gamma, bound_le, bound_ge; simpl.
      destruct mx as [b|]; simpl in *; repeat split; lia.
    + destruct mx as [b|]; simpl; [| exact I].
      apply Hmod_ok. unfold gamma, bound_le, bound_ge; simpl.
      destruct mn as [a|]; simpl in *; repeat split; lia.
    + destruct mn as [a|], mx as [b|]; simpl in *; try exact I.
      apply div_op_mono_pos; lia.
    + destruct mx as [b|]; simpl; [| exact I].
      apply Hmod_ok. unfold gamma, bound_le, bound_ge; simpl.
      destruct mn as [a|]; simpl in *; repeat split; lia.
    + destruct mn as [a|]; simpl; [| exact I].
      apply Hmod_ok. unfold gamma, bound_le, bound_ge; simpl.
      destruct mx as [b|]; simpl in *; repeat split; lia.
    + destruct mx as [b|], mn as [a|]; simpl in *; try exact I.
      apply div_op_anti_neg; lia.
  - destruct t as [mn mx r m]; destruct Hwf as [Hm [Hr [Hmn [Hmx Hord]]]]; simpl in *.
    destruct (Z.gtb_spec f 0) as [Hfpos | Hfneg]; unfold wf; simpl;
      repeat split; try lia;
      try (destruct mn as [a|]; simpl; [apply Z.mod_1_r | exact I]);
      try (destruct mx as [b|]; simpl; [apply Z.mod_1_r | exact I]);
      destruct mn as [a|], mx as [b|]; simpl in *; try exact I;
      [apply div_op_mono_pos | apply div_op_anti_neg]; lia.
Qed.

Theorem scale_div_sound : forall pos f t,
  wf t -> f <> 0 ->
  forall x, gamma t x -> gamma (scale_div pos f t) (div_op pos x f).
Proof.
  intros pos f t Hwf Hf x Hx.
  unfold scale_div.
  destruct (Z.eqb_spec f 0) as [-> | _]; [lia |].
  destruct (scale_div_exact_cond pos f t) eqn:Hcond.
  - pose proof (scale_div_affine pos f t Hwf Hf Hcond)
      as [Hm'_pos [Hm_sf [Hto _]]].
    destruct (Hto x Hx) as [q [_ Hdiv]].
    destruct t as [mn mx r m]; destruct Hx as [Hlo [Hhi Hxm]]; simpl in *.
    destruct (Z.gtb_spec f 0) as [Hfpos | Hfneg];
      unfold gamma, bound_le, bound_ge in *; simpl in *;
      repeat split.
    + destruct mn as [a|]; simpl in *; [apply div_op_mono_pos; lia | exact I].
    + destruct mx as [b|]; simpl in *; [apply div_op_mono_pos; lia | exact I].
    + rewrite Hdiv. apply mod_add_abs_s. lia.
    + destruct mx as [b|]; simpl in *; [apply div_op_anti_neg; lia | exact I].
    + destruct mn as [a|]; simpl in *; [apply div_op_anti_neg; lia | exact I].
    + rewrite Hdiv. apply mod_add_abs_s. lia.
  - destruct t as [mn mx r m]; destruct Hx as [Hlo [Hhi Hxm]]; simpl in *.
    destruct (Z.gtb_spec f 0) as [Hfpos | Hfneg];
      unfold gamma, bound_le, bound_ge in *; simpl in *;
      repeat split; try apply Z.mod_1_r.
    + destruct mn as [a|]; simpl in *; [apply div_op_mono_pos; lia | exact I].
    + destruct mx as [b|]; simpl in *; [apply div_op_mono_pos; lia | exact I].
    + destruct mx as [b|]; simpl in *; [apply div_op_anti_neg; lia | exact I].
    + destruct mn as [a|]; simpl in *; [apply div_op_anti_neg; lia | exact I].
Qed.

Theorem scale_div_under_wf : forall pos f t res,
  wf t ->
  scale_div_under pos f t = Value res ->
  wf res.
Proof.
  intros pos f t res Hwf Hres.
  unfold scale_div_under in Hres.
  destruct (Z.eqb_spec f 0) as [-> | Hf]; [discriminate |].
  destruct (scale_div_exact_cond pos f t) eqn:Hcond; [| discriminate].
  assert (Heq : res = scale_div pos f t).
  { unfold scale_div.
    destruct (Z.eqb_spec f 0); [lia |].
    rewrite Hcond.
    destruct (Z.gtb f 0); inversion Hres; reflexivity. }
  rewrite Heq. apply scale_div_wf. exact Hwf.
Qed.

Theorem scale_div_under_sound : forall pos f t res,
  wf t -> f <> 0 ->
  scale_div_under pos f t = Value res ->
  forall y, gamma res y ->
  exists x, gamma t x /\ div_op pos x f = y.
Proof.
  intros pos f t res Hwf Hf Hres y Hy.
  unfold scale_div_under in Hres.
  destruct (Z.eqb_spec f 0) as [-> | _]; [lia |].
  destruct (scale_div_exact_cond pos f t) eqn:Hcond; [| discriminate].
  pose proof (scale_div_affine pos f t Hwf Hf Hcond)
    as [Hm'_pos [Hm_sf [Hto Hfrom]]].
  set (r0 := if all_negatives t then t.(rem) - t.(modu) else t.(rem)).
  set (s := div_op pos t.(modu) f).
  set (m' := Z.abs s).
  assert (Hres_eq : res =
    let dmn := option_map (fun a => div_op pos a f) t.(min) in
    let dmx := option_map (fun a => div_op pos a f) t.(max) in
    let '(mn', mx') := if Z.gtb f 0 then (dmn, dmx) else (dmx, dmn) in
    mk_itv mn' mx' (Z.modulo (div_op pos r0 f) m') m').
  { destruct (Z.gtb f 0); inversion Hres; reflexivity. }
  rewrite Hres_eq in Hy. clear Hres Hres_eq.
  destruct t as [mn mx r m]; destruct Hwf as [Hm [Hr [Hmn [Hmx Hord]]]].
  simpl in *.
  (* Extract q from y == div_op pos r0 f (mod m'). *)
  assert (Hymod : Z.modulo y m' = Z.modulo (div_op pos r0 f) m').
  { destruct (Z.gtb f 0); destruct Hy as [_ [_ Hy_m]]; exact Hy_m. }
  apply mod_eq_iff_divide in Hymod; [| exact Hm'_pos].
  destruct Hymod as [k Hk].
  set (q := if Z.gtb f 0 then k else - k).
  assert (Hs_sign : if Z.gtb f 0 then s = m' else s = - m').
  { destruct (Z.gtb_spec f 0) as [Hfpos | Hfneg]; unfold m'; nia. }
  assert (Hy_eq : y = q * s + div_op pos r0 f).
  { unfold q. destruct (Z.gtb f 0); nia. }
  (* Show x = q * m + r0 lies in [mn..mx]. *)
  assert (Hlo : bound_le mn (q * m + r0)).
  { destruct mn as [a|]; [| exact I].
    assert (Ha_in : gamma (mk_itv (Some a) mx r m) a).
    { unfold gamma, bound_le, bound_ge; simpl.
      destruct mx as [b|]; simpl in *; repeat split; lia. }
    destruct (Hto a Ha_in) as [qa [Ha_eq Ha_div]].
    unfold bound_le; simpl.
    destruct (Z.gtb_spec f 0) as [Hfpos | Hfneg];
      destruct Hy as [Hylo [Hyhi _]]; unfold bound_le, bound_ge, r0, s, m' in *; simpl in *;
      nia. }
  assert (Hhi : bound_ge mx (q * m + r0)).
  { destruct mx as [b|]; [| exact I].
    assert (Hb_in : gamma (mk_itv mn (Some b) r m) b).
    { unfold gamma, bound_le, bound_ge; simpl.
      destruct mn as [a|]; simpl in *; repeat split; lia. }
    destruct (Hto b Hb_in) as [qb [Hb_eq Hb_div]].
    unfold bound_ge; simpl.
    destruct (Z.gtb_spec f 0) as [Hfpos | Hfneg];
      destruct Hy as [Hylo [Hyhi _]]; unfold bound_le, bound_ge, r0, s, m' in *; simpl in *;
      nia. }
  destruct (Hfrom q Hlo Hhi) as [Hx_in Hx_div].
  exists (q * m + r0). split; [exact Hx_in | unfold r0, s in *; lia].
Qed.

Theorem scale_div_under_exact : forall pos f t,
  f <> 0 ->
  scale_div_exact_cond pos f t = true ->
  scale_div_under pos f t = Value (scale_div pos f t).
Proof.
  intros pos f t Hf Hcond.
  unfold scale_div_under, scale_div.
  destruct (Z.eqb_spec f 0) as [-> | _]; [lia |].
  rewrite Hcond.
  destruct (Z.gtb f 0); reflexivity.
Qed.

Theorem scale_div_under_complete : forall pos f t,
  wf t -> f <> 0 ->
  scale_div_exact_cond pos f t = true ->
  exists res,
    scale_div_under pos f t = Value res /\
    forall x, gamma t x -> gamma res (div_op pos x f).
Proof.
  intros pos f t Hwf Hf Hcond.
  exists (scale_div pos f t).
  split.
  - exact (scale_div_under_exact pos f t Hf Hcond).
  - intros x Hx. exact (scale_div_sound pos f t Hwf Hf x Hx).
Qed.

(** ========================================================================= *)
(** 7. Constant remainder: [scale_rem].                                       *)
(** ========================================================================= *)

Definition rem_op (pos : bool) (a f : Z) : Z :=
  if pos then erem_eucl a f else Z.rem a f.

Definition scale_rem (pos : bool) (f : Z) (t : itv) : itv :=
  if Z.eqb f 0 then top
  else
    let f' := Z.abs f in
    let rem_f a := rem_op pos a f' in
    let m' := Z.gcd f' t.(modu) in
    let r' := Z.modulo t.(rem) m' in
    let '(binf, bsup) :=
      if pos then
        (round_up_to_r 0 r' m', round_down_to_r (f' - 1) r' m')
      else
        let mn0 := if all_positives t then 0 else - (f' - 1) in
        let mx0 := if all_negatives t then 0 else f' - 1 in
        (round_up_to_r mn0 r' m', round_down_to_r mx0 r' m')
    in
    let '(mn_rem, mx_rem) :=
      match t.(min), t.(max) with
      | Some mn, Some mx =>
        let div_f a := div_op pos a f' in
        if Z.eqb (div_f mn) (div_f mx)
        then (rem_f mn, rem_f mx)
        else (binf, bsup)
      | _, _ => (binf, bsup)
      end
    in
    mk_itv (Some mn_rem) (Some mx_rem) r' m'.

Lemma rem_op_abs : forall pos x f,
  f <> 0 -> rem_op pos x (Z.abs f) = rem_op pos x f.
Proof.
  intros [] x f Hf; simpl.
  - unfold erem_eucl.
    destruct (Z.gtb_spec f 0) as [Hpos | Hnpos].
    + rewrite Z.abs_eq by lia.
      destruct (Z.gtb_spec f 0); [reflexivity | lia].
    + destruct (Z.ltb_spec f 0) as [Hneg | Hnneg]; [| lia].
      rewrite Z.abs_neq by lia.
      destruct (Z.gtb_spec (- f) 0); [reflexivity | lia].
  - destruct (Z.lt_ge_cases f 0) as [Hneg | Hpos].
    + rewrite Z.abs_neq by lia. apply Z.rem_opp_r. exact Hf.
    + rewrite Z.abs_eq by lia. reflexivity.
Qed.

Lemma rem_op_div_identity : forall pos x f,
  0 < f -> x = f * div_op pos x f + rem_op pos x f.
Proof.
  intros [] x f Hf; simpl.
  - pose proof (ediv_eucl_spec x f ltac:(lia)) as [Hdm _]. exact Hdm.
  - pose proof (Z.quot_rem' x f) as Hqr. lia.
Qed.

Lemma rem_op_mod_gcd : forall pos x f r m,
  0 < f -> 0 < m ->
  Z.modulo x m = r ->
  let g := Z.gcd f m in
  Z.modulo (rem_op pos x f) g = Z.modulo r g.
Proof.
  intros pos x f r m Hf Hm Hxm g.
  assert (Hg : 0 < g) by (apply gcd_pos_l; exact Hf).
  assert (Hdf : Z.divide g f) by apply Z.gcd_divide_l.
  assert (Hdm : Z.divide g m) by apply Z.gcd_divide_r.
  pose proof (rem_op_div_identity pos x f Hf) as Hid.
  assert (Heq1 : Z.modulo (rem_op pos x f) g = Z.modulo x g).
  { apply mod_eq_iff_divide; [exact Hg |].
    destruct Hdf as [kf Hkf].
    exists (- kf * div_op pos x f). nia. }
  rewrite Heq1, <- (mod_of_mod_divide x m g Hm Hg Hdm), Hxm.
  reflexivity.
Qed.

Lemma rem_op_bounds_eucl : forall x f,
  0 < f -> 0 <= erem_eucl x f <= f - 1.
Proof.
  intros x f Hf.
  pose proof (ediv_eucl_spec x f ltac:(lia)) as [_ Hb].
  lia.
Qed.

Lemma rem_op_bounds_trunc : forall x f,
  0 < f ->
  - (f - 1) <= Z.rem x f <= f - 1 /\
  (0 <= x -> 0 <= Z.rem x f) /\
  (x <= 0 -> Z.rem x f <= 0).
Proof.
  intros x f Hf.
  destruct (Z.lt_ge_cases x 0) as [Hxneg | Hxpos].
  - pose proof (Z.rem_bound_pos (- x) f ltac:(lia) Hf) as Hb.
    rewrite Z.rem_opp_l in Hb by lia.
    repeat split; lia.
  - destruct (Z.eq_dec x 0) as [-> | Hxnz].
    + rewrite Z.rem_0_l by lia. repeat split; lia.
    + pose proof (Z.rem_bound_pos x f Hxpos Hf).
      repeat split; lia.
Qed.

Theorem scale_rem_wf : forall pos f t,
  wf t -> wf (scale_rem pos f t).
Proof.
  intros pos f [mn mx r m] [Hm [Hr [Hmn [Hmx Hord]]]].
  unfold scale_rem; simpl.
  destruct (Z.eqb_spec f 0) as [-> | Hf]; [apply top_wf |].
  set (f' := Z.abs f).
  assert (Hf' : 0 < f') by (unfold f'; lia).
  set (m' := Z.gcd f' m).
  assert (Hm' : 0 < m') by (apply gcd_pos_l; exact Hf').
  set (r' := Z.modulo r m').
  pose proof (Z.mod_pos_bound r m' Hm') as Hr'.
  assert (Hm'_le_f' : m' <= f').
  { apply Z.divide_pos_le; [exact Hf' | apply Z.gcd_divide_l]. }
  (* Fallback bounds [binf <= bsup] and congruence. *)
  assert (Hfallback :
    let '(binf, bsup) :=
      if pos then
        (round_up_to_r 0 r' m', round_down_to_r (f' - 1) r' m')
      else
        let mn0 := if all_positives (mk_itv mn mx r m) then 0 else - (f' - 1) in
        let mx0 := if all_negatives (mk_itv mn mx r m) then 0 else f' - 1 in
        (round_up_to_r mn0 r' m', round_down_to_r mx0 r' m')
    in
    Z.modulo binf m' = r' /\ Z.modulo bsup m' = r' /\ binf <= bsup).
  { destruct pos.
    - repeat split.
      + apply round_up_to_r_mod; assumption.
      + apply round_down_to_r_mod; assumption.
      + assert (H1 : round_up_to_r 0 r' m' <= r').
        { apply round_up_to_r_least; [exact Hm' | exact Hr' | lia | apply Z.mod_small; exact Hr']. }
        assert (H2 : r' <= round_down_to_r (f' - 1) r' m').
        { apply round_down_to_r_greatest; [exact Hm' | exact Hr' | lia | apply Z.mod_small; exact Hr']. }
        lia.
    - repeat split.
      + apply round_up_to_r_mod; assumption.
      + apply round_down_to_r_mod; assumption.
      + destruct (all_positives (mk_itv mn mx r m)) eqn:Hpos,
                 (all_negatives (mk_itv mn mx r m)) eqn:Hneg.
        * (* Both all_positives and all_negatives => t = [0..0], so r = 0, r' = 0 *)
          unfold all_positives, all_negatives in *; simpl in *.
          destruct mn as [a|], mx as [b|]; try discriminate.
          apply Z.geb_le in Hpos. apply Z.leb_le in Hneg.
          assert (Ha0 : a = 0) by lia. subst a.
          assert (Hr0 : r = 0) by (rewrite Z.mod_0_l in Hmn; lia).
          assert (Hr'0 : r' = 0) by (unfold r'; rewrite Hr0, Z.mod_0_l; lia).
          rewrite Hr'0.
          rewrite round_up_to_r_id, round_down_to_r_id; try lia;
            apply Z.mod_0_l; lia.
        * (* all_positives only: [0 .. f' - 1], witness r' *)
          assert (H1 : round_up_to_r 0 r' m' <= r')
            by (apply round_up_to_r_least; [exact Hm' | exact Hr' | lia | apply Z.mod_small; exact Hr']).
          assert (H2 : r' <= round_down_to_r (f' - 1) r' m')
            by (apply round_down_to_r_greatest; [exact Hm' | exact Hr' | lia | apply Z.mod_small; exact Hr']).
          lia.
        * (* all_negatives only: [-(f' - 1) .. 0], witness 0 if r'=0 else r' - m' *)
          destruct (Z.eq_dec r' 0) as [Hr'0 | Hr'nz].
          -- assert (H1 : round_up_to_r (- (f' - 1)) r' m' <= 0)
               by (apply round_up_to_r_least; [exact Hm' | exact Hr' | lia | rewrite Z.mod_0_l; lia]).
             assert (H2 : 0 <= round_down_to_r 0 r' m')
               by (apply round_down_to_r_greatest; [exact Hm' | exact Hr' | lia | rewrite Z.mod_0_l; lia]).
             lia.
          -- assert (Hw_mod : Z.modulo (r' - m') m' = r').
             { replace (r' - m') with (r' + (-1) * m') by lia.
               rewrite Z.mod_add by lia. apply Z.mod_small. exact Hr'. }
             assert (H1 : round_up_to_r (- (f' - 1)) r' m' <= r' - m')
               by (apply round_up_to_r_least; [exact Hm' | exact Hr' | lia | exact Hw_mod]).
             assert (H2 : r' - m' <= round_down_to_r 0 r' m')
               by (apply round_down_to_r_greatest; [exact Hm' | exact Hr' | lia | exact Hw_mod]).
             lia.
        * (* Neither: [-(f' - 1) .. f' - 1], witness r' *)
          assert (H1 : round_up_to_r (- (f' - 1)) r' m' <= r')
            by (apply round_up_to_r_least; [exact Hm' | exact Hr' | lia | apply Z.mod_small; exact Hr']).
          assert (H2 : r' <= round_down_to_r (f' - 1) r' m')
            by (apply round_down_to_r_greatest; [exact Hm' | exact Hr' | lia | apply Z.mod_small; exact Hr']).
          lia. }
  destruct (if pos
            then (round_up_to_r 0 r' m', round_down_to_r (f' - 1) r' m')
            else
              (round_up_to_r (if all_positives (mk_itv mn mx r m) then 0 else - (f' - 1)) r' m',
               round_down_to_r (if all_negatives (mk_itv mn mx r m) then 0 else f' - 1) r' m'))
    as [binf bsup].
  destruct Hfallback as [Hbinf_m [Hbsup_m Hbs_ord]].
  destruct mn as [a|], mx as [b|]; simpl in *.
  - destruct (Z.eqb_spec (div_op pos a f') (div_op pos b f')) as [Hdeq | Hdneq].
    + unfold wf; simpl. repeat split; try lia.
      * apply rem_op_mod_gcd; assumption.
      * apply rem_op_mod_gcd; assumption.
      * pose proof (rem_op_div_identity pos a f' Hf').
        pose proof (rem_op_div_identity pos b f' Hf').
        nia.
    + unfold wf; simpl. repeat split; lia.
  - unfold wf; simpl. repeat split; lia.
  - unfold wf; simpl. repeat split; lia.
  - unfold wf; simpl. repeat split; lia.
Qed.

Theorem scale_rem_sound : forall pos f t,
  wf t -> f <> 0 ->
  forall x, gamma t x -> gamma (scale_rem pos f t) (rem_op pos x f).
Proof.
  intros pos f [mn mx r m] [Hm [Hr [Hmn [Hmx Hord]]]] Hf x [Hlo [Hhi Hxm]].
  unfold scale_rem; simpl in *.
  destruct (Z.eqb_spec f 0) as [-> | _]; [lia |].
  set (f' := Z.abs f).
  assert (Hf' : 0 < f') by (unfold f'; lia).
  set (m' := Z.gcd f' m).
  assert (Hm' : 0 < m') by (apply gcd_pos_l; exact Hf').
  set (r' := Z.modulo r m').
  pose proof (Z.mod_pos_bound r m' Hm') as Hr'.
  rewrite <- (rem_op_abs pos x f Hf).
  fold f'.
  assert (Hmod : Z.modulo (rem_op pos x f') m' = r').
  { apply rem_op_mod_gcd; assumption. }
  assert (Hfallback_in :
    let '(binf, bsup) :=
      if pos then
        (round_up_to_r 0 r' m', round_down_to_r (f' - 1) r' m')
      else
        let mn0 := if all_positives (mk_itv mn mx r m) then 0 else - (f' - 1) in
        let mx0 := if all_negatives (mk_itv mn mx r m) then 0 else f' - 1 in
        (round_up_to_r mn0 r' m', round_down_to_r mx0 r' m')
    in
    binf <= rem_op pos x f' <= bsup).
  { destruct pos; simpl.
    - pose proof (rem_op_bounds_eucl x f' Hf') as [Hb1 Hb2].
      split.
      + apply round_up_to_r_least; [exact Hm' | exact Hr' | exact Hb1 | exact Hmod].
      + apply round_down_to_r_greatest; [exact Hm' | exact Hr' | exact Hb2 | exact Hmod].
    - pose proof (rem_op_bounds_trunc x f' Hf') as [[Hb1 Hb2] [Hbp Hbn]].
      split.
      + apply round_up_to_r_least; [exact Hm' | exact Hr' | | exact Hmod].
        destruct (all_positives (mk_itv mn mx r m)) eqn:Hpos; [| exact Hb1].
        unfold all_positives in Hpos; simpl in Hpos.
        destruct mn as [a|]; [| discriminate].
        apply Z.geb_le in Hpos. unfold bound_le in Hlo; simpl in Hlo.
        apply Hbp. lia.
      + apply round_down_to_r_greatest; [exact Hm' | exact Hr' | | exact Hmod].
        destruct (all_negatives (mk_itv mn mx r m)) eqn:Hneg; [| exact Hb2].
        unfold all_negatives in Hneg; simpl in Hneg.
        destruct mx as [b|]; [| discriminate].
        apply Z.leb_le in Hneg. unfold bound_ge in Hhi; simpl in Hhi.
        apply Hbn. lia. }
  destruct (if pos
            then (round_up_to_r 0 r' m', round_down_to_r (f' - 1) r' m')
            else
              (round_up_to_r (if all_positives (mk_itv mn mx r m) then 0 else - (f' - 1)) r' m',
               round_down_to_r (if all_negatives (mk_itv mn mx r m) then 0 else f' - 1) r' m'))
    as [binf bsup].
  destruct mn as [a|], mx as [b|]; simpl in *.
  - destruct (Z.eqb_spec (div_op pos a f') (div_op pos b f')) as [Hdeq | Hdneq].
    + unfold gamma, bound_le, bound_ge in *; simpl in *.
      assert (Hda : div_op pos a f' <= div_op pos x f')
        by (apply div_op_mono_pos; lia).
      assert (Hdb : div_op pos x f' <= div_op pos b f')
        by (apply div_op_mono_pos; lia).
      assert (Hdx : div_op pos x f' = div_op pos a f') by lia.
      pose proof (rem_op_div_identity pos a f' Hf').
      pose proof (rem_op_div_identity pos x f' Hf').
      pose proof (rem_op_div_identity pos b f' Hf').
      repeat split; [nia | nia | exact Hmod].
    + unfold gamma, bound_le, bound_ge; simpl. repeat split; lia.
  - unfold gamma, bound_le, bound_ge; simpl. repeat split; lia.
  - unfold gamma, bound_le, bound_ge; simpl. repeat split; lia.
  - unfold gamma, bound_le, bound_ge; simpl. repeat split; lia.
Qed.

(** ========================================================================= *)
(** 8. Midpoint subdivision: [subdivide].                                     *)
(** ========================================================================= *)

Definition subdivide (t : itv) : option (itv * itv) :=
  match t.(min), t.(max) with
  | Some mn, Some mx =>
    if Z.ltb mn mx then
      let mean := ediv_eucl (mn + mx) 2 in
      let succmean := mean + 1 in
      let r := t.(rem) in
      let m := t.(modu) in
      let t1 := mk_itv (Some mn) (Some (round_down_to_r mean r m)) r m in
      let t2 := mk_itv (Some (round_up_to_r succmean r m)) (Some mx) r m in
      Some (t1, t2)
    else None
  | _, _ => None
  end.

Theorem subdivide_wf : forall t t1 t2,
  wf t ->
  subdivide t = Some (t1, t2) ->
  wf t1 /\ wf t2.
Proof.
  intros [mn mx r m] t1 t2 [Hm [Hr [Hmn [Hmx Hord]]]] Hsub.
  unfold subdivide in Hsub; simpl in *.
  destruct mn as [a|]; [| discriminate].
  destruct mx as [b|]; [| discriminate].
  destruct (Z.ltb_spec a b) as [Hlt | Hge]; [| discriminate].
  inversion Hsub; subst t1 t2; clear Hsub.
  rewrite ediv_eucl_pos by lia.
  set (mean := (a + b) / 2).
  pose proof (Z.div_mod (a + b) 2 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (a + b) 2 ltac:(lia)) as Hmb.
  assert (Ha_le_mean : a <= mean) by lia.
  assert (Hmean1_le_b : mean + 1 <= b) by lia.
  split; unfold wf; simpl; repeat split; try lia.
  - apply round_down_to_r_mod; assumption.
  - apply round_down_to_r_greatest; assumption.
  - apply round_up_to_r_mod; assumption.
  - apply round_up_to_r_least; assumption.
Qed.

Theorem subdivide_cover : forall t t1 t2,
  wf t ->
  subdivide t = Some (t1, t2) ->
  forall x, gamma t x <-> gamma t1 x \/ gamma t2 x.
Proof.
  intros [mn mx r m] t1 t2 [Hm [Hr [Hmn [Hmx Hord]]]] Hsub x.
  unfold subdivide in Hsub; simpl in *.
  destruct mn as [a|]; [| discriminate].
  destruct mx as [b|]; [| discriminate].
  destruct (Z.ltb_spec a b) as [Hlt | Hge]; [| discriminate].
  inversion Hsub; subst t1 t2; clear Hsub.
  rewrite ediv_eucl_pos by lia.
  set (mean := (a + b) / 2).
  pose proof (Z.div_mod (a + b) 2 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (a + b) 2 ltac:(lia)) as Hmb.
  pose proof (round_down_to_r_bounds mean r m Hm) as Hrd.
  pose proof (round_up_to_r_bounds (mean + 1) r m Hm) as Hru.
  unfold gamma, bound_le, bound_ge; simpl.
  split.
  - intros [Hax [Hxb Hxm]].
    destruct (Z.le_gt_cases x mean) as [Hle | Hgt].
    + left. repeat split; [exact Hax | | exact Hxm].
      apply round_down_to_r_greatest; assumption.
    + right. repeat split; [| exact Hxb | exact Hxm].
      apply round_up_to_r_least; try assumption; lia.
  - intros [[Hax [Hxm' Hmod]] | [Hxm' [Hxb Hmod]]]; repeat split; lia.
Qed.

Theorem subdivide_disjoint : forall t t1 t2,
  wf t ->
  subdivide t = Some (t1, t2) ->
  forall x, ~ (gamma t1 x /\ gamma t2 x).
Proof.
  intros [mn mx r m] t1 t2 [Hm [Hr _]] Hsub x [[_ [H1 _]] [H2 _]].
  unfold subdivide in Hsub; simpl in *.
  destruct mn as [a|]; [| discriminate].
  destruct mx as [b|]; [| discriminate].
  destruct (Z.ltb_spec a b) as [Hlt | Hge]; [| discriminate].
  inversion Hsub; subst t1 t2; clear Hsub.
  unfold bound_le, bound_ge in *; simpl in *.
  rewrite ediv_eucl_pos in * by lia.
  pose proof (round_down_to_r_bounds ((a + b) / 2) r m Hm).
  pose proof (round_up_to_r_bounds ((a + b) / 2 + 1) r m Hm).
  lia.
Qed.

Theorem subdivide_none_iff : forall t,
  wf t ->
  (subdivide t = None <-> cardinal t = None \/ cardinal_zero_or_one t = true).
Proof.
  intros [mn mx r m] [Hm [Hr [Hmn [Hmx Hord]]]].
  unfold subdivide, cardinal, cardinal_zero_or_one; simpl in *.
  destruct mn as [a|], mx as [b|]; simpl in *.
  - destruct (Z.ltb_spec a b) as [Hlt | Hge]; rewrite Z.eqb_eq.
    + split; [discriminate | intros [H | H]; [discriminate | lia]].
    + split; [intros _; right; lia | intros _; reflexivity].
  - split; [intros _; left; reflexivity | intros _; reflexivity].
  - split; [intros _; left; reflexivity | intros _; reflexivity].
  - split; [intros _; left; reflexivity | intros _; reflexivity].
Qed.
