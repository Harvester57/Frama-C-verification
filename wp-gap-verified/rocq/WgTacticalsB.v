(** * WgTacticalsB: Remaining WP tacticals (Part B) and ProofScript replay

    Formalization of the remaining 5 Area 3 tacticals of Frama-C 35.0~~dev WP
    plus [ProofScript.ml] step-replay soundness over infinite [Z] sequents:
    7.  [TacBitrange]   (plugins/wp/src/TacBitrange.ml; verified + upstream bug)
    8.  [TacBitwised]   (plugins/wp/src/TacBitwised.ml; exact Z + 63-bit bug)
    9.  [TacNormalForm] (plugins/wp/src/TacNormalForm.ml: CNF goal / DNF hyp)
    10. [TacRange]      (plugins/wp/src/TacRange.ml: integer range enumeration)
    11. [TacSequence]   (plugins/wp/src/TacSequence.ml: repeat left/right/sum)
    12. [ProofScript]   (plugins/wp/src/ProofScript.ml: step lookup & replay)

    Zero custom axioms, zero admitted proofs. *)

From Stdlib Require Import ZArith Bool List Lia.
From WpGapVerified Require Import WgSequent WgTacticalsA.
Import ListNotations.
Open Scope Z_scope.

(* ========================================================================= *)
(* Section 1: Bitwise range arithmetic over infinite Z (TacBitrange)         *)
(* ========================================================================= *)

Lemma z_nonneg_testbit_le : forall a b,
  0 <= a -> 0 <= b ->
  (forall k, 0 <= k -> Z.testbit a k = true -> Z.testbit b k = true) ->
  a <= b.
Proof.
  intros a b Ha Hb Himpl.
  assert (Hdisj : Z.land a (Z.ldiff b a) = 0).
  { apply Z.bits_inj'. intros k Hk.
    rewrite Z.land_spec, Z.ldiff_spec, Z.bits_0.
    destruct (Z.testbit a k); simpl; [rewrite andb_false_r; reflexivity | reflexivity]. }
  assert (Hxor : Z.lxor a (Z.ldiff b a) = b).
  { apply Z.bits_inj'. intros k Hk.
    rewrite Z.lxor_spec, Z.ldiff_spec.
    destruct (Z.testbit a k) eqn:Ea.
    - rewrite (Himpl k Hk Ea). reflexivity.
    - simpl. rewrite andb_true_r. reflexivity. }
  assert (Hsum : a + Z.ldiff b a = b).
  { rewrite Z.add_nocarry_lxor by exact Hdisj. exact Hxor. }
  assert (Hnn : 0 <= Z.ldiff b a) by (apply Z.ldiff_nonneg; left; exact Hb).
  lia.
Qed.

Lemma z_land_le_l : forall a b, 0 <= a -> 0 <= Z.land a b /\ Z.land a b <= a.
Proof.
  intros a b Ha.
  assert (Hnn : 0 <= Z.land a b) by (apply Z.land_nonneg; left; exact Ha).
  split; [exact Hnn|].
  apply z_nonneg_testbit_le; [exact Hnn | exact Ha|].
  intros k Hk Ht. rewrite Z.land_spec in Ht. apply andb_true_iff in Ht. exact (proj1 Ht).
Qed.

Lemma z_land_le_r : forall a b, 0 <= b -> 0 <= Z.land a b /\ Z.land a b <= b.
Proof. intros a b Hb; rewrite Z.land_comm; apply z_land_le_l; exact Hb. Qed.

Lemma z_lor_ge_l : forall a b, 0 <= a -> 0 <= b -> a <= Z.lor a b.
Proof.
  intros a b Ha Hb.
  assert (Hnn : 0 <= Z.lor a b) by (apply Z.lor_nonneg; split; assumption).
  apply z_nonneg_testbit_le; [exact Ha | exact Hnn|].
  intros k Hk Ht. rewrite Z.lor_spec, Ht. reflexivity.
Qed.

Lemma z_lor_ge_r : forall a b, 0 <= a -> 0 <= b -> b <= Z.lor a b.
Proof. intros a b Ha Hb; rewrite Z.lor_comm; apply z_lor_ge_l; assumption. Qed.

Lemma z_lnot_land : forall a b, Z.lnot (Z.land a b) = Z.lor (Z.lnot a) (Z.lnot b).
Proof. intros a b; apply Z.bits_inj'; intros k Hk; rewrite Z.lnot_spec, Z.land_spec, Z.lor_spec, !Z.lnot_spec, negb_andb by exact Hk; reflexivity. Qed.

Lemma z_lnot_lor : forall a b, Z.lnot (Z.lor a b) = Z.land (Z.lnot a) (Z.lnot b).
Proof. intros a b; apply Z.bits_inj'; intros k Hk; rewrite Z.lnot_spec, Z.lor_spec, Z.land_spec, !Z.lnot_spec, negb_orb by exact Hk; reflexivity. Qed.

Lemma z_lnot_val : forall x, Z.lnot x = - x - 1.
Proof. intro x; unfold Z.lnot; lia. Qed.

Lemma z_land_neg_le : forall a b,
  a < 0 -> b < 0 ->
  Z.land a b < 0 /\ Z.land a b <= a /\ Z.land a b <= b.
Proof.
  intros a b Ha Hb.
  assert (Hla : 0 <= Z.lnot a) by (rewrite z_lnot_val; lia).
  assert (Hlb : 0 <= Z.lnot b) by (rewrite z_lnot_val; lia).
  pose proof (z_lor_ge_l (Z.lnot a) (Z.lnot b) Hla Hlb) as H1.
  pose proof (z_lor_ge_r (Z.lnot a) (Z.lnot b) Hla Hlb) as H2.
  rewrite <- z_lnot_land in H1, H2. rewrite !z_lnot_val in H1, H2. lia.
Qed.

Lemma z_lor_neg_ge_l : forall a b,
  a < 0 -> a <= Z.lor a b /\ Z.lor a b < 0.
Proof.
  intros a b Ha.
  assert (Hla : 0 <= Z.lnot a) by (rewrite z_lnot_val; lia).
  pose proof (z_land_le_l (Z.lnot a) (Z.lnot b) Hla) as [H1 H2].
  rewrite <- z_lnot_lor in H1, H2. rewrite !z_lnot_val in H1. rewrite !z_lnot_val in H2. lia.
Qed.

Lemma z_lor_neg_ge_r : forall a b, b < 0 -> b <= Z.lor a b /\ Z.lor a b < 0.
Proof. intros a b Hb; rewrite Z.lor_comm; apply z_lor_neg_ge_l; exact Hb. Qed.

Lemma z_testbit_above_pow2 : forall x p k, 0 <= p -> 0 <= x < 2 ^ p -> p <= k -> Z.testbit x k = false.
Proof. intros x p k Hp Hx Hk; rewrite <- (Z.mod_small x (2 ^ p) Hx); apply Z.mod_pow2_bits_high; lia. Qed.

Lemma z_lor_lt_pow2 : forall p a b,
  0 <= p -> 0 <= a < 2 ^ p -> 0 <= b < 2 ^ p -> 0 <= Z.lor a b < 2 ^ p.
Proof.
  intros p a b Hp Ha Hb.
  assert (Hnn : 0 <= Z.lor a b) by (apply Z.lor_nonneg; lia).
  assert (Hm : Z.lor a b = (Z.lor a b) mod 2 ^ p).
  { apply Z.bits_inj'. intros k Hk.
    destruct (Z_lt_ge_dec k p) as [Hlt | Hge].
    - rewrite Z.mod_pow2_bits_low by lia. reflexivity.
    - rewrite Z.mod_pow2_bits_high by lia.
      rewrite Z.lor_spec, (z_testbit_above_pow2 a p k Hp Ha ltac:(lia)),
              (z_testbit_above_pow2 b p k Hp Hb ltac:(lia)). reflexivity. }
  rewrite Hm. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

Lemma z_land_neg_ge_pow2 : forall p a b,
  0 <= p -> - (2 ^ p) <= a < 0 -> - (2 ^ p) <= b < 0 ->
  - (2 ^ p) <= Z.land a b < 0.
Proof.
  intros p a b Hp Ha Hb.
  assert (Hla : 0 <= Z.lnot a < 2 ^ p) by (rewrite z_lnot_val; lia).
  assert (Hlb : 0 <= Z.lnot b < 2 ^ p) by (rewrite z_lnot_val; lia).
  pose proof (z_lor_lt_pow2 p (Z.lnot a) (Z.lnot b) Hp Hla Hlb) as Hlor.
  rewrite <- z_lnot_land in Hlor. rewrite z_lnot_val in Hlor. lia.
Qed.

(* Binary land/lor folds over non-empty lists of integer terms *)
Fixpoint iland_fold (e0 : iterm) (es : list iterm) : iterm :=
  match es with
  | [] => e0
  | e :: rest => ILand e0 (iland_fold e rest)
  end.

Fixpoint ilor_fold (e0 : iterm) (es : list iterm) : iterm :=
  match es with
  | [] => e0
  | e :: rest => ILor e0 (ilor_fold e rest)
  end.

Lemma iland_fold_nonneg_le : forall env e0 es n,
  (exists e, In e (e0 :: es) /\ 0 <= ieval env e <= n) ->
  0 <= ieval env (iland_fold e0 es) <= n.
Proof.
  intros env e0 es. revert e0. induction es as [|e1 rest IH]; intros e0 n [e [Hin Hb]].
  - simpl in Hin. destruct Hin as [<- | []]. exact Hb.
  - simpl. destruct Hin as [<- | Hin].
    + pose proof (z_land_le_l (ieval env e0) (ieval env (iland_fold e1 rest)) (proj1 Hb)). lia.
    + assert (Hrest : 0 <= ieval env (iland_fold e1 rest) <= n) by (apply IH; exists e; auto).
      pose proof (z_land_le_r (ieval env e0) (ieval env (iland_fold e1 rest)) (proj1 Hrest)). lia.
Qed.

Lemma iland_fold_all_neg : forall env e0 es,
  (forall e, In e (e0 :: es) -> ieval env e < 0) ->
  ieval env (iland_fold e0 es) < 0 /\
  (forall e, In e (e0 :: es) -> ieval env (iland_fold e0 es) <= ieval env e).
Proof.
  intros env e0 es. revert e0. induction es as [|e1 rest IH]; intros e0 Hall.
  - simpl. split; [apply Hall; left; reflexivity | intros e [<- | []]; lia].
  - simpl.
    assert (He0 : ieval env e0 < 0) by (apply Hall; left; reflexivity).
    assert (Hrest : ieval env (iland_fold e1 rest) < 0 /\
                    (forall e, In e (e1 :: rest) -> ieval env (iland_fold e1 rest) <= ieval env e)).
    { apply IH. intros e He. apply Hall. right; exact He. }
    destruct Hrest as [Hrn Hrl].
    pose proof (z_land_neg_le (ieval env e0) (ieval env (iland_fold e1 rest)) He0 Hrn) as (Hn & Hl1 & Hl2).
    split; [exact Hn|]. intros e [<- | Hin]; [exact Hl1 | specialize (Hrl e Hin); lia].
Qed.

Lemma iland_fold_all_neg_ge_pow2 : forall env p e0 es,
  0 <= p ->
  (forall e, In e (e0 :: es) -> - (2 ^ p) <= ieval env e < 0) ->
  - (2 ^ p) <= ieval env (iland_fold e0 es) < 0.
Proof.
  intros env p e0 es Hp. revert e0. induction es as [|e1 rest IH]; intros e0 Hall.
  - simpl. apply Hall. left; reflexivity.
  - simpl. apply z_land_neg_ge_pow2; [exact Hp | apply Hall; left; reflexivity|].
    apply IH. intros e He. apply Hall. right; exact He.
Qed.

Lemma ilor_fold_all_lt_pow2 : forall env p e0 es,
  0 <= p ->
  (forall e, In e (e0 :: es) -> 0 <= ieval env e < 2 ^ p) ->
  0 <= ieval env (ilor_fold e0 es) < 2 ^ p.
Proof.
  intros env p e0 es Hp. revert e0. induction es as [|e1 rest IH]; intros e0 Hall.
  - simpl. apply Hall. left; reflexivity.
  - simpl. apply z_lor_lt_pow2; [exact Hp | apply Hall; left; reflexivity|].
    apply IH. intros e He. apply Hall. right; exact He.
Qed.

Lemma ilor_fold_any_neg : forall env e0 es,
  (exists e, In e (e0 :: es) /\ ieval env e < 0) ->
  ieval env (ilor_fold e0 es) < 0.
Proof.
  intros env e0 es. revert e0. induction es as [|e1 rest IH]; intros e0 [e [Hin Hn]].
  - simpl in Hin. destruct Hin as [<- | []]. exact Hn.
  - simpl. destruct Hin as [<- | Hin].
    + exact (proj2 (z_lor_neg_ge_l _ _ Hn)).
    + exact (proj2 (z_lor_neg_ge_r _ _ (IH e1 (ex_intro _ e (conj Hin Hn))))).
Qed.

Lemma ilor_fold_any_neg_ge : forall env n e0 es,
  (exists e, In e (e0 :: es) /\ n <= ieval env e < 0) ->
  n <= ieval env (ilor_fold e0 es) < 0.
Proof.
  intros env n e0 es. revert e0. induction es as [|e1 rest IH]; intros e0 [e [Hin Hb]].
  - simpl in Hin. destruct Hin as [<- | []]. exact Hb.
  - simpl. destruct Hin as [<- | Hin].
    + pose proof (z_lor_neg_ge_l (ieval env e0) (ieval env (ilor_fold e1 rest)) (proj2 Hb)). lia.
    + pose proof (IH e1 (ex_intro _ e (conj Hin Hb))) as Hr.
      pose proof (z_lor_neg_ge_r (ieval env e0) (ieval env (ilor_fold e1 rest)) (proj2 Hr)). lia.
Qed.

Lemma ilor_fold_all_nonneg_ge : forall env n e0 es,
  0 <= n ->
  (forall e, In e (e0 :: es) -> n <= ieval env e) ->
  n <= ieval env (ilor_fold e0 es).
Proof.
  intros env n e0 es Hn. revert e0. induction es as [|e1 rest IH]; intros e0 Hall.
  - simpl. apply Hall. left; reflexivity.
  - simpl.
    assert (He0 : n <= ieval env e0) by (apply Hall; left; reflexivity).
    assert (Hr : n <= ieval env (ilor_fold e1 rest)) by (apply IH; intros e He; apply Hall; right; exact He).
    pose proof (z_lor_ge_l (ieval env e0) (ieval env (ilor_fold e1 rest)) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma ilor_fold_all_nonneg : forall env e0 es, (forall e, In e (e0 :: es) -> 0 <= ieval env e) -> 0 <= ieval env (ilor_fold e0 es).
Proof. intros env e0 es Hall; exact (ilor_fold_all_nonneg_ge env 0 e0 es ltac:(lia) Hall). Qed.

(* ========================================================================= *)
(* Section 2: Tactical 7 - TacBitrange (verified + upstream F.p_any bug)     *)
(* ========================================================================= *)

Definition is_pos_f (e : iterm) : wform := WLe (ICst 0) e.
Definition is_neg_f (e : iterm) : wform := WLt e (ICst 0).

(** Verified [land_leq] ([land(es) <= n]):
    - When [0 <= n]: [(exists e in es, 0 <= e <= n)] OR (if [~pos]) [(forall e in es, e < 0)].
    - When [n < 0] and [~pos]: [(forall e in es, e < 0) /\ (exists e in es, e <= n)]. *)
Definition bitrange_land_leq_cond (positive : bool) (es : list iterm) (n : Z) : option wform :=
  if Z.leb 0 n then
    let case1 := wdisj (map (fun e => WAnd (is_pos_f e) (WLe e (ICst n))) es) in
    if positive then Some case1
    else Some (WOr case1 (wconj (map is_neg_f es)))
  else if positive then None
  else
    let all_neg := wconj (map is_neg_f es) in
    let some_le := wdisj (map (fun e => WLe e (ICst n)) es) in
    Some (WAnd all_neg some_le).

(** Faithful upstream model of [TacBitrange.ml:46-66]:
    Uses [wdisj] ([F.p_any]) instead of [wconj] ([F.p_all]) for the negative
    cases on lines 55, 61, and 65! Refuted in [NegativeWitnesses.v]. *)
Definition bitrange_land_leq_upstream (positive : bool) (es : list iterm) (n : Z) : option wform :=
  if Z.leb 0 n then
    let case1 := wdisj (map (fun e => WAnd (is_pos_f e) (WLe e (ICst n))) es) in
    if positive then Some case1
    else Some (WOr case1 (wdisj (map is_neg_f es)))
  else if positive then None
  else
    let case1 := wdisj (map (fun e => WLe e (ICst n)) es) in
    if Z.ltb n (-1) then Some case1
    else Some (WOr case1 (wdisj (map is_neg_f es))).

(** Verified [leq_land] ([n <= land(es)]) for [n <= 0]:
    - [exists e in es, 0 <= e] OR (if [~pos] and [n <= -2^p < 0]) [forall e in es, -2^p <= e < 0]. *)
Definition bitrange_leq_land_cond (positive : bool) (n : Z) (p : Z) (es : list iterm) : option wform :=
  if Z.leb n 0 then
    let case1 := wdisj (map is_pos_f es) in
    if positive then Some case1
    else if Z.leb 0 p && Z.leb n (- (2 ^ p)) then
      let case2 := wconj (map (fun e => WAnd (WLe (ICst (- (2 ^ p))) e) (is_neg_f e)) es) in
      Some (WOr case1 case2)
    else Some case1
  else None.

(** Verified [lor_leq] ([lor(es) <= n]) for [0 <= n] with [2^p - 1 <= n]:
    - [forall e in es, 0 <= e < 2^p] OR (if [~pos]) [exists e in es, e < 0]. *)
Definition bitrange_lor_leq_cond (positive : bool) (es : list iterm) (n : Z) (p : Z) : option wform :=
  if Z.leb 0 n && Z.leb 0 p && Z.leb (2 ^ p - 1) n then
    let case1 := wconj (map (fun e => WAnd (is_pos_f e) (WLt e (ICst (2 ^ p)))) es) in
    if positive then Some case1
    else Some (WOr case1 (wdisj (map is_neg_f es)))
  else None.

(** Verified [leq_lor] ([n <= lor(es)]):
    - When [0 <= n]: [forall e in es, n <= e].
    - When [n < 0] and [~pos]: [(forall e in es, 0 <= e) \/ (exists e in es, n <= e < 0)]. *)
Definition bitrange_leq_lor_cond (positive : bool) (n : Z) (es : list iterm) : option wform :=
  if Z.leb 0 n then Some (wconj (map (fun e => WLe (ICst n) e) es))
  else if positive then None
  else
    let case1 := wconj (map is_pos_f es) in
    let case2 := wdisj (map (fun e => WAnd (WLe (ICst n) e) (is_neg_f e)) es) in
    Some (WOr case1 case2).

Definition tac_bitrange_land_leq (positive : bool) (e0 : iterm) (es : list iterm) (n : Z) : wtactic :=
  fun sq =>
    match snd sq with
    | WLe lhs (ICst m) =>
        if iterm_eqb lhs (iland_fold e0 es) && Z.eqb m n then
          match bitrange_land_leq_cond positive (e0 :: es) n with
          | Some g' => Some [(fst sq, g')]
          | None => None
          end
        else None
    | _ => None
    end.

Definition tac_bitrange_land_leq_upstream (positive : bool) (e0 : iterm) (es : list iterm) (n : Z) : wtactic :=
  fun sq =>
    match snd sq with
    | WLe lhs (ICst m) =>
        if iterm_eqb lhs (iland_fold e0 es) && Z.eqb m n then
          match bitrange_land_leq_upstream positive (e0 :: es) n with
          | Some g' => Some [(fst sq, g')]
          | None => None
          end
        else None
    | _ => None
    end.

Definition tac_bitrange_leq_land (positive : bool) (n p : Z) (e0 : iterm) (es : list iterm) : wtactic :=
  fun sq =>
    match snd sq with
    | WLe (ICst m) rhs =>
        if Z.eqb m n && iterm_eqb rhs (iland_fold e0 es) then
          match bitrange_leq_land_cond positive n p (e0 :: es) with
          | Some g' => Some [(fst sq, g')]
          | None => None
          end
        else None
    | _ => None
    end.

Definition tac_bitrange_lor_leq (positive : bool) (e0 : iterm) (es : list iterm) (n p : Z) : wtactic :=
  fun sq =>
    match snd sq with
    | WLe lhs (ICst m) =>
        if iterm_eqb lhs (ilor_fold e0 es) && Z.eqb m n then
          match bitrange_lor_leq_cond positive (e0 :: es) n p with
          | Some g' => Some [(fst sq, g')]
          | None => None
          end
        else None
    | _ => None
    end.

Definition tac_bitrange_leq_lor (positive : bool) (n : Z) (e0 : iterm) (es : list iterm) : wtactic :=
  fun sq =>
    match snd sq with
    | WLe (ICst m) rhs =>
        if Z.eqb m n && iterm_eqb rhs (ilor_fold e0 es) then
          match bitrange_leq_lor_cond positive n (e0 :: es) with
          | Some g' => Some [(fst sq, g')]
          | None => None
          end
        else None
    | _ => None
    end.

Lemma wdisj_cons_eval : forall e p ps, wform_eval e (WOr p (wdisj ps)) -> exists q, In q (p :: ps) /\ wform_eval e q.
Proof. intros e p ps [Hp | Hps]; [exists p; split; [left; reflexivity | exact Hp] | apply wdisj_eval in Hps; destruct Hps as [q [Hq Hqv]]; exists q; split; [right; exact Hq | exact Hqv]]. Qed.

Lemma wconj_cons_eval : forall e p ps, wform_eval e (WAnd p (wconj ps)) -> forall q, In q (p :: ps) -> wform_eval e q.
Proof. intros e p ps [Hp Hps] q [<- | Hq]; [exact Hp | apply (proj1 (wconj_eval e ps) Hps q Hq)]. Qed.

Theorem tac_bitrange_land_leq_sound : forall pos e0 es n,
  wtactical_sound (tac_bitrange_land_leq pos e0 es n).
Proof.
  intros pos e0 es n [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_bitrange_land_leq in Ht; simpl in Ht.
  destruct g; try discriminate. destruct i0; try discriminate.
  destruct (iterm_eqb i (iland_fold e0 es) && Z.eqb z n) eqn:Eeq; try discriminate.
  apply andb_true_iff in Eeq. destruct Eeq as [Ei Ez].
  apply iterm_eqb_eq in Ei; subst i. apply Z.eqb_eq in Ez; subst z.
  unfold bitrange_land_leq_cond in Ht.
  destruct (Z.leb 0 n) eqn:En.
  - apply Z.leb_le in En. destruct pos; injection Ht as <-.
    + eapply (use_valid _ _ env Hv); [left; reflexivity|]. split; [exact Hh|]. intro Hc.
      apply Hg. cbn [snd] in Hc; simpl. apply wdisj_cons_eval in Hc. destruct Hc as [q [Hq Hqv]].
      change (In q (map (fun e => WAnd (is_pos_f e) (WLe e (ICst n))) (e0 :: es))) in Hq.
      apply in_map_iff in Hq. destruct Hq as [e [<- He]]. simpl in Hqv.
      exact (proj2 (iland_fold_nonneg_le env e0 es n (ex_intro _ e (conj He Hqv)))).
    + eapply (use_valid _ _ env Hv); [left; reflexivity|]. split; [exact Hh|]. intros [Hc1 | Hc2].
      * apply Hg. simpl. apply wdisj_cons_eval in Hc1. destruct Hc1 as [q [Hq Hqv]].
        change (In q (map (fun e => WAnd (is_pos_f e) (WLe e (ICst n))) (e0 :: es))) in Hq.
        apply in_map_iff in Hq. destruct Hq as [e [<- He]]. simpl in Hqv.
        exact (proj2 (iland_fold_nonneg_le env e0 es n (ex_intro _ e (conj He Hqv)))).
      * apply Hg. simpl. pose proof (wconj_cons_eval _ _ _ Hc2) as Hc2'.
        assert (Hall : forall e, In e (e0 :: es) -> ieval env e < 0).
        { intros e He. exact (Hc2' (is_neg_f e) (in_map _ _ _ He)). }
        pose proof (proj1 (iland_fold_all_neg env e0 es Hall)). lia.
  - destruct pos; try discriminate. injection Ht as <-.
    eapply (use_valid _ _ env Hv); [left; reflexivity|]. split; [exact Hh|]. intros [Hc1 Hc2].
    apply Hg. simpl. pose proof (wconj_cons_eval _ _ _ Hc1) as Hc1'. apply wdisj_cons_eval in Hc2.
    assert (Hall : forall e, In e (e0 :: es) -> ieval env e < 0).
    { intros e He. exact (Hc1' (is_neg_f e) (in_map _ _ _ He)). }
    destruct Hc2 as [q [Hq Hqv]].
    change (In q (map (fun e => WLe e (ICst n)) (e0 :: es))) in Hq.
    apply in_map_iff in Hq. destruct Hq as [e [<- He]]. simpl in Hqv.
    pose proof (proj2 (iland_fold_all_neg env e0 es Hall) e He). lia.
Qed.

Theorem tac_bitrange_leq_land_sound : forall pos n p e0 es,
  wtactical_sound (tac_bitrange_leq_land pos n p e0 es).
Proof.
  intros pos n p e0 es [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_bitrange_leq_land in Ht; simpl in Ht.
  destruct g; try discriminate. destruct i; try discriminate.
  destruct (Z.eqb z n && iterm_eqb i0 (iland_fold e0 es)) eqn:Eeq; try discriminate.
  apply andb_true_iff in Eeq. destruct Eeq as [Ez Ei].
  apply Z.eqb_eq in Ez; subst z. apply iterm_eqb_eq in Ei; subst i0.
  unfold bitrange_leq_land_cond in Ht.
  destruct (Z.leb n 0) eqn:En; try discriminate. apply Z.leb_le in En.
  destruct pos.
  - injection Ht as <-. eapply (use_valid _ _ env Hv); [left; reflexivity|]. split; [exact Hh|]. intro Hc.
    apply Hg. cbn [snd] in Hc; simpl. apply wdisj_cons_eval in Hc. destruct Hc as [q [Hq Hqv]].
    change (In q (map is_pos_f (e0 :: es))) in Hq.
    apply in_map_iff in Hq. destruct Hq as [e [<- He]]. simpl in Hqv.
    pose proof (iland_fold_nonneg_le env e0 es (ieval env e) (ex_intro _ e (conj He (conj Hqv (Z.le_refl _))))). lia.
  - destruct (Z.leb 0 p && Z.leb n (- 2 ^ p)) eqn:Ep; injection Ht as <-.
    + apply andb_true_iff in Ep. destruct Ep as [Hp0 Hnp]. apply Z.leb_le in Hp0. apply Z.leb_le in Hnp.
      eapply (use_valid _ _ env Hv); [left; reflexivity|]. split; [exact Hh|]. intros [Hc1 | Hc2].
      * apply Hg. simpl. apply wdisj_cons_eval in Hc1. destruct Hc1 as [q [Hq Hqv]].
        change (In q (map is_pos_f (e0 :: es))) in Hq.
        apply in_map_iff in Hq. destruct Hq as [e [<- He]]. simpl in Hqv.
        pose proof (iland_fold_nonneg_le env e0 es (ieval env e) (ex_intro _ e (conj He (conj Hqv (Z.le_refl _))))). lia.
      * apply Hg. simpl. pose proof (wconj_cons_eval _ _ _ Hc2) as Hc2'.
        assert (Hall : forall e, In e (e0 :: es) -> - (2 ^ p) <= ieval env e < 0).
        { intros e He. exact (Hc2' _ (in_map _ _ _ He)). }
        pose proof (iland_fold_all_neg_ge_pow2 env p e0 es Hp0 Hall). lia.
    + eapply (use_valid _ _ env Hv); [left; reflexivity|]. split; [exact Hh|]. intro Hc.
      apply Hg. cbn [snd] in Hc; simpl. apply wdisj_cons_eval in Hc. destruct Hc as [q [Hq Hqv]].
      change (In q (map is_pos_f (e0 :: es))) in Hq.
      apply in_map_iff in Hq. destruct Hq as [e [<- He]]. simpl in Hqv.
      pose proof (iland_fold_nonneg_le env e0 es (ieval env e) (ex_intro _ e (conj He (conj Hqv (Z.le_refl _))))). lia.
Qed.

Theorem tac_bitrange_lor_leq_sound : forall pos e0 es n p,
  wtactical_sound (tac_bitrange_lor_leq pos e0 es n p).
Proof.
  intros pos e0 es n p [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_bitrange_lor_leq in Ht; simpl in Ht.
  destruct g; try discriminate. destruct i0; try discriminate.
  destruct (iterm_eqb i (ilor_fold e0 es) && Z.eqb z n) eqn:Eeq; try discriminate.
  apply andb_true_iff in Eeq. destruct Eeq as [Ei Ez].
  apply iterm_eqb_eq in Ei; subst i. apply Z.eqb_eq in Ez; subst z.
  unfold bitrange_lor_leq_cond in Ht.
  destruct (Z.leb 0 n && Z.leb 0 p && Z.leb (2 ^ p - 1) n) eqn:Eok; try discriminate.
  apply andb_true_iff in Eok. destruct Eok as [E12 Hpn].
  apply andb_true_iff in E12. destruct E12 as [Hn Hp].
  apply Z.leb_le in Hn; apply Z.leb_le in Hp; apply Z.leb_le in Hpn.
  destruct pos; injection Ht as <-.
  - eapply (use_valid _ _ env Hv); [left; reflexivity|]. split; [exact Hh|]. intro Hc.
    apply Hg. cbn [snd] in Hc; simpl. pose proof (wconj_cons_eval _ _ _ Hc) as Hc'.
    assert (Hall : forall e, In e (e0 :: es) -> 0 <= ieval env e < 2 ^ p).
    { intros e He. exact (Hc' _ (in_map _ _ _ He)). }
    pose proof (ilor_fold_all_lt_pow2 env p e0 es Hp Hall). lia.
  - eapply (use_valid _ _ env Hv); [left; reflexivity|]. split; [exact Hh|]. intros [Hc1 | Hc2].
    + apply Hg. simpl. pose proof (wconj_cons_eval _ _ _ Hc1) as Hc1'.
      assert (Hall : forall e, In e (e0 :: es) -> 0 <= ieval env e < 2 ^ p).
      { intros e He. exact (Hc1' _ (in_map _ _ _ He)). }
      pose proof (ilor_fold_all_lt_pow2 env p e0 es Hp Hall). lia.
    + apply Hg. simpl. apply wdisj_cons_eval in Hc2. destruct Hc2 as [q [Hq Hqv]].
      change (In q (map is_neg_f (e0 :: es))) in Hq.
      apply in_map_iff in Hq. destruct Hq as [e [<- He]]. simpl in Hqv.
      pose proof (ilor_fold_any_neg env e0 es (ex_intro _ e (conj He Hqv))). lia.
Qed.

Theorem tac_bitrange_leq_lor_sound : forall pos n e0 es,
  wtactical_sound (tac_bitrange_leq_lor pos n e0 es).
Proof.
  intros pos n e0 es [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_bitrange_leq_lor in Ht; simpl in Ht.
  destruct g; try discriminate. destruct i; try discriminate.
  destruct (Z.eqb z n && iterm_eqb i0 (ilor_fold e0 es)) eqn:Eeq; try discriminate.
  apply andb_true_iff in Eeq. destruct Eeq as [Ez Ei].
  apply Z.eqb_eq in Ez; subst z. apply iterm_eqb_eq in Ei; subst i0.
  unfold bitrange_leq_lor_cond in Ht.
  destruct (Z.leb 0 n) eqn:En.
  - apply Z.leb_le in En. injection Ht as <-.
    eapply (use_valid _ _ env Hv); [left; reflexivity|]. split; [exact Hh|]. intro Hc.
    apply Hg. cbn [snd] in Hc; simpl. pose proof (wconj_cons_eval _ _ _ Hc) as Hc'.
    apply ilor_fold_all_nonneg_ge; [exact En|].
    intros e He. exact (Hc' _ (in_map _ _ _ He)).
  - apply Z.leb_gt in En. destruct pos; try discriminate. injection Ht as <-.
    eapply (use_valid _ _ env Hv); [left; reflexivity|]. split; [exact Hh|]. intros [Hc1 | Hc2].
    + apply Hg. simpl. pose proof (wconj_cons_eval _ _ _ Hc1) as Hc1'.
      assert (Hall : forall e, In e (e0 :: es) -> 0 <= ieval env e).
      { intros e He. exact (Hc1' _ (in_map _ _ _ He)). }
      pose proof (ilor_fold_all_nonneg env e0 es Hall). lia.
    + apply Hg. simpl. apply wdisj_cons_eval in Hc2. destruct Hc2 as [q [Hq Hqv]].
      change (In q (map (fun e => WAnd (WLe (ICst n) e) (is_neg_f e)) (e0 :: es))) in Hq.
      apply in_map_iff in Hq. destruct Hq as [e [<- He]]. simpl in Hqv.
      pose proof (ilor_fold_any_neg_ge env n e0 es (ex_intro _ e (conj He Hqv))). lia.
Qed.

(* ========================================================================= *)
(* Section 3: Tactical 8 - TacBitwised (exact Z vs 63-bit OCaml 1 lsl k)     *)
(* ========================================================================= *)

Definition bitwised_range (a b : iterm) (n : nat) : wform :=
  let vmax := 2 ^ (Z.of_nat n) in
  WAnd (WAnd (WLe (ICst 0) a) (WLt a (ICst vmax)))
       (WAnd (WLe (ICst 0) b) (WLt b (ICst vmax))).

Fixpoint bitwised_eqs_exact (a b : iterm) (n : nat) : list wform :=
  match n with
  | O => []
  | S k =>
      let mask := Z.shiftl 1 (Z.of_nat k) in
      WEq (ILand a (ICst mask)) (ILand b (ICst mask)) :: bitwised_eqs_exact a b k
  end.

(** Exact verified [TacBitwised]: uses arbitrary-precision [Z.shiftl 1 k]. *)
Definition tac_bitwised (n : nat) : wtactic :=
  fun sq =>
    let hs := fst sq in
    match snd sq with
    | WEq a b => Some [(hs, bitwised_range a b n); (hs, wconj (bitwised_eqs_exact a b n))]
    | WNeq a b => Some [(hs, bitwised_range a b n); (hs, WNot (wconj (bitwised_eqs_exact a b n)))]
    | _ => None
    end.

(** Upstream 63-bit OCaml [1 lsl k] mask ([TacBitwised.ml:16]):
    On 64-bit OCaml, [int] is 63-bit signed: [1 lsl 62 = -2^62], [1 lsl 63 = 0]. *)
Definition ocaml63_lsl1 (k : nat) : Z :=
  let m := (Z.shiftl 1 (Z.of_nat k)) mod (2 ^ 63) in
  if Z.ltb m (2 ^ 62) then m else m - 2 ^ 63.

Fixpoint bitwised_eqs_upstream (a b : iterm) (n : nat) : list wform :=
  match n with
  | O => []
  | S k =>
      let mask := ocaml63_lsl1 k in
      WEq (ILand a (ICst mask)) (ILand b (ICst mask)) :: bitwised_eqs_upstream a b k
  end.

Definition tac_bitwised_upstream (n : nat) : wtactic :=
  fun sq =>
    let hs := fst sq in
    match snd sq with
    | WEq a b => Some [(hs, bitwised_range a b n); (hs, wconj (bitwised_eqs_upstream a b n))]
    | WNeq a b => Some [(hs, bitwised_range a b n); (hs, WNot (wconj (bitwised_eqs_upstream a b n)))]
    | _ => None
    end.

Lemma bitwised_eqs_exact_iff : forall env a b n,
  wform_eval env (wconj (bitwised_eqs_exact a b n)) <->
  (forall k : nat, (k < n)%nat ->
     Z.land (ieval env a) (Z.shiftl 1 (Z.of_nat k)) =
     Z.land (ieval env b) (Z.shiftl 1 (Z.of_nat k))).
Proof.
  intros env a b n. induction n as [|k IH]; simpl.
  - split; [intros _ j Hj; lia | intros _; exact I].
  - split.
    + intros [Hk Hr] j Hj. destruct (Nat.eq_dec j k) as [-> | Hneq]; [exact Hk|].
      apply IH; [exact Hr | lia].
    + intros Hall. split; [apply Hall; lia | apply IH; intros j Hj; apply Hall; lia].
Qed.

Lemma z_bitwised_eq_iff : forall x y n,
  0 <= x < 2 ^ (Z.of_nat n) ->
  0 <= y < 2 ^ (Z.of_nat n) ->
  (x = y <->
   forall k : nat, (k < n)%nat ->
     Z.land x (Z.shiftl 1 (Z.of_nat k)) = Z.land y (Z.shiftl 1 (Z.of_nat k))).
Proof.
  intros x y n Hx Hy. split.
  - intros -> k _. reflexivity.
  - intros Hk. apply Z.bits_inj'. intros j Hj.
    destruct (Z_lt_ge_dec j (Z.of_nat n)) as [Hlt | Hge].
    + set (k := Z.to_nat j).
      assert (Hkn : (k < n)%nat) by lia.
      assert (Hkj : Z.of_nat k = j) by lia.
      specialize (Hk k Hkn). rewrite Hkj in Hk.
      assert (Htb : Z.testbit (Z.land x (Z.shiftl 1 j)) j = Z.testbit (Z.land y (Z.shiftl 1 j)) j)
        by (rewrite Hk; reflexivity).
      rewrite !Z.land_spec, Z.shiftl_1_l, Z.pow2_bits_true, !andb_true_r in Htb by exact Hj.
      exact Htb.
    + rewrite (z_testbit_above_pow2 x (Z.of_nat n) j ltac:(lia) Hx ltac:(lia)),
              (z_testbit_above_pow2 y (Z.of_nat n) j ltac:(lia) Hy ltac:(lia)).
      reflexivity.
Qed.

Theorem tac_bitwised_sound : forall n, wtactical_sound (tac_bitwised n).
Proof.
  intros n [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_bitwised in Ht; simpl in Ht. destruct g; try discriminate; injection Ht as <-.
  - assert (Hr : ~ ~ wform_eval env (bitwised_range i i0 n)).
    { intro Hn. apply (use_valid _ (hs, bitwised_range i i0 n) env Hv); [left; reflexivity | split; assumption]. }
    assert (Hb : ~ ~ wform_eval env (wconj (bitwised_eqs_exact i i0 n))).
    { intro Hn. apply (use_valid _ (hs, wconj (bitwised_eqs_exact i i0 n)) env Hv); [right; left; reflexivity | split; assumption]. }
    apply Hr; intros [Ha Hbnd]. apply Hb; intro Hbits. apply Hg. simpl.
    apply (proj2 (z_bitwised_eq_iff (ieval env i) (ieval env i0) n Ha Hbnd)).
    apply (proj1 (bitwised_eqs_exact_iff env i i0 n)). exact Hbits.
  - assert (Hr : ~ ~ wform_eval env (bitwised_range i i0 n)).
    { intro Hn. apply (use_valid _ (hs, bitwised_range i i0 n) env Hv); [left; reflexivity | split; assumption]. }
    assert (Hb : ~ ~ ~ wform_eval env (wconj (bitwised_eqs_exact i i0 n))).
    { intro Hn. apply (use_valid _ (hs, WNot (wconj (bitwised_eqs_exact i i0 n))) env Hv);
        [right; left; reflexivity | split; assumption]. }
    apply Hr; intros [Ha Hbnd]. apply Hb; intro Hbits. apply Hg. simpl. intro Heq.
    apply Hbits. apply (proj2 (bitwised_eqs_exact_iff env i i0 n)).
    apply (proj1 (z_bitwised_eq_iff (ieval env i) (ieval env i0) n Ha Hbnd)). exact Heq.
Qed.

(* ========================================================================= *)
(* Section 4: Tactical 9 - TacNormalForm (CNF on goal, DNF on hypothesis)    *)
(* ========================================================================= *)

(** [TacNormalForm.ml:38-62]: Polarity-indexed CNF decomposition for goal
    splitting and DNF decomposition for hypothesis splitting, including exact
    [WXor] handling. Structurally decreasing on [p]. *)
Fixpoint cnf_list_pol (pos : bool) (p : wform) : list wform :=
  if pos then
    match p with
    | WTrue => []
    | WAnd a b => cnf_list_pol true a ++ cnf_list_pol true b
    | WImp a b => map (fun c => WImp a c) (cnf_list_pol true b)
    | WXor a b => [WOr a b; WOr (WNot a) (WNot b)]
    | WNot a => cnf_list_pol false a
    | _ => [p]
    end
  else
    match p with
    | WFalse => []
    | WOr a b => cnf_list_pol false a ++ cnf_list_pol false b
    | WImp a b => cnf_list_pol true a ++ cnf_list_pol false b
    | WXor a b => [WOr (WNot a) b; WOr a (WNot b)]
    | WNot a => cnf_list_pol true a
    | _ => [WNot p]
    end.

Fixpoint dnf_list_pol (pos : bool) (p : wform) : list wform :=
  if pos then
    match p with
    | WFalse => []
    | WOr a b => dnf_list_pol true a ++ dnf_list_pol true b
    | WXor a b => [WAnd a (WNot b); WAnd (WNot a) b]
    | WNot a => dnf_list_pol false a
    | _ => [p]
    end
  else
    match p with
    | WTrue => []
    | WAnd a b => dnf_list_pol false a ++ dnf_list_pol false b
    | WXor a b => [WAnd a b; WAnd (WNot a) (WNot b)]
    | WNot a => dnf_list_pol true a
    | _ => [WNot p]
    end.

Definition cnf_list (p : wform) : list wform := cnf_list_pol true p.
Definition dnf_list (p : wform) : list wform := dnf_list_pol true p.

Definition tac_normal_form_goal : wtactic :=
  fun sq => Some (map (fun c => (fst sq, c)) (cnf_list (snd sq))).

Definition tac_normal_form_step (k : nat) : wtactic :=
  fun sq =>
    match nth_error (fst sq) k with
    | Some (SHave p) => Some (map (fun d => (replace_top (fst sq) k (SHave d), snd sq)) (dnf_list p))
    | _ => None
    end.

Definition pol_eval (env : wenv) (pos : bool) (p : wform) : Prop :=
  if pos then wform_eval env p else ~ wform_eval env p.

Lemma cnf_list_pol_sound : forall p pos env,
  (forall c, In c (cnf_list_pol pos p) -> ~ ~ wform_eval env c) ->
  ~ ~ pol_eval env pos p.
Proof.
  induction p; intros [|] env H Hnp; unfold pol_eval in *; simpl in *;
    try (apply (H _ (or_introl eq_refl)); exact Hnp).
  - exact (Hnp I).
  - exact (Hnp (fun x => x)).
  - apply (IHp false env H). exact Hnp.
  - apply (IHp true env H). intro Hp. apply Hnp. intro Hn. exact (Hn Hp).
  - assert (H1 : ~ ~ wform_eval env p1) by (apply (IHp1 true env); intros c Hc; apply H; apply in_or_app; left; exact Hc).
    assert (H2 : ~ ~ wform_eval env p2) by (apply (IHp2 true env); intros c Hc; apply H; apply in_or_app; right; exact Hc).
    apply H1; intro A. apply H2; intro B. apply Hnp. exact (conj A B).
  - assert (H1 : ~ ~ ~ wform_eval env p1) by (apply (IHp1 false env); intros c Hc; apply H; apply in_or_app; left; exact Hc).
    assert (H2 : ~ ~ ~ wform_eval env p2) by (apply (IHp2 false env); intros c Hc; apply H; apply in_or_app; right; exact Hc).
    apply H1; intro N1. apply H2; intro N2. apply Hnp. intros [A | B]; [exact (N1 A) | exact (N2 B)].
  - apply Hnp. intro Hp1. exfalso. apply (IHp2 true env).
    + intros c Hc Hnc. apply (H (WImp p1 c)); [apply in_map; exact Hc | intro Hi; exact (Hnc (Hi Hp1))].
    + intro Hp2. apply Hnp. intros _. exact Hp2.
  - assert (H1 : ~ ~ wform_eval env p1) by (apply (IHp1 true env); intros c Hc; apply H; apply in_or_app; left; exact Hc).
    assert (H2 : ~ ~ ~ wform_eval env p2) by (apply (IHp2 false env); intros c Hc; apply H; apply in_or_app; right; exact Hc).
    apply H1; intro A. apply H2; intro N2. apply Hnp. intro Hi. exact (N2 (Hi A)).
  - assert (H1 : ~ ~ wform_eval env (WOr p1 p2)) by (apply H; left; reflexivity).
    assert (H2 : ~ ~ wform_eval env (WOr (WNot p1) (WNot p2))) by (apply H; right; left; reflexivity).
    apply H1; intros [A | B]; apply H2; intros [NA | NB]; [exact (NA A) | apply Hnp; left; auto | apply Hnp; right; auto | exact (NB B)].
  - assert (H1 : ~ ~ wform_eval env (WOr (WNot p1) p2)) by (apply H; left; reflexivity).
    assert (H2 : ~ ~ wform_eval env (WOr p1 (WNot p2))) by (apply H; right; left; reflexivity).
    apply H1; intros [NA | B]; apply H2; intros [A | NB].
    + exact (NA A).
    + apply Hnp. intros [[Ha _] | [_ Hb]]; [exact (NA Ha) | exact (NB Hb)].
    + apply Hnp. intros [[_ Hnb] | [Hna _]]; [exact (Hnb B) | exact (Hna A)].
    + exact (NB B).
Qed.

Lemma dnf_list_pol_sound : forall p pos env,
  (forall d, In d (dnf_list_pol pos p) -> ~ wform_eval env d) ->
  ~ pol_eval env pos p.
Proof.
  induction p; intros [|] env H Hp; unfold pol_eval in *; simpl in *;
    try exact (H _ (or_introl eq_refl) Hp).
  - exact (Hp I).
  - exact Hp.
  - exact (IHp false env H Hp).
  - apply Hp. intro Ha. exact (IHp true env H Ha).
  - apply Hp. split.
    + exfalso. apply (IHp1 false env); [intros d Hd; apply H; apply in_or_app; left; exact Hd|].
      intro A. apply Hp. split; [exact A|].
      exfalso. apply (IHp2 false env); [intros d Hd; apply H; apply in_or_app; right; exact Hd|].
      intro B. apply Hp. exact (conj A B).
    + exfalso. apply (IHp2 false env); [intros d Hd; apply H; apply in_or_app; right; exact Hd|].
      intro B. apply Hp. split; [|exact B].
      exfalso. apply (IHp1 false env); [intros d Hd; apply H; apply in_or_app; left; exact Hd|].
      intro A. apply Hp. exact (conj A B).
  - destruct Hp as [A | B].
    + apply (IHp1 true env); [intros d Hd; apply H; apply in_or_app; left; exact Hd | exact A].
    + apply (IHp2 true env); [intros d Hd; apply H; apply in_or_app; right; exact Hd | exact B].
  - destruct Hp as [[A NB] | [NA B]].
    + exact (H (WAnd p1 (WNot p2)) (or_introl eq_refl) (conj A NB)).
    + exact (H (WAnd (WNot p1) p2) (or_intror (or_introl eq_refl)) (conj NA B)).
  - apply Hp.
    assert (Hna : ~ wform_eval env p1).
    { intro A. apply (H (WAnd p1 p2) (or_introl eq_refl)). split; [exact A|].
      exfalso. apply Hp. left. split; [exact A|]. intro B.
      exact (H (WAnd p1 p2) (or_introl eq_refl) (conj A B)). }
    assert (Hnb : ~ wform_eval env p2).
    { intro B. exact (Hp (or_intror (conj Hna B))). }
    exfalso. exact (H (WAnd (WNot p1) (WNot p2)) (or_intror (or_introl eq_refl)) (conj Hna Hnb)).
Qed.

Theorem tac_normal_form_goal_sound : wtactical_sound tac_normal_form_goal.
Proof.
  intros [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_normal_form_goal, cnf_list in Ht; simpl in Ht. injection Ht as <-.
  apply (cnf_list_pol_sound g true env); [|exact Hg].
  intros c Hc Hnc. apply (use_valid _ (hs, c) env Hv); [apply in_map; exact Hc | split; assumption].
Qed.

Theorem tac_normal_form_step_sound : forall k, wtactical_sound (tac_normal_form_step k).
Proof.
  intros k [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_normal_form_step, dnf_list in Ht; simpl in Ht.
  destruct (nth_error hs k) as [[p | | ] | ] eqn:En; try discriminate.
  injection Ht as <-.
  apply (dnf_list_pol_sound p true env); [|exact (wseq_eval_nth env hs k (SHave p) En Hh)].
  intros d Hd Hdv. apply (use_valid _ (replace_top hs k (SHave d), g) env Hv).
  - apply (in_map (fun d0 => (replace_top hs k (SHave d0), g)) _ d Hd).
  - split; [apply replace_top_eval; [exact Hdv | exact Hh] | exact Hg].
Qed.

(* ========================================================================= *)
(* Section 5: Tactical 10 - TacRange (TacRange.ml)                           *)
(* ========================================================================= *)

Fixpoint range_eq_forms (e : iterm) (a : Z) (cnt : nat) : list wform :=
  match cnt with
  | O => []
  | S n => WEq e (ICst a) :: range_eq_forms e (a + 1) n
  end.

(** [TacRange.ml:17-58]: split on [e < a], [e = a], ..., [e = b], [b < e]. *)
Definition tac_range (e : iterm) (a b : Z) : wtactic :=
  fun sq =>
    if Z.ltb b a then None
    else
      let cnt := S (Z.to_nat (b - a)) in
      let cases := WLt e (ICst a) :: range_eq_forms e a cnt ++ [WLt (ICst b) e] in
      Some (map (fun c => (SHave c :: fst sq, snd sq)) cases).

Lemma range_eq_forms_cover : forall e v a cnt,
  a <= v < a + Z.of_nat cnt ->
  exists c, In c (range_eq_forms e a cnt) /\ (forall env, ieval env e = v -> wform_eval env c).
Proof.
  intros e v a cnt. revert a. induction cnt as [|n IH]; intros a Hb; [lia|].
  destruct (Z.eq_dec v a) as [-> | Hneq].
  - exists (WEq e (ICst a)). split; [left; reflexivity | intros env He; exact He].
  - destruct (IH (a + 1) ltac:(lia)) as [c [Hin Hc]].
    exists c. split; [right; exact Hin | exact Hc].
Qed.

Theorem tac_range_sound : forall e a b, wtactical_sound (tac_range e a b).
Proof.
  intros e a b [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_range in Ht; cbn [fst snd] in Ht.
  destruct (Z.ltb b a) eqn:Eba; try discriminate.
  apply Z.ltb_ge in Eba. injection Ht as <-.
  set (v := ieval env e).
  destruct (Z_lt_ge_dec v a) as [Hlt | Hge].
  - apply (use_valid _ (SHave (WLt e (ICst a)) :: hs, g) env Hv); [left; reflexivity|].
    split; simpl; [split; [exact Hlt | exact Hh] | exact Hg].
  - destruct (Z_lt_ge_dec b v) as [Hgt | Hle].
    + apply (use_valid _ (SHave (WLt (ICst b) e) :: hs, g) env Hv).
      * right; right. apply (in_map (fun c0 => (SHave c0 :: hs, g)) _ (WLt (ICst b) e)).
        apply in_or_app; right; left; reflexivity.
      * split; simpl; [split; [exact Hgt | exact Hh] | exact Hg].
    + assert (Hbnd : a <= v < a + Z.of_nat (S (Z.to_nat (b - a)))) by lia.
      destruct (range_eq_forms_cover e v a (S (Z.to_nat (b - a))) Hbnd) as [c [Hin Hc]].
      apply (use_valid _ (SHave c :: hs, g) env Hv).
      * simpl in Hin. destruct Hin as [<- | Hin].
        -- right; left; reflexivity.
        -- right; right. apply (in_map (fun c0 => (SHave c0 :: hs, g)) _ c).
           apply in_or_app; left; exact Hin.
      * split; simpl; [split; [apply Hc; reflexivity | exact Hh] | exact Hg].
Qed.

(* ========================================================================= *)
(* Section 6: Tactical 11 - TacSequence (TacSequence.ml)                     *)
(* ========================================================================= *)

Fixpoint rw_sterm_s (src dst s : sterm) : sterm :=
  if sterm_eqb s src then dst
  else match s with
  | SVar _ | SNil | SSingle _ => s
  | SConcat xs =>
      SConcat ((fix go l := match l with [] => [] | u :: us => rw_sterm_s src dst u :: go us end) xs)
  | SRepeat a n => SRepeat (rw_sterm_s src dst a) n
  end.

Fixpoint rw_sterm_wform (src dst : sterm) (p : wform) : wform :=
  match p with
  | WSEq s1 s2 => WSEq (rw_sterm_s src dst s1) (rw_sterm_s src dst s2)
  | WNot q => WNot (rw_sterm_wform src dst q)
  | WAnd p1 p2 => WAnd (rw_sterm_wform src dst p1) (rw_sterm_wform src dst p2)
  | WOr p1 p2 => WOr (rw_sterm_wform src dst p1) (rw_sterm_wform src dst p2)
  | WImp p1 p2 => WImp (rw_sterm_wform src dst p1) (rw_sterm_wform src dst p2)
  | WXor p1 p2 => WXor (rw_sterm_wform src dst p1) (rw_sterm_wform src dst p2)
  | WForall x q =>
      if ivar_in_sterm x src || ivar_in_sterm x dst then WForall x q
      else WForall x (rw_sterm_wform src dst q)
  | WExists x q =>
      if ivar_in_sterm x src || ivar_in_sterm x dst then WExists x q
      else WExists x (rw_sterm_wform src dst q)
  | _ => p
  end.

Lemma rw_sterm_s_unfold : forall src dst s,
  rw_sterm_s src dst s =
  if sterm_eqb s src then dst
  else match s with
  | SVar _ | SNil | SSingle _ => s
  | SConcat xs =>
      SConcat ((fix go l := match l with [] => [] | u :: us => rw_sterm_s src dst u :: go us end) xs)
  | SRepeat a n => SRepeat (rw_sterm_s src dst a) n
  end.
Proof. destruct s; reflexivity. Qed.

Lemma rw_sterm_s_eval : forall s env src dst,
  seval env src = seval env dst ->
  seval env (rw_sterm_s src dst s) = seval env s.
Proof.
  fix IH 1. intros s env src dst Heq.
  rewrite rw_sterm_s_unfold.
  destruct (sterm_eqb s src) eqn:Es.
  - apply sterm_eqb_eq in Es. subst s. symmetry. exact Heq.
  - clear Es. destruct s; cbn [seval]; try reflexivity.
    + induction l as [|u us IHu]; [reflexivity|].
      rewrite (IH u env src dst Heq). f_equal. exact IHu.
    + rewrite IH by exact Heq. reflexivity.
Qed.

Lemma rw_sterm_wform_eval : forall p env src dst,
  seval env src = seval env dst ->
  (wform_eval env (rw_sterm_wform src dst p) <-> wform_eval env p).
Proof.
  induction p; intros env src dst Heq; simpl; try reflexivity.
  - rewrite !rw_sterm_s_eval by exact Heq. reflexivity.
  - rewrite IHp by exact Heq. reflexivity.
  - rewrite IHp1, IHp2 by exact Heq. reflexivity.
  - rewrite IHp1, IHp2 by exact Heq. reflexivity.
  - rewrite IHp1, IHp2 by exact Heq. reflexivity.
  - rewrite IHp1, IHp2 by exact Heq. reflexivity.
  - destruct (ivar_in_sterm n src || ivar_in_sterm n dst) eqn:Eb; [reflexivity|].
    apply orb_false_iff in Eb. destruct Eb as [Hs Hd]. simpl.
    split; intros Hq v;
      [apply (proj1 (IHp (upd_i env n v) src dst ltac:(rewrite !seval_upd_unused by assumption; exact Heq)))
      |apply (proj2 (IHp (upd_i env n v) src dst ltac:(rewrite !seval_upd_unused by assumption; exact Heq)))];
      apply Hq.
  - destruct (ivar_in_sterm n src || ivar_in_sterm n dst) eqn:Eb; [reflexivity|].
    apply orb_false_iff in Eb. destruct Eb as [Hs Hd]. simpl.
    split; intros [v Hv]; exists v;
      [apply (proj1 (IHp (upd_i env n v) src dst ltac:(rewrite !seval_upd_unused by assumption; exact Heq)))
      |apply (proj2 (IHp (upd_i env n v) src dst ltac:(rewrite !seval_upd_unused by assumption; exact Heq)))];
      exact Hv.
Qed.

Lemma list_repeat_z_app : forall l m n, list_repeat_z l (m + n) = list_repeat_z l m ++ list_repeat_z l n.
Proof. intros l m n; induction m as [|m IH]; simpl; [reflexivity | rewrite IH, app_assoc; reflexivity]. Qed.

Lemma list_repeat_z_succ_r : forall l n, list_repeat_z l (S n) = list_repeat_z l n ++ l.
Proof. intros l n; replace (S n) with (n + 1)%nat by lia; rewrite list_repeat_z_app; simpl; rewrite app_nil_r; reflexivity. Qed.

Lemma z_repeat_list_nonpos : forall l n, n <= 0 -> z_repeat_list l n = [].
Proof. intros l n Hn; unfold z_repeat_list; rewrite (proj2 (Z.leb_le _ _) Hn); reflexivity. Qed.

Lemma z_repeat_list_unroll_left : forall l n,
  0 <= n - 1 -> z_repeat_list l n = l ++ z_repeat_list l (n - 1).
Proof.
  intros l n Hn. unfold z_repeat_list.
  assert (Hp : Z.leb n 0 = false) by (apply Z.leb_gt; lia).
  rewrite Hp. destruct (Z.eq_dec n 1) as [-> | Hneq].
  - simpl. rewrite app_nil_r. reflexivity.
  - assert (Hp1 : Z.leb (n - 1) 0 = false) by (apply Z.leb_gt; lia).
    rewrite Hp1. replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia. reflexivity.
Qed.

Lemma z_repeat_list_unroll_right : forall l n,
  0 <= n - 1 -> z_repeat_list l n = z_repeat_list l (n - 1) ++ l.
Proof.
  intros l n Hn. unfold z_repeat_list.
  assert (Hp : Z.leb n 0 = false) by (apply Z.leb_gt; lia).
  rewrite Hp. destruct (Z.eq_dec n 1) as [-> | Hneq].
  - simpl. rewrite app_nil_r. reflexivity.
  - assert (Hp1 : Z.leb (n - 1) 0 = false) by (apply Z.leb_gt; lia).
    rewrite Hp1. replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia.
    apply list_repeat_z_succ_r.
Qed.

Lemma z_repeat_list_sum : forall l n1 n2,
  0 <= n1 -> 0 <= n2 ->
  z_repeat_list l (n1 + n2) = z_repeat_list l n1 ++ z_repeat_list l n2.
Proof.
  intros l n1 n2 H1 H2. unfold z_repeat_list.
  destruct (Z.eq_dec n1 0) as [-> | H1p]; [simpl; reflexivity|].
  destruct (Z.eq_dec n2 0) as [-> | H2p].
  - rewrite Z.add_0_r. simpl. rewrite app_nil_r. reflexivity.
  - assert (E1 : Z.leb n1 0 = false) by (apply Z.leb_gt; lia).
    assert (E2 : Z.leb n2 0 = false) by (apply Z.leb_gt; lia).
    assert (E12 : Z.leb (n1 + n2) 0 = false) by (apply Z.leb_gt; lia).
    rewrite E1, E2, E12. rewrite Z2Nat.inj_add by lia.
    apply list_repeat_z_app.
Qed.

Inductive seq_unroll_mode : Type :=
  | SeqLeft
  | SeqRight
  | SeqSum.

(** [TacSequence.ml:43-97]: unroll [a *^ n] left, right, or over sum [n1 + n2]. *)
Definition tac_sequence (mode : seq_unroll_mode) (s : sterm) : wtactic :=
  fun sq =>
    let hs := fst sq in
    let g := snd sq in
    match s with
    | SRepeat a n =>
        match mode with
        | SeqLeft =>
            let p := IAdd n (ICst (-1)) in
            let unroll := SConcat [a; SRepeat a p] in
            Some [
              (SHave (WLe n (ICst 0)) :: hs, rw_sterm_wform s (SConcat []) g);
              (SHave (WLe (ICst 0) p) :: hs, rw_sterm_wform s unroll g)
            ]
        | SeqRight =>
            let p := IAdd n (ICst (-1)) in
            let unroll := SConcat [SRepeat a p; a] in
            Some [
              (SHave (WLe n (ICst 0)) :: hs, rw_sterm_wform s (SConcat []) g);
              (SHave (WLe (ICst 0) p) :: hs, rw_sterm_wform s unroll g)
            ]
        | SeqSum =>
            match n with
            | IAdd n1 n2 =>
                let pos := WAnd (WLe (ICst 0) n1) (WLe (ICst 0) n2) in
                let cat := SConcat [SRepeat a n1; SRepeat a n2] in
                Some [
                  (hs, pos);
                  (SHave pos :: hs, rw_sterm_wform s cat g)
                ]
            | _ => None
            end
        end
    | _ => None
    end.

Theorem tac_sequence_sound : forall mode s, wtactical_sound (tac_sequence mode s).
Proof.
  intros mode s [hs g] subs Ht Hv env [Hh Hg].
  unfold tac_sequence in Ht; simpl in Ht. destruct s; try discriminate.
  destruct mode.
  - injection Ht as <-.
    destruct (Z_le_gt_dec (ieval env i) 0) as [Hle | Hgt].
    + apply (use_valid _ (SHave (WLe i (ICst 0)) :: hs, rw_sterm_wform (SRepeat s i) (SConcat []) g) env Hv);
        [left; reflexivity|].
      split; simpl; [split; [exact Hle | exact Hh]|].
      intro Hrw. apply Hg. apply rw_sterm_wform_eval in Hrw; [exact Hrw|].
      simpl. apply z_repeat_list_nonpos. exact Hle.
    + apply (use_valid _ (SHave (WLe (ICst 0) (IAdd i (ICst (-1)))) :: hs,
                 rw_sterm_wform (SRepeat s i) (SConcat [s; SRepeat s (IAdd i (ICst (-1)))]) g) env Hv);
        [right; left; reflexivity|].
      split; simpl; [split; [lia | exact Hh]|].
      intro Hrw. apply Hg. apply rw_sterm_wform_eval in Hrw; [exact Hrw|].
      simpl. rewrite app_nil_r.
      replace (ieval env i + -1) with (ieval env i - 1) by lia.
      apply z_repeat_list_unroll_left. lia.
  - injection Ht as <-.
    destruct (Z_le_gt_dec (ieval env i) 0) as [Hle | Hgt].
    + apply (use_valid _ (SHave (WLe i (ICst 0)) :: hs, rw_sterm_wform (SRepeat s i) (SConcat []) g) env Hv);
        [left; reflexivity|].
      split; simpl; [split; [exact Hle | exact Hh]|].
      intro Hrw. apply Hg. apply rw_sterm_wform_eval in Hrw; [exact Hrw|].
      simpl. apply z_repeat_list_nonpos. exact Hle.
    + apply (use_valid _ (SHave (WLe (ICst 0) (IAdd i (ICst (-1)))) :: hs,
                 rw_sterm_wform (SRepeat s i) (SConcat [SRepeat s (IAdd i (ICst (-1))); s]) g) env Hv);
        [right; left; reflexivity|].
      split; simpl; [split; [lia | exact Hh]|].
      intro Hrw. apply Hg. apply rw_sterm_wform_eval in Hrw; [exact Hrw|].
      simpl. rewrite app_nil_r.
      replace (ieval env i + -1) with (ieval env i - 1) by lia.
      apply z_repeat_list_unroll_right. lia.
  - destruct i; try discriminate. injection Ht as <-.
    assert (Hpos : ~ ~ wform_eval env (WAnd (WLe (ICst 0) i1) (WLe (ICst 0) i2))).
    { intro Hn. apply (use_valid _ (hs, WAnd (WLe (ICst 0) i1) (WLe (ICst 0) i2)) env Hv);
        [left; reflexivity | split; assumption]. }
    apply Hpos; intros [H1 H2].
    apply (use_valid _ (SHave (WAnd (WLe (ICst 0) i1) (WLe (ICst 0) i2)) :: hs,
               rw_sterm_wform (SRepeat s (IAdd i1 i2)) (SConcat [SRepeat s i1; SRepeat s i2]) g) env Hv);
      [right; left; reflexivity|].
    split; simpl; [split; [exact (conj H1 H2) | exact Hh]|].
    intro Hrw. apply Hg. apply rw_sterm_wform_eval in Hrw; [exact Hrw|].
    simpl. rewrite app_nil_r. apply z_repeat_list_sum; assumption.
Qed.

(* ========================================================================= *)
(* Section 7: ProofScript step-replay soundness (ProofScript.ml)             *)
(* ========================================================================= *)

Inductive pverdict : Type :=
  | PVValid
  | PVUnknown
  | PVTimeout
  | PVFailed
  | PVInvalid.

Unset Elimination Schemes.
Inductive pscript : Type :=
  | PSProver : pverdict -> pscript
  | PSTactic : nat -> list pscript -> pscript
  | PSError : pscript.
Set Elimination Schemes.

(** [ProofScript.ml:370-385]: pending subgoals count of a proof script tree. *)
Fixpoint ps_pending (sc : pscript) : nat :=
  match sc with
  | PSProver PVValid => O
  | PSProver _ => 1%nat
  | PSError => 1%nat
  | PSTactic _ subs =>
      (fix go (l : list pscript) : nat :=
        match l with
        | [] => O
        | s :: rest => (ps_pending s + go rest)%nat
        end) subs
  end.

(** [ProofScript.ml:16-31]: [around] top-level step lookup scanning
    [k, k-1, k+1, k-2, k+2, ...] bounded by [length hs]. *)
Fixpoint scan_around (pred : wstep -> bool) (hs : wseq) (k dist fuel : nat) : option nat :=
  match fuel with
  | O => None
  | S fuel' =>
      let try_idx (idx : nat) : option nat :=
        match nth_error hs idx with
        | Some st => if pred st then Some idx else None
        | None => None
        end in
      match if Nat.leb dist k then try_idx (k - dist)%nat else None with
      | Some idx => Some idx
      | None =>
          match try_idx (k + dist)%nat with
          | Some idx => Some idx
          | None => scan_around pred hs k (S dist) fuel'
          end
      end
  end.

Definition locate_top_step (pred : wstep -> bool) (hs : wseq) (k : nat) : option nat :=
  match nth_error hs k with
  | Some st => if pred st then Some k else scan_around pred hs k 1%nat (S (length hs))
  | None => scan_around pred hs k 1%nat (S (length hs))
  end.

Lemma scan_around_spec : forall pred hs k dist fuel idx,
  scan_around pred hs k dist fuel = Some idx ->
  exists st, nth_error hs idx = Some st /\ pred st = true.
Proof.
  intros pred hs k dist fuel. revert dist.
  induction fuel as [|f IH]; intros dist idx H; simpl in H; [discriminate|].
  destruct (if Nat.leb dist k
            then match nth_error hs (k - dist) with
                 | Some st => if pred st then Some (k - dist)%nat else None
                 | None => None
                 end
            else None) as [i1|] eqn:E1.
  - injection H as <-. destruct (Nat.leb dist k); try discriminate.
    destruct (nth_error hs (k - dist)) as [st|] eqn:En; try discriminate.
    destruct (pred st) eqn:Ep; try discriminate. injection E1 as <-.
    exists st; auto.
  - destruct (match nth_error hs (k + dist) with
              | Some st => if pred st then Some (k + dist)%nat else None
              | None => None
              end) as [i2|] eqn:E2.
    + injection H as <-.
      destruct (nth_error hs (k + dist)) as [st|] eqn:En; try discriminate.
      destruct (pred st) eqn:Ep; try discriminate. injection E2 as <-.
      exists st; auto.
    + exact (IH (S dist) idx H).
Qed.

Theorem locate_top_step_sound : forall pred hs k idx,
  locate_top_step pred hs k = Some idx ->
  exists st, nth_error hs idx = Some st /\ pred st = true.
Proof.
  intros pred hs k idx H. unfold locate_top_step in H.
  destruct (nth_error hs k) as [st|] eqn:En.
  - destruct (pred st) eqn:Ep.
    + injection H as <-. exists st; auto.
    + exact (scan_around_spec pred hs k 1%nat (S (length hs)) idx H).
  - exact (scan_around_spec pred hs k 1%nat (S (length hs)) idx H).
Qed.

(** [ProofScript.ml] replay: given an external sound leaf oracle [oracle] and
    a tactical dispatcher [dispatch], replay a script tree on a root sequent. *)
Fixpoint ps_replay
    (oracle : wsequent -> pverdict -> bool)
    (dispatch : nat -> wtactic)
    (sc : pscript) (sq : wsequent) : bool :=
  match sc with
  | PSProver v => oracle sq v
  | PSError => false
  | PSTactic tid sub_scripts =>
      match dispatch tid sq with
      | None => false
      | Some sub_goals =>
          (fix go (scs : list pscript) (sqs : list wsequent) : bool :=
            match scs, sqs with
            | [], [] => true
            | s :: sr, g :: gr => ps_replay oracle dispatch s g && go sr gr
            | _, _ => false
            end) sub_scripts sub_goals
      end
  end.

Theorem ps_replay_sound : forall oracle dispatch sc sq,
  (forall s v, oracle s v = true -> wvalid s) ->
  (forall tid, wtactical_sound (dispatch tid)) ->
  ps_replay oracle dispatch sc sq = true ->
  wvalid sq.
Proof.
  intros oracle dispatch.
  fix IH 1. intros sc sq Hor Hdisp Hrep.
  destruct sc as [v | tid sub_scripts | ]; simpl in Hrep.
  - exact (Hor sq v Hrep).
  - destruct (dispatch tid sq) as [sub_goals|] eqn:Ed; try discriminate.
    apply (Hdisp tid sq sub_goals Ed).
    assert (Hwalk : forall scs sqs,
      (fix go (scs0 : list pscript) (sqs0 : list wsequent) : bool :=
        match scs0, sqs0 with
        | [], [] => true
        | s :: sr, g :: gr => ps_replay oracle dispatch s g && go sr gr
        | _, _ => false
        end) scs sqs = true ->
      wall_valid sqs).
    { induction scs as [|s sr IHs]; intros [|g gr] Hw; simpl in Hw; try discriminate.
      - intros x [].
      - apply andb_true_iff in Hw. destruct Hw as [H1 H2].
        intros x [<- | Hin].
        + exact (IH s g Hor Hdisp H1).
        + exact (IHs gr H2 x Hin). }
    exact (Hwalk sub_scripts sub_goals Hrep).
  - discriminate.
Qed.

Theorem ps_replay_zero_pending : forall oracle dispatch sc sq,
  (forall s v, oracle s v = true -> v = PVValid) ->
  ps_replay oracle dispatch sc sq = true ->
  ps_pending sc = O.
Proof.
  intros oracle dispatch.
  fix IH 1. intros sc sq Hor Hrep.
  destruct sc as [v | tid sub_scripts | ]; simpl in *.
  - rewrite (Hor sq v Hrep). reflexivity.
  - destruct (dispatch tid sq) as [sub_goals|] eqn:Ed; try discriminate.
    clear Ed. revert sub_goals Hrep.
    induction sub_scripts as [|s sr IHs]; intros [|g gr] Hw; simpl in Hw; try discriminate.
    + reflexivity.
    + apply andb_true_iff in Hw. destruct Hw as [H1 H2].
      rewrite (IH s g Hor H1), (IHs gr H2). reflexivity.
  - discriminate.
Qed.
