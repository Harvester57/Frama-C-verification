(* WbTacticsInt: the integer and bit-vector tacticals of Frama-C 35.0~~dev
   not covered by Stages 32 / 38, on the nested sequent model:
   TacBittest (Wp.bittestrange), TacBitwised (Wp.bitwised, including the
   native OCaml masks `1 lsl k` of TacBitwised.ml:16, which wrap for
   k >= 62), TacShift (Wp.shift), TacModMask (Wp.modmask) and TacArray
   (Wp.array). *)

From Stdlib Require Import ZArith List Bool Lia.
From WpBackendVerified Require Import WbSequent WbTactics.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Bit lemmas                                                           *)
(* ------------------------------------------------------------------ *)

Lemma testbit_small_false : forall n k,
  0 <= k -> 0 <= n < 2 ^ k -> Z.testbit n k = false.
Proof.
  intros n k Hk Hn. rewrite <- (Z.mod_small n (2 ^ k)) by lia.
  apply Z.mod_pow2_bits_high. lia.
Qed.

Lemma testbit_band_true : forall n k,
  0 <= k -> 2 ^ k <= n < 2 ^ (k + 1) -> Z.testbit n k = true.
Proof.
  intros n k Hk Hn.
  assert (Hp : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  assert (Hq : n / 2 ^ k = 1).
  { symmetry. apply Z.div_unique with (n - 2 ^ k); [left; rewrite Z.pow_add_r in Hn by lia; lia|].
    lia. }
  pose proof (Z.testbit_spec' n k Hk) as Hs. rewrite Hq in Hs. simpl in Hs.
  destruct (Z.testbit n k); simpl in Hs; [reflexivity|discriminate].
Qed.

(* ------------------------------------------------------------------ *)
(* TacBittest.ml:47-64                                                  *)
(* ------------------------------------------------------------------ *)

Definition bittest_inf (n : term) (k : Z) : form :=
  FAnd (FBit n k) (FImp (FLe (TCst 0) n) (FLe (TCst (2 ^ k)) n)).

Definition bittest_sup (n : term) (k : Z) : form :=
  FAnd (FNot (FBit n k))
       (FImp (FAnd (FLe (TCst 0) n) (FLt n (TCst (2 ^ (k + 1))))) (FLt n (TCst (2 ^ k)))).

(* The selection is a bit_test(n,k) term; the two cases are inserted at
   the selected step ([pos]). *)
Definition tac_bittest (n : term) (k : Z) (pos : nat) : tactic :=
  fun sq =>
    if (0 <=? k) && (k <? 128) then
      Some [(q_ins (fst sq) pos (SHave (bittest_inf n k)), snd sq);
            (q_ins (fst sq) pos (SHave (bittest_sup n k)), snd sq)]
    else None.

Theorem tac_bittest_local_sound : forall n k pos, local_sound (tac_bittest n k pos).
Proof.
  intros n k pos dom [hs g] subs m Ht Hr. unfold tac_bittest in Ht; simpl in Ht.
  destruct ((0 <=? k) && (k <? 128)) eqn:Ek; [|discriminate].
  apply andb_prop in Ek. destruct Ek as [Ek _]. apply Z.leb_le in Ek.
  injection Ht; intros; subst.
  apply refutes_split in Hr. destruct Hr as [Hh Hg].
  destruct (Z.testbit (teval m n) k) eqn:Eb.
  - eexists; split; [left; reflexivity|]. apply refutes_split. split; [|assumption].
    apply q_ins_weaken; [|assumption]. simpl. rewrite Eb. simpl.
    destruct (Z.leb_spec 0 (teval m n)); simpl; [|reflexivity].
    apply Z.leb_le. destruct (Z.le_gt_cases (2 ^ k) (teval m n)); [assumption|].
    rewrite testbit_small_false in Eb by lia. discriminate.
  - eexists; split; [right; left; reflexivity|]. apply refutes_split. split; [|assumption].
    apply q_ins_weaken; [|assumption]. simpl. rewrite Eb. simpl.
    destruct (Z.leb_spec 0 (teval m n)); destruct (Z.ltb_spec (teval m n) (2 ^ (k + 1)));
      simpl; try reflexivity.
    apply Z.ltb_lt. destruct (Z.lt_ge_cases (teval m n) (2 ^ k)); [assumption|].
    rewrite testbit_band_true in Eb by lia. discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* TacBitwised.ml:9-62                                                  *)
(* ------------------------------------------------------------------ *)

(* OCaml native int: 63-bit two's complement. *)
Definition wrap63 (z : Z) : Z := ((z + 2 ^ 62) mod 2 ^ 63) - 2 ^ 62.

(* bit_test x k = Cint.l_and x (F.e_int (1 lsl k)): the mask is computed on
   OCaml native ints (upstream) or exactly (reference). *)
Definition mask_upstream (k : nat) : Z := wrap63 (2 ^ Z.of_nat k).
Definition mask_exact (k : nat) : Z := 2 ^ Z.of_nat k.

(* bitwise_eqs a b (n-1): one equality per bit, k = n-1 down to 0. *)
Fixpoint bits_conj (mask : nat -> Z) (a b : term) (k : nat) : form :=
  match k with
  | O => FTrue
  | S k' => FAnd (FEq (TLand a (TCst (mask k'))) (TLand b (TCst (mask k'))))
                 (bits_conj mask a b k')
  end.

Definition range_form (a : term) (n : nat) : form :=
  FAnd (FLe (TCst 0) a) (FLt a (TCst (2 ^ Z.of_nat n))).

(* Clause(Goal (a = b)) and Clause(Goal (a <> b)), spinner 0..64. *)
Definition bitwised_core (mask : nat -> Z) (n : Z) : tactic :=
  fun sq =>
    if (0 <=? n) && (n <=? 64) then
      let nn := Z.to_nat n in
      match snd sq with
      | FEq a b =>
          Some [(fst sq, FAnd (range_form a nn) (range_form b nn));
                (fst sq, bits_conj mask a b nn)]
      | FNot (FEq a b) =>
          Some [(fst sq, FAnd (range_form a nn) (range_form b nn));
                (fst sq, FNot (bits_conj mask a b nn))]
      | _ => None
      end
    else None.

Definition tac_bitwised_upstream := bitwised_core mask_upstream.
Definition tac_bitwised := bitwised_core mask_exact.

Lemma bits_conj_eval : forall dom m mask a b k,
  feval dom m (bits_conj mask a b k) = true <->
  forall j, (j < k)%nat ->
    Z.land (teval m a) (mask j) = Z.land (teval m b) (mask j).
Proof.
  intros dom m mask a b k. induction k as [|k IH]; simpl.
  - split; [intros _ j Hj; lia|reflexivity].
  - rewrite andb_true_iff, Z.eqb_eq, IH. split.
    + intros [H1 H2] j Hj. destruct (Nat.eq_dec j k); [subst; assumption|apply H2; lia].
    + intros H. split; [apply H; lia|intros j Hj; apply H; lia].
Qed.

Lemma bits_conj_refl : forall dom m mask a b k,
  teval m a = teval m b -> feval dom m (bits_conj mask a b k) = true.
Proof.
  intros. apply bits_conj_eval. intros j _. rewrite H. reflexivity.
Qed.

Lemma mask_upstream_small : forall k, (k <= 61)%nat -> mask_upstream k = 2 ^ Z.of_nat k.
Proof.
  intros k Hk. unfold mask_upstream, wrap63.
  assert (H1 : 0 < 2 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
  assert (H2 : 2 ^ Z.of_nat k <= 2 ^ 61) by (apply Z.pow_le_mono_r; lia).
  rewrite Z.mod_small; [lia|]. split; [lia|].
  replace (2 ^ 63) with (2 ^ 62 + 2 ^ 62) by reflexivity.
  replace (2 ^ 62) with (2 * 2 ^ 61) by reflexivity. lia.
Qed.

Lemma mask_upstream_62 : mask_upstream 62 = - 2 ^ 62.
Proof. reflexivity. Qed.

Lemma testbit_neg_pow62 : forall i, 62 <= i -> Z.testbit (- 2 ^ 62) i = true.
Proof.
  intros i Hi.
  replace (- 2 ^ 62) with (Z.lnot (Z.ones 62)) by reflexivity.
  rewrite Z.lnot_spec by lia. rewrite Z.ones_spec_high by lia. reflexivity.
Qed.

(* Every bit below n is selected by one of the n masks. *)
Definition mask_cover (mask : nat -> Z) (n : nat) : Prop :=
  forall i, 0 <= i < Z.of_nat n -> exists j, (j < n)%nat /\ Z.testbit (mask j) i = true.

Lemma mask_exact_cover : forall n, mask_cover mask_exact n.
Proof.
  intros n i Hi. exists (Z.to_nat i). split; [lia|].
  unfold mask_exact. rewrite Z2Nat.id by lia. apply Z.pow2_bits_true. lia.
Qed.

(* TacBitwised is sound for every spinner value: for k >= 62 the OCaml
   mask 1 lsl 62 = -2^62 still selects bits 62 and 63. *)
Lemma mask_upstream_cover : forall n, (n <= 64)%nat -> mask_cover mask_upstream n.
Proof.
  intros n Hn i Hi.
  destruct (Z.le_gt_cases i 61) as [Hs|Hs].
  - exists (Z.to_nat i). split; [lia|].
    rewrite mask_upstream_small by lia. rewrite Z2Nat.id by lia.
    apply Z.pow2_bits_true. lia.
  - exists 62%nat. split; [lia|]. rewrite mask_upstream_62.
    apply testbit_neg_pow62. lia.
Qed.

Lemma bitwised_eq : forall (mask : nat -> Z) (va vb : Z) (n : nat),
  mask_cover mask n ->
  0 <= va < 2 ^ Z.of_nat n -> 0 <= vb < 2 ^ Z.of_nat n ->
  (forall j, (j < n)%nat -> Z.land va (mask j) = Z.land vb (mask j)) ->
  va = vb.
Proof.
  intros mask va vb n Hc Ha Hb H.
  apply Z.bits_inj'. intros i Hi.
  destruct (Z.lt_ge_cases i (Z.of_nat n)) as [Hin|Hin].
  - destruct (Hc i (conj Hi Hin)) as [j [Hj Hm]].
    pose proof (H j Hj) as Hl.
    apply (f_equal (fun z => Z.testbit z i)) in Hl.
    rewrite !Z.land_spec, Hm, !andb_true_r in Hl. exact Hl.
  - assert (Hp : 2 ^ Z.of_nat n <= 2 ^ i) by (apply Z.pow_le_mono_r; lia).
    rewrite !testbit_small_false by lia. reflexivity.
Qed.

Lemma range_form_eval : forall dom m a n,
  feval dom m (range_form a n) = true <-> 0 <= teval m a < 2 ^ Z.of_nat n.
Proof.
  intros. unfold range_form. simpl. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. tauto.
Qed.

Lemma bitwised_core_local : forall mask,
  (forall n, (n <= 64)%nat -> mask_cover mask n) ->
  forall n, local_sound (bitwised_core mask n).
Proof.
  intros mask Hcov n dom [hs g] subs m Ht Hr. unfold bitwised_core in Ht; simpl in Ht.
  destruct ((0 <=? n) && (n <=? 64)) eqn:En; [|discriminate].
  apply andb_prop in En. destruct En as [En1 En2]. apply Z.leb_le in En1. apply Z.leb_le in En2.
  apply refutes_split in Hr. destruct Hr as [Hh Hg].
  assert (Hnn : (Z.to_nat n <= 64)%nat) by lia.
  set (nn := Z.to_nat n) in *.
  destruct g; try discriminate.
  - injection Ht; intros; subst.
    destruct (feval dom m (FAnd (range_form a nn) (range_form b nn))) eqn:Er.
    + exists (hs, bits_conj mask a b nn). split; [right; left; reflexivity|].
      apply refutes_split. split; [assumption|].
      destruct (feval dom m (bits_conj mask a b nn)) eqn:Ec; [|reflexivity].
      exfalso. simpl in Hg. apply Z.eqb_neq in Hg. apply Hg.
      change (feval dom m (range_form a nn) && feval dom m (range_form b nn) = true) in Er.
      apply andb_prop in Er. destruct Er as [Ea Eb].
      apply range_form_eval in Ea. apply range_form_eval in Eb.
      rewrite bits_conj_eval in Ec.
      apply (bitwised_eq mask _ _ nn (Hcov nn Hnn)); assumption.
    + exists (hs, FAnd (range_form a nn) (range_form b nn)). split; [left; reflexivity|].
      apply refutes_split. split; assumption.
  - destruct g; try discriminate. injection Ht; intros; subst.
    destruct (feval dom m (FAnd (range_form a nn) (range_form b nn))) eqn:Er.
    + exists (hs, FNot (bits_conj mask a b nn)). split; [right; left; reflexivity|].
      apply refutes_split. split; [assumption|]. simpl in *.
      apply negb_false_iff in Hg. apply Z.eqb_eq in Hg.
      rewrite bits_conj_refl by assumption. reflexivity.
    + exists (hs, FAnd (range_form a nn) (range_form b nn)). split; [left; reflexivity|].
      apply refutes_split. split; assumption.
Qed.

Theorem tac_bitwised_local_sound : forall n, local_sound (tac_bitwised n).
Proof. apply bitwised_core_local. intros. apply mask_exact_cover. Qed.

Theorem tac_bitwised_upstream_local_sound : forall n, local_sound (tac_bitwised_upstream n).
Proof. apply bitwised_core_local. apply mask_upstream_cover. Qed.

(* The OCaml masks differ from 2^k exactly from k = 62 on. *)
Theorem bitwised_mask_wraps : mask_upstream 62 <> mask_exact 62 /\ mask_upstream 63 = 0.
Proof. split; [discriminate|reflexivity]. Qed.

(* ------------------------------------------------------------------ *)
(* Guarded rewriting: TacShift, TacModMask                              *)
(* ------------------------------------------------------------------ *)

(* A rewrite of src into tgt everywhere, after proving a guard under the
   original hypotheses (Tactical.condition + Tactical.rewrite). *)
Definition guarded_rewrite (guard : form) (src tgt : term) : tactic :=
  fun sq => Some [(fst sq, guard); sequent_subst src tgt sq].

Lemma guarded_rewrite_local : forall guard src tgt,
  (forall dom m, feval dom m guard = true -> teval m src = teval m tgt) ->
  local_sound (guarded_rewrite guard src tgt).
Proof.
  intros guard src tgt Hv dom [hs g] subs m Ht Hr. unfold guarded_rewrite in Ht.
  injection Ht; intros; subst.
  pose proof Hr as Hr'. apply refutes_split in Hr. destruct Hr as [Hh Hg].
  destruct (feval dom m guard) eqn:Eg.
  - exists (sequent_subst src tgt (hs, g)). split; [right; left; reflexivity|].
    rewrite sequent_subst_refutes by (apply (Hv dom); assumption). exact Hr'.
  - exists (hs, guard). split; [left; reflexivity|]. apply refutes_split. auto.
Qed.

(* TacShift.ml:13-27: a >> n into a div 2^n under 0 <= a; a << n into
   a * 2^n (no guard); n is a constant in 0..64. *)
Definition tac_shift (e : term) : tactic :=
  fun sq =>
    match e with
    | TLsr a (TCst n) =>
        if (0 <=? n) && (n <=? 64)
        then guarded_rewrite (FLe (TCst 0) a) e (TQuot a (TCst (2 ^ n))) sq else None
    | TLsl a (TCst n) =>
        if (0 <=? n) && (n <=? 64)
        then Some [sequent_subst e (TMul a (TCst (2 ^ n))) sq] else None
    | _ => None
    end.

Theorem tac_shift_local_sound : forall e, local_sound (tac_shift e).
Proof.
  intros e dom s subs m Ht Hr. unfold tac_shift in Ht.
  destruct e; try discriminate; destruct e2; try discriminate;
    destruct ((0 <=? z) && (z <=? 64)) eqn:En; try discriminate;
    apply andb_prop in En; destruct En as [En _]; apply Z.leb_le in En.
  - (* lsl *)
    injection Ht; intros; subst. eexists; split; [left; reflexivity|].
    rewrite sequent_subst_refutes; [exact Hr|]. simpl. apply Z.shiftl_mul_pow2. assumption.
  - (* lsr *)
    eapply guarded_rewrite_local; [|exact Ht|exact Hr].
    intros dom' m' Hg. simpl in *. apply Z.leb_le in Hg.
    rewrite Z.shiftr_div_pow2 by assumption.
    rewrite Z.quot_div_nonneg; [reflexivity|assumption|apply Z.pow_pos_nonneg; lia].
Qed.

Definition is_pow2 (z : Z) : bool := (0 <? z) && Z.eqb z (2 ^ Z.log2 z).

(* TacModMask.ml:40-95: a mod 2^k into a land (2^k - 1), and a land (2^k -
   1) into a mod 2^k, both under 0 <= a (the "hard" forms with a symbolic
   power of two are covered by the same guard and are not modeled). *)
Definition tac_modmask (e : term) : tactic :=
  fun sq =>
    match e with
    | TRem a (TCst m) =>
        if is_pow2 m then guarded_rewrite (FLe (TCst 0) a) e (TLand a (TCst (m - 1))) sq
        else None
    | TLand a (TCst m) =>
        if is_pow2 (m + 1) then guarded_rewrite (FLe (TCst 0) a) e (TRem a (TCst (m + 1))) sq
        else None
    | _ => None
    end.

Lemma rem_pow2_land : forall a m, 0 <= a -> is_pow2 m = true ->
  Z.rem a m = Z.land a (m - 1).
Proof.
  intros a m Ha Hp. unfold is_pow2 in Hp. apply andb_prop in Hp. destruct Hp as [H0 H1].
  apply Z.ltb_lt in H0. apply Z.eqb_eq in H1.
  rewrite Z.rem_mod_nonneg by lia. rewrite H1 at 2.
  replace (2 ^ Z.log2 m - 1) with (Z.ones (Z.log2 m)) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones by (apply Z.log2_nonneg). rewrite <- H1. reflexivity.
Qed.

Theorem tac_modmask_local_sound : forall e, local_sound (tac_modmask e).
Proof.
  intros e dom s subs m Ht Hr. unfold tac_modmask in Ht.
  destruct e; try discriminate; destruct e2; try discriminate.
  - destruct (is_pow2 z) eqn:Ep; [|discriminate].
    eapply guarded_rewrite_local; [|exact Ht|exact Hr].
    intros dom' m' Hg. simpl in *. apply Z.leb_le in Hg. apply rem_pow2_land; assumption.
  - destruct (is_pow2 (z + 1)) eqn:Ep; [|discriminate].
    eapply guarded_rewrite_local; [|exact Ht|exact Hr].
    intros dom' m' Hg. simpl in *. apply Z.leb_le in Hg.
    rewrite (rem_pow2_land _ (z + 1)) by assumption. f_equal. lia.
Qed.

(* ------------------------------------------------------------------ *)
(* TacArray.ml:13-47: a[i <- v][j] by cases i = j and i <> j             *)
(* ------------------------------------------------------------------ *)

Definition case_rewrite (pos : nat) (src : term) (cs : list (form * term)) : tactic :=
  fun sq =>
    Some (map (fun c : form * term => let (gd, tgt) := c in
                        let sq' := sequent_subst src tgt sq in
                        (q_ins (fst sq') pos (SHave gd), snd sq')) cs).

Definition tac_array (pos : nat) (e : term) : tactic :=
  fun sq =>
    match e with
    | TGet (ASet a i v) j =>
        case_rewrite pos e [(FEq i j, v); (FNot (FEq i j), TGet a j)] sq
    | _ => None
    end.

Theorem tac_array_local_sound : forall pos e, local_sound (tac_array pos e).
Proof.
  intros pos e dom [hs g] subs m Ht Hr. unfold tac_array, case_rewrite in Ht.
  destruct e; try discriminate. destruct a; try discriminate.
  injection Ht; intros; subst. simpl.
  pose proof Hr as Hr'. apply refutes_split in Hr. destruct Hr as [Hh Hg].
  destruct (Z.eqb (teval m i) (teval m e)) eqn:Ei.
  - eexists; split; [left; reflexivity|]. simpl.
    assert (He : teval m (TGet (ASet a i v) e) = teval m v)
      by (simpl; apply Z.eqb_eq in Ei; rewrite Ei, Z.eqb_refl; reflexivity).
    pose proof (sequent_subst_refutes dom m _ _ (hs, g) He) as Hs.
    unfold sequent_subst in Hs; simpl in Hs. rewrite Hr' in Hs.
    apply refutes_split in Hs. destruct Hs as [Hs1 Hs2].
    apply refutes_split. split; [apply q_ins_weaken; [simpl; exact Ei|exact Hs1]|exact Hs2].
  - eexists; split; [right; left; reflexivity|]. simpl.
    assert (He : teval m (TGet (ASet a i v) e) = teval m (TGet a e)).
    { simpl. destruct (Z.eqb (teval m e) (teval m i)) eqn:E2; [|reflexivity].
      apply Z.eqb_eq in E2. rewrite E2, Z.eqb_refl in Ei. discriminate. }
    pose proof (sequent_subst_refutes dom m _ _ (hs, g) He) as Hs.
    unfold sequent_subst in Hs; simpl in Hs. rewrite Hr' in Hs.
    apply refutes_split in Hs. destruct Hs as [Hs1 Hs2].
    apply refutes_split. split; [apply q_ins_weaken; [simpl; rewrite Ei; reflexivity|exact Hs1]|exact Hs2].
Qed.
