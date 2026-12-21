(** * ShiftScanConsistency: Machine-checked consistency witnesses for unbounded
    step-scan and shift-scan recurrences (Track V, Class 3b / V-Rec-A).

    This module is strictly isolated from the 12 constructive [WpWhy3IntMem]
    realizations (NEVER imported by [IntMemPrelude] or any constructive
    realization). It relies exclusively on Rocq Stdlib classical choice
    ([Classical_Prop.classic] and
    [ClassicalEpsilon.constructive_indefinite_description]) with zero custom
    axioms and zero [Admitted].

    Provides:
    - General parametric step-scan consistency theorems
      ([step_scan_consistent], [step_scan_bool_consistent],
      [step_scan_spec_consistent]) supporting arbitrary state spaces [St],
      return types [R], [Prop]/[bool] stop conditions, combinators [comb], and
      non-terminating orbit functions [orb].
    - Modular-arithmetic orbit lemmas ([orb_id], [orb_add1_Z],
      [orb_add1_to_uint64], [orb_add1_to_uint32], [orb_add1_to_sint64],
      [orb_add1_to_sint32], plus general [step] and right-addition variants).
    - Concrete shift-scan consistency corollaries for [Z], [Cint.to_uint64],
      [Cint.to_sint64], [Cint.to_uint32], [Cint.to_sint32], and identity
      combinator ([shift_scan_id_consistent], [shift_scan_id_bool_consistent]). *)

From Stdlib Require Import ZArith Lia Classical ClassicalEpsilon.
From WpWhy3IntMem Require Import IntMemPrelude CintRealization MemAddrRealization.
Open Scope Z_scope.

Module ShiftScanHelpers.
  Lemma nat_exists_min_le : forall (P : nat -> Prop) (n : nat),
    (exists m : nat, (m <= n)%nat /\ P m) ->
    exists k : nat, P k /\ forall j : nat, (j < k)%nat -> ~ P j.
  Proof.
    intros P n. induction n as [|n IH].
    - intros [m [Hm HPm]]. assert (m = 0%nat) by lia. subst.
      exists 0%nat. split; [exact HPm | lia].
    - intros [m [Hm HPm]].
      destruct (classic (exists j : nat, (j <= n)%nat /\ P j)) as [Hle | Hgt].
      + exact (IH Hle).
      + assert (m = S n) by (destruct (Nat.le_gt_cases m n); [exfalso; apply Hgt; exists m; auto | lia]).
        subst. exists (S n). split; [exact HPm |].
        intros j Hlt HPj. apply Hgt. exists j. split; [lia | exact HPj].
  Qed.

  Lemma nat_exists_min : forall (P : nat -> Prop),
    (exists n : nat, P n) ->
    exists k : nat, P k /\ forall j : nat, (j < k)%nat -> ~ P j.
  Proof.
    intros P [n HPn]. apply (nat_exists_min_le P n).
    exists n. split; [lia | exact HPn].
  Qed.

  Lemma nat_min_unique : forall (P : nat -> Prop) (k1 k2 : nat),
    (P k1 /\ forall j : nat, (j < k1)%nat -> ~ P j) ->
    (P k2 /\ forall j : nat, (j < k2)%nat -> ~ P j) ->
    k1 = k2.
  Proof.
    intros P k1 k2 [Hp1 Hm1] [Hp2 Hm2].
    destruct (Nat.lt_trichotomy k1 k2) as [Hlt | [Heq | Hgt]].
    - exfalso. exact (Hm2 k1 Hlt Hp1).
    - exact Heq.
    - exfalso. exact (Hm1 k2 Hgt Hp2).
  Qed.

  Fixpoint iter_next {St : Type} (next : St -> St) (k : nat) (st : St) : St :=
    match k with
    | O => st
    | S k' => iter_next next k' (next st)
    end.

  Fixpoint iter_comb {R : Type} (comb : R -> R) (k : nat) (r : R) : R :=
    match k with
    | O => r
    | S k' => comb (iter_comb comb k' r)
    end.

  Lemma iter_comb_in_range : forall {R : Type} (comb : R -> R) (in_range : R -> Prop) (k : nat) (r : R),
    (forall x : R, in_range x -> in_range (comb x)) ->
    in_range r ->
    in_range (iter_comb comb k r).
  Proof.
    intros R comb in_range k r Hcomb Hr. induction k as [|k' IH]; cbn [iter_comb].
    - exact Hr.
    - apply Hcomb. exact IH.
  Qed.

  Definition step_scan_witness
    {St R : Type}
    (next : St -> St) (rank : St -> Z)
    (stop : St -> Prop) (base : St -> R)
    (comb : R -> R) (orb : Z -> R)
    (st : St) : R :=
    match excluded_middle_informative (exists k : nat, stop (iter_next next k st)) with
    | left Hex =>
        let Hmin := nat_exists_min (fun k => stop (iter_next next k st)) Hex in
        let '(exist _ k _) := constructive_indefinite_description _ Hmin in
        iter_comb comb k (base (iter_next next k st))
    | right _ =>
        orb (rank st)
    end.

  Lemma to_uint_w_add_wrap : forall w x y : Z,
    0 <= w ->
    CintHelpers.to_uint_w w (x + CintHelpers.to_uint_w w y) = CintHelpers.to_uint_w w (x + y).
  Proof.
    intros w x y Hw. pose proof (CintHelpers.max_uint_w_pos w Hw).
    unfold CintHelpers.to_uint_w. apply Z.add_mod_idemp_r. lia.
  Qed.

  Lemma to_sint_w_add_wrap : forall w x y : Z,
    0 < w ->
    CintHelpers.to_sint_w w (x + CintHelpers.to_sint_w w y) = CintHelpers.to_sint_w w (x + y).
  Proof.
    intros w x y Hw.
    pose proof (CintHelpers.max_uint_w_split w Hw).
    pose proof (CintHelpers.max_sint_w_pos w Hw).
    unfold CintHelpers.to_sint_w. f_equal.
    replace (x + ((y + CintHelpers.max_sint_w w) mod CintHelpers.max_uint_w w - CintHelpers.max_sint_w w) + CintHelpers.max_sint_w w)
      with (x + (y + CintHelpers.max_sint_w w) mod CintHelpers.max_uint_w w) by ring.
    rewrite Z.add_mod_idemp_r by lia.
    f_equal. ring.
  Qed.
End ShiftScanHelpers.

Import ShiftScanHelpers.

(* ========================================================================= *)
(* General parametric step-scan consistency theorems                         *)
(* ========================================================================= *)

Theorem step_scan_spec_consistent :
  forall (St R : Type)
    (next : St -> St) (rank : St -> Z)
    (stop : St -> Prop) (base : St -> R)
    (comb : R -> R) (orb : Z -> R)
    (in_range : R -> Prop),
    (forall st, rank (next st) = (rank st + 1)%Z) ->
    (forall z, comb (orb (z + 1)%Z) = orb z) ->
    (forall st, in_range (base st)) ->
    (forall r, in_range r -> in_range (comb r)) ->
    (forall z, in_range (orb z)) ->
    exists f : St -> R,
      (forall st, in_range (f st)) /\
      (forall st,
        (stop st -> f st = base st) /\
        (~ stop st -> f st = comb (f (next st)))).
Proof.
  intros St R next rank stop base comb orb in_range Hrank Horb Hbase Hcomb Horb_rng.
  exists (step_scan_witness next rank stop base comb orb).
  split.
  - intros st. unfold step_scan_witness.
    destruct (excluded_middle_informative _) as [Hex | Hno].
    + destruct (constructive_indefinite_description _ _) as [k _].
      apply iter_comb_in_range; [exact Hcomb | apply Hbase].
    + apply Horb_rng.
  - intros st. unfold step_scan_witness.
    split.
    + intros Hstop.
      destruct (excluded_middle_informative (exists k : nat, stop (iter_next next k st))) as [Hex | Hno].
      * destruct (constructive_indefinite_description _ (nat_exists_min _ Hex)) as [k [Hk Hmin]].
        destruct k as [|k'].
        { reflexivity. }
        { exfalso. exact (Hmin 0%nat ltac:(lia) Hstop). }
      * exfalso. apply Hno. exists 0%nat. exact Hstop.
    + intros Hnstop.
      destruct (excluded_middle_informative (exists k : nat, stop (iter_next next k st))) as [Hex | Hno].
      * destruct (constructive_indefinite_description _ (nat_exists_min _ Hex)) as [k [Hk Hmin]].
        destruct k as [|k'].
        { exfalso. exact (Hnstop Hk). }
        { destruct (excluded_middle_informative (exists n : nat, stop (iter_next next n (next st)))) as [Hex' | Hno'].
          - destruct (constructive_indefinite_description _ (nat_exists_min _ Hex')) as [k2 [Hk2 Hmin2]].
            assert (Hk_eq : k' = k2).
            { apply (nat_min_unique (fun j => stop (iter_next next j (next st)))).
              - split; [exact Hk | intros j Hj Hpj; exact (Hmin (S j) ltac:(lia) Hpj)].
              - split; [exact Hk2 | exact Hmin2]. }
            subst k2. reflexivity.
          - exfalso. apply Hno'. exists k'. exact Hk. }
      * destruct (excluded_middle_informative (exists n : nat, stop (iter_next next n (next st)))) as [Hex' | Hno'].
        { exfalso. destruct Hex' as [n Hn]. apply Hno. exists (S n). exact Hn. }
        { rewrite Hrank, Horb. reflexivity. }
Qed.

Theorem step_scan_consistent :
  forall (St R : Type)
    (next : St -> St) (rank : St -> Z)
    (stop : St -> Prop) (base : St -> R)
    (comb : R -> R) (orb : Z -> R),
    (forall st, rank (next st) = (rank st + 1)%Z) ->
    (forall z, comb (orb (z + 1)%Z) = orb z) ->
    exists f : St -> R,
      forall st,
        (stop st -> f st = base st) /\
        (~ stop st -> f st = comb (f (next st))).
Proof.
  intros St R next rank stop base comb orb Hrank Horb.
  destruct (step_scan_spec_consistent St R next rank stop base comb orb (fun _ => True)
              Hrank Horb (fun _ => I) (fun _ _ => I) (fun _ => I)) as [f [_ Hf]].
  exists f. exact Hf.
Qed.

Theorem step_scan_bool_consistent :
  forall (St R : Type)
    (next : St -> St) (rank : St -> Z)
    (stopb : St -> bool) (base : St -> R)
    (comb : R -> R) (orb : Z -> R),
    (forall st, rank (next st) = (rank st + 1)%Z) ->
    (forall z, comb (orb (z + 1)%Z) = orb z) ->
    exists f : St -> R,
      forall st,
        f st = if stopb st then base st else comb (f (next st)).
Proof.
  intros St R next rank stopb base comb orb Hrank Horb.
  destruct (step_scan_consistent St R next rank (fun st => stopb st = true) base comb orb Hrank Horb) as [f Hf].
  exists f. intros st. destruct (Hf st) as [Ht Hf'].
  destruct (stopb st) eqn:E.
  - apply Ht. reflexivity.
  - apply Hf'. discriminate.
Qed.

(* ========================================================================= *)
(* Orbit lemmas for modular integer wraps and identity combinators           *)
(* ========================================================================= *)

Lemma orb_id : forall (R : Type) (r0 : R) (z : Z),
  (fun x : R => x) ((fun _ : Z => r0) (z + 1)%Z) = (fun _ : Z => r0) z.
Proof. intros R r0 z. reflexivity. Qed.

Lemma orb_add_Z : forall (step z : Z),
  step + (- step * (z + 1)) = - step * z.
Proof. intros step z. ring. Qed.

Lemma orb_add1_Z : forall z : Z,
  1 + (- (z + 1)) = - z.
Proof. intros z. ring. Qed.

Lemma orb_add1_Z_r : forall z : Z,
  (- (z + 1)) + 1 = - z.
Proof. intros z. ring. Qed.

Lemma orb_add_to_uint64 : forall (step z : Z),
  Cint.to_uint64 (step + Cint.to_uint64 (- step * (z + 1))) = Cint.to_uint64 (- step * z).
Proof.
  intros step z. unfold Cint.to_uint64.
  rewrite to_uint_w_add_wrap by lia. f_equal. ring.
Qed.

Lemma orb_add_to_sint64 : forall (step z : Z),
  Cint.to_sint64 (step + Cint.to_sint64 (- step * (z + 1))) = Cint.to_sint64 (- step * z).
Proof.
  intros step z. unfold Cint.to_sint64.
  rewrite to_sint_w_add_wrap by lia. f_equal. ring.
Qed.

Lemma orb_add_to_uint32 : forall (step z : Z),
  Cint.to_uint32 (step + Cint.to_uint32 (- step * (z + 1))) = Cint.to_uint32 (- step * z).
Proof.
  intros step z. unfold Cint.to_uint32.
  rewrite to_uint_w_add_wrap by lia. f_equal. ring.
Qed.

Lemma orb_add_to_sint32 : forall (step z : Z),
  Cint.to_sint32 (step + Cint.to_sint32 (- step * (z + 1))) = Cint.to_sint32 (- step * z).
Proof.
  intros step z. unfold Cint.to_sint32.
  rewrite to_sint_w_add_wrap by lia. f_equal. ring.
Qed.

Lemma orb_add1_to_uint64 : forall z : Z,
  Cint.to_uint64 (1 + Cint.to_uint64 (- (z + 1))) = Cint.to_uint64 (- z).
Proof.
  intros z. unfold Cint.to_uint64.
  rewrite to_uint_w_add_wrap by lia. f_equal. ring.
Qed.

Lemma orb_add1_to_uint32 : forall z : Z,
  Cint.to_uint32 (1 + Cint.to_uint32 (- (z + 1))) = Cint.to_uint32 (- z).
Proof.
  intros z. unfold Cint.to_uint32.
  rewrite to_uint_w_add_wrap by lia. f_equal. ring.
Qed.

Lemma orb_add1_to_sint64 : forall z : Z,
  Cint.to_sint64 (1 + Cint.to_sint64 (- (z + 1))) = Cint.to_sint64 (- z).
Proof.
  intros z. unfold Cint.to_sint64.
  rewrite to_sint_w_add_wrap by lia. f_equal. ring.
Qed.

Lemma orb_add1_to_sint32 : forall z : Z,
  Cint.to_sint32 (1 + Cint.to_sint32 (- (z + 1))) = Cint.to_sint32 (- z).
Proof.
  intros z. unfold Cint.to_sint32.
  rewrite to_sint_w_add_wrap by lia. f_equal. ring.
Qed.

Lemma orb_add1_to_uint64_r : forall z : Z,
  Cint.to_uint64 (Cint.to_uint64 (- (z + 1)) + 1) = Cint.to_uint64 (- z).
Proof.
  intros z. rewrite Z.add_comm. apply orb_add1_to_uint64.
Qed.

Lemma orb_add1_to_uint32_r : forall z : Z,
  Cint.to_uint32 (Cint.to_uint32 (- (z + 1)) + 1) = Cint.to_uint32 (- z).
Proof.
  intros z. rewrite Z.add_comm. apply orb_add1_to_uint32.
Qed.

Lemma orb_add1_to_sint64_r : forall z : Z,
  Cint.to_sint64 (Cint.to_sint64 (- (z + 1)) + 1) = Cint.to_sint64 (- z).
Proof.
  intros z. rewrite Z.add_comm. apply orb_add1_to_sint64.
Qed.

Lemma orb_add1_to_sint32_r : forall z : Z,
  Cint.to_sint32 (Cint.to_sint32 (- (z + 1)) + 1) = Cint.to_sint32 (- z).
Proof.
  intros z. rewrite Z.add_comm. apply orb_add1_to_sint32.
Qed.

(* ========================================================================= *)
(* Shift-scan parametric & identity corollaries                              *)
(* ========================================================================= *)

Theorem shift_scan_wrap_spec_consistent :
  forall (wrap : Z -> Z) (in_range : Z -> Prop) (term base_val step : Z),
    (forall x y : Z, wrap (x + wrap y) = wrap (x + y)) ->
    (forall x : Z, in_range (wrap x)) ->
    in_range base_val ->
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      (forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr), in_range (f m s)) /\
      (forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else wrap (step + f m (MemAddr.shift s 1))).
Proof.
  intros wrap in_range term base_val step Hwrap Hrng Hbase.
  destruct (step_scan_spec_consistent
              (Map.map MemAddr.addr Z * MemAddr.addr) Z
              (fun st => (fst st, MemAddr.shift (snd st) 1))
              (fun st => MemAddr.offset (snd st))
              (fun st => Z.eqb (Map.get (fst st) (MemAddr.shift (snd st) 0)) term = true)
              (fun _ => base_val)
              (fun r => wrap (step + r))
              (fun z => wrap (- step * z))
              in_range) as [g [Hg_rng Hg_eq]].
  - intros [m s]. cbn [fst snd]. apply MemAddr.offset_shift.
  - intros z. rewrite Hwrap. f_equal. ring.
  - intros _. exact Hbase.
  - intros r _. apply Hrng.
  - intros z. apply Hrng.
  - exists (fun m s => g (m, s)). split.
    + intros m s. exact (Hg_rng (m, s)).
    + intros m s. destruct (Hg_eq (m, s)) as [Ht Hf]. cbn [fst snd] in Ht, Hf.
      destruct (Z.eqb (Map.get m (MemAddr.shift s 0)) term) eqn:E.
      * apply Ht. reflexivity.
      * apply Hf. discriminate.
Qed.

Theorem shift_scan_wrap_consistent :
  forall (wrap : Z -> Z) (term base_val step : Z),
    (forall x y : Z, wrap (x + wrap y) = wrap (x + y)) ->
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else wrap (step + f m (MemAddr.shift s 1)).
Proof.
  intros wrap term base_val step Hwrap.
  destruct (shift_scan_wrap_spec_consistent wrap (fun _ => True) term base_val step Hwrap (fun _ => I) I) as [f [_ Hf]].
  exists f. exact Hf.
Qed.

Theorem shift_scan_wrap_prop_consistent :
  forall (wrap : Z -> Z) (term base_val step : Z),
    (forall x y : Z, wrap (x + wrap y) = wrap (x + y)) ->
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        (Map.get m (MemAddr.shift s 0) = term -> f m s = base_val) /\
        (Map.get m (MemAddr.shift s 0) <> term -> f m s = wrap (step + f m (MemAddr.shift s 1))).
Proof.
  intros wrap term base_val step Hwrap.
  destruct (shift_scan_wrap_consistent wrap term base_val step Hwrap) as [f Hf].
  exists f. intros m s. specialize (Hf m s).
  destruct (Z.eqb_spec (Map.get m (MemAddr.shift s 0)) term) as [Heq | Hneq];
    split; intros H; try contradiction; exact Hf.
Qed.

Theorem shift_scan_wrap_radd_consistent :
  forall (wrap : Z -> Z) (term base_val step : Z),
    (forall x y : Z, wrap (x + wrap y) = wrap (x + y)) ->
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else wrap (f m (MemAddr.shift s 1) + step).
Proof.
  intros wrap term base_val step Hwrap.
  destruct (shift_scan_wrap_consistent wrap term base_val step Hwrap) as [f Hf].
  exists f. intros m s. rewrite Hf.
  destruct (Z.eqb (Map.get m (MemAddr.shift s 0)) term); [reflexivity | f_equal; ring].
Qed.

Theorem shift_scan_wrap_noshift0_consistent :
  forall (wrap : Z -> Z) (term base_val step : Z),
    (forall x y : Z, wrap (x + wrap y) = wrap (x + y)) ->
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m s) term
          then base_val
          else wrap (step + f m (MemAddr.shift s 1)).
Proof.
  intros wrap term base_val step Hwrap.
  destruct (shift_scan_wrap_consistent wrap term base_val step Hwrap) as [f Hf].
  exists f. intros m s. rewrite Hf, MemAddr.shift_0. reflexivity.
Qed.

Theorem shift_scan_wrap_swapped_consistent :
  forall (wrap : Z -> Z) (term base_val step : Z),
    (forall x y : Z, wrap (x + wrap y) = wrap (x + y)) ->
    exists f : MemAddr.addr -> Map.map MemAddr.addr Z -> Z,
      forall (s : MemAddr.addr) (m : Map.map MemAddr.addr Z),
        f s m =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else wrap (step + f (MemAddr.shift s 1) m).
Proof.
  intros wrap term base_val step Hwrap.
  destruct (shift_scan_wrap_consistent wrap term base_val step Hwrap) as [f Hf].
  exists (fun s m => f m s). intros s m. exact (Hf m s).
Qed.

Theorem shift_scan_id_consistent :
  forall (R : Type) (r0 : R)
    (stop : Map.map MemAddr.addr Z -> MemAddr.addr -> Prop)
    (base : Map.map MemAddr.addr Z -> MemAddr.addr -> R),
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> R,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        (stop m s -> f m s = base m s) /\
        (~ stop m s -> f m s = f m (MemAddr.shift s 1)).
Proof.
  intros R r0 stop base.
  destruct (step_scan_consistent
              (Map.map MemAddr.addr Z * MemAddr.addr) R
              (fun st => (fst st, MemAddr.shift (snd st) 1))
              (fun st => MemAddr.offset (snd st))
              (fun st => stop (fst st) (snd st))
              (fun st => base (fst st) (snd st))
              (fun r => r)
              (fun _ => r0)) as [g Hg].
  - intros [m s]. cbn [fst snd]. apply MemAddr.offset_shift.
  - intros z. reflexivity.
  - exists (fun m s => g (m, s)). intros m s. exact (Hg (m, s)).
Qed.

Theorem shift_scan_id_bool_consistent :
  forall (R : Type) (r0 : R)
    (stopb : Map.map MemAddr.addr Z -> MemAddr.addr -> bool)
    (base : Map.map MemAddr.addr Z -> MemAddr.addr -> R),
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> R,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s = if stopb m s then base m s else f m (MemAddr.shift s 1).
Proof.
  intros R r0 stopb base.
  destruct (shift_scan_id_consistent R r0 (fun m s => stopb m s = true) base) as [f Hf].
  exists f. intros m s. destruct (Hf m s) as [Ht Hf'].
  destruct (stopb m s).
  - apply Ht. reflexivity.
  - apply Hf'. discriminate.
Qed.

(* ========================================================================= *)
(* Concrete integer-width consistency theorems                               *)
(* ========================================================================= *)

Theorem shift_scan_Z_consistent :
  forall (term base_val step : Z),
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else step + f m (MemAddr.shift s 1).
Proof.
  intros term base_val step.
  exact (shift_scan_wrap_consistent (fun x => x) term base_val step (fun _ _ => eq_refl)).
Qed.

Theorem shift_scan_uint64_consistent :
  forall (term base_val step : Z),
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else Cint.to_uint64 (step + f m (MemAddr.shift s 1)).
Proof.
  intros term base_val step.
  apply (shift_scan_wrap_consistent Cint.to_uint64 term base_val step).
  intros x y. exact (to_uint_w_add_wrap 64 x y ltac:(lia)).
Qed.

Theorem shift_scan_sint64_consistent :
  forall (term base_val step : Z),
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else Cint.to_sint64 (step + f m (MemAddr.shift s 1)).
Proof.
  intros term base_val step.
  apply (shift_scan_wrap_consistent Cint.to_sint64 term base_val step).
  intros x y. exact (to_sint_w_add_wrap 64 x y ltac:(lia)).
Qed.

Theorem shift_scan_uint32_consistent :
  forall (term base_val step : Z),
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else Cint.to_uint32 (step + f m (MemAddr.shift s 1)).
Proof.
  intros term base_val step.
  apply (shift_scan_wrap_consistent Cint.to_uint32 term base_val step).
  intros x y. exact (to_uint_w_add_wrap 32 x y ltac:(lia)).
Qed.

Theorem shift_scan_sint32_consistent :
  forall (term base_val step : Z),
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else Cint.to_sint32 (step + f m (MemAddr.shift s 1)).
Proof.
  intros term base_val step.
  apply (shift_scan_wrap_consistent Cint.to_sint32 term base_val step).
  intros x y. exact (to_sint_w_add_wrap 32 x y ltac:(lia)).
Qed.

(* ========================================================================= *)
(* Prop-level and range-typed concrete corollaries                           *)
(* ========================================================================= *)

Theorem shift_scan_Z_prop_consistent :
  forall (term base_val step : Z),
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        (Map.get m (MemAddr.shift s 0) = term -> f m s = base_val) /\
        (Map.get m (MemAddr.shift s 0) <> term -> f m s = step + f m (MemAddr.shift s 1)).
Proof.
  intros term base_val step.
  exact (shift_scan_wrap_prop_consistent (fun x => x) term base_val step (fun _ _ => eq_refl)).
Qed.

Theorem shift_scan_uint64_prop_consistent :
  forall (term base_val step : Z),
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        (Map.get m (MemAddr.shift s 0) = term -> f m s = base_val) /\
        (Map.get m (MemAddr.shift s 0) <> term -> f m s = Cint.to_uint64 (step + f m (MemAddr.shift s 1))).
Proof.
  intros term base_val step.
  apply (shift_scan_wrap_prop_consistent Cint.to_uint64 term base_val step).
  intros x y. exact (to_uint_w_add_wrap 64 x y ltac:(lia)).
Qed.

Theorem shift_scan_sint64_prop_consistent :
  forall (term base_val step : Z),
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        (Map.get m (MemAddr.shift s 0) = term -> f m s = base_val) /\
        (Map.get m (MemAddr.shift s 0) <> term -> f m s = Cint.to_sint64 (step + f m (MemAddr.shift s 1))).
Proof.
  intros term base_val step.
  apply (shift_scan_wrap_prop_consistent Cint.to_sint64 term base_val step).
  intros x y. exact (to_sint_w_add_wrap 64 x y ltac:(lia)).
Qed.

Theorem shift_scan_uint32_prop_consistent :
  forall (term base_val step : Z),
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        (Map.get m (MemAddr.shift s 0) = term -> f m s = base_val) /\
        (Map.get m (MemAddr.shift s 0) <> term -> f m s = Cint.to_uint32 (step + f m (MemAddr.shift s 1))).
Proof.
  intros term base_val step.
  apply (shift_scan_wrap_prop_consistent Cint.to_uint32 term base_val step).
  intros x y. exact (to_uint_w_add_wrap 32 x y ltac:(lia)).
Qed.

Theorem shift_scan_sint32_prop_consistent :
  forall (term base_val step : Z),
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        (Map.get m (MemAddr.shift s 0) = term -> f m s = base_val) /\
        (Map.get m (MemAddr.shift s 0) <> term -> f m s = Cint.to_sint32 (step + f m (MemAddr.shift s 1))).
Proof.
  intros term base_val step.
  apply (shift_scan_wrap_prop_consistent Cint.to_sint32 term base_val step).
  intros x y. exact (to_sint_w_add_wrap 32 x y ltac:(lia)).
Qed.

Theorem shift_scan_uint64_typed_consistent :
  forall (term base_val step : Z),
    Cint.is_uint64 base_val ->
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      (forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr), Cint.is_uint64 (f m s)) /\
      (forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else Cint.to_uint64 (step + f m (MemAddr.shift s 1))).
Proof.
  intros term base_val step Hbase.
  apply (shift_scan_wrap_spec_consistent Cint.to_uint64 Cint.is_uint64 term base_val step).
  - intros x y. exact (to_uint_w_add_wrap 64 x y ltac:(lia)).
  - exact Cint.is_to_uint64.
  - exact Hbase.
Qed.

Theorem shift_scan_sint64_typed_consistent :
  forall (term base_val step : Z),
    Cint.is_sint64 base_val ->
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      (forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr), Cint.is_sint64 (f m s)) /\
      (forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else Cint.to_sint64 (step + f m (MemAddr.shift s 1))).
Proof.
  intros term base_val step Hbase.
  apply (shift_scan_wrap_spec_consistent Cint.to_sint64 Cint.is_sint64 term base_val step).
  - intros x y. exact (to_sint_w_add_wrap 64 x y ltac:(lia)).
  - exact Cint.is_to_sint64.
  - exact Hbase.
Qed.

Theorem shift_scan_uint32_typed_consistent :
  forall (term base_val step : Z),
    Cint.is_uint32 base_val ->
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      (forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr), Cint.is_uint32 (f m s)) /\
      (forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else Cint.to_uint32 (step + f m (MemAddr.shift s 1))).
Proof.
  intros term base_val step Hbase.
  apply (shift_scan_wrap_spec_consistent Cint.to_uint32 Cint.is_uint32 term base_val step).
  - intros x y. exact (to_uint_w_add_wrap 32 x y ltac:(lia)).
  - exact Cint.is_to_uint32.
  - exact Hbase.
Qed.

Theorem shift_scan_sint32_typed_consistent :
  forall (term base_val step : Z),
    Cint.is_sint32 base_val ->
    exists f : Map.map MemAddr.addr Z -> MemAddr.addr -> Z,
      (forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr), Cint.is_sint32 (f m s)) /\
      (forall (m : Map.map MemAddr.addr Z) (s : MemAddr.addr),
        f m s =
          if Z.eqb (Map.get m (MemAddr.shift s 0)) term
          then base_val
          else Cint.to_sint32 (step + f m (MemAddr.shift s 1))).
Proof.
  intros term base_val step Hbase.
  apply (shift_scan_wrap_spec_consistent Cint.to_sint32 Cint.is_sint32 term base_val step).
  - intros x y. exact (to_sint_w_add_wrap 32 x y ltac:(lia)).
  - exact Cint.is_to_sint32.
  - exact Hbase.
Qed.
