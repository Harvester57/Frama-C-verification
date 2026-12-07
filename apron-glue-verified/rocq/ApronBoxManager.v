(** * ApronBoxManager: verified executable reference integer-box [ApronManager]
    and canonical total-order comparator for [ApronGlue_core].

    Instantiates the abstract [ApronManager] interface from [ApronDomain] with
    an exact arbitrary-precision interval-box domain ([box_manager]) proved
    sound via [box_manager_sound], plus a canonical antisymmetric total-order
    comparator [box_compare] fixing DEF-APRON-05 (#122). *)

From Stdlib Require Import ZArith Lia Bool List.
From IvalVerified Require IvalSpec.
From ApronGlueVerified Require Import ApronTypes ApronTranslate ApronDomain.

Import ListNotations.
Open Scope Z_scope.

(** ------------------------------------------------------------------------- *)
(** 5. Verified Executable Reference Box Manager ([BoxManager])               *)
(** ------------------------------------------------------------------------- *)

Inductive box_state : Type :=
| BBot : env_t -> box_state
| BState : env_t -> list (var_id * apron_itv) -> box_state.

Fixpoint box_lookup (m : list (var_id * apron_itv)) (x : var_id) : apron_itv :=
  match m with
  | [] => aitv_top
  | (y, iv) :: rest => if Z.eqb x y then iv else box_lookup rest x
  end.

Fixpoint box_set (m : list (var_id * apron_itv)) (x : var_id) (iv : apron_itv)
    : list (var_id * apron_itv) :=
  match m with
  | [] => [(x, iv)]
  | (y, iv0) :: rest =>
    if Z.eqb x y then (x, iv) :: rest else (y, iv0) :: box_set rest x iv
  end.

Lemma box_lookup_set_eq : forall m x iv,
  box_lookup (box_set m x iv) x = iv.
Proof.
  induction m as [|[y iv0] rest IH]; intros x iv; simpl.
  - rewrite Z.eqb_refl; reflexivity.
  - destruct (Z.eqb_spec x y); simpl; [rewrite Z.eqb_refl; reflexivity |].
    destruct (Z.eqb_spec x y); [congruence | apply IH].
Qed.

Lemma box_lookup_set_neq : forall m x y iv,
  y <> x -> box_lookup (box_set m x iv) y = box_lookup m y.
Proof.
  induction m as [|[z iv0] rest IH]; intros x y iv Hne; simpl.
  - destruct (Z.eqb_spec y x); [congruence | reflexivity].
  - destruct (Z.eqb_spec x z); simpl.
    + subst. destruct (Z.eqb_spec y z); [congruence | reflexivity].
    + destruct (Z.eqb_spec y z); [reflexivity | apply IH; exact Hne].
Qed.

Definition aitv_leq (i1 i2 : apron_itv) : bool :=
  match i1, i2 with
  | AItvBot, _ => true
  | AItv _ _, AItvBot => false
  | AItv lo1 hi1, AItv lo2 hi2 =>
    if aitv_is_bottom i1 then true
    else
      (match lo2, lo1 with
       | None, _ => true
       | Some _, None => false
       | Some l2, Some l1 => l2 <=? l1
       end) &&
      (match hi2, hi1 with
       | None, _ => true
       | Some _, None => false
       | Some h2, Some h1 => h1 <=? h2
       end)
  end.

Definition aitv_join (i1 i2 : apron_itv) : apron_itv :=
  if aitv_is_bottom i1 then i2
  else if aitv_is_bottom i2 then i1
  else
    match i1, i2 with
    | AItv lo1 hi1, AItv lo2 hi2 =>
      let lo := match lo1, lo2 with Some l1, Some l2 => Some (Z.min l1 l2) | _, _ => None end in
      let hi := match hi1, hi2 with Some h1, Some h2 => Some (Z.max h1 h2) | _, _ => None end in
      AItv lo hi
    | _, _ => aitv_top
    end.

Definition aitv_widen (i1 i2 : apron_itv) : apron_itv :=
  if aitv_is_bottom i1 then i2
  else if aitv_is_bottom i2 then i1
  else
    match i1, i2 with
    | AItv lo1 hi1, AItv lo2 hi2 =>
      let lo :=
        match lo1, lo2 with
        | Some l1, Some l2 => if l2 <? l1 then None else Some l1
        | _, _ => None
        end in
      let hi :=
        match hi1, hi2 with
        | Some h1, Some h2 => if h1 <? h2 then None else Some h1
        | _, _ => None
        end in
      AItv lo hi
    | _, _ => aitv_top
    end.

Definition aitv_meet (i1 i2 : apron_itv) : apron_itv :=
  match i1, i2 with
  | AItvBot, _ | _, AItvBot => AItvBot
  | AItv lo1 hi1, AItv lo2 hi2 =>
    let lo := match lo1, lo2 with
              | Some l1, Some l2 => Some (Z.max l1 l2)
              | Some l, None | None, Some l => Some l
              | None, None => None
              end in
    let hi := match hi1, hi2 with
              | Some h1, Some h2 => Some (Z.min h1 h2)
              | Some h, None | None, Some h => Some h
              | None, None => None
              end in
    aitv_of_bounds lo hi
  end.

Definition aitv_neg (i : apron_itv) : apron_itv :=
  match i with
  | AItvBot => AItvBot
  | AItv lo hi =>
    aitv_of_bounds (IvalSpec.option_map Z.opp hi) (IvalSpec.option_map Z.opp lo)
  end.

Definition aitv_add (i1 i2 : apron_itv) : apron_itv :=
  match i1, i2 with
  | AItvBot, _ | _, AItvBot => AItvBot
  | AItv lo1 hi1, AItv lo2 hi2 =>
    aitv_of_bounds (IvalSpec.opt_map2 Z.add lo1 lo2) (IvalSpec.opt_map2 Z.add hi1 hi2)
  end.

Definition aitv_sub (i1 i2 : apron_itv) : apron_itv :=
  aitv_add i1 (aitv_neg i2).

Definition aitv_mul (i1 i2 : apron_itv) : apron_itv :=
  match i1, i2 with
  | AItvBot, _ | _, AItvBot => AItvBot
  | AItv (Some l1) (Some h1), AItv (Some l2) (Some h2) =>
    if (h1 <? l1) || (h2 <? l2) then AItvBot
    else
      let p1 := l1 * l2 in let p2 := l1 * h2 in
      let p3 := h1 * l2 in let p4 := h1 * h2 in
      AItv (Some (Z.min (Z.min p1 p2) (Z.min p3 p4)))
           (Some (Z.max (Z.max p1 p2) (Z.max p3 p4)))
  | _, _ => aitv_top
  end.

Definition box_get (e : env_t) (m : list (var_id * apron_itv)) (x : var_id) : apron_itv :=
  if env_mem x e then box_lookup m x else aitv_top.

Fixpoint box_eval_texpr (e : env_t) (m : list (var_id * apron_itv)) (te : apron_texpr) : apron_itv :=
  match te with
  | ATCst c => aitv_singleton c
  | ATItv iv => iv
  | ATVar x => box_get e m x
  | ATUnop AUNeg e1 => aitv_neg (box_eval_texpr e m e1)
  | ATBinop ABAdd e1 e2 => aitv_add (box_eval_texpr e m e1) (box_eval_texpr e m e2)
  | ATBinop ABSub e1 e2 => aitv_sub (box_eval_texpr e m e1) (box_eval_texpr e m e2)
  | ATBinop ABMul e1 e2 => aitv_mul (box_eval_texpr e m e1) (box_eval_texpr e m e2)
  | ATBinop ABDiv _ _ => aitv_top
  | ATBinop ABMod _ _ => aitv_top
  end.

Definition box_env (s : box_state) : env_t :=
  match s with BBot e => e | BState e _ => e end.

Definition box_top (e : env_t) : box_state := BState e [].

Definition box_bottom (e : env_t) : box_state := BBot e.

Definition box_is_bottom (s : box_state) : bool :=
  match s with
  | BBot _ => true
  | BState e m => existsb (fun x => aitv_is_bottom (box_lookup m x)) e
  end.

Definition box_is_leq (s1 s2 : box_state) : bool :=
  if box_is_bottom s1 then true
  else
    match s1, s2 with
    | _, BBot _ => false
    | BState e1 m1, BState _ m2 =>
      forallb (fun x => aitv_leq (box_lookup m1 x) (box_lookup m2 x)) e1
    | BBot _, _ => true
    end.

Definition box_join (s1 s2 : box_state) : box_state :=
  if box_is_bottom s1 then s2
  else if box_is_bottom s2 then s1
  else
    match s1, s2 with
    | BState e1 m1, BState _ m2 =>
      BState e1 (map (fun x => (x, aitv_join (box_lookup m1 x) (box_lookup m2 x))) e1)
    | _, _ => s1
    end.

Definition box_widen (s1 s2 : box_state) : box_state :=
  if box_is_bottom s1 then s2
  else if box_is_bottom s2 then s1
  else
    match s1, s2 with
    | BState e1 m1, BState _ m2 =>
      BState e1 (map (fun x => (x, aitv_widen (box_lookup m1 x) (box_lookup m2 x))) e1)
    | _, _ => s1
    end.

Definition box_meet (s1 s2 : box_state) : box_state :=
  match s1, s2 with
  | BBot e, _ | _, BBot e => BBot e
  | BState e1 m1, BState _ m2 =>
    let m' := map (fun x => (x, aitv_meet (box_lookup m1 x) (box_lookup m2 x))) e1 in
    if existsb (fun p => aitv_is_bottom (snd p)) m' then BBot e1 else BState e1 m'
  end.

Definition box_change_env (s : box_state) (e : env_t) : box_state :=
  match s with
  | BBot _ => BBot e
  | BState e0 m =>
    let m' := map (fun x => (x, box_get e0 m x)) e in
    BState e m'
  end.

Definition box_forget (s : box_state) (xs : list var_id) : box_state :=
  match s with
  | BBot e => BBot e
  | BState e m =>
    BState e (fold_left (fun acc x => box_set acc x aitv_top) xs m)
  end.

Definition box_assign (s : box_state) (x : var_id) (te : apron_texpr) : box_state :=
  match s with
  | BBot e => BBot e
  | BState e m =>
    let iv := box_eval_texpr e m te in
    if aitv_is_bottom iv then BBot e else BState e (box_set m x iv)
  end.

Definition box_assign_array (s : box_state) (eqs : list (var_id * apron_texpr)) : box_state :=
  match s with
  | BBot e => BBot e
  | BState e m =>
    let evaluated := map (fun p => (fst p, box_eval_texpr e m (snd p))) eqs in
    if existsb (fun p => aitv_is_bottom (snd p)) evaluated then BBot e
    else BState e (fold_left (fun acc p => box_set acc (fst p) (snd p)) evaluated m)
  end.

(** Sound single-constraint box refinement for [x - iv == 0], [x - c >= 0],
    [-(x - c) >= 0], etc., falling back cleanly to unchanged state for
    general relational constraints (over-approximating!). *)
Definition box_refine_one (e : env_t) (m : list (var_id * apron_itv)) (tc : apron_tcons)
    : box_state :=
  let iv_e := box_eval_texpr e m tc.(tc_expr) in
  let unsat :=
    match tc.(tc_rel), iv_e with
    | _, AItvBot => true
    | AREq, AItv (Some lo) (Some hi) => (0 <? lo) || (hi <? 0)
    | AREq, AItv (Some lo) None => 0 <? lo
    | AREq, AItv None (Some hi) => hi <? 0
    | ARDiseq, AItv (Some lo) (Some hi) => (lo =? 0) && (hi =? 0)
    | ARSupeq, AItv _ (Some hi) => hi <? 0
    | ARSup, AItv _ (Some hi) => hi <=? 0
    | _, _ => false
    end in
  if unsat then BBot e
  else
    match tc.(tc_rel), tc.(tc_expr) with
    | AREq, ATBinop ABSub (ATVar x) (ATItv iv) =>
      let iv' := aitv_meet (box_get e m x) iv in
      if aitv_is_bottom iv' then BBot e else BState e (box_set m x iv')
    | AREq, ATBinop ABSub (ATVar x) (ATCst c) =>
      let iv' := aitv_meet (box_get e m x) (aitv_singleton c) in
      if aitv_is_bottom iv' then BBot e else BState e (box_set m x iv')
    | ARSupeq, ATBinop ABSub (ATVar x) (ATCst c) =>
      let iv' := aitv_meet (box_get e m x) (AItv (Some c) None) in
      if aitv_is_bottom iv' then BBot e else BState e (box_set m x iv')
    | ARSup, ATBinop ABSub (ATVar x) (ATCst c) =>
      let iv' := aitv_meet (box_get e m x) (AItv (Some (c + 1)) None) in
      if aitv_is_bottom iv' then BBot e else BState e (box_set m x iv')
    | ARSupeq, ATUnop AUNeg (ATBinop ABSub (ATVar x) (ATCst c)) =>
      let iv' := aitv_meet (box_get e m x) (AItv None (Some c)) in
      if aitv_is_bottom iv' then BBot e else BState e (box_set m x iv')
    | ARSup, ATUnop AUNeg (ATBinop ABSub (ATVar x) (ATCst c)) =>
      let iv' := aitv_meet (box_get e m x) (AItv None (Some (c - 1))) in
      if aitv_is_bottom iv' then BBot e else BState e (box_set m x iv')
    | _, _ => BState e m
    end.

Fixpoint box_meet_tcons (s : box_state) (cs : list apron_tcons) : box_state :=
  match cs with
  | [] => s
  | c :: rest =>
    match s with
    | BBot e => BBot e
    | BState e m => box_meet_tcons (box_refine_one e m c) rest
    end
  end.

Definition box_bound_texpr (s : box_state) (te : apron_texpr) : apron_itv :=
  match s with
  | BBot _ => AItvBot
  | BState e m => box_eval_texpr e m te
  end.

Definition box_manager : ApronManager box_state :=
  mk_apron_manager box_state
    box_env box_top box_bottom box_is_bottom box_is_leq
    box_join box_widen box_meet box_change_env box_forget
    box_assign box_assign_array box_meet_tcons box_bound_texpr.

Definition gamma_box (s : box_state) (rho : var_id -> Z) : Prop :=
  match s with
  | BBot _ => False
  | BState e m => forall x, In x e -> gamma_aitv (box_lookup m x) (rho x)
  end.

(** Soundness proofs for [BoxManager]. *)
Lemma aitv_leq_sound : forall i1 i2 v,
  aitv_leq i1 i2 = true -> gamma_aitv i1 v -> gamma_aitv i2 v.
Proof.
  intros i1 i2 v Hle Hg. destruct i1 as [|lo1 hi1]; [contradiction |].
  destruct i2 as [|lo2 hi2]; [simpl in Hle; discriminate |].
  unfold aitv_leq in Hle. destruct (aitv_is_bottom (AItv lo1 hi1)) eqn:Hb.
  - exfalso. eapply aitv_is_bottom_sound; eassumption.
  - apply andb_true_iff in Hle. destruct Hle as [Hlo Hhi].
    destruct Hg as [Hglo Hghi]. unfold IvalSpec.bound_le, IvalSpec.bound_ge in *. split.
    + destruct lo2 as [l2|], lo1 as [l1|]; simpl in *; try exact I; try discriminate.
      apply Z.leb_le in Hlo; lia.
    + destruct hi2 as [h2|], hi1 as [h1|]; simpl in *; try exact I; try discriminate.
      apply Z.leb_le in Hhi; lia.
Qed.

Lemma aitv_join_sound_l : forall i1 i2 v,
  gamma_aitv i1 v -> gamma_aitv (aitv_join i1 i2) v.
Proof.
  intros i1 i2 v Hg. unfold aitv_join.
  destruct (aitv_is_bottom i1) eqn:Hb1; [exfalso; eapply aitv_is_bottom_sound; eassumption |].
  destruct (aitv_is_bottom i2) eqn:Hb2; [exact Hg |].
  destruct i1 as [|lo1 hi1]; [contradiction |].
  destruct i2 as [|lo2 hi2]; [apply aitv_top_gamma |].
  destruct Hg as [Hlo Hhi]; unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; split;
    [destruct lo1 as [l1|], lo2 as [l2|]; simpl in *; try exact I; lia
    |destruct hi1 as [h1|], hi2 as [h2|]; simpl in *; try exact I; lia].
Qed.

Lemma aitv_join_sound_r : forall i1 i2 v,
  gamma_aitv i2 v -> gamma_aitv (aitv_join i1 i2) v.
Proof.
  intros i1 i2 v Hg. unfold aitv_join.
  destruct (aitv_is_bottom i1) eqn:Hb1; [exact Hg |].
  destruct (aitv_is_bottom i2) eqn:Hb2; [exfalso; eapply aitv_is_bottom_sound; eassumption |].
  destruct i1 as [|lo1 hi1]; [apply aitv_top_gamma |].
  destruct i2 as [|lo2 hi2]; [contradiction |].
  destruct Hg as [Hlo Hhi]; unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; split;
    [destruct lo1 as [l1|], lo2 as [l2|]; simpl in *; try exact I; lia
    |destruct hi1 as [h1|], hi2 as [h2|]; simpl in *; try exact I; lia].
Qed.

Lemma aitv_widen_sound_l : forall i1 i2 v,
  gamma_aitv i1 v -> gamma_aitv (aitv_widen i1 i2) v.
Proof.
  intros i1 i2 v Hg. unfold aitv_widen.
  destruct (aitv_is_bottom i1) eqn:Hb1; [exfalso; eapply aitv_is_bottom_sound; eassumption |].
  destruct (aitv_is_bottom i2) eqn:Hb2; [exact Hg |].
  destruct i1 as [|lo1 hi1]; [contradiction |].
  destruct i2 as [|lo2 hi2]; [apply aitv_top_gamma |].
  destruct Hg as [Hlo Hhi]; unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; split.
  - destruct lo1 as [l1|], lo2 as [l2|]; simpl in *; try exact I.
    destruct (Z.ltb_spec l2 l1); simpl; [exact I | lia].
  - destruct hi1 as [h1|], hi2 as [h2|]; simpl in *; try exact I.
    destruct (Z.ltb_spec h1 h2); simpl; [exact I | lia].
Qed.

Lemma aitv_widen_sound_r : forall i1 i2 v,
  gamma_aitv i2 v -> gamma_aitv (aitv_widen i1 i2) v.
Proof.
  intros i1 i2 v Hg. unfold aitv_widen.
  destruct (aitv_is_bottom i1) eqn:Hb1; [exact Hg |].
  destruct (aitv_is_bottom i2) eqn:Hb2; [exfalso; eapply aitv_is_bottom_sound; eassumption |].
  destruct i1 as [|lo1 hi1]; [apply aitv_top_gamma |].
  destruct i2 as [|lo2 hi2]; [contradiction |].
  destruct Hg as [Hlo Hhi]; unfold IvalSpec.bound_le, IvalSpec.bound_ge in *; split.
  - destruct lo1 as [l1|], lo2 as [l2|]; simpl in *; try exact I.
    destruct (Z.ltb_spec l2 l1); simpl; [exact I | lia].
  - destruct hi1 as [h1|], hi2 as [h2|]; simpl in *; try exact I.
    destruct (Z.ltb_spec h1 h2); simpl; [exact I | lia].
Qed.

Lemma aitv_meet_sound : forall i1 i2 v,
  gamma_aitv i1 v -> gamma_aitv i2 v -> gamma_aitv (aitv_meet i1 i2) v.
Proof.
  intros i1 i2 v Hg1 Hg2.
  destruct i1 as [|lo1 hi1]; [contradiction |].
  destruct i2 as [|lo2 hi2]; [contradiction |].
  destruct Hg1 as [Hlo1 Hhi1]; destruct Hg2 as [Hlo2 Hhi2].
  unfold IvalSpec.bound_le, IvalSpec.bound_ge in *.
  unfold aitv_meet. apply aitv_of_bounds_gamma; unfold IvalSpec.bound_le, IvalSpec.bound_ge.
  - destruct lo1 as [l1|], lo2 as [l2|]; simpl in *; try assumption; try exact I; lia.
  - destruct hi1 as [h1|], hi2 as [h2|]; simpl in *; try assumption; try exact I; lia.
Qed.

Lemma aitv_neg_sound : forall i v,
  gamma_aitv i v -> gamma_aitv (aitv_neg i) (- v).
Proof.
  intros i v Hg. destruct i as [|lo hi]; [contradiction |].
  destruct Hg as [Hlo Hhi]. unfold IvalSpec.bound_le, IvalSpec.bound_ge in *.
  unfold aitv_neg.
  apply aitv_of_bounds_gamma; unfold IvalSpec.bound_le, IvalSpec.bound_ge;
    [destruct hi as [h|]; simpl in *; try exact I; lia
    |destruct lo as [l|]; simpl in *; try exact I; lia].
Qed.

Lemma aitv_add_sound : forall i1 i2 v1 v2,
  gamma_aitv i1 v1 -> gamma_aitv i2 v2 -> gamma_aitv (aitv_add i1 i2) (v1 + v2).
Proof.
  intros i1 i2 v1 v2 Hg1 Hg2.
  destruct i1 as [|lo1 hi1]; [contradiction |].
  destruct i2 as [|lo2 hi2]; [contradiction |].
  destruct Hg1 as [Hlo1 Hhi1]; destruct Hg2 as [Hlo2 Hhi2].
  unfold IvalSpec.bound_le, IvalSpec.bound_ge in *.
  unfold aitv_add. apply aitv_of_bounds_gamma; unfold IvalSpec.bound_le, IvalSpec.bound_ge;
    [destruct lo1 as [l1|], lo2 as [l2|]; simpl in *; try exact I; lia
    |destruct hi1 as [h1|], hi2 as [h2|]; simpl in *; try exact I; lia].
Qed.

Lemma aitv_mul_sound : forall i1 i2 v1 v2,
  gamma_aitv i1 v1 -> gamma_aitv i2 v2 -> gamma_aitv (aitv_mul i1 i2) (v1 * v2).
Proof.
  intros i1 i2 v1 v2 Hg1 Hg2.
  destruct i1 as [|lo1 hi1]; [contradiction |].
  destruct i2 as [|lo2 hi2]; [contradiction |].
  destruct Hg1 as [Hlo1 Hhi1]; destruct Hg2 as [Hlo2 Hhi2].
  unfold IvalSpec.bound_le, IvalSpec.bound_ge in *.
  unfold aitv_mul.
  destruct lo1 as [l1|], hi1 as [h1|], lo2 as [l2|], hi2 as [h2|];
    try apply aitv_top_gamma.
  simpl in Hlo1, Hhi1, Hlo2, Hhi2.
  destruct ((h1 <? l1) || (h2 <? l2)) eqn:Hb.
  - apply orb_true_iff in Hb. destruct Hb as [H|H]; apply Z.ltb_lt in H; lia.
  - simpl. unfold IvalSpec.bound_le, IvalSpec.bound_ge.
    assert (Hlo : l1 * l2 <= v1 * v2 \/ l1 * h2 <= v1 * v2 \/
                  h1 * l2 <= v1 * v2 \/ h1 * h2 <= v1 * v2).
    { destruct (Z_le_gt_dec 0 v2); [destruct (Z_le_gt_dec 0 l1) | destruct (Z_le_gt_dec 0 h1)];
        [left; nia | right; left; nia | right; right; left; nia | right; right; right; nia]. }
    assert (Hhi : v1 * v2 <= l1 * l2 \/ v1 * v2 <= l1 * h2 \/
                  v1 * v2 <= h1 * l2 \/ v1 * v2 <= h1 * h2).
    { destruct (Z_le_gt_dec 0 v2); [destruct (Z_le_gt_dec 0 h1) | destruct (Z_le_gt_dec 0 l1)];
        [right; right; right; nia | right; right; left; nia | right; left; nia | left; nia]. }
    split; lia.
Qed.

Lemma box_lookup_map_self : forall (f : var_id -> apron_itv) e x,
  In x e -> box_lookup (map (fun y => (y, f y)) e) x = f x.
Proof.
  intros f e x Hin. induction e as [|y ys IH]; simpl in *; [contradiction |].
  destruct (Z.eqb_spec x y); [subst; reflexivity |].
  destruct Hin as [Heq|Hin]; [congruence | apply IH; exact Hin].
Qed.

Lemma box_get_sound : forall e m rho x,
  gamma_box (BState e m) rho ->
  gamma_aitv (box_get e m x) (rho x).
Proof.
  intros e m rho x Hg. unfold box_get.
  destruct (env_mem x e) eqn:Hm.
  - apply env_mem_In in Hm. apply Hg; exact Hm.
  - apply aitv_top_gamma.
Qed.

Lemma box_eval_texpr_sound : forall e m rho te v,
  gamma_box (BState e m) rho ->
  eval_texpr rho te v ->
  gamma_aitv (box_eval_texpr e m te) v.
Proof.
  intros e m rho te v Hrho Hte. induction Hte; simpl.
  - split; unfold IvalSpec.bound_le, IvalSpec.bound_ge; lia.
  - exact H.
  - apply box_get_sound; exact Hrho.
  - apply aitv_neg_sound; exact IHHte.
  - apply aitv_add_sound; assumption.
  - unfold aitv_sub. replace (v1 - v2) with (v1 + (- v2)) by lia.
    apply aitv_add_sound; [exact IHHte1 | apply aitv_neg_sound; exact IHHte2].
  - apply aitv_mul_sound; assumption.
  - split; exact I.
  - split; exact I.
Qed.

Lemma box_forget_fold_sound : forall xs e m rho rho',
  gamma_box (BState e m) rho ->
  (forall y, ~ In y xs -> rho' y = rho y) ->
  gamma_box (BState e (fold_left (fun acc v => box_set acc v aitv_top) xs m)) rho'.
Proof.
  induction xs as [|z rest IH]; intros e m rho rho' Hm Hkeep; simpl.
  - intros x Hx. rewrite Hkeep by (intros H; exact H). apply Hm; exact Hx.
  - eapply IH with (rho := rho_update rho z (rho' z)).
    + intros y Hy. unfold rho_update. destruct (Z.eqb_spec y z).
      * subst. rewrite box_lookup_set_eq. apply aitv_top_gamma.
      * rewrite box_lookup_set_neq by assumption. apply Hm; exact Hy.
    + intros y Hny. unfold rho_update. destruct (Z.eqb_spec y z); [subst; reflexivity |].
      apply Hkeep. intros [Heq|Hin]; [congruence | contradiction].
Qed.

Lemma box_assign_array_fold_sound : forall eqs vals e m_pre m_cur rho_pre rho_cur,
  gamma_box (BState e m_pre) rho_pre ->
  gamma_box (BState e m_cur) rho_cur ->
  eval_assigns rho_pre eqs vals ->
  gamma_box
    (BState e
      (fold_left (fun acc p => box_set acc (fst p) (snd p))
         (map (fun p => (fst p, box_eval_texpr e m_pre (snd p))) eqs) m_cur))
    (rho_update_par rho_pre rho_cur vals).
Proof.
  intros eqs.
  induction eqs as [|[v te] rest IH]; intros vals e m_pre m_cur rho_pre rho_cur Hpre Hcur Heval;
    inversion Heval as [|? [v' val] ? ? [Hvid Hte] Hrest]; subst; simpl in *.
  - exact Hcur.
  - subst v'. eapply IH; [exact Hpre | | exact Hrest].
    intros y Hy. unfold rho_update. destruct (Z.eqb_spec y v).
    + subst. rewrite box_lookup_set_eq. eapply box_eval_texpr_sound; eassumption.
    + rewrite box_lookup_set_neq by assumption. apply Hcur; exact Hy.
Qed.

Lemma box_refine_one_sound : forall e m tc rho,
  gamma_box (BState e m) rho ->
  eval_tcons rho tc ->
  gamma_box (box_refine_one e m tc) rho.
Proof.
  intros e m tc rho Hm [v [Hte Hrel]].
  unfold box_refine_one.
  assert (Hiv : gamma_aitv (box_eval_texpr e m tc.(tc_expr)) v)
    by (eapply box_eval_texpr_sound; eassumption).
  set (iv_e := box_eval_texpr e m tc.(tc_expr)) in *.
  assert (Hunsat :
    (match tc.(tc_rel), iv_e with
     | _, AItvBot => true
     | AREq, AItv (Some lo) (Some hi) => (0 <? lo) || (hi <? 0)
     | AREq, AItv (Some lo) None => 0 <? lo
     | AREq, AItv None (Some hi) => hi <? 0
     | ARDiseq, AItv (Some lo) (Some hi) => (lo =? 0) && (hi =? 0)
     | ARSupeq, AItv _ (Some hi) => hi <? 0
     | ARSup, AItv _ (Some hi) => hi <=? 0
     | _, _ => false
     end) = false).
  { destruct tc.(tc_rel); destruct iv_e as [|[lo|] [hi|]]; simpl in *; try contradiction; try reflexivity;
    unfold IvalSpec.bound_le, IvalSpec.bound_ge in Hiv.
    - destruct Hiv; subst. destruct (Z.ltb_spec 0 lo); destruct (Z.ltb_spec hi 0); simpl; lia.
    - destruct Hiv; subst. destruct (Z.ltb_spec 0 lo); lia.
    - destruct Hiv; subst. destruct (Z.ltb_spec hi 0); lia.
    - destruct Hiv. destruct (Z.eqb_spec lo 0); destruct (Z.eqb_spec hi 0); simpl; lia.
    - destruct Hiv. destruct (Z.ltb_spec hi 0); lia.
    - destruct Hiv. destruct (Z.ltb_spec hi 0); lia.
    - destruct Hiv. destruct (Z.leb_spec hi 0); lia.
    - destruct Hiv. destruct (Z.leb_spec hi 0); lia. }
  rewrite Hunsat.
  destruct tc as [ex rel]; simpl in *.
  destruct rel; simpl in Hrel; destruct ex; try (simpl; exact Hm).
  - destruct a; try (simpl; exact Hm).
    destruct ex1 as [| |x| |]; try (simpl; exact Hm).
    destruct ex2 as [c|iv| | |]; try (simpl; exact Hm).
    + repeat match goal with H : eval_texpr _ _ _ |- _ => inversion H; clear H end; subst.
      match goal with |- context [aitv_singleton ?k] =>
        assert (Hx : gamma_aitv (aitv_meet (box_get e m x) (aitv_singleton k)) (rho x))
          by (apply aitv_meet_sound; [apply box_get_sound; exact Hm | unfold aitv_singleton, gamma_aitv, IvalSpec.bound_le, IvalSpec.bound_ge; lia]);
        destruct (aitv_is_bottom (aitv_meet (box_get e m x) (aitv_singleton k))) eqn:Hb;
        [exfalso; eapply aitv_is_bottom_sound; eassumption
        |intros y Hy; destruct (Z.eqb_spec y x);
          [subst; rewrite box_lookup_set_eq; exact Hx
          |rewrite box_lookup_set_neq by assumption; apply Hm; exact Hy]]
      end.
    + repeat match goal with H : eval_texpr _ _ _ |- _ => inversion H; clear H end; subst.
      assert (Hx : gamma_aitv (aitv_meet (box_get e m x) iv) (rho x)).
      { apply aitv_meet_sound; [apply box_get_sound; exact Hm |].
        match goal with Hg : gamma_aitv iv ?w |- _ => replace (rho x) with w by lia; exact Hg end. }
      destruct (aitv_is_bottom (aitv_meet (box_get e m x) iv)) eqn:Hb.
      * exfalso. eapply aitv_is_bottom_sound; eassumption.
      * intros y Hy. destruct (Z.eqb_spec y x);
          [subst; rewrite box_lookup_set_eq; exact Hx
          |rewrite box_lookup_set_neq by assumption; apply Hm; exact Hy].
  - destruct a; destruct ex; try (simpl; exact Hm).
    destruct a; destruct ex1 as [| |x| |]; destruct ex2 as [c| | | |]; try (simpl; exact Hm).
    repeat match goal with H : eval_texpr _ _ _ |- _ => inversion H; clear H end; subst.
    match goal with |- context [AItv None (Some ?k)] =>
      assert (Hx : gamma_aitv (aitv_meet (box_get e m x) (AItv None (Some k))) (rho x))
        by (apply aitv_meet_sound; [apply box_get_sound; exact Hm | unfold gamma_aitv, IvalSpec.bound_le, IvalSpec.bound_ge; split; [exact I | lia]]);
      destruct (aitv_is_bottom (aitv_meet (box_get e m x) (AItv None (Some k)))) eqn:Hb;
      [exfalso; eapply aitv_is_bottom_sound; eassumption
      |intros y Hy; destruct (Z.eqb_spec y x);
        [subst; rewrite box_lookup_set_eq; exact Hx
        |rewrite box_lookup_set_neq by assumption; apply Hm; exact Hy]]
    end.
  - destruct a; destruct ex1 as [| |x| |]; destruct ex2 as [c| | | |]; try (simpl; exact Hm).
    repeat match goal with H : eval_texpr _ _ _ |- _ => inversion H; clear H end; subst.
    match goal with |- context [AItv (Some ?k) None] =>
      assert (Hx : gamma_aitv (aitv_meet (box_get e m x) (AItv (Some k) None)) (rho x))
        by (apply aitv_meet_sound; [apply box_get_sound; exact Hm | unfold gamma_aitv, IvalSpec.bound_le, IvalSpec.bound_ge; split; [lia | exact I]]);
      destruct (aitv_is_bottom (aitv_meet (box_get e m x) (AItv (Some k) None))) eqn:Hb;
      [exfalso; eapply aitv_is_bottom_sound; eassumption
      |intros y Hy; destruct (Z.eqb_spec y x);
        [subst; rewrite box_lookup_set_eq; exact Hx
        |rewrite box_lookup_set_neq by assumption; apply Hm; exact Hy]]
    end.
  - destruct a; destruct ex; try (simpl; exact Hm).
    destruct a; destruct ex1 as [| |x| |]; destruct ex2 as [c| | | |]; try (simpl; exact Hm).
    repeat match goal with H : eval_texpr _ _ _ |- _ => inversion H; clear H end; subst.
    match goal with |- context [AItv None (Some ?k)] =>
      assert (Hx : gamma_aitv (aitv_meet (box_get e m x) (AItv None (Some k))) (rho x))
        by (apply aitv_meet_sound; [apply box_get_sound; exact Hm | unfold gamma_aitv, IvalSpec.bound_le, IvalSpec.bound_ge; split; [exact I | lia]]);
      destruct (aitv_is_bottom (aitv_meet (box_get e m x) (AItv None (Some k)))) eqn:Hb;
      [exfalso; eapply aitv_is_bottom_sound; eassumption
      |intros y Hy; destruct (Z.eqb_spec y x);
        [subst; rewrite box_lookup_set_eq; exact Hx
        |rewrite box_lookup_set_neq by assumption; apply Hm; exact Hy]]
    end.
  - destruct a; destruct ex1 as [| |x| |]; destruct ex2 as [c| | | |]; try (simpl; exact Hm).
    repeat match goal with H : eval_texpr _ _ _ |- _ => inversion H; clear H end; subst.
    match goal with |- context [AItv (Some ?k) None] =>
      assert (Hx : gamma_aitv (aitv_meet (box_get e m x) (AItv (Some k) None)) (rho x))
        by (apply aitv_meet_sound; [apply box_get_sound; exact Hm | unfold gamma_aitv, IvalSpec.bound_le, IvalSpec.bound_ge; split; [lia | exact I]]);
      destruct (aitv_is_bottom (aitv_meet (box_get e m x) (AItv (Some k) None))) eqn:Hb;
      [exfalso; eapply aitv_is_bottom_sound; eassumption
      |intros y Hy; destruct (Z.eqb_spec y x);
        [subst; rewrite box_lookup_set_eq; exact Hx
        |rewrite box_lookup_set_neq by assumption; apply Hm; exact Hy]]
    end.
Qed.

Theorem box_manager_sound : ApronManagerSound box_manager gamma_box.
Proof.
  constructor.
  - intros e rho x _; simpl; split; exact I.
  - intros e rho H; exact H.
  - intros s rho Hb Hg. destruct s as [e|e m]; [exact Hg |].
    simpl in Hb. apply existsb_exists in Hb. destruct Hb as [x [Hx Hxb]].
    eapply aitv_is_bottom_sound; [exact Hxb | apply Hg; exact Hx].
  - intros s1 s2 rho Heq Hle Hg1.
    destruct s1 as [e1|e1 m1]; [contradiction |].
    change (box_is_leq (BState e1 m1) s2 = true) in Hle.
    unfold box_is_leq in Hle.
    destruct (box_is_bottom (BState e1 m1)) eqn:Hb1.
    + exfalso. simpl in Hb1. apply existsb_exists in Hb1.
      destruct Hb1 as [x [Hx Hxb]]. eapply aitv_is_bottom_sound; [exact Hxb | apply Hg1; exact Hx].
    + destruct s2 as [e2|e2 m2]; [discriminate |].
      intros x Hx2.
      assert (Hx1 : In x e1) by (apply Heq; exact Hx2).
      apply forallb_forall with (x := x) in Hle; [| exact Hx1].
      eapply aitv_leq_sound; [exact Hle | apply Hg1; exact Hx1].
  - intros s1 s2 rho Heq Hg1.
    destruct s1 as [e1|e1 m1]; [contradiction |].
    change (gamma_box (box_join (BState e1 m1) s2) rho).
    unfold box_join.
    destruct (box_is_bottom (BState e1 m1)) eqn:Hb1.
    + exfalso. simpl in Hb1. apply existsb_exists in Hb1.
      destruct Hb1 as [x [Hx Hxb]]. eapply aitv_is_bottom_sound; [exact Hxb | apply Hg1; exact Hx].
    + destruct (box_is_bottom s2) eqn:Hb2; [exact Hg1 |].
      destruct s2 as [e2|e2 m2]; [simpl in Hb2; discriminate |].
      intros x Hx. rewrite box_lookup_map_self by exact Hx.
      apply aitv_join_sound_l; apply Hg1; exact Hx.
  - intros s1 s2 rho Heq Hg2.
    destruct s2 as [e2|e2 m2]; [contradiction |].
    change (gamma_box (box_join s1 (BState e2 m2)) rho).
    unfold box_join.
    destruct (box_is_bottom s1) eqn:Hb1; [exact Hg2 |].
    destruct (box_is_bottom (BState e2 m2)) eqn:Hb2.
    + exfalso. simpl in Hb2. apply existsb_exists in Hb2.
      destruct Hb2 as [x [Hx Hxb]]. eapply aitv_is_bottom_sound; [exact Hxb | apply Hg2; exact Hx].
    + destruct s1 as [e1|e1 m1]; [simpl in Hb1; discriminate |].
      intros x Hx1. rewrite box_lookup_map_self by exact Hx1.
      apply aitv_join_sound_r; apply Hg2; apply Heq; exact Hx1.
  - intros s1 s2 rho Heq Hg1.
    destruct s1 as [e1|e1 m1]; [contradiction |].
    change (gamma_box (box_widen (BState e1 m1) s2) rho).
    unfold box_widen.
    destruct (box_is_bottom (BState e1 m1)) eqn:Hb1.
    + exfalso. simpl in Hb1. apply existsb_exists in Hb1.
      destruct Hb1 as [x [Hx Hxb]]. eapply aitv_is_bottom_sound; [exact Hxb | apply Hg1; exact Hx].
    + destruct (box_is_bottom s2) eqn:Hb2; [exact Hg1 |].
      destruct s2 as [e2|e2 m2]; [simpl in Hb2; discriminate |].
      intros x Hx. rewrite box_lookup_map_self by exact Hx.
      apply aitv_widen_sound_l; apply Hg1; exact Hx.
  - intros s1 s2 rho Heq Hg2.
    destruct s2 as [e2|e2 m2]; [contradiction |].
    change (gamma_box (box_widen s1 (BState e2 m2)) rho).
    unfold box_widen.
    destruct (box_is_bottom s1) eqn:Hb1; [exact Hg2 |].
    destruct (box_is_bottom (BState e2 m2)) eqn:Hb2.
    + exfalso. simpl in Hb2. apply existsb_exists in Hb2.
      destruct Hb2 as [x [Hx Hxb]]. eapply aitv_is_bottom_sound; [exact Hxb | apply Hg2; exact Hx].
    + destruct s1 as [e1|e1 m1]; [simpl in Hb1; discriminate |].
      intros x Hx1. rewrite box_lookup_map_self by exact Hx1.
      apply aitv_widen_sound_r; apply Hg2; apply Heq; exact Hx1.
  - intros s1 s2 rho Heq Hg1 Hg2.
    destruct s1 as [e1|e1 m1]; [contradiction |].
    destruct s2 as [e2|e2 m2]; [contradiction |].
    change (gamma_box (box_meet (BState e1 m1) (BState e2 m2)) rho).
    unfold box_meet.
    set (m' := map (fun x => (x, aitv_meet (box_lookup m1 x) (box_lookup m2 x))) e1).
    destruct (existsb (fun p => aitv_is_bottom (snd p)) m') eqn:Hb.
    + exfalso. apply existsb_exists in Hb. destruct Hb as [[x iv] [Hin Hbot]].
      unfold m' in Hin. apply in_map_iff in Hin. destruct Hin as [y [Hp Hy]].
      inversion Hp; subst.
      eapply aitv_is_bottom_sound; [exact Hbot |].
      apply aitv_meet_sound; [apply Hg1; exact Hy | apply Hg2; apply Heq; exact Hy].
    + intros x Hx1. unfold m'. rewrite box_lookup_map_self by exact Hx1.
      apply aitv_meet_sound; [apply Hg1; exact Hx1 | apply Hg2; apply Heq; exact Hx1].
  - intros s e x; destruct s; simpl; tauto.
  - intros s e rho Hg. destruct s as [e0|e0 m]; [contradiction |].
    intros x Hx. simpl. rewrite box_lookup_map_self by exact Hx.
    apply box_get_sound; exact Hg.
  - intros s xs rho rho' Hg Hkeep. destruct s as [e|e m]; [contradiction |].
    apply box_forget_fold_sound with (rho := rho); assumption.
  - intros s x te rho v Hg Hte. destruct s as [e|e m]; [contradiction |].
    change (gamma_box (box_assign (BState e m) x te) (rho_update rho x v)).
    unfold box_assign.
    assert (Hiv : gamma_aitv (box_eval_texpr e m te) v)
      by (eapply box_eval_texpr_sound; eassumption).
    destruct (aitv_is_bottom (box_eval_texpr e m te)) eqn:Hb.
    + exfalso. eapply aitv_is_bottom_sound; eassumption.
    + intros y Hy. unfold rho_update. destruct (Z.eqb_spec y x).
      * subst. rewrite box_lookup_set_eq; exact Hiv.
      * rewrite box_lookup_set_neq by assumption; apply Hg; exact Hy.
  - intros s eqs vals rho Hg Heval. destruct s as [e|e m]; [contradiction |].
    change (gamma_box (box_assign_array (BState e m) eqs) (rho_update_par rho rho vals)).
    unfold box_assign_array.
    set (ev := map (fun p => (fst p, box_eval_texpr e m (snd p))) eqs).
    destruct (existsb (fun p => aitv_is_bottom (snd p)) ev) eqn:Hb.
    + exfalso. apply existsb_exists in Hb. destruct Hb as [[x iv] [Hin Hbot]].
      unfold ev in Hin. apply in_map_iff in Hin. destruct Hin as [[x' te'] [Hp Hin']].
      inversion Hp; subst.
      assert (Hex : exists v', eval_texpr rho te' v').
      { clear - Heval Hin'. induction Heval as [|[u t] [u' w] ? ? [? Hte] ? IH]; simpl in Hin'.
        - contradiction.
        - destruct Hin' as [Heq|Hin'].
          + inversion Heq; subst; exists w; exact Hte.
          + apply IH; exact Hin'. }
      destruct Hex as [v' Hv'].
      eapply aitv_is_bottom_sound; [exact Hbot | eapply box_eval_texpr_sound; eassumption].
    + apply box_assign_array_fold_sound; assumption.
  - intros s cs rho Hg Hcs. revert s Hg.
    induction Hcs as [|c rest Hc Hrest IH]; intros s Hg; [exact Hg |].
    destruct s as [e|e m]; [contradiction |].
    simpl. apply IH. apply box_refine_one_sound; assumption.
  - intros s te rho v Hg Hte. destruct s as [e|e m]; [contradiction |].
    eapply box_eval_texpr_sound; eassumption.
Qed.

(** ------------------------------------------------------------------------- *)
(** 6. Canonical total-order comparator for [box_state] (fixing DEF-APRON-05) *)
(** ------------------------------------------------------------------------- *)

Definition cmp_option_Z (o1 o2 : option Z) : comparison :=
  match o1, o2 with
  | None, None => Eq
  | None, Some _ => Lt
  | Some _, None => Gt
  | Some a, Some b => Z.compare a b
  end.

Definition cmp_lex (c1 c2 : comparison) : comparison :=
  match c1 with
  | Eq => c2
  | _ => c1
  end.

Definition cmp_aitv (i1 i2 : apron_itv) : comparison :=
  match i1, i2 with
  | AItvBot, AItvBot => Eq
  | AItvBot, AItv _ _ => Lt
  | AItv _ _, AItvBot => Gt
  | AItv l1 h1, AItv l2 h2 => cmp_lex (cmp_option_Z l1 l2) (cmp_option_Z h1 h2)
  end.

Fixpoint cmp_list {A : Type} (cmpA : A -> A -> comparison) (l1 l2 : list A) : comparison :=
  match l1, l2 with
  | [], [] => Eq
  | [], _ :: _ => Lt
  | _ :: _, [] => Gt
  | x :: xs, y :: ys => cmp_lex (cmpA x y) (cmp_list cmpA xs ys)
  end.

Definition cmp_binding (p1 p2 : var_id * apron_itv) : comparison :=
  cmp_lex (Z.compare (fst p1) (fst p2)) (cmp_aitv (snd p1) (snd p2)).

Definition box_compare (s1 s2 : box_state) : comparison :=
  match s1, s2 with
  | BBot e1, BBot e2 => cmp_list Z.compare e1 e2
  | BBot _, BState _ _ => Lt
  | BState _ _, BBot _ => Gt
  | BState e1 m1, BState e2 m2 =>
    cmp_lex (cmp_list Z.compare e1 e2) (cmp_list cmp_binding m1 m2)
  end.

Lemma cmp_option_Z_antisym : forall o1 o2,
  cmp_option_Z o1 o2 = CompOpp (cmp_option_Z o2 o1).
Proof.
  intros [a|] [b|]; simpl; try reflexivity. apply Z.compare_antisym.
Qed.

Lemma cmp_aitv_antisym : forall i1 i2,
  cmp_aitv i1 i2 = CompOpp (cmp_aitv i2 i1).
Proof.
  intros [|l1 h1] [|l2 h2]; simpl; try reflexivity.
  rewrite (cmp_option_Z_antisym l1 l2), (cmp_option_Z_antisym h1 h2).
  destruct (cmp_option_Z l2 l1); simpl; reflexivity.
Qed.

Lemma cmp_list_antisym : forall A (cmpA : A -> A -> comparison),
  (forall x y, cmpA x y = CompOpp (cmpA y x)) ->
  forall l1 l2, cmp_list cmpA l1 l2 = CompOpp (cmp_list cmpA l2 l1).
Proof.
  intros A cmpA Hanti. induction l1 as [|x xs IH]; intros [|y ys]; simpl; try reflexivity.
  rewrite Hanti, IH. destruct (cmpA y x); simpl; reflexivity.
Qed.

Theorem box_compare_antisym : forall s1 s2,
  box_compare s1 s2 = CompOpp (box_compare s2 s1).
Proof.
  intros [e1|e1 m1] [e2|e2 m2]; simpl; try reflexivity.
  - apply cmp_list_antisym; intros x y; apply Z.compare_antisym.
  - rewrite (cmp_list_antisym _ Z.compare (fun x y => Z.compare_antisym y x) e1 e2).
    assert (Hb : forall p1 p2, cmp_binding p1 p2 = CompOpp (cmp_binding p2 p1)).
    { intros [k1 v1] [k2 v2]; unfold cmp_binding; simpl.
      rewrite (Z.compare_antisym k2 k1), cmp_aitv_antisym.
      destruct (Z.compare k2 k1); simpl; reflexivity. }
    rewrite (cmp_list_antisym _ cmp_binding Hb m1 m2).
    destruct (cmp_list Z.compare e2 e1); simpl; reflexivity.
Qed.

Lemma cmp_list_refl : forall A (cmpA : A -> A -> comparison),
  (forall x, cmpA x x = Eq) ->
  forall l, cmp_list cmpA l l = Eq.
Proof.
  intros A cmpA Hrefl; induction l as [|x xs IH]; simpl; [reflexivity |].
  rewrite Hrefl, IH; reflexivity.
Qed.

Theorem box_compare_refl : forall s, box_compare s s = Eq.
Proof.
  intros [e|e m]; simpl.
  - apply cmp_list_refl; exact Z.compare_refl.
  - rewrite (cmp_list_refl _ Z.compare Z.compare_refl e); simpl.
    apply cmp_list_refl.
    intros [k v]; unfold cmp_binding; simpl; rewrite Z.compare_refl; simpl.
    destruct v as [|[l|] [h|]]; simpl; repeat rewrite Z.compare_refl; reflexivity.
Qed.
