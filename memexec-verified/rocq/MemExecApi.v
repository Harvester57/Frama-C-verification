(** * MemExecApi: Concrete Verified Domains and Non-Dependent Export API.

    Instantiates [MemExecContract], [MemExecCache], and [InoutRecursion] with
    concrete, executable non-dependent domains and operations:
    1. [val_mem_state]: non-relational interval map per base (Cvalue-style).
    2. [rel_state]: octagonal difference constraints [lo <= x - y <= hi] with
       modified-base tracking and [relate] / [filter] / [reuse].
    3. [prod_state := val_mem_state * rel_state]: [Domain_product] composition.
    4. [taint_state]: data/control taint zones with recursive substitution and
       ACSL-written base preservation.
    5. Non-dependent [api_*] entry points for extraction to OCaml. *)

From Stdlib Require Import ZArith List Bool Lia.
From OffsetmapVerified Require Import IntIntervals.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes MemoryZone.
From MemExecVerified Require Import MemExecContract MemExecCache InoutRecursion.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Concrete Non-Relational Domain ([val_mem_state])               *)
(** ========================================================================= *)

Definition val_mem_state : Type := list (base_id * (Z * Z)).

Definition vm_wf (st : val_mem_state) : Prop :=
  sorted_keys st /\
  Forall (fun kv => 0 <= fst kv /\ fst (snd kv) <= snd (snd kv)) st.

Definition vm_gamma (st : val_mem_state) (s : store Z) : Prop :=
  forall b lo hi, am_find b st = Some (lo, hi) -> lo <= s b <= hi.

Definition vm_relate (_ : list base_id) (_ : val_mem_state) : base_set_lat :=
  bsl_empty.

Definition vm_filter (B : list base_id) (st : val_mem_state) : val_mem_state :=
  am_filter (fun k _ => mem_list_b B k) st.

Definition vm_reuse (O : list base_id) (cur prev_out : val_mem_state) : val_mem_state :=
  am_merge
    (fun k _ p => if mem_list_b O k then Some p else None)
    (fun k c => if mem_list_b O k then None else Some c)
    (fun k p => if mem_list_b O k then Some p else None)
    cur prev_out.

Definition pair_eqb (a b : Z * Z) : bool :=
  (fst a =? fst b) && (snd a =? snd b).

Definition vm_eqb (s1 s2 : val_mem_state) : bool :=
  am_forall2 (fun _ a b => pair_eqb a b) (fun _ _ => false) (fun _ _ => false) s1 s2.

Definition vm_domain : memexec_domain val_mem_state Z :=
  mk_memexec_domain vm_wf vm_gamma vm_relate vm_filter vm_reuse vm_eqb.

Lemma vm_wf_find : forall st b lo hi,
  vm_wf st -> am_find b st = Some (lo, hi) -> 0 <= b /\ lo <= hi.
Proof.
  intros st b lo hi [Hs Hf] Hfind.
  apply (proj1 (am_forall_find _ (fun k v => 0 <= k /\ fst v <= snd v) st Hs))
    with (k := b) (v := (lo, hi)) in Hf; [exact Hf | exact Hfind].
Qed.

Theorem vm_memexec_contract : memexec_contract vm_domain.
Proof.
  constructor; simpl.
  - intros d s1 s2 Hext Hg b lo hi Hf. rewrite <- Hext. exact (Hg b lo hi Hf).
  - intros d1 d2 [Hs1 Hf1] [Hs2 Hf2] Heq s.
    unfold vm_eqb in Heq.
    pose proof (proj1 (am_forall2_spec _ _ _ _ _ d1 d2 Hs1 Hs2) Heq) as Hall.
    unfold vm_gamma. split; intros Hg b lo hi Hfind.
    + specialize (Hall b). rewrite Hfind in Hall.
      destruct (am_find b d1) as [[lo1 hi1] |] eqn:E1; simpl in Hall; [| discriminate].
      apply andb_true_iff in Hall. destruct Hall as [Elo Ehi].
      apply Z.eqb_eq in Elo. apply Z.eqb_eq in Ehi. simpl in *. subst lo1 hi1.
      exact (Hg b lo hi E1).
    + specialize (Hall b). rewrite Hfind in Hall.
      destruct (am_find b d2) as [[lo2 hi2] |] eqn:E2; simpl in Hall; [| discriminate].
      apply andb_true_iff in Hall. destruct Hall as [Elo Ehi].
      apply Z.eqb_eq in Elo. apply Z.eqb_eq in Ehi. simpl in *. subst lo2 hi2.
      exact (Hg b lo hi E2).
  - intros B d _ _. apply bsl_empty_wf.
  - intros B d [Hs Hf] _. split; [apply am_filter_sorted; exact Hs |].
    apply Forall_forall. intros [k [lo hi]] Hin.
    apply (am_find_In _ k (lo, hi) _ (am_filter_sorted _ _ d Hs)) in Hin.
    rewrite am_find_filter in Hin by exact Hs.
    destruct (am_find k d) as [[lo' hi'] |] eqn:Ek; [| discriminate].
    destruct (mem_list_b B k); [| discriminate]. inversion Hin; subst lo' hi'.
    exact (vm_wf_find d k lo hi (conj Hs Hf) Ek).
  - intros O cur prev [Hsc Hfc] [Hsp Hfp] _.
    split; [apply am_merge_sorted; assumption |].
    apply Forall_forall. intros [k [lo hi]] Hin.
    apply (am_find_In _ k (lo, hi) _ (am_merge_sorted _ _ _ _ _ _ cur prev Hsc Hsp)) in Hin.
    rewrite am_find_merge in Hin by assumption.
    destruct (am_find k cur) as [c |] eqn:Ec; destruct (am_find k prev) as [p |] eqn:Ep;
      simpl in Hin; try discriminate.
    + destruct (mem_list_b O k); [| discriminate].
      inversion Hin; subst p.
      exact (vm_wf_find prev k lo hi (conj Hsp Hfp) Ep).
    + destruct (mem_list_b O k); [discriminate |].
      inversion Hin; subst c.
      exact (vm_wf_find cur k lo hi (conj Hsc Hfc) Ec).
    + destruct (mem_list_b O k); [| discriminate].
      inversion Hin; subst p.
      exact (vm_wf_find prev k lo hi (conj Hsp Hfp) Ep).
  - intros B d s [Hs _] _ Hg b lo hi Hfind.
    unfold vm_filter in Hfind. rewrite am_find_filter in Hfind by exact Hs.
    destruct (am_find b d) as [[lo' hi'] |] eqn:Ed; [| discriminate].
    destruct (mem_list_b B b); [| discriminate].
    inversion Hfind; subst lo' hi'. exact (Hg b lo hi Ed).
  - intros B d1 s2 [Hs1 Hf1] _ _ Hg.
    set (s_def := fun b => match am_find b d1 with Some (lo, _) => lo | None => 0 end).
    exists (splice_store B s2 s_def). split.
    + intros b lo hi Hfind.
      destruct (in_dec Z.eq_dec b B) as [Hin | Hnot].
      * rewrite (splice_store_in Z B s2 s_def b Hin).
        apply (Hg b lo hi). unfold vm_filter. rewrite am_find_filter by exact Hs1.
        rewrite Hfind. apply mem_list_b_spec in Hin. rewrite Hin. reflexivity.
      * rewrite (splice_store_out Z B s2 s_def b Hnot).
        unfold s_def. rewrite Hfind.
        destruct (vm_wf_find d1 b lo hi (conj Hs1 Hf1) Hfind) as [_ Hle]. lia.
    + intros b Hb. apply splice_store_in. exact Hb.
  - intros B d s_in s_out _ _ _ Gin Gout b lo hi Hfind.
    destruct (in_dec Z.eq_dec b B) as [Hin | Hnot].
    + rewrite (splice_store_in Z B s_in s_out b Hin). exact (Gin b lo hi Hfind).
    + rewrite (splice_store_out Z B s_in s_out b Hnot). exact (Gout b lo hi Hfind).
  - intros B O W cur prev s_in s_prev s_out [Hsc _] [Hsp _] _ _ _ HWO _
      Gin Gpr HagO HagNW b lo hi Hfind.
    unfold vm_reuse in Hfind. rewrite am_find_merge in Hfind by assumption.
    destruct (am_find b cur) as [[lc hc] |] eqn:Ec;
      destruct (am_find b prev) as [[lp hp] |] eqn:Ep;
      simpl in Hfind; try discriminate.
    + destruct (mem_list_b O b) eqn:Eb; [| discriminate].
      inversion Hfind; subst.
      assert (HbO : mem_list O b) by (apply mem_list_b_spec; exact Eb).
      rewrite <- (HagO b HbO). apply (Gpr b lo hi).
      unfold vm_filter. rewrite am_find_filter by exact Hsp. rewrite Ep, Eb. reflexivity.
    + destruct (mem_list_b O b) eqn:Eb; [discriminate |].
      inversion Hfind; subst.
      assert (HnW : ~ W b) by (intro Hw; apply mem_list_b_false in Eb; apply Eb; exact (HWO b Hw)).
      rewrite <- (HagNW b HnW). exact (Gin b lo hi Ec).
    + destruct (mem_list_b O b) eqn:Eb; [| discriminate].
      inversion Hfind; subst.
      assert (HbO : mem_list O b) by (apply mem_list_b_spec; exact Eb).
      rewrite <- (HagO b HbO). apply (Gpr b lo hi).
      unfold vm_filter. rewrite am_find_filter by exact Hsp. rewrite Ep, Eb. reflexivity.
Qed.

(** ========================================================================= *)
(** Section 2: Concrete Relational Domain ([rel_state], Octagons-style)       *)
(** ========================================================================= *)

Record rel_pair : Type := mk_rel_pair {
  rp_x : base_id;
  rp_y : base_id;
  rp_lo : Z;
  rp_hi : Z
}.

Record rel_state : Type := mk_rel_state {
  rs_pairs : list rel_pair;
  rs_modified : list base_id
}.

Definition rp_eqb (p1 p2 : rel_pair) : bool :=
  (rp_x p1 =? rp_x p2) && (rp_y p1 =? rp_y p2) &&
  (rp_lo p1 =? rp_lo p2) && (rp_hi p1 =? rp_hi p2).

Lemma rp_eqb_eq : forall p1 p2, rp_eqb p1 p2 = true -> p1 = p2.
Proof.
  intros [x1 y1 l1 h1] [x2 y2 l2 h2] H. unfold rp_eqb in H. simpl in H.
  repeat (apply andb_true_iff in H; destruct H as [H ?]).
  apply Z.eqb_eq in H; apply Z.eqb_eq in H0; apply Z.eqb_eq in H1; apply Z.eqb_eq in H2.
  subst. reflexivity.
Qed.

Definition rp_holds (p : rel_pair) (s : store Z) : Prop :=
  rp_lo p <= s (rp_x p) - s (rp_y p) <= rp_hi p.

Definition rs_wf (st : rel_state) : Prop :=
  CvalTypes.sorted_strict (rs_modified st) /\
  Forall (fun b => 0 <= b) (rs_modified st) /\
  Forall (fun p => 0 <= rp_x p /\ 0 <= rp_y p /\ rp_lo p <= rp_hi p) (rs_pairs st) /\
  exists s0, forall p, In p (rs_pairs st) -> rp_holds p s0.

Definition rs_gamma (st : rel_state) (s : store Z) : Prop :=
  forall p, In p (rs_pairs st) -> rp_holds p s.

Fixpoint rs_relate_list (B : list base_id) (ps : list rel_pair) : list base_id :=
  match ps with
  | [] => []
  | p :: rest =>
      let acc := rs_relate_list B rest in
      if mem_list_b B (rp_x p) || mem_list_b B (rp_y p)
      then ls_add (rp_x p) (ls_add (rp_y p) acc)
      else acc
  end.

Lemma rs_relate_list_sorted : forall B ps,
  CvalTypes.sorted_strict (rs_relate_list B ps).
Proof.
  intros B ps. induction ps as [| p rest IH]; simpl; [exact I |].
  destruct (mem_list_b B (rp_x p) || mem_list_b B (rp_y p));
    [repeat apply ls_add_sorted; exact IH | exact IH].
Qed.

Lemma rs_relate_list_nonneg : forall B ps b,
  Forall (fun p => 0 <= rp_x p /\ 0 <= rp_y p /\ rp_lo p <= rp_hi p) ps ->
  In b (rs_relate_list B ps) -> 0 <= b.
Proof.
  intros B ps. induction ps as [| p rest IH]; intros b Hp Hin; simpl in *; [contradiction |].
  inversion Hp as [| ? ? [Hx [Hy _]] Hrest]; subst.
  destruct (mem_list_b B (rp_x p) || mem_list_b B (rp_y p)); [| exact (IH b Hrest Hin)].
  apply ls_add_in in Hin; [| apply ls_add_sorted; apply rs_relate_list_sorted].
  destruct Hin as [E | Hin]; [subst; exact Hx |].
  apply ls_add_in in Hin; [| apply rs_relate_list_sorted].
  destruct Hin as [E | Hin]; [subst; exact Hy | exact (IH b Hrest Hin)].
Qed.

Lemma rs_relate_list_covers : forall B ps p,
  In p ps ->
  (In (rp_x p) B \/ In (rp_y p) B) ->
  In (rp_x p) (rs_relate_list B ps) /\ In (rp_y p) (rs_relate_list B ps).
Proof.
  intros B ps. induction ps as [| q rest IH]; intros p Hin Htouch; simpl in *; [contradiction |].
  destruct Hin as [Eq | Hin].
  - subst q.
    assert (Ht : mem_list_b B (rp_x p) || mem_list_b B (rp_y p) = true).
    { apply orb_true_iff. destruct Htouch as [Hx | Hy];
        [left; apply mem_list_b_spec; exact Hx | right; apply mem_list_b_spec; exact Hy]. }
    rewrite Ht. split.
    + apply ls_add_in; [apply ls_add_sorted; apply rs_relate_list_sorted | left; reflexivity].
    + apply ls_add_in; [apply ls_add_sorted; apply rs_relate_list_sorted | right].
      apply ls_add_in; [apply rs_relate_list_sorted | left; reflexivity].
  - destruct (IH p Hin Htouch) as [Ix Iy].
    destruct (mem_list_b B (rp_x q) || mem_list_b B (rp_y q)); [| split; assumption].
    split; apply ls_add_in; try (apply ls_add_sorted; apply rs_relate_list_sorted); right;
      apply ls_add_in; try apply rs_relate_list_sorted; right; assumption.
Qed.

Definition rs_relate (B : list base_id) (st : rel_state) : base_set_lat :=
  BSLSet (rs_relate_list B (rs_pairs st)).

Definition rs_filter (B : list base_id) (st : rel_state) : rel_state :=
  mk_rel_state
    (filter (fun p => mem_list_b B (rp_x p) && mem_list_b B (rp_y p)) (rs_pairs st))
    (ls_filter (mem_list_b B) (rs_modified st)).

Definition rs_reuse (O : list base_id) (cur prev_out : rel_state) : rel_state :=
  let kept_cur :=
    filter (fun p => negb (mem_list_b O (rp_x p)) && negb (mem_list_b O (rp_y p)))
           (rs_pairs cur)
  in
  let kept_prev :=
    filter (fun p => mem_list_b O (rp_x p) && mem_list_b O (rp_y p))
           (rs_pairs prev_out)
  in
  mk_rel_state (kept_cur ++ kept_prev) (rs_modified cur).

Fixpoint list_eqb {A : Type} (eq : A -> A -> bool) (l1 l2 : list A) : bool :=
  match l1, l2 with
  | [], [] => true
  | x :: xs, y :: ys => eq x y && list_eqb eq xs ys
  | _, _ => false
  end.

Lemma list_eqb_eq : forall A (eq : A -> A -> bool),
  (forall x y, eq x y = true -> x = y) ->
  forall l1 l2, list_eqb eq l1 l2 = true -> l1 = l2.
Proof.
  intros A eq Heq l1. induction l1 as [| x xs IH]; intros [| y ys] H; simpl in *; try discriminate.
  - reflexivity.
  - apply andb_true_iff in H. destruct H as [Hxy Hrest].
    f_equal; [apply Heq; exact Hxy | apply IH; exact Hrest].
Qed.

Definition rs_eqb (s1 s2 : rel_state) : bool :=
  list_eqb rp_eqb (rs_pairs s1) (rs_pairs s2) &&
  list_eqb Z.eqb (rs_modified s1) (rs_modified s2).

Definition rs_domain : memexec_domain rel_state Z :=
  mk_memexec_domain rs_wf rs_gamma rs_relate rs_filter rs_reuse rs_eqb.

Theorem rs_memexec_contract : memexec_contract rs_domain.
Proof.
  constructor; simpl.
  - intros d s1 s2 Hext Hg p Hin. specialize (Hg p Hin).
    unfold rp_holds in *. rewrite <- !Hext. exact Hg.
  - intros [p1 m1] [p2 m2] _ _ Heq s. unfold rs_eqb in Heq. simpl in Heq.
    apply andb_true_iff in Heq. destruct Heq as [Hp Hm].
    apply list_eqb_eq in Hp; [| exact rp_eqb_eq].
    apply list_eqb_eq in Hm; [| exact (fun x y H => proj1 (Z.eqb_eq x y) H)].
    subst. tauto.
  - intros B [ps md] (_ & _ & Hp & _) _.
    apply wf_bsl_set_iff. split; [apply rs_relate_list_sorted | intros b Hb; eapply rs_relate_list_nonneg; eauto].
  - intros B [ps md] (Hsm & Hnnm & Hp & [s0 Hs0]) _.
    repeat split.
    + apply ls_filter_sorted; exact Hsm.
    + apply Forall_forall. intros b Hb. apply ls_filter_in in Hb; [| exact Hsm].
      eapply (proj1 (Forall_forall _ _) Hnnm); exact (proj2 Hb).
    + apply Forall_forall. intros p Hin. apply filter_In in Hin.
      eapply (proj1 (Forall_forall _ _) Hp); exact (proj1 Hin).
    + exists s0. intros p Hin. apply filter_In in Hin. exact (Hs0 p (proj1 Hin)).
  - intros O [cp cm] [pp pm] (Hsc & Hnnc & Hpc & [sc Hsc0]) (Hsp & Hnnp & Hpp & [sp Hsp0]) _.
    repeat split.
    + exact Hsc.
    + exact Hnnc.
    + apply Forall_app. split; apply Forall_forall; intros p Hin; apply filter_In in Hin.
      * eapply (proj1 (Forall_forall _ _) Hpc); exact (proj1 Hin).
      * eapply (proj1 (Forall_forall _ _) Hpp); exact (proj1 Hin).
    + exists (splice_store O sp sc). intros p Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      * apply filter_In in Hin. destruct Hin as [Hin HnotO].
        apply andb_true_iff in HnotO. destruct HnotO as [Hnx Hny].
        apply negb_true_iff, mem_list_b_false in Hnx.
        apply negb_true_iff, mem_list_b_false in Hny.
        unfold rp_holds.
        rewrite (splice_store_out Z O sp sc _ Hnx), (splice_store_out Z O sp sc _ Hny).
        exact (Hsc0 p Hin).
      * apply filter_In in Hin. destruct Hin as [Hin HinO].
        apply andb_true_iff in HinO. destruct HinO as [Hx Hy].
        apply mem_list_b_spec in Hx. apply mem_list_b_spec in Hy.
        unfold rp_holds.
        rewrite (splice_store_in Z O sp sc _ Hx), (splice_store_in Z O sp sc _ Hy).
        exact (Hsp0 p Hin).
  - intros B [ps md] s _ _ Hg p Hin. simpl in Hin.
    apply filter_In in Hin. exact (Hg p (proj1 Hin)).
  - intros B [ps md] s2 (_ & _ & _ & [s0 Hs0]) _ Hrel Hg.
    simpl (rs_pairs _) in Hrel.
    fold (bsl_is_included (BSLSet (rs_relate_list B ps)) (BSLSet B)) in Hrel.
    exists (splice_store B s2 s0). split.
    + intros p Hin.
      destruct (in_dec Z.eq_dec (rp_x p) B) as [Hx | Hnx];
      destruct (in_dec Z.eq_dec (rp_y p) B) as [Hy | Hny].
      * unfold rp_holds.
        rewrite (splice_store_in Z B s2 s0 _ Hx), (splice_store_in Z B s2 s0 _ Hy).
        apply Hg. simpl. apply filter_In. split; [exact Hin |].
        apply andb_true_iff. split; apply mem_list_b_spec; assumption.
      * exfalso. apply Hny.
        pose proof (rs_relate_list_covers B ps p Hin (or_introl Hx)) as [_ HyR].
        exact (proj1 (bsl_is_included_set_iff (rs_relate_list B ps) B) Hrel (rp_y p) HyR).
      * exfalso. apply Hnx.
        pose proof (rs_relate_list_covers B ps p Hin (or_intror Hy)) as [HxR _].
        exact (proj1 (bsl_is_included_set_iff (rs_relate_list B ps) B) Hrel (rp_x p) HxR).
      * unfold rp_holds.
        rewrite (splice_store_out Z B s2 s0 _ Hnx), (splice_store_out Z B s2 s0 _ Hny).
        exact (Hs0 p Hin).
    + intros b Hb. apply splice_store_in. exact Hb.
  - intros B [ps md] s_in s_out _ _ Hrel Gin Gout p Hin.
    simpl (rs_pairs _) in Hrel.
    fold (bsl_is_included (BSLSet (rs_relate_list B ps)) (BSLSet B)) in Hrel.
    destruct (in_dec Z.eq_dec (rp_x p) B) as [Hx | Hnx];
    destruct (in_dec Z.eq_dec (rp_y p) B) as [Hy | Hny].
    + unfold rp_holds.
      rewrite (splice_store_in Z B s_in s_out _ Hx), (splice_store_in Z B s_in s_out _ Hy).
      exact (Gin p Hin).
    + exfalso. apply Hny.
      pose proof (rs_relate_list_covers B ps p Hin (or_introl Hx)) as [_ HyR].
      exact (proj1 (bsl_is_included_set_iff (rs_relate_list B ps) B) Hrel (rp_y p) HyR).
    + exfalso. apply Hnx.
      pose proof (rs_relate_list_covers B ps p Hin (or_intror Hy)) as [HxR _].
      exact (proj1 (bsl_is_included_set_iff (rs_relate_list B ps) B) Hrel (rp_x p) HxR).
    + unfold rp_holds.
      rewrite (splice_store_out Z B s_in s_out _ Hnx), (splice_store_out Z B s_in s_out _ Hny).
      exact (Gout p Hin).
  - intros B O W cur prev s_in s_prev s_out _ _ _ _ _ HWO _
      Gin Gpr HagO HagNW p Hin.
    simpl in Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + apply filter_In in Hin. destruct Hin as [Hin HnotO].
      apply andb_true_iff in HnotO. destruct HnotO as [Hnx Hny].
      apply negb_true_iff, mem_list_b_false in Hnx.
      apply negb_true_iff, mem_list_b_false in Hny.
      assert (HnwX : ~ W (rp_x p)) by (intro Hw; apply Hnx; exact (HWO _ Hw)).
      assert (HnwY : ~ W (rp_y p)) by (intro Hw; apply Hny; exact (HWO _ Hw)).
      unfold rp_holds.
      rewrite <- (HagNW _ HnwX), <- (HagNW _ HnwY).
      exact (Gin p Hin).
    + apply filter_In in Hin. destruct Hin as [Hin HinO].
      apply andb_true_iff in HinO. destruct HinO as [Hx Hy].
      apply mem_list_b_spec in Hx. apply mem_list_b_spec in Hy.
      unfold rp_holds.
      rewrite <- (HagO _ Hx), <- (HagO _ Hy).
      apply Gpr. simpl. apply filter_In. split; [exact Hin |].
      apply andb_true_iff. split; apply mem_list_b_spec; assumption.
Qed.

(** Product of [vm_domain] and [rs_domain]. *)
Definition prod_state : Type := val_mem_state * rel_state.

Definition prod_vm_rs_domain : memexec_domain prod_state Z :=
  product_domain vm_domain rs_domain.

(** ========================================================================= *)
(** Section 3: Taint Domain & Live Bug Models (Fixed vs Upstream)             *)
(** ========================================================================= *)

Record taint_state : Type := mk_taint_state {
  ts_data : zone;
  ts_ctrl : zone;
  ts_tainted_call : bool;
  ts_acsl_written : list base_id
}.

Definition taint_start_recursive_fixed (r : rec_info) (st : taint_state) : taint_state :=
  let sub := rec_subst r in
  let keep := fun b => negb (mem_list_b (rec_withdrawal r) b) &&
                       negb (mem_list_b (map fst sub) b) in
  mk_taint_state
    (subst_zone sub (z_filter_base keep (ts_data st)))
    (subst_zone sub (z_filter_base keep (ts_ctrl st)))
    (ts_tainted_call st)
    (ts_acsl_written st).

Definition taint_finalize_recursive_fixed (r : rec_info) (pre post : taint_state) : taint_state :=
  let rev_sub := rec_subst (rec_revert r) in
  let restored_wd_data := z_filter_base (mem_list_b (rec_withdrawal r)) (ts_data pre) in
  let restored_wd_ctrl := z_filter_base (mem_list_b (rec_withdrawal r)) (ts_ctrl pre) in
  mk_taint_state
    (z_join (subst_zone rev_sub (ts_data post)) restored_wd_data)
    (z_join (subst_zone rev_sub (ts_ctrl post)) restored_wd_ctrl)
    (ts_tainted_call pre)
    (ts_acsl_written post).

(** Faithful model of upstream [taint_domain.ml:476-488, 544-548, 773-775]:
    ignores [recursion] and removes [leaving_vars] directly from taint zones. *)
Definition taint_finalize_recursive_upstream (leaving_vars : list base_id) (pre post : taint_state) : taint_state :=
  let rem := fun b => negb (mem_list_b leaving_vars b) in
  mk_taint_state
    (z_filter_base rem (ts_data post))
    (z_filter_base rem (ts_ctrl post))
    (ts_tainted_call pre)
    (ts_acsl_written post).

(** Faithful model of upstream [octagons.ml:1828-1830] vs fixed recursive
    [finalize_call] reverting [post.modified]. *)
Definition oct_finalize_call_upstream (pre post : rel_state) : rel_state :=
  let mod_bases := rs_modified post in
  let kept :=
    filter (fun p => negb (mem_list_b mod_bases (rp_x p)) &&
                     negb (mem_list_b mod_bases (rp_y p)))
           (rs_pairs pre)
  in
  mk_rel_state kept (ls_union (rs_modified post) (rs_modified pre)).

Definition oct_finalize_call_fixed (r_opt : option rec_info) (pre post : rel_state) : rel_state :=
  let mod_bases :=
    match r_opt with
    | None => rs_modified post
    | Some r => subst_base_list (rec_subst (rec_revert r)) (rs_modified post)
    end
  in
  let kept :=
    filter (fun p => negb (mem_list_b mod_bases (rp_x p)) &&
                     negb (mem_list_b mod_bases (rp_y p)))
           (rs_pairs pre)
  in
  mk_rel_state kept (fold_right ls_add (rs_modified pre) mod_bases).

(** Fixed vs upstream [Mem_exec] taint filtering:
    upstream filters [taint_state] solely to C [inout] bases, dropping
    bases tainted by ACSL [/*@ taint g; */] annotations. *)
Definition taint_memexec_output_bases_fixed (all_c_out : list base_id) (post : taint_state) : list base_id :=
  fold_right ls_add all_c_out (ts_acsl_written post).

Definition taint_filter (bases : list base_id) (st : taint_state) : taint_state :=
  mk_taint_state
    (z_filter_base (mem_list_b bases) (ts_data st))
    (z_filter_base (mem_list_b bases) (ts_ctrl st))
    (ts_tainted_call st)
    (ls_filter (mem_list_b bases) (ts_acsl_written st)).

Definition taint_reuse (bases : list base_id) (cur prev_out : taint_state) : taint_state :=
  let keep_out := fun b => negb (mem_list_b bases b) in
  mk_taint_state
    (z_join (z_filter_base keep_out (ts_data cur)) (ts_data prev_out))
    (z_join (z_filter_base keep_out (ts_ctrl cur)) (ts_ctrl prev_out))
    (ts_tainted_call cur)
    (ls_union (ts_acsl_written cur) (ts_acsl_written prev_out)).

(** ========================================================================= *)
(** Section 4: Non-Dependent Extraction API ([api_*])                         *)
(** ========================================================================= *)

Definition api_val_validity_empty : base_validity := BVEmpty.
Definition api_val_validity_var : base_validity := BVVariable.
Definition api_val_validity_known (lo hi : Z) : base_validity := BVKnown lo hi.

Definition api_diff_base_full_zone
  (val_fn : base_id -> base_validity)
  (bases : list base_id)
  (under_out : zone) : list base_id :=
  diff_base_full_zone val_fn bases under_out.

Definition api_expand_relations_vm (fuel : nat) (bases : list base_id) (st : val_mem_state) : base_set_lat :=
  expand_inputs_with_relations vm_domain fuel bases st.

Definition api_expand_relations_rs (fuel : nat) (bases : list base_id) (st : rel_state) : base_set_lat :=
  expand_inputs_with_relations rs_domain fuel bases st.

Definition api_expand_relations_prod (fuel : nat) (bases : list base_id) (st : prod_state) : base_set_lat :=
  expand_inputs_with_relations prod_vm_rs_domain fuel bases st.

Definition api_cache_empty : memexec_cache prod_state Z (option Z) := [].

Definition opt_z_eqb (a b : option Z) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => x =? y
  | _, _ => false
  end.

Definition api_store_call_prod
  (rm : bool)
  (val_fn : base_id -> base_validity)
  (fuel : nat)
  (kf : kf_id)
  (args : list (option Z))
  (inout : inout_summary)
  (ret_base : option base_id)
  (init_st : prod_state)
  (call_res : list (Z * prod_state))
  (call_id : Z)
  (cache : memexec_cache prod_state Z (option Z))
  : memexec_cache prod_state Z (option Z) :=
  store_computed_call prod_vm_rs_domain rm val_fn fuel kf args inout ret_base init_st call_res call_id cache.

Definition api_reuse_call_prod
  (kf : kf_id)
  (args : list (option Z))
  (cur_st : prod_state)
  (cache : memexec_cache prod_state Z (option Z))
  : option (list (Z * prod_state) * Z) :=
  reuse_previous_call prod_vm_rs_domain opt_z_eqb kf args cur_st cache.

Definition api_acc_bottom : access := acc_bottom.
Definition api_acc_is_bottom : access -> bool := acc_is_bottom.
Definition api_acc_is_included : access -> access -> bool := acc_is_included.
Definition api_acc_join : access -> access -> access := acc_join.
Definition api_acc_make : zone -> zone -> access := acc_make.
Definition api_acc_add_read : zone -> access -> access := acc_add_read.
Definition api_acc_add_write : zone -> access -> access := acc_add_write.
Definition api_acc_keep_globals : (base_id -> bool) -> access -> access := acc_keep_globals_only.
Definition api_stmt_access : imp_stmt -> access := stmt_access.

Definition api_use_spec : bool -> bool -> bool -> Z -> Z -> bool := use_spec_instead_of_def.
Definition api_analysis_target : option Z -> bool -> bool -> bool -> Z -> Z -> analysis_target :=
  analysis_target_dispatch.
Definition api_merge_status : analysis_status -> analysis_status -> analysis_status := merge_status.

Definition api_rec_make : Z -> list (base_id * base_id * bool) -> option rec_info := rec_make.
Definition api_rec_revert : rec_info -> rec_info := rec_revert.
Definition api_rec_start_mem : rec_info -> store rval -> store rval := start_recursive_mem.
Definition api_rec_finalize_mem : rec_info -> store rval -> store rval -> store rval := finalize_recursive_mem.
Definition api_rec_finalize_oct_fixed : option rec_info -> rel_state -> rel_state -> rel_state :=
  oct_finalize_call_fixed.
Definition api_rec_finalize_oct_upstream : rel_state -> rel_state -> rel_state :=
  oct_finalize_call_upstream.
Definition api_rec_start_taint_fixed : rec_info -> taint_state -> taint_state :=
  taint_start_recursive_fixed.
Definition api_rec_finalize_taint_fixed : rec_info -> taint_state -> taint_state -> taint_state :=
  taint_finalize_recursive_fixed.
Definition api_rec_finalize_taint_upstream : list base_id -> taint_state -> taint_state -> taint_state :=
  taint_finalize_recursive_upstream.
Definition api_taint_memexec_store_fixed
  (all_c_out : list base_id) (post : taint_state) : taint_state :=
  taint_filter (taint_memexec_output_bases_fixed all_c_out post) post.
Definition api_taint_memexec_store_upstream
  (all_c_out : list base_id) (post : taint_state) : taint_state :=
  taint_filter all_c_out post.
Definition api_taint_memexec_reuse : list base_id -> taint_state -> taint_state -> taint_state :=
  taint_reuse.

(** Number of exported API values in [MemExecApi] (excluding [memexec_exported_ops]). *)
Definition memexec_exported_ops : Z := 34.

(** ========================================================================= *)
(** Section 5: API Soundness Theorems                                         *)
(** ========================================================================= *)

Theorem api_diff_base_full_zone_sound : forall val_fn bases under_out b,
  CvalTypes.sorted_strict bases ->
  In b (api_diff_base_full_zone val_fn bases under_out) ->
  In b bases.
Proof.
  intros. eapply diff_base_full_zone_subset; eauto.
Qed.

Theorem api_expand_relations_prod_closed : forall fuel bases st B',
  prod_wf vm_domain rs_domain st ->
  (forall p, prod_wf vm_domain rs_domain p -> exists s0, prod_gamma vm_domain rs_domain p s0) ->
  CvalTypes.sorted_strict bases ->
  (forall b, In b bases -> 0 <= b) ->
  api_expand_relations_prod fuel bases st = BSLSet B' ->
  CvalTypes.sorted_strict B' /\
  bsl_is_included (md_relate prod_vm_rs_domain B' st) (BSLSet B') = true.
Proof.
  intros fuel bases st B' Wst Hne Hs Hnn Heq.
  destruct (expand_inputs_sound_closed prod_state Z prod_vm_rs_domain
              (product_memexec_contract_preserved _ _ _ vm_domain rs_domain
                 vm_memexec_contract rs_memexec_contract Hne)
              fuel bases st B' Wst Hs Hnn Heq) as (H1 & _ & _ & H4).
  split; assumption.
Qed.

Theorem api_reuse_call_prod_sound : forall cache kf args cur_st outs cid s_in s_out sem,
  (forall p, prod_wf vm_domain rs_domain p -> exists s0, prod_gamma vm_domain rs_domain p s0) ->
  cache_sound prod_vm_rs_domain sem cache ->
  prod_wf vm_domain rs_domain cur_st ->
  api_reuse_call_prod kf args cur_st cache = Some (outs, cid) ->
  prod_gamma vm_domain rs_domain cur_st s_in ->
  sem kf args s_in s_out ->
  exists k d_out, In (k, d_out) outs /\ prod_gamma vm_domain rs_domain d_out s_out.
Proof.
  intros cache kf args cur_st outs cid s_in s_out sem Hne Hcache Wcur Hreuse Gin Hsem.
  eapply memexec_cache_replay_sound with (dom := prod_vm_rs_domain) (aeqb := opt_z_eqb);
    try eassumption.
  - exact (product_memexec_contract_preserved _ _ _ vm_domain rs_domain
             vm_memexec_contract rs_memexec_contract Hne).
  - intros [a |] [b |] H; simpl in H; [apply Z.eqb_eq in H; subst | discriminate | discriminate |]; reflexivity.
Qed.

Theorem api_acc_join_sound : forall a1 a2,
  acc_wf a1 -> acc_wf a2 -> acc_wf (api_acc_join a1 a2).
Proof. exact acc_wf_join. Qed.

Theorem api_stmt_access_sound : forall s R W,
  stmt_nonneg s -> exec_rw s R W -> acc_covers (api_stmt_access s) R W.
Proof. exact stmt_access_overapprox_sound. Qed.

Theorem api_rec_finalize_mem_sound : forall r x copy_x w pre post v,
  wf_bijection (rec_subst r) ->
  In (x, copy_x) (rec_subst r) ->
  ~ In x (rec_withdrawal r) ->
  In w (rec_withdrawal r) ->
  post copy_x = v ->
  api_rec_finalize_mem r pre post x = subst_rval (rec_subst (rec_revert r)) v /\
  api_rec_finalize_mem r pre post w = pre w.
Proof. exact recursion_frame_push_pop_pointer_alias_sound. Qed.

Theorem api_rec_finalize_oct_fixed_kills_reverted : forall r x copy_x pre post s_post,
  wf_bijection (rec_subst r) ->
  In (x, copy_x) (rec_subst r) ->
  In copy_x (rs_modified post) ->
  rs_gamma (api_rec_finalize_oct_fixed (Some r) pre post) s_post ->
  forall p, In p (rs_pairs (api_rec_finalize_oct_fixed (Some r) pre post)) ->
    rp_x p <> x /\ rp_y p <> x.
Proof.
  intros r x copy_x pre post s_post Hbij Hin Hmod _ p Hp.
  unfold api_rec_finalize_oct_fixed, oct_finalize_call_fixed in Hp. simpl in Hp.
  apply filter_In in Hp. destruct Hp as [_ Hkeep].
  apply andb_true_iff in Hkeep. destruct Hkeep as [Hx Hy].
  apply negb_true_iff, mem_list_b_false in Hx.
  apply negb_true_iff, mem_list_b_false in Hy.
  assert (Hx_in : In x (subst_base_list (rec_subst (rec_revert r)) (rs_modified post))).
  { unfold subst_base_list. apply in_map_iff. exists copy_x. split; [| exact Hmod].
    destruct r as [d sub wd]. simpl in *.
    destruct Hbij as [_ [Hnd2 _]].
    apply subst_base_in.
    - rewrite map_fst_swap. exact Hnd2.
    - apply in_map_iff. exists (x, copy_x). split; [reflexivity | exact Hin]. }
  split; intro E; subst; [apply Hx | apply Hy]; exact Hx_in.
Qed.

Lemma fold_ls_add_sorted : forall l acc,
  CvalTypes.sorted_strict acc ->
  CvalTypes.sorted_strict (fold_right ls_add acc l).
Proof.
  induction l as [| a r IH]; intros acc Hacc; simpl; [exact Hacc |].
  apply ls_add_sorted. apply IH. exact Hacc.
Qed.

Lemma fold_ls_add_in : forall l acc b,
  CvalTypes.sorted_strict acc ->
  (In b (fold_right ls_add acc l) <-> In b l \/ In b acc).
Proof.
  induction l as [| a r IH]; intros acc b Hacc; simpl.
  - tauto.
  - rewrite ls_add_in by (apply fold_ls_add_sorted; exact Hacc).
    rewrite IH by exact Hacc.
    split; [intros [H | [H | H]]; subst; auto | intros [[H | H] | H]; subst; auto].
Qed.

Theorem api_taint_memexec_store_fixed_keeps_acsl : forall all_c_out post b p,
  CvalTypes.sorted_strict all_c_out ->
  wf_zone (ts_data post) ->
  In b (ts_acsl_written post) ->
  gamma_zone (ts_data post) b p ->
  gamma_zone (ts_data (api_taint_memexec_store_fixed all_c_out post)) b p.
Proof.
  intros all_c_out post b p Hsort Hwf Hin Hg.
  unfold api_taint_memexec_store_fixed, taint_filter, taint_memexec_output_bases_fixed. simpl.
  apply z_filter_base_sound; [exact Hwf | | exact Hg].
  apply mem_list_b_spec.
  apply fold_ls_add_in; [exact Hsort | left; exact Hin].
Qed.

Lemma subst_base_nonneg : forall sub b,
  Forall (fun ab => 0 <= fst ab /\ 0 <= snd ab) sub ->
  0 <= b -> 0 <= subst_base sub b.
Proof.
  induction sub as [| [a c] rest IH]; intros b Hnn Hb; simpl in *; [exact Hb |].
  inversion Hnn as [| ? ? [_ Hc] Hrest]; subst.
  destruct (a =? b); [exact Hc | exact (IH b Hrest Hb)].
Qed.

Lemma subst_zone_wf : forall sub z,
  Forall (fun ab => 0 <= fst ab /\ 0 <= snd ab) sub ->
  wf_zone z ->
  wf_zone (subst_zone sub z).
Proof.
  intros sub [[| l] o | m] Hnn Hz; simpl; [exact I | |].
  - apply wf_bs_fin_iff in Hz. destruct Hz as [Hs Hp].
    apply wf_bs_fin_iff. split; [apply fold_ls_add_sorted; exact I |].
    intros b Hb. apply fold_ls_add_in in Hb; [| exact I].
    destruct Hb as [Hb | []]. unfold subst_base_list in Hb.
    apply in_map_iff in Hb. destruct Hb as [x [Ex Hx]]. subst b.
    apply subst_base_nonneg; [exact Hnn | exact (Hp x Hx)].
  - destruct Hz as [Hs Hf].
    induction m as [| [b itv] r IH]; cbn [fold_right]; [apply z_bottom_wf |].
    inversion Hf as [| ? ? (Hb & Hitv & Hnb) Hr]; subst.
    apply z_join_wf.
    + apply z_inject_wf; [apply subst_base_nonneg; assumption | exact Hitv].
    + apply IH; [exact (proj2 (proj1 (sorted_keys_cons_iff _ b itv r) Hs)) | exact Hr].
Qed.

Theorem api_rec_finalize_taint_fixed_preserves_caller_taint :
  forall r x pre post p,
    Forall (fun ab => 0 <= fst ab /\ 0 <= snd ab) (rec_subst r) ->
    wf_zone (ts_data pre) ->
    wf_zone (ts_data post) ->
    In x (rec_withdrawal r) ->
    gamma_zone (ts_data pre) x p ->
    gamma_zone (ts_data (api_rec_finalize_taint_fixed r pre post)) x p.
Proof.
  intros r x pre post p Hnn Wpre Wpost Hin Hg.
  unfold api_rec_finalize_taint_fixed, taint_finalize_recursive_fixed. simpl.
  apply z_join_sound.
  - apply subst_zone_wf; [| exact Wpost].
    destruct r as [d sub wd]. simpl in *.
    apply Forall_map. eapply Forall_impl; [| exact Hnn].
    intros [a b] [Ha Hb]. simpl. split; assumption.
  - apply z_filter_base_wf; exact Wpre.
  - right. apply z_filter_base_sound; [exact Wpre | apply mem_list_b_spec; exact Hin | exact Hg].
Qed.
