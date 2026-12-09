(** * OffsmDomain: verified model of Frama-C Eva [Offsm_domain] on [HptmapVerified].

    Models [domains/offsm_domain.ml] ([name = "bitwise"]), instantiated as
    [Lmap.Make_LOffset (V_Offsetmap.M) (V_Or_Uninitialized)] with
    [default_contents = Lmap.Top V_Or_Uninitialized.top].

    Backed by [HptmapVerified] canonical big-endian Patricia trees
    ([ptree offsetmap]) with parametric O(1) subtree-sharing callbacks
    ([fast_eq], [val_fast_eq]) and pure node-interning hooks ([intern]).
    Unbound bases default to [Top vou_top], so:
    - [bw_join_hc] and [bw_widen_hc] use O(1) absorbing one-sided branches
      and drop all-top offsetmaps to keep states sparse;
    - [bw_is_included_hc] skips left-only subtrees and [Empty] right states
      in O(1);
    - [bw_narrow_hc] preserves one-sided subtrees in O(1);
    - [bw_kill_hc] leaves unbound bases untouched in O(log N) with zero
      allocation and removes bases that become all-top.

    Fixes two confirmed upstream defects:
    - Issue #40 ([bug_offsm_domain_store_top_size_crash]): [bw_store]
      guards [loc_size dst = STop] by topifying the affected bases via
      [bw_kill] instead of calling [Int_Base.project] and crashing with
      [Error_Top].
    - Issue #17 ([bug_offsm_domain_store_size0_garbled_dst]): [bw_store]
      returns the unchanged state when [size <= 0], avoiding garbled-dst
      corruption on empty writes. *)

From Stdlib Require Import ZArith List Bool Lia.
From HptmapVerified Require Import HptKeyBits HptTree HptTreeOps HptCombine HptPredicates HptSet.
From OffsetmapVerified Require Import BitVal IntIntervals TrOffset VOrUninit
  OffsetmapSpec OffsetmapLattice OffsetmapRead OffsetmapWrite OffsetmapSlice.
From CvalueVerified Require CvalTypes.
From ModelVerified Require Import ModelTypes LmapModel.
From BitwiseOffsmVerified Require Import BitwiseTypes OffsmValue.

Import ListNotations.
Open Scope Z_scope.

(** ========================================================================= *)
(** Section 1: Patricia-backed State and [default_contents = Top vou_top]     *)
(** ========================================================================= *)

Inductive bw_state : Type :=
| BWBottom : bw_state
| BWTop : bw_state
| BWMap : ptree offsetmap -> bw_state.

Definition bw_default_offsetmap (bi : base_info) : or_bottom offsetmap :=
  match size_from_validity (bi_validity bi) with
  | Bottom => Bottom
  | Value size => Value (om_create_isotropic size vou_top)
  end.

Definition bw_find_or_default (env : model_env) (b : base_id)
  (m : ptree offsetmap) : or_bottom offsetmap :=
  match pt_find b m with
  | Some om => Value om
  | None => bw_default_offsetmap (env b)
  end.

Definition wf_bw_map (env : model_env) (m : ptree offsetmap) : Prop :=
  wf_ptree m /\ forall b om, pt_find b m = Some om -> wf_binding env b om.

Definition wf_bw_state (env : model_env) (st : bw_state) : Prop :=
  match st with
  | BWBottom => Logic.True
  | BWTop => Logic.True
  | BWMap m => wf_bw_map env m
  end.

Definition gamma_bw_state (env : model_env) (le : bool) (st : bw_state) (cs : cstate) : Prop :=
  match st with
  | BWBottom => Logic.False
  | BWTop => Logic.True
  | BWMap m =>
      forall b, 0 <= b ->
        gamma_base le (env b) (bw_find_or_default env b m) (cs_live cs b) (cs_mem cs b)
  end.

Definition cs_static_live (env : model_env) (cs : cstate) : Prop :=
  forall b, 0 <= b -> bi_validity (env b) <> VInvalid ->
    bi_kind (env b) <> BKAllocated -> cs_live cs b = true.

Definition vou_is_top (v : v_or_uninit) : bool :=
  match vou_val v with
  | VTop => negb (v_init (vou_flags v)) && v_esc (vou_flags v)
  | _ => false
  end.

Definition om_is_all_top (om : offsetmap) : bool :=
  forallb (fun sl => vou_is_top (sl_val sl)) om.

Fixpoint pt_for_all {V : Type} (p : Z -> V -> bool) (t : ptree V) : bool :=
  match t with
  | Empty => true
  | Leaf k v => p k v
  | Branch _ _ l r => pt_for_all p l && pt_for_all p r
  end.

Lemma pt_for_all_iff : forall {V : Type} (p : Z -> V -> bool) (t : ptree V),
  wf_ptree t ->
  pt_for_all p t = true <-> forall k v, pt_find k t = Some v -> p k v = true.
Proof.
  intros V p t Hwf. destruct Hwf as [| t Hne].
  - simpl. split; [intros _ k v H; discriminate | intro; reflexivity].
  - induction Hne.
    + simpl. split.
      * intros Hp k0 v0 Hf. unfold pt_find in Hf. simpl in Hf.
        destruct (Z.eqb k0 k) eqn:Ek; [| discriminate].
        apply Z.eqb_eq in Ek. inversion Hf; subst. exact Hp.
      * intro Hall. apply (Hall k v). unfold pt_find. simpl. rewrite Z.eqb_refl. reflexivity.
    + simpl. rewrite andb_true_iff, IHHne1, IHHne2. split.
      * intros [Hl Hr] k0 v0 Hf. unfold pt_find in Hf. simpl in Hf.
        destruct (Z.testbit (encode_key k0) b); [apply Hr | apply Hl]; exact Hf.
      * intro Hall.
        assert (Hbr : wf_ne (Branch p0 b l r)) by (constructor; assumption).
        split; intros k0 v0 Hf.
        -- pose proof (wf_ne_find_l p0 b l r Hbr k0 v0 Hf) as [_ Hbit].
           apply (Hall k0 v0). unfold pt_find. simpl. rewrite Hbit. exact Hf.
        -- pose proof (wf_ne_find_r p0 b l r Hbr k0 v0 Hf) as [_ Hbit].
           apply (Hall k0 v0). unfold pt_find. simpl. rewrite Hbit. exact Hf.
Qed.

Lemma bw_default_offsetmap_wf : forall bi om,
  bw_default_offsetmap bi = Value om ->
  wf_offsetmap om /\ size_from_validity (bi_validity bi) = Value (om_size om).
Proof.
  intros bi om H. unfold bw_default_offsetmap in H.
  destruct (size_from_validity (bi_validity bi)) as [| size] eqn:Hsz; [discriminate |].
  inversion H; subst om. split.
  - apply om_create_isotropic_wf. exact vou_top_wf.
  - f_equal. unfold om_create_isotropic, om_size.
    destruct (Z.leb_spec size 0) as [Hle | Hgt].
    + simpl. pose proof (size_from_validity_nonneg _ _ Hsz). lia.
    + simpl. lia.
Qed.

Lemma bw_default_offsetmap_sound : forall le bi om M,
  bw_default_offsetmap bi = Value om ->
  gamma_offsetmap le om M.
Proof.
  intros le bi om M H. unfold bw_default_offsetmap in H.
  destruct (size_from_validity (bi_validity bi)) as [| size] eqn:Hsz; [discriminate |].
  inversion H; subst om.
  destruct (Z.leb_spec size 0) as [Hle | Hgt].
  - unfold om_create_isotropic.
    replace (size <=? 0) with true by (symmetry; apply Z.leb_le; exact Hle).
    apply om_empty_sound.
  - apply om_create_isotropic_sound; [exact vou_top_wf | exact Hgt |].
    intros p _. apply gamma_bit_top.
Qed.

Lemma bw_default_offsetmap_nonbottom : forall bi,
  wf_validity (bi_validity bi) -> bi_validity bi <> VInvalid ->
  exists om, bw_default_offsetmap bi = Value om.
Proof.
  intros bi Hwf Hnv. unfold bw_default_offsetmap.
  destruct (bi_validity bi) as [| | lo hi | lo kh mh | wk ma mxa]; simpl in *;
    [contradiction | eexists; reflexivity | ..].
  - destruct (0 <=? hi + 1) eqn:E; [eexists; reflexivity | apply Z.leb_gt in E; lia].
  - destruct (0 <=? mh + 1) eqn:E; [eexists; reflexivity | apply Z.leb_gt in E; lia].
  - destruct (0 <=? mxa + 1) eqn:E; [eexists; reflexivity | apply Z.leb_gt in E; lia].
Qed.

Lemma bw_gamma_base_default : forall le bi live M,
  wf_validity (bi_validity bi) ->
  (bi_validity bi <> VInvalid -> bi_kind bi <> BKAllocated -> live = true) ->
  gamma_base le bi (bw_default_offsetmap bi) live M.
Proof.
  intros le bi live M Hwv Hlive. unfold gamma_base.
  destruct (bw_default_offsetmap bi) as [| om] eqn:Ed.
  - assert (Hinv : bi_validity bi = VInvalid).
    { destruct (bi_validity bi) eqn:Hv; try reflexivity;
        exfalso; destruct (bw_default_offsetmap_nonbottom bi ltac:(rewrite Hv; exact Hwv) ltac:(rewrite Hv; discriminate)) as [? Hx]; congruence. }
    rewrite Hinv. exact Logic.I.
  - destruct (bi_validity bi) eqn:Hval; try exact Logic.I;
      (split;
       [ intros Hk; apply Hlive; [try rewrite Hval; discriminate | exact Hk]
       | intros _; exists om; split; [reflexivity | eapply bw_default_offsetmap_sound; exact Ed] ]).
Qed.

Lemma bw_gamma_base_of_default_val : forall le bi x live M d,
  bw_default_offsetmap bi = Value d ->
  gamma_base le bi x live M ->
  gamma_base le bi (bw_default_offsetmap bi) live M.
Proof.
  intros le bi x live M d Ed Hg.
  unfold gamma_base in Hg |- *.
  destruct (bi_validity bi) eqn:Hv; try exact Logic.I;
    (destruct Hg as [Hkl _];
     split; [exact Hkl | intros _; exists d; split; [exact Ed | eapply bw_default_offsetmap_sound; exact Ed]]).
Qed.

Lemma bw_fod_wf : forall env m b om,
  wf_bw_map env m -> bw_find_or_default env b m = Value om ->
  wf_offsetmap om /\ size_from_validity (bi_validity (env b)) = Value (om_size om).
Proof.
  unfold bw_find_or_default. intros env m b om [_ Hbind] H.
  destruct (pt_find b m) as [o |] eqn:E.
  - inversion H; subst. destruct (Hbind b om E) as (_ & H1 & H2). auto.
  - apply bw_default_offsetmap_wf. exact H.
Qed.

Lemma bw_live_lookup : forall env le m cs b,
  gamma_bw_state env le (BWMap m) cs ->
  0 <= b -> cs_live cs b = true -> bi_validity (env b) <> VInvalid ->
  exists om, bw_find_or_default env b m = Value om /\ gamma_offsetmap le om (cs_mem cs b).
Proof.
  intros env le m cs b Hg Hb Hl Hv. specialize (Hg b Hb).
  unfold gamma_base in Hg.
  destruct (bi_validity (env b)); [contradiction | | | |];
    destruct Hg as [_ H]; apply H; exact Hl.
Qed.

(** ========================================================================= *)
(** Section 2: Lattice operations ([bottom], [top], [empty], [join], etc.)    *)
(** ========================================================================= *)

Definition bw_bottom : bw_state := BWBottom.
Definition bw_top : bw_state := BWTop.
Definition bw_empty : bw_state := BWMap pt_empty.

Theorem bw_bottom_wf : forall env, wf_bw_state env bw_bottom.
Proof. intros env. exact Logic.I. Qed.

Theorem bw_top_wf : forall env, wf_bw_state env bw_top.
Proof. intros env. exact Logic.I. Qed.

Theorem bw_empty_wf : forall env, wf_bw_state env bw_empty.
Proof.
  intros env. split; [exact wf_pt_empty | intros b om H; discriminate].
Qed.

Theorem bw_bottom_sound : forall env le cs, ~ gamma_bw_state env le bw_bottom cs.
Proof. intros env le cs H. exact H. Qed.

Theorem bw_top_sound : forall env le cs, gamma_bw_state env le bw_top cs.
Proof. intros. exact Logic.I. Qed.

Theorem bw_empty_sound : forall env le cs,
  wf_env env -> cs_static_live env cs -> gamma_bw_state env le bw_empty cs.
Proof.
  intros env le cs He Hlive b Hb. simpl. unfold bw_find_or_default. simpl.
  apply bw_gamma_base_default; [exact (wf_env_validity env b He Hb) | apply Hlive; exact Hb].
Qed.

(** Sparse Patricia join/widen combinator:
    - [fast_eq m1 m2 = true] short-circuits to [m1] in O(1);
    - one-sided bases (present in only one map) are dropped in O(1) via
      [Empty] absorbing actions, since missing keys denote [Top vou_top];
    - shared bases short-circuit on [val_fast_eq o1 o2 = true] and drop
      results where [om_is_all_top (f o1 o2) = true]. *)
Definition bw_combine_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (fast_eq : ptree offsetmap -> ptree offsetmap -> bool)
    (val_fast_eq : offsetmap -> offsetmap -> bool)
    (f : offsetmap -> offsetmap -> offsetmap)
    (m1 m2 : ptree offsetmap) : ptree offsetmap :=
  pt_generic_merge_hc intern
    (fun a b => if fast_eq a b then Some a else None)
    (fun _ => Empty)
    (fun _ => Empty)
    (fun _ o1 o2 =>
       if val_fast_eq o1 o2 then Some o1
       else
         let o' := f o1 o2 in
         if om_is_all_top o' then None else Some o')
    m1 m2.

Lemma mk_branch_hc_empty_r : forall {V : Type} (intern : ptree V -> ptree V) p b (t : ptree V),
  mk_branch_hc intern p b t Empty = t.
Proof. intros V intern p b [| |]; reflexivity. Qed.

Lemma bw_combine_hc_spec : forall intern fast_eq val_fast_eq f m1 m2,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_ptree m1 -> wf_ptree m2 ->
  wf_ptree (bw_combine_hc intern fast_eq val_fast_eq f m1 m2) /\
  forall k,
    match pt_find k m1, pt_find k m2 with
    | Some o1, Some o2 =>
        pt_find k (bw_combine_hc intern fast_eq val_fast_eq f m1 m2) = None \/
        (o1 = o2 /\ pt_find k (bw_combine_hc intern fast_eq val_fast_eq f m1 m2) = Some o1) \/
        pt_find k (bw_combine_hc intern fast_eq val_fast_eq f m1 m2) = Some (f o1 o2)
    | _, _ =>
        pt_find k (bw_combine_hc intern fast_eq val_fast_eq f m1 m2) = None
    end.
Proof.
  intros intern fast_eq val_fast_eq f m1 m2 Hintern Hfeq Hvfeq H1 H2.
  unfold bw_combine_hc.
  set (dec := fun (_ : Z) o1 o2 =>
         if val_fast_eq o1 o2 then Some o1
         else let o' := f o1 o2 in if om_is_all_top o' then None else Some o').
  revert m2 H2. induction m1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1]; intros m2 H2.
  - assert (Hunf : pt_generic_merge_hc intern
                     (fun a b => if fast_eq a b then Some a else None)
                     (fun _ => Empty) (fun _ => Empty) dec Empty m2 =
                   if fast_eq Empty m2 then Empty else Empty)
      by (destruct m2; simpl; destruct (fast_eq Empty _); reflexivity).
    rewrite Hunf. destruct (fast_eq Empty m2); split; try constructor; intro k; reflexivity.
  - induction m2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
    + simpl. destruct (fast_eq (Leaf k1 v1) Empty) eqn:E.
      * split; [exact H1 |]. intro k. rewrite (Hfeq _ _ E k). reflexivity.
      * split; [constructor |]. intro k. destruct (pt_find k (Leaf k1 v1)); reflexivity.
    + simpl. destruct (fast_eq (Leaf k1 v1) (Leaf k2 v2)) eqn:E.
      * split; [exact H1 |]. intro k. rewrite <- (Hfeq _ _ E k).
        destruct (pt_find k (Leaf k1 v1)); [right; left; auto | reflexivity].
      * destruct (Z.eqb k1 k2) eqn:Hk.
        -- apply Z.eqb_eq in Hk. subst k2.
           unfold dec. destruct (val_fast_eq v1 v2) eqn:Ev.
           ++ apply Hvfeq in Ev. subst v2. rewrite Hintern.
              split; [apply wf_some; constructor |].
              intro k. unfold pt_find. simpl.
              destruct (Z.eqb k k1); [right; left; auto | reflexivity].
           ++ destruct (om_is_all_top (f v1 v2)) eqn:Et.
              ** split; [constructor |].
                 intro k. unfold pt_find. simpl.
                 destruct (Z.eqb k k1); [left; reflexivity | reflexivity].
              ** rewrite Hintern. split; [apply wf_some; constructor |].
                 intro k. unfold pt_find. simpl.
                 destruct (Z.eqb k k1); [right; right; reflexivity | reflexivity].
        -- apply Z.eqb_neq in Hk. simpl. split; [constructor |].
           intro k. unfold pt_find. simpl.
           destruct (Z.eqb k k1) eqn:E1; destruct (Z.eqb k k2) eqn:E2;
             try reflexivity.
           apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. congruence.
    + inversion H2 as [| ? Hne2]; subst.
      inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
      simpl. destruct (fast_eq (Leaf k1 v1) (Branch p2 b2 l2 r2)) eqn:E.
      * split; [exact H1 |]. intro k. rewrite <- (Hfeq _ _ E k).
        destruct (pt_find k (Leaf k1 v1)); [right; left; auto | reflexivity].
      * destruct (match_prefix (encode_key k1) p2 b2) eqn:Hmp.
        -- destruct (Z.testbit (encode_key k1) b2) eqn:Hbit1.
           ++ destruct (IHr2 (wf_some r2 Hwfr2)) as [Hwfr_m Hfr_m].
              split; [exact Hwfr_m |].
              intro k. unfold pt_find. simpl.
              destruct (Z.testbit (encode_key k) b2) eqn:Ek; [apply Hfr_m |].
              destruct (Z.eqb k k1) eqn:E1.
              ** apply Z.eqb_eq in E1. subst k. congruence.
              ** destruct (pt_find_aux k (encode_key k) l2);
                   [|]; specialize (Hfr_m k); unfold pt_find in Hfr_m; simpl in Hfr_m;
                   rewrite E1 in Hfr_m; exact Hfr_m.
           ++ destruct (IHl2 (wf_some l2 Hwfl2)) as [Hwfl_m Hfl_m].
              rewrite mk_branch_hc_empty_r.
              split; [exact Hwfl_m |].
              intro k. unfold pt_find. simpl.
              destruct (Z.testbit (encode_key k) b2) eqn:Ek; [| apply Hfl_m].
              destruct (Z.eqb k k1) eqn:E1.
              ** apply Z.eqb_eq in E1. subst k. congruence.
              ** destruct (pt_find_aux k (encode_key k) r2);
                   specialize (Hfl_m k); unfold pt_find in Hfl_m; simpl in Hfl_m;
                   rewrite E1 in Hfl_m; exact Hfl_m.
        -- simpl. split; [constructor |].
           intro k. destruct (pt_find k (Leaf k1 v1)) as [v|] eqn:E1;
             destruct (pt_find k (Branch p2 b2 l2 r2)) as [v'|] eqn:E2;
             try reflexivity.
           unfold pt_find in E1. simpl in E1. destruct (Z.eqb k k1) eqn:Ek; [| discriminate].
           apply Z.eqb_eq in Ek. subst k.
           pose proof (wf_ne_find_outside_branch p2 b2 l2 r2 Hne2 k1 Hmp). congruence.
  - inversion H1 as [| ? Hne1]; subst.
    inversion Hne1 as [| ? ? ? ? Hb1 Hp1 Hmp1 Hwfl1 Hwfr1 Hbl1 Hbr1 Hpl1 Hpr1 Htl1 Htr1]; subst.
    induction m2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
    + simpl. destruct (fast_eq (Branch p1 b1 l1 r1) Empty) eqn:E.
      * split; [exact H1 |]. intro k. rewrite (Hfeq _ _ E k). reflexivity.
      * split; [constructor |]. intro k. destruct (pt_find k (Branch p1 b1 l1 r1)); reflexivity.
    + simpl. destruct (fast_eq (Branch p1 b1 l1 r1) (Leaf k2 v2)) eqn:E.
      * split; [exact H1 |]. intro k. rewrite <- (Hfeq _ _ E k).
        destruct (pt_find k (Branch p1 b1 l1 r1)); [right; left; auto | reflexivity].
      * destruct (match_prefix (encode_key k2) p1 b1) eqn:Hmp.
        -- destruct (Z.testbit (encode_key k2) b1) eqn:Hbit2.
           ++ destruct (IHr1 (wf_some r1 Hwfr1) (Leaf k2 v2) H2) as [Hwfr_m Hfr_m].
              split; [exact Hwfr_m |].
              intro k. unfold pt_find. simpl.
              destruct (Z.testbit (encode_key k) b1) eqn:Ek; [apply Hfr_m |].
              destruct (Z.eqb k k2) eqn:E2.
              ** apply Z.eqb_eq in E2. subst k. congruence.
              ** destruct (pt_find_aux k (encode_key k) l1);
                   specialize (Hfr_m k); unfold pt_find in Hfr_m; simpl in Hfr_m;
                   rewrite E2 in Hfr_m; destruct (pt_find_aux k (encode_key k) r1); exact Hfr_m.
           ++ destruct (IHl1 (wf_some l1 Hwfl1) (Leaf k2 v2) H2) as [Hwfl_m Hfl_m].
              rewrite mk_branch_hc_empty_r.
              split; [exact Hwfl_m |].
              intro k. unfold pt_find. simpl.
              destruct (Z.testbit (encode_key k) b1) eqn:Ek; [| apply Hfl_m].
              destruct (Z.eqb k k2) eqn:E2.
              ** apply Z.eqb_eq in E2. subst k. congruence.
              ** destruct (pt_find_aux k (encode_key k) r1);
                   specialize (Hfl_m k); unfold pt_find in Hfl_m; simpl in Hfl_m;
                   rewrite E2 in Hfl_m; destruct (pt_find_aux k (encode_key k) l1); exact Hfl_m.
        -- simpl. split; [constructor |].
           intro k. destruct (pt_find k (Branch p1 b1 l1 r1)) as [v|] eqn:E1;
             destruct (pt_find k (Leaf k2 v2)) as [v'|] eqn:E2; try reflexivity.
           unfold pt_find in E2. simpl in E2. destruct (Z.eqb k k2) eqn:Ek; [| discriminate].
           apply Z.eqb_eq in Ek. subst k.
           pose proof (wf_ne_find_outside_branch p1 b1 l1 r1 Hne1 k2 Hmp). congruence.
    + inversion H2 as [| ? Hne2]; subst.
      inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
      simpl. destruct (fast_eq (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)) eqn:E.
      * split; [exact H1 |]. intro k. rewrite <- (Hfeq _ _ E k).
        destruct (pt_find k (Branch p1 b1 l1 r1)); [right; left; auto | reflexivity].
      * destruct (Z.eqb b1 b2 && Z.eqb p1 p2) eqn:Hsame.
        -- apply andb_true_iff in Hsame. destruct Hsame as [Hb_eq Hp_eq].
           apply Z.eqb_eq in Hb_eq. apply Z.eqb_eq in Hp_eq. subst b2 p2.
           destruct (IHl1 (wf_some l1 Hwfl1) l2 (wf_some l2 Hwfl2)) as [Hwfl_m Hfl_m].
           destruct (IHr1 (wf_some r1 Hwfr1) r2 (wf_some r2 Hwfr2)) as [Hwfr_m Hfr_m].
           assert (Hkl : forall k v, pt_find k (pt_generic_merge_hc intern
                           (fun a b => if fast_eq a b then Some a else None)
                           (fun _ => Empty) (fun _ => Empty) dec l1 l2) = Some v ->
                         match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = false).
           { intros k v Hf. specialize (Hfl_m k).
             destruct (pt_find k l1) as [a|] eqn:Ha; destruct (pt_find k l2) as [b|] eqn:Hb;
               try congruence.
             eapply wf_ne_find_l; [exact Hne1 | exact Ha]. }
           assert (Hkr : forall k v, pt_find k (pt_generic_merge_hc intern
                           (fun a b => if fast_eq a b then Some a else None)
                           (fun _ => Empty) (fun _ => Empty) dec r1 r2) = Some v ->
                         match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = true).
           { intros k v Hf. specialize (Hfr_m k).
             destruct (pt_find k r1) as [a|] eqn:Ha; destruct (pt_find k r2) as [b|] eqn:Hb;
               try congruence.
             eapply wf_ne_find_r; [exact Hne1 | exact Ha]. }
           split; [apply wf_mk_branch_hc; assumption |].
           intro k. rewrite pt_find_mk_branch_hc; try assumption;
             [| intros k0 v0 Hf0; apply (proj2 (Hkl k0 v0 Hf0))
              | intros k0 v0 Hf0; apply (proj2 (Hkr k0 v0 Hf0))].
           unfold pt_find. simpl.
           destruct (Z.testbit (encode_key k) b1); [apply Hfr_m | apply Hfl_m].
        -- destruct ((b2 <? b1) && match_prefix p2 p1 b1) eqn:H1gt2.
           ++ apply andb_true_iff in H1gt2. destruct H1gt2 as [Hlt Hmp21].
              apply Z.ltb_lt in Hlt.
              destruct (Z.testbit p2 b1) eqn:Hbit2.
              ** destruct (IHr1 (wf_some r1 Hwfr1) (Branch p2 b2 l2 r2) H2) as [Hwfr_m Hfr_m].
                 split; [exact Hwfr_m |].
                 intro k. destruct (Z.testbit (encode_key k) b1) eqn:Ek.
                 --- unfold pt_find. simpl. rewrite Ek. apply Hfr_m.
                 --- assert (Hnone2 : pt_find k (Branch p2 b2 l2 r2) = None).
                     { destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2; [| reflexivity].
                       pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [_ Bit].
                       simpl in Bit. congruence. }
                     specialize (Hfr_m k). rewrite Hnone2 in Hfr_m |- *.
                     destruct (pt_find k (Branch p1 b1 l1 r1));
                       destruct (pt_find k r1); exact Hfr_m.
              ** destruct (IHl1 (wf_some l1 Hwfl1) (Branch p2 b2 l2 r2) H2) as [Hwfl_m Hfl_m].
                 rewrite mk_branch_hc_empty_r.
                 split; [exact Hwfl_m |].
                 intro k. destruct (Z.testbit (encode_key k) b1) eqn:Ek.
                 --- assert (Hnone2 : pt_find k (Branch p2 b2 l2 r2) = None).
                     { destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2; [| reflexivity].
                       pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [_ Bit].
                       simpl in Bit. congruence. }
                     specialize (Hfl_m k). rewrite Hnone2 in Hfl_m |- *.
                     destruct (pt_find k (Branch p1 b1 l1 r1));
                       destruct (pt_find k l1); exact Hfl_m.
                 --- unfold pt_find. simpl. rewrite Ek. apply Hfl_m.
           ++ destruct ((b1 <? b2) && match_prefix p1 p2 b2) eqn:H2gt1.
              ** apply andb_true_iff in H2gt1. destruct H2gt1 as [Hlt Hmp12].
                 apply Z.ltb_lt in Hlt.
                 destruct (Z.testbit p1 b2) eqn:Hbit1.
                 --- destruct (IHr2 (wf_some r2 Hwfr2)) as [Hwfr_m Hfr_m].
                     split; [exact Hwfr_m |].
                     intro k. destruct (Z.testbit (encode_key k) b2) eqn:Ek.
                     +++ unfold pt_find. simpl. rewrite Ek. apply Hfr_m.
                     +++ assert (Hnone1 : pt_find k (Branch p1 b1 l1 r1) = None).
                         { destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                           pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [_ Bit].
                           simpl in Bit. congruence. }
                         specialize (Hfr_m k). rewrite Hnone1 in Hfr_m |- *.
                         destruct (pt_find k (Branch p2 b2 l2 r2));
                           destruct (pt_find k r2); exact Hfr_m.
                 --- destruct (IHl2 (wf_some l2 Hwfl2)) as [Hwfl_m Hfl_m].
                     rewrite mk_branch_hc_empty_r.
                     split; [exact Hwfl_m |].
                     intro k. destruct (Z.testbit (encode_key k) b2) eqn:Ek.
                     +++ assert (Hnone1 : pt_find k (Branch p1 b1 l1 r1) = None).
                         { destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                           pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [_ Bit].
                           simpl in Bit. congruence. }
                         specialize (Hfl_m k). rewrite Hnone1 in Hfl_m |- *.
                         destruct (pt_find k (Branch p2 b2 l2 r2));
                           destruct (pt_find k l2); exact Hfl_m.
                     +++ unfold pt_find. simpl. rewrite Ek. apply Hfl_m.
              ** simpl. split; [constructor |].
                 intro k.
                 destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:E1;
                 destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:E2;
                   try reflexivity.
                 exfalso.
                 pose proof (wf_ne_find_branch_prefix p1 b1 l1 r1 Hne1 k v1 E1) as Mp1.
                 pose proof (wf_ne_find_branch_prefix p2 b2 l2 r2 Hne2 k v2 E2) as Mp2.
                 destruct (Z.lt_trichotomy b1 b2) as [Hlt | [Heq | Hgt]].
                 --- assert (Hltb : (b1 <? b2) = true) by (apply Z.ltb_lt; exact Hlt).
                     rewrite Hltb in H2gt1. simpl in H2gt1.
                     pose proof (match_prefix_not_both (encode_key k) p1 p2 b1 b2 Hb1 Hlt Mp1 H2gt1).
                     congruence.
                 --- subst b2. rewrite Z.eqb_refl in Hsame. simpl in Hsame.
                     apply Z.eqb_neq in Hsame. rewrite match_prefix_iff in Mp1, Mp2. congruence.
                 --- assert (Hltb : (b2 <? b1) = true) by (apply Z.ltb_lt; exact Hgt).
                     rewrite Hltb in H1gt2. simpl in H1gt2.
                     pose proof (match_prefix_not_both (encode_key k) p2 p1 b2 b1 Hb2 Hgt Mp2 H1gt2).
                     congruence.
Qed.

Lemma bw_combine_hc_wf : forall intern fast_eq val_fast_eq env f m1 m2,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  op_laws f -> wf_bw_map env m1 -> wf_bw_map env m2 ->
  wf_bw_map env (bw_combine_hc intern fast_eq val_fast_eq f m1 m2).
Proof.
  intros intern fast_eq val_fast_eq env f m1 m2 Hintern Hfeq Hvfeq (Hwf_f & _ & _) [Hw1 Hb1] [Hw2 Hb2].
  destruct (bw_combine_hc_spec intern fast_eq val_fast_eq f m1 m2 Hintern Hfeq Hvfeq Hw1 Hw2)
    as [Hw' Hfind].
  split; [exact Hw' |].
  intros b om H. specialize (Hfind b).
  destruct (pt_find b m1) as [o1 |] eqn:E1, (pt_find b m2) as [o2 |] eqn:E2;
    try congruence.
  destruct Hfind as [Hnone | [[Heq Hsame] | Hcomb]].
  - congruence.
  - rewrite H in Hsame. inversion Hsame; subst om. exact (Hb1 b o1 E1).
  - rewrite H in Hcomb. inversion Hcomb; subst om.
    destruct (Hb1 b o1 E1) as (Hb & Ho1 & Hz1).
    destruct (Hb2 b o2 E2) as (_ & Ho2 & Hz2).
    assert (Heq : om_size o1 = om_size o2) by (eapply size_eq_of; eassumption).
    destruct (Hwf_f o1 o2 Ho1 Ho2 Heq) as [Hw_o Hz_o].
    split; [exact Hb | split; [exact Hw_o | rewrite Hz_o; exact Hz1]].
Qed.

Lemma bw_combine_hc_sound_l : forall intern fast_eq val_fast_eq env le f m1 m2 cs,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  op_laws f -> wf_bw_map env m1 -> wf_bw_map env m2 ->
  gamma_bw_state env le (BWMap m1) cs ->
  gamma_bw_state env le (BWMap (bw_combine_hc intern fast_eq val_fast_eq f m1 m2)) cs.
Proof.
  intros intern fast_eq val_fast_eq env le f m1 m2 cs Hintern Hfeq Hvfeq
    (_ & Hsl & _) [Hw1 Hb1] [Hw2 Hb2] Hg b Hb.
  destruct (bw_combine_hc_spec intern fast_eq val_fast_eq f m1 m2 Hintern Hfeq Hvfeq Hw1 Hw2)
    as [_ Hfind].
  specialize (Hfind b).
  pose proof (Hg b Hb) as Hgb.
  unfold bw_find_or_default in Hgb |- *.
  destruct (pt_find b m1) as [o1 |] eqn:E1, (pt_find b m2) as [o2 |] eqn:E2.
  - destruct Hfind as [Hnone | [[_ Hsame] | Hcomb]].
    + rewrite Hnone.
      destruct (Hb1 b o1 E1) as (_ & _ & Hz1).
      assert (Ed : bw_default_offsetmap (env b) = Value (om_create_isotropic (om_size o1) vou_top))
        by (unfold bw_default_offsetmap; rewrite Hz1; reflexivity).
      eapply bw_gamma_base_of_default_val; [exact Ed | exact Hgb].
    + rewrite Hsame. exact Hgb.
    + rewrite Hcomb.
      refine (gamma_base_mono _ _ _ _ _ _ _ Hgb).
      intros om E _ G. inversion E; subst om.
      destruct (Hb1 b o1 E1) as (_ & Ho1 & Hz1).
      destruct (Hb2 b o2 E2) as (_ & Ho2 & Hz2).
      exists (f o1 o2); split; [reflexivity |].
      apply Hsl; [exact Ho1 | exact Ho2 | eapply size_eq_of; eassumption | exact G].
  - rewrite Hfind.
    destruct (Hb1 b o1 E1) as (_ & _ & Hz1).
    assert (Ed : bw_default_offsetmap (env b) = Value (om_create_isotropic (om_size o1) vou_top))
      by (unfold bw_default_offsetmap; rewrite Hz1; reflexivity).
    eapply bw_gamma_base_of_default_val; [exact Ed | exact Hgb].
  - rewrite Hfind. exact Hgb.
  - rewrite Hfind. exact Hgb.
Qed.

Lemma bw_combine_hc_sound_r : forall intern fast_eq val_fast_eq env le f m1 m2 cs,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  op_laws f -> wf_bw_map env m1 -> wf_bw_map env m2 ->
  gamma_bw_state env le (BWMap m2) cs ->
  gamma_bw_state env le (BWMap (bw_combine_hc intern fast_eq val_fast_eq f m1 m2)) cs.
Proof.
  intros intern fast_eq val_fast_eq env le f m1 m2 cs Hintern Hfeq Hvfeq
    (_ & _ & Hsr) [Hw1 Hb1] [Hw2 Hb2] Hg b Hb.
  destruct (bw_combine_hc_spec intern fast_eq val_fast_eq f m1 m2 Hintern Hfeq Hvfeq Hw1 Hw2)
    as [_ Hfind].
  specialize (Hfind b).
  pose proof (Hg b Hb) as Hgb.
  unfold bw_find_or_default in Hgb |- *.
  destruct (pt_find b m1) as [o1 |] eqn:E1, (pt_find b m2) as [o2 |] eqn:E2.
  - destruct Hfind as [Hnone | [[Heq Hsame] | Hcomb]].
    + rewrite Hnone.
      destruct (Hb2 b o2 E2) as (_ & _ & Hz2).
      assert (Ed : bw_default_offsetmap (env b) = Value (om_create_isotropic (om_size o2) vou_top))
        by (unfold bw_default_offsetmap; rewrite Hz2; reflexivity).
      eapply bw_gamma_base_of_default_val; [exact Ed | exact Hgb].
    + subst o2. rewrite Hsame. exact Hgb.
    + rewrite Hcomb.
      refine (gamma_base_mono _ _ _ _ _ _ _ Hgb).
      intros om E _ G. inversion E; subst om.
      destruct (Hb1 b o1 E1) as (_ & Ho1 & Hz1).
      destruct (Hb2 b o2 E2) as (_ & Ho2 & Hz2).
      exists (f o1 o2); split; [reflexivity |].
      apply Hsr; [exact Ho1 | exact Ho2 | eapply size_eq_of; eassumption | exact G].
  - rewrite Hfind. exact Hgb.
  - rewrite Hfind.
    destruct (Hb2 b o2 E2) as (_ & _ & Hz2).
    assert (Ed : bw_default_offsetmap (env b) = Value (om_create_isotropic (om_size o2) vou_top))
      by (unfold bw_default_offsetmap; rewrite Hz2; reflexivity).
    eapply bw_gamma_base_of_default_val; [exact Ed | exact Hgb].
  - rewrite Hfind. exact Hgb.
Qed.

Definition bw_join_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (fast_eq : ptree offsetmap -> ptree offsetmap -> bool)
    (val_fast_eq : offsetmap -> offsetmap -> bool)
    (_env : model_env) (st1 st2 : bw_state) : bw_state :=
  match st1, st2 with
  | BWBottom, _ => st2
  | _, BWBottom => st1
  | BWTop, _ | _, BWTop => BWTop
  | BWMap m1, BWMap m2 => BWMap (bw_combine_hc intern fast_eq val_fast_eq om_join m1 m2)
  end.

Definition bw_widen_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (fast_eq : ptree offsetmap -> ptree offsetmap -> bool)
    (val_fast_eq : offsetmap -> offsetmap -> bool)
    (_env : model_env) (st1 st2 : bw_state) : bw_state :=
  match st1, st2 with
  | BWBottom, _ => st2
  | _, BWBottom => st1
  | BWTop, _ | _, BWTop => BWTop
  | BWMap m1, BWMap m2 => BWMap (bw_combine_hc intern fast_eq val_fast_eq om_widen m1 m2)
  end.

Definition bw_join (env : model_env) (st1 st2 : bw_state) : bw_state :=
  bw_join_hc (fun t => t) (fun _ _ => false) (fun _ _ => false) env st1 st2.

Definition bw_widen (env : model_env) (st1 st2 : bw_state) : bw_state :=
  bw_widen_hc (fun t => t) (fun _ _ => false) (fun _ _ => false) env st1 st2.

Theorem bw_join_hc_wf : forall intern fast_eq val_fast_eq env st1 st2,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  wf_bw_state env (bw_join_hc intern fast_eq val_fast_eq env st1 st2).
Proof.
  intros intern fast_eq val_fast_eq env [| | m1] [| | m2] Hintern Hfeq Hvfeq H1 H2;
    simpl; try assumption; try exact Logic.I.
  apply bw_combine_hc_wf; [exact Hintern | exact Hfeq | exact Hvfeq | exact om_join_laws | exact H1 | exact H2].
Qed.

Theorem bw_join_hc_sound_l : forall intern fast_eq val_fast_eq env le st1 st2 cs,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st1 cs ->
  gamma_bw_state env le (bw_join_hc intern fast_eq val_fast_eq env st1 st2) cs.
Proof.
  intros intern fast_eq val_fast_eq env le [| | m1] [| | m2] cs Hintern Hfeq Hvfeq H1 H2 Hg;
    simpl in *; try contradiction; try exact Hg; try exact Logic.I.
  apply bw_combine_hc_sound_l;
    [exact Hintern | exact Hfeq | exact Hvfeq | exact om_join_laws | exact H1 | exact H2 | exact Hg].
Qed.

Theorem bw_join_hc_sound_r : forall intern fast_eq val_fast_eq env le st1 st2 cs,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st2 cs ->
  gamma_bw_state env le (bw_join_hc intern fast_eq val_fast_eq env st1 st2) cs.
Proof.
  intros intern fast_eq val_fast_eq env le [| | m1] [| | m2] cs Hintern Hfeq Hvfeq H1 H2 Hg;
    simpl in *; try contradiction; try exact Hg; try exact Logic.I.
  apply bw_combine_hc_sound_r;
    [exact Hintern | exact Hfeq | exact Hvfeq | exact om_join_laws | exact H1 | exact H2 | exact Hg].
Qed.

Theorem bw_join_wf : forall env st1 st2,
  wf_bw_state env st1 -> wf_bw_state env st2 -> wf_bw_state env (bw_join env st1 st2).
Proof.
  intros env st1 st2 H1 H2.
  apply bw_join_hc_wf; [auto | discriminate | discriminate | exact H1 | exact H2].
Qed.

Theorem bw_join_sound_l : forall env le st1 st2 cs,
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le (bw_join env st1 st2) cs.
Proof.
  intros env le st1 st2 cs H1 H2 Hg.
  apply bw_join_hc_sound_l; [auto | discriminate | discriminate | exact H1 | exact H2 | exact Hg].
Qed.

Theorem bw_join_sound_r : forall env le st1 st2 cs,
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st2 cs -> gamma_bw_state env le (bw_join env st1 st2) cs.
Proof.
  intros env le st1 st2 cs H1 H2 Hg.
  apply bw_join_hc_sound_r; [auto | discriminate | discriminate | exact H1 | exact H2 | exact Hg].
Qed.

Theorem bw_widen_hc_wf : forall intern fast_eq val_fast_eq env st1 st2,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  wf_bw_state env (bw_widen_hc intern fast_eq val_fast_eq env st1 st2).
Proof.
  intros intern fast_eq val_fast_eq env [| | m1] [| | m2] Hintern Hfeq Hvfeq H1 H2;
    simpl; try assumption; try exact Logic.I.
  apply bw_combine_hc_wf; [exact Hintern | exact Hfeq | exact Hvfeq | exact om_widen_laws | exact H1 | exact H2].
Qed.

Theorem bw_widen_hc_sound_l : forall intern fast_eq val_fast_eq env le st1 st2 cs,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st1 cs ->
  gamma_bw_state env le (bw_widen_hc intern fast_eq val_fast_eq env st1 st2) cs.
Proof.
  intros intern fast_eq val_fast_eq env le [| | m1] [| | m2] cs Hintern Hfeq Hvfeq H1 H2 Hg;
    simpl in *; try contradiction; try exact Hg; try exact Logic.I.
  apply bw_combine_hc_sound_l;
    [exact Hintern | exact Hfeq | exact Hvfeq | exact om_widen_laws | exact H1 | exact H2 | exact Hg].
Qed.

Theorem bw_widen_hc_sound_r : forall intern fast_eq val_fast_eq env le st1 st2 cs,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st2 cs ->
  gamma_bw_state env le (bw_widen_hc intern fast_eq val_fast_eq env st1 st2) cs.
Proof.
  intros intern fast_eq val_fast_eq env le [| | m1] [| | m2] cs Hintern Hfeq Hvfeq H1 H2 Hg;
    simpl in *; try contradiction; try exact Hg; try exact Logic.I.
  apply bw_combine_hc_sound_r;
    [exact Hintern | exact Hfeq | exact Hvfeq | exact om_widen_laws | exact H1 | exact H2 | exact Hg].
Qed.

Theorem bw_widen_wf : forall env st1 st2,
  wf_bw_state env st1 -> wf_bw_state env st2 -> wf_bw_state env (bw_widen env st1 st2).
Proof.
  intros env st1 st2 H1 H2.
  apply bw_widen_hc_wf; [auto | discriminate | discriminate | exact H1 | exact H2].
Qed.

Theorem bw_widen_sound_l : forall env le st1 st2 cs,
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le (bw_widen env st1 st2) cs.
Proof.
  intros env le st1 st2 cs H1 H2 Hg.
  apply bw_widen_hc_sound_l; [auto | discriminate | discriminate | exact H1 | exact H2 | exact Hg].
Qed.

Theorem bw_widen_sound_r : forall env le st1 st2 cs,
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st2 cs -> gamma_bw_state env le (bw_widen env st1 st2) cs.
Proof.
  intros env le st1 st2 cs H1 H2 Hg.
  apply bw_widen_hc_sound_r; [auto | discriminate | discriminate | exact H1 | exact H2 | exact Hg].
Qed.

(** Inclusion test with O(1) [fast_eq], O(1) [m2 = Empty -> true], and O(1)
    left-only subtree skipping (since missing right keys denote [Top]). *)
Definition bw_is_included_hc
    (fast_eq : ptree offsetmap -> ptree offsetmap -> bool)
    (val_fast_eq : offsetmap -> offsetmap -> bool)
    (env : model_env) (st1 st2 : bw_state) : bool :=
  match st1, st2 with
  | BWBottom, _ => true
  | _, BWTop => true
  | _, BWBottom | BWTop, _ => false
  | BWMap m1, BWMap m2 =>
      pt_binary_predicate Pred_Universal
        (fun a b =>
           if fast_eq a b then FD_True
           else match b with Empty => FD_True | _ => FD_Unknown end)
        (fun _ o1 o2 => if val_fast_eq o1 o2 then true else om_is_included o1 o2)
        (fun _ => true)
        (pt_for_all (fun b o2 =>
           match bw_default_offsetmap (env b) with
           | Value d => om_is_included d o2
           | Bottom => true
           end))
        m1 m2
  end.

Definition bw_is_included (env : model_env) (st1 st2 : bw_state) : bool :=
  bw_is_included_hc (fun _ _ => false) (fun _ _ => false) env st1 st2.

Theorem bw_is_included_hc_sound : forall fast_eq val_fast_eq env le st1 st2 cs,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_env env -> wf_bw_state env st1 -> wf_bw_state env st2 ->
  bw_is_included_hc fast_eq val_fast_eq env st1 st2 = true ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le st2 cs.
Proof.
  intros fast_eq val_fast_eq env le [| | m1] [| | m2] cs Hfeq Hvfeq He H1 H2 Hi Hg;
    simpl in *; try contradiction; try discriminate; try exact Logic.I; try exact Hg.
  destruct H1 as [Hw1 Hb1]. destruct H2 as [Hw2 Hb2].
  set (p_right := fun b o2 =>
         match bw_default_offsetmap (env b) with
         | Value d => om_is_included d o2
         | Bottom => true
         end).
  set (dec_both := fun (_ : Z) o1 o2 =>
         if val_fast_eq o1 o2 then true else om_is_included o1 o2).
  (* Prove sound implication directly without assuming om_is_included_refl by
     handling the fast_eq short-circuit directly via a structural induction. *)
  assert (Hpoint : forall b,
            match pt_find b m1, pt_find b m2 with
            | Some o1, Some o2 => o1 = o2 \/ om_is_included o1 o2 = true
            | None, Some o2 => p_right b o2 = true
            | _, _ => True
            end).
  { assert (Hgen : forall a1 a2,
              wf_ptree a1 -> wf_ptree a2 ->
              pt_binary_predicate Pred_Universal
                (fun a b => if fast_eq a b then FD_True
                            else match b with Empty => FD_True | _ => FD_Unknown end)
                dec_both (fun _ => true) (pt_for_all p_right) a1 a2 = true ->
              forall b,
                match pt_find b a1, pt_find b a2 with
                | Some o1, Some o2 => o1 = o2 \/ om_is_included o1 o2 = true
                | None, Some o2 => p_right b o2 = true
                | _, _ => True
                end).
    { clear Hi Hw1 Hw2 Hb1 Hb2 Hg.
      intros a1. induction a1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1]; intros a2 Hwa1 Hwa2 Hpred.
      - assert (Hunf : pt_binary_predicate Pred_Universal
                         (fun a b => if fast_eq a b then FD_True
                                     else match b with Empty => FD_True | _ => FD_Unknown end)
                         dec_both (fun _ => true) (pt_for_all p_right) Empty a2 =
                       if fast_eq Empty a2 then true
                       else match a2 with Empty => true | _ => pt_for_all p_right a2 end)
          by (destruct a2; simpl; destruct (fast_eq Empty _); reflexivity).
        rewrite Hunf in Hpred.
        destruct (fast_eq Empty a2) eqn:E.
        + intro b. rewrite <- (Hfeq Empty a2 E b). unfold pt_find; simpl; trivial.
        + destruct a2 as [| k2 v2 | p2 b2 l2 r2];
            [intro b; unfold pt_find; simpl; trivial | |];
            (rewrite (pt_for_all_iff p_right _ Hwa2) in Hpred;
             intro b; change (pt_find b Empty) with (@None offsetmap);
             destruct (pt_find b _) as [o2|] eqn:F2; [apply Hpred; exact F2 | trivial]).
      - induction a2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
        + intro b. unfold pt_find; simpl; destruct (Z.eqb b k1); trivial.
        + simpl in Hpred. destruct (fast_eq (Leaf k1 v1) (Leaf k2 v2)) eqn:E.
          * intro b. rewrite <- (Hfeq _ _ E b).
            destruct (pt_find b (Leaf k1 v1)); [left; reflexivity | trivial].
          * destruct (Z.eqb k1 k2) eqn:Hk.
            -- apply Z.eqb_eq in Hk. subst k2. intro b. unfold pt_find. simpl.
               destruct (Z.eqb b k1); [| trivial].
               unfold dec_both in Hpred.
               destruct (val_fast_eq v1 v2) eqn:Ev; [left; apply Hvfeq; exact Ev | right; exact Hpred].
            -- simpl in Hpred. apply Z.eqb_neq in Hk. intro b. unfold pt_find. simpl.
               destruct (Z.eqb b k1) eqn:E1; destruct (Z.eqb b k2) eqn:E2;
                 try trivial.
               ++ apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. congruence.
               ++ apply Z.eqb_eq in E2. subst b. exact Hpred.
        + inversion Hwa2 as [| ? Hne2]; subst.
          inversion Hne2 as [| ? ? ? ? Hb2' Hp2' Hmp2' Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
          simpl in Hpred. destruct (fast_eq (Leaf k1 v1) (Branch p2 b2 l2 r2)) eqn:E.
          * intro b. rewrite <- (Hfeq _ _ E b).
            destruct (pt_find b (Leaf k1 v1)); [left; reflexivity | trivial].
          * destruct (match_prefix (encode_key k1) p2 b2) eqn:Hmp.
            -- destruct (Z.testbit (encode_key k1) b2) eqn:Hbit1.
               ++ apply andb_true_iff in Hpred. destruct Hpred as [Hl Hr].
                  rewrite (pt_for_all_iff p_right l2 (wf_some l2 Hwfl2)) in Hl.
                  specialize (IHr2 (wf_some r2 Hwfr2) Hr).
                  intro b. unfold pt_find. simpl.
                  destruct (Z.testbit (encode_key b) b2) eqn:Ek; [apply IHr2 |].
                  destruct (Z.eqb b k1) eqn:E1; [apply Z.eqb_eq in E1; subst; congruence |].
                  destruct (pt_find_aux b (encode_key b) l2) as [o2|] eqn:Fl; [apply Hl; exact Fl | trivial].
               ++ apply andb_true_iff in Hpred. destruct Hpred as [Hl Hr].
                  rewrite (pt_for_all_iff p_right r2 (wf_some r2 Hwfr2)) in Hr.
                  specialize (IHl2 (wf_some l2 Hwfl2) Hl).
                  intro b. unfold pt_find. simpl.
                  destruct (Z.testbit (encode_key b) b2) eqn:Ek; [| apply IHl2].
                  destruct (Z.eqb b k1) eqn:E1; [apply Z.eqb_eq in E1; subst; congruence |].
                  destruct (pt_find_aux b (encode_key b) r2) as [o2|] eqn:Fr; [apply Hr; exact Fr | trivial].
            -- simpl in Hpred.
               assert (Hr : pt_for_all p_right (Branch p2 b2 l2 r2) = true) by exact Hpred.
               rewrite (pt_for_all_iff p_right _ Hwa2) in Hr.
               intro b.
               destruct (pt_find b (Leaf k1 v1)) as [o1|] eqn:E1;
               destruct (pt_find b (Branch p2 b2 l2 r2)) as [o2|] eqn:E2; try trivial.
               ++ unfold pt_find in E1. simpl in E1. destruct (Z.eqb b k1) eqn:Ek; [| discriminate].
                  apply Z.eqb_eq in Ek. subst b.
                  pose proof (wf_ne_find_outside_branch p2 b2 l2 r2 Hne2 k1 Hmp). congruence.
               ++ apply Hr. exact E2.
      - inversion Hwa1 as [| ? Hne1]; subst.
        inversion Hne1 as [| ? ? ? ? Hb1' Hp1' Hmp1' Hwfl1 Hwfr1 Hbl1 Hbr1 Hpl1 Hpr1 Htl1 Htr1]; subst.
        induction a2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
        + intro b. change (pt_find b Empty) with (@None offsetmap).
          destruct (pt_find b (Branch p1 b1 l1 r1)); trivial.
        + simpl in Hpred. destruct (fast_eq (Branch p1 b1 l1 r1) (Leaf k2 v2)) eqn:E.
          * intro b. rewrite <- (Hfeq _ _ E b).
            destruct (pt_find b (Branch p1 b1 l1 r1)); [left; reflexivity | trivial].
          * destruct (match_prefix (encode_key k2) p1 b1) eqn:Hmp.
            -- destruct (Z.testbit (encode_key k2) b1) eqn:Hbit2.
               ++ simpl in Hpred. specialize (IHr1 (Leaf k2 v2) (wf_some r1 Hwfr1) Hwa2 Hpred).
                  intro b. unfold pt_find. simpl.
                  destruct (Z.testbit (encode_key b) b1) eqn:Ek; [apply IHr1 |].
                  destruct (Z.eqb b k2) eqn:E2; [apply Z.eqb_eq in E2; subst; congruence |].
                  destruct (pt_find_aux b (encode_key b) l1); trivial.
               ++ rewrite andb_true_r in Hpred. specialize (IHl1 (Leaf k2 v2) (wf_some l1 Hwfl1) Hwa2 Hpred).
                  intro b. unfold pt_find. simpl.
                  destruct (Z.testbit (encode_key b) b1) eqn:Ek; [| apply IHl1].
                  destruct (Z.eqb b k2) eqn:E2; [apply Z.eqb_eq in E2; subst; congruence |].
                  destruct (pt_find_aux b (encode_key b) r1); trivial.
            -- simpl in Hpred. intro b.
               destruct (pt_find b (Branch p1 b1 l1 r1)) as [o1|] eqn:E1;
               destruct (pt_find b (Leaf k2 v2)) as [o2|] eqn:E2; try trivial.
               ++ unfold pt_find in E2. simpl in E2. destruct (Z.eqb b k2) eqn:Ek; [| discriminate].
                  apply Z.eqb_eq in Ek. subst b.
                  pose proof (wf_ne_find_outside_branch p1 b1 l1 r1 Hne1 k2 Hmp). congruence.
               ++ unfold pt_find in E2. simpl in E2. destruct (Z.eqb b k2) eqn:Ek; [| discriminate].
                  apply Z.eqb_eq in Ek. inversion E2; subst. exact Hpred.
        + inversion Hwa2 as [| ? Hne2]; subst.
          inversion Hne2 as [| ? ? ? ? Hb2' Hp2' Hmp2' Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
          simpl in Hpred. destruct (fast_eq (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)) eqn:E.
          * intro b. rewrite <- (Hfeq _ _ E b).
            destruct (pt_find b (Branch p1 b1 l1 r1)); [left; reflexivity | trivial].
          * destruct (Z.eqb b1 b2 && Z.eqb p1 p2) eqn:Hsame.
            -- apply andb_true_iff in Hsame. destruct Hsame as [Hb_eq Hp_eq].
               apply Z.eqb_eq in Hb_eq. apply Z.eqb_eq in Hp_eq. subst b2 p2.
               apply andb_true_iff in Hpred. destruct Hpred as [Hl Hr].
               specialize (IHl1 l2 (wf_some l1 Hwfl1) (wf_some l2 Hwfl2) Hl).
               specialize (IHr1 r2 (wf_some r1 Hwfr1) (wf_some r2 Hwfr2) Hr).
               intro b. unfold pt_find. simpl.
               destruct (Z.testbit (encode_key b) b1); [apply IHr1 | apply IHl1].
            -- destruct ((b2 <? b1) && match_prefix p2 p1 b1) eqn:H1gt2.
               ++ apply andb_true_iff in H1gt2. destruct H1gt2 as [Hlt Hmp21].
                  apply Z.ltb_lt in Hlt.
                  destruct (Z.testbit p2 b1) eqn:Hbit2.
                  ** simpl in Hpred.
                     specialize (IHr1 (Branch p2 b2 l2 r2) (wf_some r1 Hwfr1) Hwa2 Hpred).
                     intro b. destruct (Z.testbit (encode_key b) b1) eqn:Ek.
                     --- unfold pt_find. simpl. rewrite Ek. apply IHr1.
                     --- destruct (pt_find b (Branch p2 b2 l2 r2)) as [o2|] eqn:E2;
                           [| destruct (pt_find b (Branch p1 b1 l1 r1)); trivial].
                         pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1' Hp1' Hmp1' Hlt Hmp21 b o2 E2) as [_ Bit].
                         simpl in Bit. congruence.
                  ** rewrite andb_true_r in Hpred.
                     specialize (IHl1 (Branch p2 b2 l2 r2) (wf_some l1 Hwfl1) Hwa2 Hpred).
                     intro b. destruct (Z.testbit (encode_key b) b1) eqn:Ek.
                     --- destruct (pt_find b (Branch p2 b2 l2 r2)) as [o2|] eqn:E2;
                           [| destruct (pt_find b (Branch p1 b1 l1 r1)); trivial].
                         pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1' Hp1' Hmp1' Hlt Hmp21 b o2 E2) as [_ Bit].
                         simpl in Bit. congruence.
                     --- unfold pt_find. simpl. rewrite Ek. apply IHl1.
               ++ destruct ((b1 <? b2) && match_prefix p1 p2 b2) eqn:H2gt1.
                  ** apply andb_true_iff in H2gt1. destruct H2gt1 as [Hlt Hmp12].
                     apply Z.ltb_lt in Hlt.
                     destruct (Z.testbit p1 b2) eqn:Hbit1.
                     --- apply andb_true_iff in Hpred. destruct Hpred as [Hl Hr].
                         rewrite (pt_for_all_iff p_right l2 (wf_some l2 Hwfl2)) in Hl.
                         specialize (IHr2 (wf_some r2 Hwfr2) Hr).
                         intro b. destruct (Z.testbit (encode_key b) b2) eqn:Ek.
                         +++ unfold pt_find. simpl. rewrite Ek. apply IHr2.
                         +++ assert (Hnone1 : pt_find b (Branch p1 b1 l1 r1) = None).
                             { destruct (pt_find b (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                               pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2' Hp2' Hmp2' Hlt Hmp12 b v1 Hv1) as [_ Bit].
                               simpl in Bit. congruence. }
                             rewrite Hnone1. unfold pt_find. simpl. rewrite Ek.
                             destruct (pt_find_aux b (encode_key b) l2) as [o2|] eqn:Fl; [apply Hl; exact Fl | trivial].
                     --- apply andb_true_iff in Hpred. destruct Hpred as [Hl Hr].
                         rewrite (pt_for_all_iff p_right r2 (wf_some r2 Hwfr2)) in Hr.
                         specialize (IHl2 (wf_some l2 Hwfl2) Hl).
                         intro b. destruct (Z.testbit (encode_key b) b2) eqn:Ek.
                         +++ assert (Hnone1 : pt_find b (Branch p1 b1 l1 r1) = None).
                             { destruct (pt_find b (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                               pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2' Hp2' Hmp2' Hlt Hmp12 b v1 Hv1) as [_ Bit].
                               simpl in Bit. congruence. }
                             rewrite Hnone1. unfold pt_find. simpl. rewrite Ek.
                             destruct (pt_find_aux b (encode_key b) r2) as [o2|] eqn:Fr; [apply Hr; exact Fr | trivial].
                         +++ unfold pt_find. simpl. rewrite Ek. apply IHl2.
                  ** simpl in Hpred.
                     assert (Hr : pt_for_all p_right (Branch p2 b2 l2 r2) = true) by exact Hpred.
                     rewrite (pt_for_all_iff p_right _ Hwa2) in Hr.
                     intro b.
                     destruct (pt_find b (Branch p1 b1 l1 r1)) as [v1|] eqn:E1;
                     destruct (pt_find b (Branch p2 b2 l2 r2)) as [v2|] eqn:E2; try trivial.
                     --- exfalso.
                         pose proof (wf_ne_find_branch_prefix p1 b1 l1 r1 Hne1 b v1 E1) as Mp1.
                         pose proof (wf_ne_find_branch_prefix p2 b2 l2 r2 Hne2 b v2 E2) as Mp2.
                         destruct (Z.lt_trichotomy b1 b2) as [Hlt | [Heq | Hgt]].
                         +++ assert (Hltb : (b1 <? b2) = true) by (apply Z.ltb_lt; exact Hlt).
                             rewrite Hltb in H2gt1. simpl in H2gt1.
                             pose proof (match_prefix_not_both (encode_key b) p1 p2 b1 b2 Hb1' Hlt Mp1 H2gt1).
                             congruence.
                         +++ subst b2. rewrite Z.eqb_refl in Hsame. simpl in Hsame.
                             apply Z.eqb_neq in Hsame. rewrite match_prefix_iff in Mp1, Mp2. congruence.
                         +++ assert (Hltb : (b2 <? b1) = true) by (apply Z.ltb_lt; exact Hgt).
                             rewrite Hltb in H1gt2. simpl in H1gt2.
                             pose proof (match_prefix_not_both (encode_key b) p2 p1 b2 b1 Hb2' Hgt Mp2 H1gt2).
                             congruence.
                     --- apply Hr. exact E2. }
    exact (Hgen m1 m2 Hw1 Hw2 Hi). }
  intros b Hb. specialize (Hpoint b).
  pose proof (Hg b Hb) as Hgb.
  unfold bw_find_or_default in Hgb |- *.
  destruct (pt_find b m1) as [o1 |] eqn:F1, (pt_find b m2) as [o2 |] eqn:F2.
  - destruct Hpoint as [Heq | Hinc].
    + subst o2. exact Hgb.
    + refine (gamma_base_mono _ _ _ _ _ _ _ Hgb).
      intros om E1 _ G1. inversion E1; subst om.
      destruct (Hb1 b o1 F1) as (_ & Ho1 & _).
      destruct (Hb2 b o2 F2) as (_ & Ho2 & _).
      exists o2; split; [reflexivity | apply (om_is_included_sound le o1 o2 _ Ho1 Ho2 Hinc G1)].
  - destruct (Hb1 b o1 F1) as (_ & _ & Hz1).
    assert (Ed : bw_default_offsetmap (env b) = Value (om_create_isotropic (om_size o1) vou_top))
      by (unfold bw_default_offsetmap; rewrite Hz1; reflexivity).
    eapply bw_gamma_base_of_default_val; [exact Ed | exact Hgb].
  - refine (gamma_base_mono _ _ _ _ _ _ _ Hgb).
    intros om E1 _ G1.
    destruct (Hb2 b o2 F2) as (_ & Ho2 & _).
    unfold p_right in Hpoint.
    destruct (bw_default_offsetmap (env b)) as [| d] eqn:Ed; [discriminate |].
    inversion E1; subst om.
    exists o2; split; [reflexivity |].
    apply (om_is_included_sound le d o2 _ (proj1 (bw_default_offsetmap_wf _ _ Ed)) Ho2 Hpoint G1).
  - exact Hgb.
Qed.

Theorem bw_is_included_sound : forall env le st1 st2 cs,
  wf_env env -> wf_bw_state env st1 -> wf_bw_state env st2 ->
  bw_is_included env st1 st2 = true ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le st2 cs.
Proof.
  intros env le st1 st2 cs He H1 H2 Hi Hg.
  apply (bw_is_included_hc_sound (fun _ _ => false) (fun _ _ => false) env le st1 st2 cs);
    [intros ? ? Hab; discriminate | intros ? ? Hv; discriminate | exact He | exact H1 | exact H2 | exact Hi | exact Hg].
Qed.

(** Narrowing with O(1) [fast_eq] short-circuit, O(1) neutral one-sided
    branches, and O(changed) collapse check. *)
Definition bw_narrow_collapses_hc
    (fast_eq : ptree offsetmap -> ptree offsetmap -> bool)
    (val_fast_eq : offsetmap -> offsetmap -> bool)
    (env : model_env) (le : bool) (m1 m2 : ptree offsetmap) : bool :=
  pt_binary_predicate Pred_Existential
    (fun a b => if fast_eq a b then FD_False else FD_Unknown)
    (fun b o1 o2 =>
       if val_fast_eq o1 o2 then false
       else
         match om_narrow_reinterpret le o1 o2 with
         | Bottom => bi_is_static (env b)
         | Value _ => false
         end)
    (fun _ => false)
    (fun _ => false)
    m1 m2.

Definition bw_narrow_merge_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (fast_eq : ptree offsetmap -> ptree offsetmap -> bool)
    (val_fast_eq : offsetmap -> offsetmap -> bool)
    (le : bool) (m1 m2 : ptree offsetmap) : ptree offsetmap :=
  pt_generic_merge_hc intern
    (fun a b => if fast_eq a b then Some a else None)
    (fun t => t)
    (fun t => t)
    (fun _ o1 o2 =>
       if val_fast_eq o1 o2 then Some o1
       else
         match om_narrow_reinterpret le o1 o2 with
         | Value om => Some om
         | Bottom => None
         end)
    m1 m2.

Definition bw_narrow_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (fast_eq : ptree offsetmap -> ptree offsetmap -> bool)
    (val_fast_eq : offsetmap -> offsetmap -> bool)
    (env : model_env) (le : bool) (st1 st2 : bw_state) : bw_state :=
  match st1, st2 with
  | BWBottom, _ | _, BWBottom => BWBottom
  | BWTop, _ => st2
  | _, BWTop => st1
  | BWMap m1, BWMap m2 =>
      if fast_eq m1 m2 then BWMap m1
      else if bw_narrow_collapses_hc fast_eq val_fast_eq env le m1 m2 then BWBottom
      else BWMap (bw_narrow_merge_hc intern fast_eq val_fast_eq le m1 m2)
  end.

Definition bw_narrow (env : model_env) (le : bool) (st1 st2 : bw_state) : bw_state :=
  bw_narrow_hc (fun t => t) (fun _ _ => false) (fun _ _ => false) env le st1 st2.

Lemma bw_narrow_collapses_hc_sound : forall fast_eq val_fast_eq env le m1 m2,
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_ptree m1 -> wf_ptree m2 ->
  bw_narrow_collapses_hc fast_eq val_fast_eq env le m1 m2 = true ->
  exists b o1 o2,
    pt_find b m1 = Some o1 /\ pt_find b m2 = Some o2 /\
    om_narrow_reinterpret le o1 o2 = Bottom /\ bi_is_static (env b) = true.
Proof.
  intros fast_eq val_fast_eq env le m1 m2 Hfeq Hvfeq H1 H2 Hc.
  unfold bw_narrow_collapses_hc in Hc.
  set (dec := fun b o1 o2 =>
         if val_fast_eq o1 o2 then false
         else match om_narrow_reinterpret le o1 o2 with
              | Bottom => bi_is_static (env b)
              | Value _ => false
              end).
  assert (Hgen : forall a1 a2,
            wf_ptree a1 -> wf_ptree a2 ->
            pt_binary_predicate Pred_Existential
              (fun a b => if fast_eq a b then FD_False else FD_Unknown)
              dec (fun _ => false) (fun _ => false) a1 a2 = true ->
            exists b o1 o2, pt_find b a1 = Some o1 /\ pt_find b a2 = Some o2 /\ dec b o1 o2 = true).
  { clear H1 H2 Hc. intros a1.
    induction a1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1]; intros a2 Hwa1 Hwa2 Hp.
    - assert (Hunf : pt_binary_predicate Pred_Existential
                       (fun a b => if fast_eq a b then FD_False else FD_Unknown)
                       dec (fun _ => false) (fun _ => false) Empty a2 = false)
        by (destruct a2; simpl; destruct (fast_eq Empty _); reflexivity).
      rewrite Hunf in Hp. discriminate.
    - induction a2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
      + simpl in Hp. destruct (fast_eq (Leaf k1 v1) Empty); discriminate.
      + simpl in Hp. destruct (fast_eq (Leaf k1 v1) (Leaf k2 v2)); [discriminate |].
        destruct (Z.eqb k1 k2) eqn:Hk; [| discriminate].
        apply Z.eqb_eq in Hk. subst k2.
        exists k1, v1, v2. unfold pt_find. simpl. rewrite Z.eqb_refl. auto.
      + inversion Hwa2 as [| ? Hne2]; subst.
        inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
        simpl in Hp. destruct (fast_eq (Leaf k1 v1) (Branch p2 b2 l2 r2)); [discriminate |].
        destruct (match_prefix (encode_key k1) p2 b2) eqn:Hmp; [| discriminate].
        destruct (Z.testbit (encode_key k1) b2) eqn:Hbit.
        * simpl in Hp. destruct (IHr2 (wf_some r2 Hwfr2) Hp) as [b [o1 [o2 [F1 [F2 Hd]]]]].
          exists b, o1, o2. repeat split; try assumption.
          pose proof (wf_ne_find_r p2 b2 l2 r2 Hne2 b o2 F2) as [_ Hbk].
          unfold pt_find. simpl. rewrite Hbk. exact F2.
        * rewrite orb_false_r in Hp. destruct (IHl2 (wf_some l2 Hwfl2) Hp) as [b [o1 [o2 [F1 [F2 Hd]]]]].
          exists b, o1, o2. repeat split; try assumption.
          pose proof (wf_ne_find_l p2 b2 l2 r2 Hne2 b o2 F2) as [_ Hbk].
          unfold pt_find. simpl. rewrite Hbk. exact F2.
    - inversion Hwa1 as [| ? Hne1]; subst.
      inversion Hne1 as [| ? ? ? ? Hb1 Hp1 Hmp1 Hwfl1 Hwfr1 Hbl1 Hbr1 Hpl1 Hpr1 Htl1 Htr1]; subst.
      induction a2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
      + simpl in Hp. destruct (fast_eq (Branch p1 b1 l1 r1) Empty); discriminate.
      + simpl in Hp. destruct (fast_eq (Branch p1 b1 l1 r1) (Leaf k2 v2)); [discriminate |].
        destruct (match_prefix (encode_key k2) p1 b1) eqn:Hmp; [| discriminate].
        destruct (Z.testbit (encode_key k2) b1) eqn:Hbit.
        * simpl in Hp. destruct (IHr1 (Leaf k2 v2) (wf_some r1 Hwfr1) Hwa2 Hp) as [b [o1 [o2 [F1 [F2 Hd]]]]].
          exists b, o1, o2. repeat split; try assumption.
          pose proof (wf_ne_find_r p1 b1 l1 r1 Hne1 b o1 F1) as [_ Hbk].
          unfold pt_find. simpl. rewrite Hbk. exact F1.
        * rewrite orb_false_r in Hp. destruct (IHl1 (Leaf k2 v2) (wf_some l1 Hwfl1) Hwa2 Hp) as [b [o1 [o2 [F1 [F2 Hd]]]]].
          exists b, o1, o2. repeat split; try assumption.
          pose proof (wf_ne_find_l p1 b1 l1 r1 Hne1 b o1 F1) as [_ Hbk].
          unfold pt_find. simpl. rewrite Hbk. exact F1.
      + inversion Hwa2 as [| ? Hne2]; subst.
        inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
        simpl in Hp. destruct (fast_eq (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)); [discriminate |].
        destruct (Z.eqb b1 b2 && Z.eqb p1 p2) eqn:Hsame.
        * apply andb_true_iff in Hsame. destruct Hsame as [Hb_eq Hp_eq].
          apply Z.eqb_eq in Hb_eq. apply Z.eqb_eq in Hp_eq. subst b2 p2.
          apply orb_true_iff in Hp. destruct Hp as [Hl | Hr].
          -- destruct (IHl1 l2 (wf_some l1 Hwfl1) (wf_some l2 Hwfl2) Hl) as [b [o1 [o2 [F1 [F2 Hd]]]]].
             exists b, o1, o2.
             pose proof (wf_ne_find_l p1 b1 l1 r1 Hne1 b o1 F1) as [_ Hbk].
             repeat split; try assumption; unfold pt_find; simpl; rewrite Hbk; assumption.
          -- destruct (IHr1 r2 (wf_some r1 Hwfr1) (wf_some r2 Hwfr2) Hr) as [b [o1 [o2 [F1 [F2 Hd]]]]].
             exists b, o1, o2.
             pose proof (wf_ne_find_r p1 b1 l1 r1 Hne1 b o1 F1) as [_ Hbk].
             repeat split; try assumption; unfold pt_find; simpl; rewrite Hbk; assumption.
        * destruct ((b2 <? b1) && match_prefix p2 p1 b1) eqn:H1gt2.
          -- destruct (Z.testbit p2 b1) eqn:Hbit2.
             ++ simpl in Hp.
                destruct (IHr1 (Branch p2 b2 l2 r2) (wf_some r1 Hwfr1) Hwa2 Hp) as [b [o1 [o2 [F1 [F2 Hd]]]]].
                exists b, o1, o2.
                pose proof (wf_ne_find_r p1 b1 l1 r1 Hne1 b o1 F1) as [_ Hbk].
                repeat split; try assumption; unfold pt_find; simpl; rewrite Hbk; exact F1.
             ++ rewrite orb_false_r in Hp.
                destruct (IHl1 (Branch p2 b2 l2 r2) (wf_some l1 Hwfl1) Hwa2 Hp) as [b [o1 [o2 [F1 [F2 Hd]]]]].
                exists b, o1, o2.
                pose proof (wf_ne_find_l p1 b1 l1 r1 Hne1 b o1 F1) as [_ Hbk].
                repeat split; try assumption; unfold pt_find; simpl; rewrite Hbk; exact F1.
          -- destruct ((b1 <? b2) && match_prefix p1 p2 b2) eqn:H2gt1; [| discriminate].
             destruct (Z.testbit p1 b2) eqn:Hbit1.
             ++ simpl in Hp.
                destruct (IHr2 (wf_some r2 Hwfr2) Hp) as [b [o1 [o2 [F1 [F2 Hd]]]]].
                exists b, o1, o2.
                pose proof (wf_ne_find_r p2 b2 l2 r2 Hne2 b o2 F2) as [_ Hbk].
                repeat split; try assumption; unfold pt_find; simpl; rewrite Hbk; exact F2.
             ++ rewrite orb_false_r in Hp.
                destruct (IHl2 (wf_some l2 Hwfl2) Hp) as [b [o1 [o2 [F1 [F2 Hd]]]]].
                exists b, o1, o2.
                pose proof (wf_ne_find_l p2 b2 l2 r2 Hne2 b o2 F2) as [_ Hbk].
                repeat split; try assumption; unfold pt_find; simpl; rewrite Hbk; exact F2. }
  destruct (Hgen m1 m2 H1 H2 Hc) as [b [o1 [o2 [F1 [F2 Hd]]]]].
  unfold dec in Hd. destruct (val_fast_eq o1 o2); [discriminate |].
  destruct (om_narrow_reinterpret le o1 o2) as [| om] eqn:En; [| discriminate].
  exists b, o1, o2. auto.
Qed.

Lemma bw_narrow_merge_hc_spec : forall intern fast_eq val_fast_eq le m1 m2,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_ptree m1 -> wf_ptree m2 ->
  wf_ptree (bw_narrow_merge_hc intern fast_eq val_fast_eq le m1 m2) /\
  forall k,
    match pt_find k m1, pt_find k m2 with
    | None, None => pt_find k (bw_narrow_merge_hc intern fast_eq val_fast_eq le m1 m2) = None
    | Some o1, None => pt_find k (bw_narrow_merge_hc intern fast_eq val_fast_eq le m1 m2) = Some o1
    | None, Some o2 => pt_find k (bw_narrow_merge_hc intern fast_eq val_fast_eq le m1 m2) = Some o2
    | Some o1, Some o2 =>
        (o1 = o2 /\ pt_find k (bw_narrow_merge_hc intern fast_eq val_fast_eq le m1 m2) = Some o1) \/
        pt_find k (bw_narrow_merge_hc intern fast_eq val_fast_eq le m1 m2) =
          match om_narrow_reinterpret le o1 o2 with Value om => Some om | Bottom => None end
    end.
Proof.
  intros intern fast_eq val_fast_eq le m1 m2 Hintern Hfeq Hvfeq H1 H2.
  unfold bw_narrow_merge_hc.
  set (dec := fun (_ : Z) o1 o2 =>
         if val_fast_eq o1 o2 then Some o1
         else match om_narrow_reinterpret le o1 o2 with Value om => Some om | Bottom => None end).
  revert m2 H2. induction m1 as [| k1 v1 | p1 b1 l1 IHl1 r1 IHr1]; intros m2 H2.
  - assert (Hunf : pt_generic_merge_hc intern
                     (fun a b => if fast_eq a b then Some a else None)
                     (fun t => t) (fun t => t) dec Empty m2 =
                   if fast_eq Empty m2 then Empty else m2)
      by (destruct m2; simpl; destruct (fast_eq Empty _); reflexivity).
    rewrite Hunf. destruct (fast_eq Empty m2) eqn:E.
    + split; [constructor |]. intro k. rewrite <- (Hfeq Empty m2 E k). reflexivity.
    + split; [exact H2 |]. intro k. destruct (pt_find k m2); reflexivity.
  - induction m2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
    + simpl. destruct (fast_eq (Leaf k1 v1) Empty) eqn:E.
      * split; [exact H1 |]. intro k. rewrite (Hfeq _ _ E k). reflexivity.
      * split; [exact H1 |]. intro k. destruct (pt_find k (Leaf k1 v1)); reflexivity.
    + simpl. destruct (fast_eq (Leaf k1 v1) (Leaf k2 v2)) eqn:E.
      * split; [exact H1 |]. intro k. rewrite <- (Hfeq _ _ E k).
        destruct (pt_find k (Leaf k1 v1)); [left; auto | reflexivity].
      * destruct (Z.eqb k1 k2) eqn:Hk.
        -- apply Z.eqb_eq in Hk. subst k2.
           unfold dec. destruct (val_fast_eq v1 v2) eqn:Ev.
           ++ apply Hvfeq in Ev. subst v2. rewrite Hintern.
              split; [apply wf_some; constructor |].
              intro k. unfold pt_find. simpl.
              destruct (Z.eqb k k1); [left; auto | reflexivity].
           ++ destruct (om_narrow_reinterpret le v1 v2) as [| om] eqn:En.
              ** split; [constructor |].
                 intro k. unfold pt_find. simpl.
                 destruct (Z.eqb k k1); [right; rewrite En; reflexivity | reflexivity].
              ** rewrite Hintern. split; [apply wf_some; constructor |].
                 intro k. unfold pt_find. simpl.
                 destruct (Z.eqb k k1); [right; rewrite En; reflexivity | reflexivity].
        -- apply Z.eqb_neq in Hk.
           assert (Hres : wf_ptree (join_opt_hc intern (encode_key k1) (Leaf k1 v1)
                                                        (encode_key k2) (Leaf k2 v2)) /\
                          forall k, pt_find k (join_opt_hc intern (encode_key k1) (Leaf k1 v1)
                                                                  (encode_key k2) (Leaf k2 v2)) =
                                    merge_spec (fun _ v => Some v) (fun _ v => Some v) dec k
                                      (pt_find k (Leaf k1 v1)) (pt_find k (Leaf k2 v2))).
           { apply (join_opt_disjoint_spec intern (fun t => t) (fun t => t) dec
                      (fun _ v => Some v) (fun _ v => Some v) (Leaf k1 v1) (Leaf k2 v2));
               try assumption; try constructor; simpl;
               try (intro Heq; apply Hk, encode_key_inj, Heq);
               try (pose proof (branch_bit_nonneg (encode_key k1) (encode_key k2)); lia);
               try (intro k0; destruct (pt_find k0 _); reflexivity). }
           destruct Hres as [Hwf Hfind]. split; [exact Hwf |].
           intro k. rewrite Hfind. unfold merge_spec, dec.
           destruct (pt_find k (Leaf k1 v1)) as [a|], (pt_find k (Leaf k2 v2)) as [b|]; try reflexivity.
           destruct (val_fast_eq a b) eqn:Ev; [left; split; [apply Hvfeq; exact Ev | reflexivity] | right; reflexivity].
    + inversion H2 as [| ? Hne2]; subst.
      inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
      simpl. destruct (fast_eq (Leaf k1 v1) (Branch p2 b2 l2 r2)) eqn:E.
      * split; [exact H1 |]. intro k. rewrite <- (Hfeq _ _ E k).
        destruct (pt_find k (Leaf k1 v1)); [left; auto | reflexivity].
      * destruct (match_prefix (encode_key k1) p2 b2) eqn:Hmp.
        -- destruct (Z.testbit (encode_key k1) b2) eqn:Hbit1.
           ++ destruct (IHr2 (wf_some r2 Hwfr2)) as [Hwfr_m Hfr_m].
              assert (Hkr : forall k v, pt_find k (pt_generic_merge_hc intern
                              (fun a b => if fast_eq a b then Some a else None)
                              (fun t => t) (fun t => t) dec (Leaf k1 v1) r2) = Some v ->
                            match_prefix (encode_key k) p2 b2 = true /\ Z.testbit (encode_key k) b2 = true).
              { intros k v Hf. specialize (Hfr_m k).
                destruct (pt_find k (Leaf k1 v1)) as [a|] eqn:Ha;
                destruct (pt_find k r2) as [b|] eqn:Hb; try congruence.
                - eapply wf_ne_find_r; eauto.
                - unfold pt_find in Ha. simpl in Ha.
                  destruct (Z.eqb k k1) eqn:Ek; [| discriminate].
                  apply Z.eqb_eq in Ek. subst k. split; assumption.
                - eapply wf_ne_find_r; eauto. }
              split; [apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfl2 | intros k v Hf; eapply wf_ne_find_l; eauto] |].
              intro k. rewrite pt_find_mk_branch_hc; try assumption;
                [| intros k0 v0 Hf0; eapply wf_ne_find_l; eauto
                 | intros k0 v0 Hf0; apply (proj2 (Hkr k0 v0 Hf0))].
              destruct (Z.testbit (encode_key k) b2) eqn:Ek.
              ** unfold pt_find. simpl. rewrite Ek. apply Hfr_m.
              ** assert (Ha : pt_find k (Leaf k1 v1) = None).
                 { unfold pt_find. simpl.
                   destruct (Z.eqb k k1) eqn:E1; [apply Z.eqb_eq in E1; subst; congruence | reflexivity]. }
                 rewrite Ha. unfold pt_find. simpl. rewrite Ek.
                 destruct (pt_find_aux k (encode_key k) l2); reflexivity.
           ++ destruct (IHl2 (wf_some l2 Hwfl2)) as [Hwfl_m Hfl_m].
              assert (Hkl : forall k v, pt_find k (pt_generic_merge_hc intern
                              (fun a b => if fast_eq a b then Some a else None)
                              (fun t => t) (fun t => t) dec (Leaf k1 v1) l2) = Some v ->
                            match_prefix (encode_key k) p2 b2 = true /\ Z.testbit (encode_key k) b2 = false).
              { intros k v Hf. specialize (Hfl_m k).
                destruct (pt_find k (Leaf k1 v1)) as [a|] eqn:Ha;
                destruct (pt_find k l2) as [b|] eqn:Hb; try congruence.
                - eapply wf_ne_find_l; eauto.
                - unfold pt_find in Ha. simpl in Ha.
                  destruct (Z.eqb k k1) eqn:Ek; [| discriminate].
                  apply Z.eqb_eq in Ek. subst k. split; assumption.
                - eapply wf_ne_find_l; eauto. }
              split; [apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfr2 | intros k v Hf; eapply wf_ne_find_r; eauto] |].
              intro k. rewrite pt_find_mk_branch_hc; try assumption;
                [| intros k0 v0 Hf0; apply (proj2 (Hkl k0 v0 Hf0))
                 | intros k0 v0 Hf0; eapply wf_ne_find_r; eauto].
              destruct (Z.testbit (encode_key k) b2) eqn:Ek.
              ** assert (Ha : pt_find k (Leaf k1 v1) = None).
                 { unfold pt_find. simpl.
                   destruct (Z.eqb k k1) eqn:E1; [apply Z.eqb_eq in E1; subst; congruence | reflexivity]. }
                 rewrite Ha. unfold pt_find. simpl. rewrite Ek.
                 destruct (pt_find_aux k (encode_key k) r2); reflexivity.
              ** unfold pt_find. simpl. rewrite Ek. apply Hfl_m.
        -- assert (Hneq : encode_key k1 <> p2).
           { intro Heq. rewrite <- Heq in Hmp, Hmp2.
             unfold match_prefix in Hmp. rewrite Hmp2, Z.eqb_refl in Hmp. discriminate. }
           assert (Hlt_b : b2 < branch_bit (encode_key k1) p2).
           { apply branch_bit_gt_of_prefix_mismatch; try assumption; [apply encode_key_nonneg |].
             rewrite Hmp2. unfold match_prefix in Hmp. apply Z.eqb_neq. exact Hmp. }
           assert (Hres : wf_ptree (join_opt_hc intern (encode_key k1) (Leaf k1 v1) p2 (Branch p2 b2 l2 r2)) /\
                          forall k, pt_find k (join_opt_hc intern (encode_key k1) (Leaf k1 v1) p2 (Branch p2 b2 l2 r2)) =
                                    merge_spec (fun _ v => Some v) (fun _ v => Some v) dec k
                                      (pt_find k (Leaf k1 v1)) (pt_find k (Branch p2 b2 l2 r2))).
           { apply (join_opt_disjoint_spec intern (fun t => t) (fun t => t) dec
                      (fun _ v => Some v) (fun _ v => Some v) (Leaf k1 v1) (Branch p2 b2 l2 r2));
               try assumption; try constructor; simpl; try lia;
               try (intro k0; destruct (pt_find k0 _); reflexivity). }
           destruct Hres as [Hwf Hfind]. split; [exact Hwf |].
           intro k. rewrite Hfind. unfold merge_spec, dec.
           destruct (pt_find k (Leaf k1 v1)) as [a|], (pt_find k (Branch p2 b2 l2 r2)) as [b|]; try reflexivity.
           destruct (val_fast_eq a b) eqn:Ev; [left; split; [apply Hvfeq; exact Ev | reflexivity] | right; reflexivity].
  - inversion H1 as [| ? Hne1]; subst.
    inversion Hne1 as [| ? ? ? ? Hb1 Hp1 Hmp1 Hwfl1 Hwfr1 Hbl1 Hbr1 Hpl1 Hpr1 Htl1 Htr1]; subst.
    induction m2 as [| k2 v2 | p2 b2 l2 IHl2 r2 IHr2].
    + simpl. destruct (fast_eq (Branch p1 b1 l1 r1) Empty) eqn:E.
      * split; [exact H1 |]. intro k. rewrite (Hfeq _ _ E k). reflexivity.
      * split; [exact H1 |]. intro k. destruct (pt_find k (Branch p1 b1 l1 r1)); reflexivity.
    + simpl. destruct (fast_eq (Branch p1 b1 l1 r1) (Leaf k2 v2)) eqn:E.
      * split; [exact H1 |]. intro k. rewrite <- (Hfeq _ _ E k).
        destruct (pt_find k (Branch p1 b1 l1 r1)); [left; auto | reflexivity].
      * destruct (match_prefix (encode_key k2) p1 b1) eqn:Hmp.
        -- destruct (Z.testbit (encode_key k2) b1) eqn:Hbit2.
           ++ destruct (IHr1 (wf_some r1 Hwfr1) (Leaf k2 v2) H2) as [Hwfr_m Hfr_m].
              assert (Hkr : forall k v, pt_find k (pt_generic_merge_hc intern
                              (fun a b => if fast_eq a b then Some a else None)
                              (fun t => t) (fun t => t) dec r1 (Leaf k2 v2)) = Some v ->
                            match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = true).
              { intros k v Hf. specialize (Hfr_m k).
                destruct (pt_find k r1) as [a|] eqn:Ha;
                destruct (pt_find k (Leaf k2 v2)) as [b|] eqn:Hb; try congruence.
                - eapply wf_ne_find_r; eauto.
                - eapply wf_ne_find_r; eauto.
                - unfold pt_find in Hb. simpl in Hb.
                  destruct (Z.eqb k k2) eqn:Ek; [| discriminate].
                  apply Z.eqb_eq in Ek. subst k. split; assumption. }
              split; [apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfl1 | intros k v Hf; eapply wf_ne_find_l; eauto] |].
              intro k. rewrite pt_find_mk_branch_hc; try assumption;
                [| intros k0 v0 Hf0; eapply wf_ne_find_l; eauto
                 | intros k0 v0 Hf0; apply (proj2 (Hkr k0 v0 Hf0))].
              destruct (Z.testbit (encode_key k) b1) eqn:Ek.
              ** unfold pt_find. simpl. rewrite Ek. apply Hfr_m.
              ** assert (Hb : pt_find k (Leaf k2 v2) = None).
                 { unfold pt_find. simpl.
                   destruct (Z.eqb k k2) eqn:E2; [apply Z.eqb_eq in E2; subst; congruence | reflexivity]. }
                 rewrite Hb. unfold pt_find. simpl. rewrite Ek.
                 destruct (pt_find_aux k (encode_key k) l1); reflexivity.
           ++ destruct (IHl1 (wf_some l1 Hwfl1) (Leaf k2 v2) H2) as [Hwfl_m Hfl_m].
              assert (Hkl : forall k v, pt_find k (pt_generic_merge_hc intern
                              (fun a b => if fast_eq a b then Some a else None)
                              (fun t => t) (fun t => t) dec l1 (Leaf k2 v2)) = Some v ->
                            match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = false).
              { intros k v Hf. specialize (Hfl_m k).
                destruct (pt_find k l1) as [a|] eqn:Ha;
                destruct (pt_find k (Leaf k2 v2)) as [b|] eqn:Hb; try congruence.
                - eapply wf_ne_find_l; eauto.
                - eapply wf_ne_find_l; eauto.
                - unfold pt_find in Hb. simpl in Hb.
                  destruct (Z.eqb k k2) eqn:Ek; [| discriminate].
                  apply Z.eqb_eq in Ek. subst k. split; assumption. }
              split; [apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfr1 | intros k v Hf; eapply wf_ne_find_r; eauto] |].
              intro k. rewrite pt_find_mk_branch_hc; try assumption;
                [| intros k0 v0 Hf0; apply (proj2 (Hkl k0 v0 Hf0))
                 | intros k0 v0 Hf0; eapply wf_ne_find_r; eauto].
              destruct (Z.testbit (encode_key k) b1) eqn:Ek.
              ** assert (Hb : pt_find k (Leaf k2 v2) = None).
                 { unfold pt_find. simpl.
                   destruct (Z.eqb k k2) eqn:E2; [apply Z.eqb_eq in E2; subst; congruence | reflexivity]. }
                 rewrite Hb. unfold pt_find. simpl. rewrite Ek.
                 destruct (pt_find_aux k (encode_key k) r1); reflexivity.
              ** unfold pt_find. simpl. rewrite Ek. apply Hfl_m.
        -- assert (Hneq : p1 <> encode_key k2).
           { intro Heq. rewrite Heq in Hmp, Hmp1.
             unfold match_prefix in Hmp. rewrite Hmp1, Z.eqb_refl in Hmp. discriminate. }
           assert (Hlt_b : b1 < branch_bit p1 (encode_key k2)).
           { apply branch_bit_gt_of_prefix_mismatch; try assumption; [apply encode_key_nonneg |].
             rewrite Hmp1. unfold match_prefix in Hmp.
             intro Heq. apply Z.eqb_neq in Hmp. apply Hmp. symmetry. exact Heq. }
           assert (Hres : wf_ptree (join_opt_hc intern p1 (Branch p1 b1 l1 r1) (encode_key k2) (Leaf k2 v2)) /\
                          forall k, pt_find k (join_opt_hc intern p1 (Branch p1 b1 l1 r1) (encode_key k2) (Leaf k2 v2)) =
                                    merge_spec (fun _ v => Some v) (fun _ v => Some v) dec k
                                      (pt_find k (Branch p1 b1 l1 r1)) (pt_find k (Leaf k2 v2))).
           { apply (join_opt_disjoint_spec intern (fun t => t) (fun t => t) dec
                      (fun _ v => Some v) (fun _ v => Some v) (Branch p1 b1 l1 r1) (Leaf k2 v2));
               try assumption; try constructor; simpl; try lia;
               try (intro k0; destruct (pt_find k0 _); reflexivity). }
           destruct Hres as [Hwf Hfind]. split; [exact Hwf |].
           intro k. rewrite Hfind. unfold merge_spec, dec.
           destruct (pt_find k (Branch p1 b1 l1 r1)) as [a|], (pt_find k (Leaf k2 v2)) as [b|]; try reflexivity.
           destruct (val_fast_eq a b) eqn:Ev; [left; split; [apply Hvfeq; exact Ev | reflexivity] | right; reflexivity].
    + inversion H2 as [| ? Hne2]; subst.
      inversion Hne2 as [| ? ? ? ? Hb2 Hp2 Hmp2 Hwfl2 Hwfr2 Hbl2 Hbr2 Hpl2 Hpr2 Htl2 Htr2]; subst.
      simpl. destruct (fast_eq (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2)) eqn:E.
      * split; [exact H1 |]. intro k. rewrite <- (Hfeq _ _ E k).
        destruct (pt_find k (Branch p1 b1 l1 r1)); [left; auto | reflexivity].
      * destruct (Z.eqb b1 b2 && Z.eqb p1 p2) eqn:Hsame.
        -- apply andb_true_iff in Hsame. destruct Hsame as [Hb_eq Hp_eq].
           apply Z.eqb_eq in Hb_eq. apply Z.eqb_eq in Hp_eq. subst b2 p2.
           destruct (IHl1 (wf_some l1 Hwfl1) l2 (wf_some l2 Hwfl2)) as [Hwfl_m Hfl_m].
           destruct (IHr1 (wf_some r1 Hwfr1) r2 (wf_some r2 Hwfr2)) as [Hwfr_m Hfr_m].
           assert (Hkl : forall k v, pt_find k (pt_generic_merge_hc intern
                           (fun a b => if fast_eq a b then Some a else None)
                           (fun t => t) (fun t => t) dec l1 l2) = Some v ->
                         match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = false).
           { intros k v Hf. specialize (Hfl_m k).
             destruct (pt_find k l1) as [a|] eqn:Ha; destruct (pt_find k l2) as [b|] eqn:Hb;
               try (eapply wf_ne_find_l; [exact Hne1 | exact Ha]);
               try (eapply wf_ne_find_l; [exact Hne2 | exact Hb]);
               congruence. }
           assert (Hkr : forall k v, pt_find k (pt_generic_merge_hc intern
                           (fun a b => if fast_eq a b then Some a else None)
                           (fun t => t) (fun t => t) dec r1 r2) = Some v ->
                         match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = true).
           { intros k v Hf. specialize (Hfr_m k).
             destruct (pt_find k r1) as [a|] eqn:Ha; destruct (pt_find k r2) as [b|] eqn:Hb;
               try (eapply wf_ne_find_r; [exact Hne1 | exact Ha]);
               try (eapply wf_ne_find_r; [exact Hne2 | exact Hb]);
               congruence. }
           split; [apply wf_mk_branch_hc; assumption |].
           intro k. rewrite pt_find_mk_branch_hc; try assumption;
             [| intros k0 v0 Hf0; apply (proj2 (Hkl k0 v0 Hf0))
              | intros k0 v0 Hf0; apply (proj2 (Hkr k0 v0 Hf0))].
           unfold pt_find. simpl.
           destruct (Z.testbit (encode_key k) b1); [apply Hfr_m | apply Hfl_m].
        -- destruct ((b2 <? b1) && match_prefix p2 p1 b1) eqn:H1gt2.
           ++ apply andb_true_iff in H1gt2. destruct H1gt2 as [Hlt Hmp21].
              apply Z.ltb_lt in Hlt.
              destruct (Z.testbit p2 b1) eqn:Hbit2.
              ** destruct (IHr1 (wf_some r1 Hwfr1) (Branch p2 b2 l2 r2) H2) as [Hwfr_m Hfr_m].
                 assert (Hkr : forall k v, pt_find k (pt_generic_merge_hc intern
                                 (fun a b => if fast_eq a b then Some a else None)
                                 (fun t => t) (fun t => t) dec r1 (Branch p2 b2 l2 r2)) = Some v ->
                               match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = true).
                 { intros k v Hf. specialize (Hfr_m k).
                   destruct (pt_find k r1) as [a|] eqn:Ha;
                   destruct (pt_find k (Branch p2 b2 l2 r2)) as [b|] eqn:Hb;
                     try (eapply wf_ne_find_r; [exact Hne1 | exact Ha]); [| congruence].
                   pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k b Hb) as [Mp Bit].
                   simpl in Bit. rewrite Hbit2 in Bit. split; assumption. }
                 split; [apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfl1 | intros k v Hf; eapply wf_ne_find_l; eauto] |].
                 intro k. rewrite pt_find_mk_branch_hc; try assumption;
                   [| intros k0 v0 Hf0; eapply wf_ne_find_l; eauto
                    | intros k0 v0 Hf0; apply (proj2 (Hkr k0 v0 Hf0))].
                 destruct (Z.testbit (encode_key k) b1) eqn:Ek.
                 --- unfold pt_find. simpl. rewrite Ek. apply Hfr_m.
                 --- assert (Hnone2 : pt_find k (Branch p2 b2 l2 r2) = None).
                     { destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2; [| reflexivity].
                       pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [_ Bit].
                       simpl in Bit. congruence. }
                     rewrite Hnone2. unfold pt_find. simpl. rewrite Ek.
                     destruct (pt_find_aux k (encode_key k) l1); reflexivity.
              ** destruct (IHl1 (wf_some l1 Hwfl1) (Branch p2 b2 l2 r2) H2) as [Hwfl_m Hfl_m].
                 assert (Hkl : forall k v, pt_find k (pt_generic_merge_hc intern
                                 (fun a b => if fast_eq a b then Some a else None)
                                 (fun t => t) (fun t => t) dec l1 (Branch p2 b2 l2 r2)) = Some v ->
                               match_prefix (encode_key k) p1 b1 = true /\ Z.testbit (encode_key k) b1 = false).
                 { intros k v Hf. specialize (Hfl_m k).
                   destruct (pt_find k l1) as [a|] eqn:Ha;
                   destruct (pt_find k (Branch p2 b2 l2 r2)) as [b|] eqn:Hb;
                     try (eapply wf_ne_find_l; [exact Hne1 | exact Ha]); [| congruence].
                   pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k b Hb) as [Mp Bit].
                   simpl in Bit. rewrite Hbit2 in Bit. split; assumption. }
                 split; [apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfr1 | intros k v Hf; eapply wf_ne_find_r; eauto] |].
                 intro k. rewrite pt_find_mk_branch_hc; try assumption;
                   [| intros k0 v0 Hf0; apply (proj2 (Hkl k0 v0 Hf0))
                    | intros k0 v0 Hf0; eapply wf_ne_find_r; eauto].
                 destruct (Z.testbit (encode_key k) b1) eqn:Ek.
                 --- assert (Hnone2 : pt_find k (Branch p2 b2 l2 r2) = None).
                     { destruct (pt_find k (Branch p2 b2 l2 r2)) as [v2|] eqn:Hv2; [| reflexivity].
                       pose proof (wf_ne_find_match_prefix_above _ p1 b1 Hne2 Hb1 Hp1 Hmp1 Hlt Hmp21 k v2 Hv2) as [_ Bit].
                       simpl in Bit. congruence. }
                     rewrite Hnone2. unfold pt_find. simpl. rewrite Ek.
                     destruct (pt_find_aux k (encode_key k) r1); reflexivity.
                 --- unfold pt_find. simpl. rewrite Ek. apply Hfl_m.
           ++ destruct ((b1 <? b2) && match_prefix p1 p2 b2) eqn:H2gt1.
              ** apply andb_true_iff in H2gt1. destruct H2gt1 as [Hlt Hmp12].
                 apply Z.ltb_lt in Hlt.
                 destruct (Z.testbit p1 b2) eqn:Hbit1.
                 --- destruct (IHr2 (wf_some r2 Hwfr2)) as [Hwfr_m Hfr_m].
                     assert (Hkr : forall k v, pt_find k (pt_generic_merge_hc intern
                                     (fun a b => if fast_eq a b then Some a else None)
                                     (fun t => t) (fun t => t) dec (Branch p1 b1 l1 r1) r2) = Some v ->
                                   match_prefix (encode_key k) p2 b2 = true /\ Z.testbit (encode_key k) b2 = true).
                     { intros k v Hf. specialize (Hfr_m k).
                       destruct (pt_find k (Branch p1 b1 l1 r1)) as [a|] eqn:Ha;
                       destruct (pt_find k r2) as [b|] eqn:Hb;
                         try (eapply wf_ne_find_r; [exact Hne2 | exact Hb]); [| congruence].
                       pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k a Ha) as [Mp Bit].
                       simpl in Bit. rewrite Hbit1 in Bit. split; assumption. }
                     split; [apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfl2 | intros k v Hf; eapply wf_ne_find_l; eauto] |].
                     intro k. rewrite pt_find_mk_branch_hc; try assumption;
                       [| intros k0 v0 Hf0; eapply wf_ne_find_l; eauto
                        | intros k0 v0 Hf0; apply (proj2 (Hkr k0 v0 Hf0))].
                     destruct (Z.testbit (encode_key k) b2) eqn:Ek.
                     +++ unfold pt_find. simpl. rewrite Ek. apply Hfr_m.
                     +++ assert (Hnone1 : pt_find k (Branch p1 b1 l1 r1) = None).
                         { destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                           pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [_ Bit].
                           simpl in Bit. congruence. }
                         rewrite Hnone1. unfold pt_find. simpl. rewrite Ek.
                         destruct (pt_find_aux k (encode_key k) l2); reflexivity.
                 --- destruct (IHl2 (wf_some l2 Hwfl2)) as [Hwfl_m Hfl_m].
                     assert (Hkl : forall k v, pt_find k (pt_generic_merge_hc intern
                                     (fun a b => if fast_eq a b then Some a else None)
                                     (fun t => t) (fun t => t) dec (Branch p1 b1 l1 r1) l2) = Some v ->
                                   match_prefix (encode_key k) p2 b2 = true /\ Z.testbit (encode_key k) b2 = false).
                     { intros k v Hf. specialize (Hfl_m k).
                       destruct (pt_find k (Branch p1 b1 l1 r1)) as [a|] eqn:Ha;
                       destruct (pt_find k l2) as [b|] eqn:Hb;
                         try (eapply wf_ne_find_l; [exact Hne2 | exact Hb]); [| congruence].
                       pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k a Ha) as [Mp Bit].
                       simpl in Bit. rewrite Hbit1 in Bit. split; assumption. }
                     split; [apply wf_mk_branch_hc; try assumption; [apply wf_some; exact Hwfr2 | intros k v Hf; eapply wf_ne_find_r; eauto] |].
                     intro k. rewrite pt_find_mk_branch_hc; try assumption;
                       [| intros k0 v0 Hf0; apply (proj2 (Hkl k0 v0 Hf0))
                        | intros k0 v0 Hf0; eapply wf_ne_find_r; eauto].
                     destruct (Z.testbit (encode_key k) b2) eqn:Ek.
                     +++ assert (Hnone1 : pt_find k (Branch p1 b1 l1 r1) = None).
                         { destruct (pt_find k (Branch p1 b1 l1 r1)) as [v1|] eqn:Hv1; [| reflexivity].
                           pose proof (wf_ne_find_match_prefix_above _ p2 b2 Hne1 Hb2 Hp2 Hmp2 Hlt Hmp12 k v1 Hv1) as [_ Bit].
                           simpl in Bit. congruence. }
                         rewrite Hnone1. unfold pt_find. simpl. rewrite Ek.
                         destruct (pt_find_aux k (encode_key k) r2); reflexivity.
                     +++ unfold pt_find. simpl. rewrite Ek. apply Hfl_m.
              ** assert (Hdisj_bb : p1 <> p2 /\ b1 < branch_bit p1 p2 /\ b2 < branch_bit p1 p2).
                 { destruct (Z.lt_trichotomy b1 b2) as [Hlt | [Heq | Hgt]].
                   - assert (Hltb : (b1 <? b2) = true) by (apply Z.ltb_lt; exact Hlt).
                     rewrite Hltb in H2gt1. simpl in H2gt1.
                     assert (Hmne : mask_prefix p1 b2 <> mask_prefix p2 b2).
                     { rewrite Hmp2. unfold match_prefix in H2gt1. apply Z.eqb_neq. exact H2gt1. }
                     assert (Hbb : b2 < branch_bit p1 p2) by (apply branch_bit_gt_of_prefix_mismatch; assumption).
                     repeat split; [congruence | lia | exact Hbb].
                   - subst b2. rewrite Z.eqb_refl in Hsame. simpl in Hsame.
                     apply Z.eqb_neq in Hsame.
                     assert (Hmne : mask_prefix p1 b1 <> mask_prefix p2 b1) by (rewrite Hmp1, Hmp2; exact Hsame).
                     assert (Hbb : b1 < branch_bit p1 p2) by (apply branch_bit_gt_of_prefix_mismatch; assumption).
                     repeat split; assumption.
                   - assert (Hltb : (b2 <? b1) = true) by (apply Z.ltb_lt; exact Hgt).
                     rewrite Hltb in H1gt2. simpl in H1gt2.
                     assert (Hmne : mask_prefix p1 b1 <> mask_prefix p2 b1).
                     { rewrite Hmp1. unfold match_prefix in H1gt2.
                       intro Heq. apply Z.eqb_neq in H1gt2. apply H1gt2. symmetry. exact Heq. }
                     assert (Hbb : b1 < branch_bit p1 p2) by (apply branch_bit_gt_of_prefix_mismatch; assumption).
                     repeat split; [congruence | exact Hbb | lia]. }
                 destruct Hdisj_bb as [Hpneq [Hlt1 Hlt2]].
                 assert (Hres : wf_ptree (join_opt_hc intern p1 (Branch p1 b1 l1 r1) p2 (Branch p2 b2 l2 r2)) /\
                                forall k, pt_find k (join_opt_hc intern p1 (Branch p1 b1 l1 r1) p2 (Branch p2 b2 l2 r2)) =
                                          merge_spec (fun _ v => Some v) (fun _ v => Some v) dec k
                                            (pt_find k (Branch p1 b1 l1 r1)) (pt_find k (Branch p2 b2 l2 r2))).
                 { apply (join_opt_disjoint_spec intern (fun t => t) (fun t => t) dec
                            (fun _ v => Some v) (fun _ v => Some v) (Branch p1 b1 l1 r1) (Branch p2 b2 l2 r2));
                     try assumption; simpl; try assumption;
                     try (intro k0; destruct (pt_find k0 _); reflexivity). }
                 destruct Hres as [Hwf Hfind]. split; [exact Hwf |].
                 intro k. rewrite Hfind. unfold merge_spec, dec.
                 destruct (pt_find k (Branch p1 b1 l1 r1)) as [a|],
                          (pt_find k (Branch p2 b2 l2 r2)) as [b|]; try reflexivity.
                 destruct (val_fast_eq a b) eqn:Ev;
                   [left; split; [apply Hvfeq; exact Ev | reflexivity] | right; reflexivity].
Qed.

Theorem bw_narrow_hc_wf : forall intern fast_eq val_fast_eq env le st1 st2,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_bw_state env st1 -> wf_bw_state env st2 ->
  wf_bw_state env (bw_narrow_hc intern fast_eq val_fast_eq env le st1 st2).
Proof.
  intros intern fast_eq val_fast_eq env le [| | m1] [| | m2] Hintern Hfeq Hvfeq H1 H2;
    simpl; try exact Logic.I; try assumption.
  destruct (fast_eq m1 m2); [exact H1 |].
  destruct (bw_narrow_collapses_hc fast_eq val_fast_eq env le m1 m2); [exact Logic.I |].
  destruct H1 as [Hw1 Hb1]. destruct H2 as [Hw2 Hb2].
  destruct (bw_narrow_merge_hc_spec intern fast_eq val_fast_eq le m1 m2 Hintern Hfeq Hvfeq Hw1 Hw2)
    as [Hw' Hfind].
  split; [exact Hw' |].
  intros b om H. specialize (Hfind b).
  destruct (pt_find b m1) as [o1 |] eqn:E1, (pt_find b m2) as [o2 |] eqn:E2;
    try congruence.
  - destruct Hfind as [[_ Hsame] | Hnar].
    + rewrite H in Hsame. inversion Hsame; subst om. exact (Hb1 b o1 E1).
    + rewrite H in Hnar.
      destruct (om_narrow_reinterpret le o1 o2) as [| om'] eqn:En; [discriminate |].
      inversion Hnar; subst om'.
      destruct (Hb1 b o1 E1) as (Hb & Ho1 & Hz1).
      destruct (Hb2 b o2 E2) as (_ & Ho2 & Hz2).
      split; [exact Hb |].
      split; [eapply om_narrow_reinterpret_wf; [exact Ho1 | exact Ho2 | exact En] |].
      rewrite (om_narrow_reinterpret_size _ _ _ _ Ho1 Ho2 En). exact Hz1.
  - rewrite H in Hfind. inversion Hfind; subst om. exact (Hb1 b o1 E1).
  - rewrite H in Hfind. inversion Hfind; subst om. exact (Hb2 b o2 E2).
Qed.

Theorem bw_narrow_hc_sound : forall intern fast_eq val_fast_eq env le st1 st2 cs,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  (forall v1 v2, val_fast_eq v1 v2 = true -> v1 = v2) ->
  wf_env env -> wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le st2 cs ->
  gamma_bw_state env le (bw_narrow_hc intern fast_eq val_fast_eq env le st1 st2) cs.
Proof.
  intros intern fast_eq val_fast_eq env le [| | m1] [| | m2] cs Hintern Hfeq Hvfeq He H1 H2 Hg1 Hg2;
    simpl in *; try contradiction; try exact Hg1; try exact Hg2.
  destruct (fast_eq m1 m2); [exact Hg1 |].
  destruct H1 as [Hw1 Hb1]. destruct H2 as [Hw2 Hb2].
  destruct (bw_narrow_collapses_hc fast_eq val_fast_eq env le m1 m2) eqn:Ec.
  - destruct (bw_narrow_collapses_hc_sound fast_eq val_fast_eq env le m1 m2 Hfeq Hvfeq Hw1 Hw2 Ec)
      as [b [o1 [o2 [E1 [E2 [En Hst]]]]]].
    destruct (Hb1 b o1 E1) as (Hb & Ho1 & Hz1).
    destruct (Hb2 b o2 E2) as (_ & Ho2 & Hz2).
    pose proof (bi_is_static_valid _ Hst) as Hnv.
    assert (Hnk : bi_kind (env b) <> BKAllocated)
      by (unfold bi_is_static in Hst; destruct (bi_kind (env b)); discriminate).
    specialize (Hg1 b Hb). specialize (Hg2 b Hb).
    unfold gamma_base in Hg1, Hg2.
    destruct (bi_validity (env b)); try contradiction;
      assert (Hl : cs_live cs b = true) by (apply (proj1 Hg1); exact Hnk);
      destruct Hg1 as [_ G1], Hg2 as [_ G2];
      destruct (G1 Hl) as [o1' [Eo1 Gm1]], (G2 Hl) as [o2' [Eo2 Gm2]];
      unfold bw_find_or_default in Eo1, Eo2; rewrite E1 in Eo1; rewrite E2 in Eo2;
      inversion Eo1; subst o1'; inversion Eo2; subst o2';
      destruct (om_narrow_reinterpret_sound le o1 o2 (cs_mem cs b) Ho1 Ho2
                  (size_eq_of _ _ _ Hz1 Hz2) Gm1 Gm2) as [om' [En' _]];
      congruence.
  - destruct (bw_narrow_merge_hc_spec intern fast_eq val_fast_eq le m1 m2 Hintern Hfeq Hvfeq Hw1 Hw2)
      as [_ Hfind].
    intros b Hb. specialize (Hg1 b Hb). specialize (Hg2 b Hb). specialize (Hfind b).
    pose proof (bw_default_offsetmap_nonbottom (env b) (wf_env_validity env b He Hb)) as Hd_nb.
    unfold gamma_base in Hg1, Hg2 |- *.
    destruct (bi_validity (env b)) eqn:Hv; try exact Logic.I;
      (split; [exact (proj1 Hg1) | intros Hl;
       destruct Hg1 as [_ G1]; destruct (G1 Hl) as [o1 [Eo1 Gm1]];
       destruct Hg2 as [_ G2]; destruct (G2 Hl) as [o2 [Eo2 Gm2]];
       unfold bw_find_or_default in Eo1, Eo2 |- *;
       destruct (pt_find b m1) as [om1 |] eqn:E1, (pt_find b m2) as [om2 |] eqn:E2;
       [inversion Eo1; subst om1; inversion Eo2; subst om2;
        destruct Hfind as [[_ Hsame] | Hnar];
        [rewrite Hsame; exists o1; split; [reflexivity | exact Gm1]
        | destruct (Hb1 b o1 E1) as (_ & Ho1 & Hz1);
          destruct (Hb2 b o2 E2) as (_ & Ho2 & Hz2);
          destruct (om_narrow_reinterpret_sound le o1 o2 (cs_mem cs b) Ho1 Ho2
                      (size_eq_of _ _ _ Hz1 Hz2) Gm1 Gm2) as [om' [En' Gm']];
          rewrite En' in Hnar; rewrite Hnar; exists om'; split; [reflexivity | exact Gm']]
       | inversion Eo1; subst om1; rewrite Hfind; exists o1; split; [reflexivity | exact Gm1]
       | inversion Eo2; subst om2; rewrite Hfind; exists o2; split; [reflexivity | exact Gm2]
       | rewrite Hfind; destruct (Hd_nb ltac:(try rewrite Hv; discriminate)) as [d Ed];
         exists d; split; [exact Ed | eapply bw_default_offsetmap_sound; exact Ed]]]).
Qed.

Theorem bw_narrow_wf : forall env le st1 st2,
  wf_bw_state env st1 -> wf_bw_state env st2 -> wf_bw_state env (bw_narrow env le st1 st2).
Proof.
  intros env le st1 st2 H1 H2.
  apply bw_narrow_hc_wf; [auto | discriminate | discriminate | exact H1 | exact H2].
Qed.

Theorem bw_narrow_sound : forall env le st1 st2 cs,
  wf_env env -> wf_bw_state env st1 -> wf_bw_state env st2 ->
  gamma_bw_state env le st1 cs -> gamma_bw_state env le st2 cs ->
  gamma_bw_state env le (bw_narrow env le st1 st2) cs.
Proof.
  intros env le st1 st2 cs He H1 H2 Hg1 Hg2.
  apply bw_narrow_hc_sound; [auto | discriminate | discriminate | exact He | exact H1 | exact H2 | exact Hg1 | exact Hg2].
Qed.

(** ========================================================================= *)
(** Section 3: Write / Kill / Store / Assign (O(|keys| * log N))              *)
(** ========================================================================= *)

Fixpoint bw_update_keys_hc {A : Type}
    (intern : ptree offsetmap -> ptree offsetmap)
    (env : model_env) (m : ptree offsetmap) (keys : list (base_id * A))
    (upd : base_id -> A -> offsetmap -> or_bottom offsetmap)
    : ptree offsetmap :=
  match keys with
  | [] => m
  | (b, a) :: rest =>
      let m' :=
        pt_replace_hc intern
          (fun cur =>
             match cur with
             | Some om =>
                 match upd b a om with
                 | Value om' => if om_is_all_top om' then None else Some om'
                 | Bottom => Some om
                 end
             | None =>
                 match bw_default_offsetmap (env b) with
                 | Value d =>
                     match upd b a d with
                     | Value om' => if om_is_all_top om' then None else Some om'
                     | Bottom => None
                     end
                 | Bottom => None
                 end
             end)
          b m
      in
      bw_update_keys_hc intern env m' rest upd
  end.

Definition bw_write_nb {A : Type} (env : model_env) (m : ptree offsetmap)
  (keys : list (base_id * A)) (upd : base_id -> A -> offsetmap -> or_bottom offsetmap) : bool :=
  existsb (fun kv => match bw_find_or_default env (fst kv) m with
                     | Value om => match upd (fst kv) (snd kv) om with
                                   | Value _ => true
                                   | Bottom => false
                                   end
                     | Bottom => false
                     end) keys.

Definition bw_write_hc {A : Type}
    (intern : ptree offsetmap -> ptree offsetmap)
    (env : model_env) (m : ptree offsetmap)
    (keys : list (base_id * A)) (upd : base_id -> A -> offsetmap -> or_bottom offsetmap)
    : bw_state :=
  if bw_write_nb env m keys upd
  then BWMap (bw_update_keys_hc intern env m keys upd)
  else BWBottom.

Lemma sorted_keys_head_not_in_tail : forall {A : Type} k (a : A) rest,
  sorted_keys ((k, a) :: rest) -> am_find k rest = None.
Proof.
  intros A k a rest Hs.
  destruct (am_find k rest) as [a'|] eqn:Ef; [| reflexivity].
  exfalso.
  apply sorted_keys_cons_iff in Hs. destruct Hs as [Hgt _].
  apply am_find_some_in in Ef.
  specialize (Hgt k (in_map fst _ _ Ef)). simpl in Hgt. lia.
Qed.

Lemma bw_update_keys_hc_spec : forall {A : Type} intern env m (keys : list (base_id * A)) upd,
  (forall t, intern t = t) ->
  wf_ptree m -> sorted_keys keys ->
  wf_ptree (bw_update_keys_hc intern env m keys upd) /\
  forall b,
    pt_find b (bw_update_keys_hc intern env m keys upd) =
    match am_find b keys with
    | None => pt_find b m
    | Some a =>
        match pt_find b m with
        | Some om =>
            match upd b a om with
            | Value om' => if om_is_all_top om' then None else Some om'
            | Bottom => Some om
            end
        | None =>
            match bw_default_offsetmap (env b) with
            | Value d =>
                match upd b a d with
                | Value om' => if om_is_all_top om' then None else Some om'
                | Bottom => None
                end
            | Bottom => None
            end
        end
    end.
Proof.
  intros A intern env m keys upd Hintern Hwm Hsk.
  revert m Hwm. induction keys as [| [k0 a0] rest IH]; intros m Hwm.
  - simpl. split; [exact Hwm | reflexivity].
  - pose proof Hsk as Hsk0.
    apply sorted_keys_cons_iff in Hsk. destruct Hsk as [Hgt Hsk_r].
    set (f0 := fun cur =>
           match cur with
           | Some om =>
               match upd k0 a0 om with
               | Value om' => if om_is_all_top om' then None else Some om'
               | Bottom => Some om
               end
           | None =>
               match bw_default_offsetmap (env k0) with
               | Value d =>
                   match upd k0 a0 d with
                   | Value om' => if om_is_all_top om' then None else Some om'
                   | Bottom => None
                   end
               | Bottom => None
               end
           end).
    assert (Hwm' : wf_ptree (pt_replace_hc intern f0 k0 m))
      by (apply wf_pt_replace_hc; assumption).
    destruct (IH Hsk_r (pt_replace_hc intern f0 k0 m) Hwm') as [Hwf Hfind].
    split; [exact Hwf |].
    intro b. simpl. rewrite Hfind.
    rewrite pt_find_replace_hc by assumption.
    destruct (Z.eqb_spec b k0) as [-> | Hne].
    + rewrite (sorted_keys_head_not_in_tail k0 a0 rest Hsk0).
      rewrite Z.eqb_refl. reflexivity.
    + destruct (Z.eqb_spec k0 b) as [| _]; [lia |].
      destruct (b <? k0) eqn:Hlt; [| reflexivity].
      assert (Hnone : am_find b rest = None).
      { destruct (am_find b rest) as [a'|] eqn:Ef; [| reflexivity].
        apply am_find_some_in in Ef.
        specialize (Hgt b (in_map fst _ _ Ef)). simpl in Hgt. apply Z.ltb_lt in Hlt. lia. }
      rewrite Hnone. reflexivity.
Qed.

Lemma bw_write_hc_wf : forall A intern env m (keys : list (base_id * A)) upd,
  (forall t, intern t = t) ->
  wf_bw_state env (BWMap m) -> sorted_keys keys -> Forall (fun kv => 0 <= fst kv) keys ->
  (forall b a om om', 0 <= b -> wf_binding env b om -> upd b a om = Value om' ->
     wf_binding env b om') ->
  wf_bw_state env (bw_write_hc intern env m keys upd).
Proof.
  intros A intern env m keys upd Hintern [Hwm Hbm] Hk Hf Hu. unfold bw_write_hc.
  destruct (bw_write_nb env m keys upd); [| exact Logic.I].
  destruct (bw_update_keys_hc_spec intern env m keys upd Hintern Hwm Hk) as [Hw' Hfind].
  split; [exact Hw' |].
  intros b om H. rewrite Hfind in H.
  destruct (am_find b keys) as [a |] eqn:E2; [| exact (Hbm b om H)].
  destruct (pt_find b m) as [o |] eqn:E1.
  - pose proof (Hbm b o E1) as Hb.
    destruct (upd b a o) as [| o'] eqn:Eu.
    + inversion H; subst om. exact Hb.
    + destruct (om_is_all_top o'); [discriminate |].
      inversion H; subst om.
      apply (Hu b a o o'); [destruct Hb; assumption | exact Hb | exact Eu].
  - assert (Hb : 0 <= b).
    { apply am_find_some_in in E2. rewrite Forall_forall in Hf. exact (Hf _ E2). }
    destruct (bw_default_offsetmap (env b)) as [| d] eqn:Ed; [discriminate |].
    destruct (upd b a d) as [| o'] eqn:Eu; [discriminate |].
    destruct (om_is_all_top o'); [discriminate |].
    inversion H; subst om. apply (Hu b a d o' Hb); [| exact Eu].
    destruct (bw_default_offsetmap_wf _ _ Ed) as [Hwd Hzd].
    split; [exact Hb | split; assumption].
Qed.

Lemma bw_write_hc_sound : forall A intern env le m (keys : list (base_id * A)) upd cs cs' b0 a0,
  (forall t, intern t = t) ->
  wf_bw_state env (BWMap m) -> sorted_keys keys ->
  gamma_bw_state env le (BWMap m) cs -> cs_agree_except cs cs' b0 ->
  0 <= b0 -> cs_live cs b0 = true -> cs_live cs' b0 = true ->
  bi_validity (env b0) <> VInvalid -> am_find b0 keys = Some a0 ->
  (forall om, bw_find_or_default env b0 m = Value om -> gamma_offsetmap le om (cs_mem cs b0) ->
     exists om', upd b0 a0 om = Value om' /\ gamma_offsetmap le om' (cs_mem cs' b0)) ->
  (forall b a om om', b <> b0 -> 0 <= b -> am_find b keys = Some a ->
     bw_find_or_default env b m = Value om -> upd b a om = Value om' ->
     gamma_offsetmap le om (cs_mem cs b) -> gamma_offsetmap le om' (cs_mem cs b)) ->
  gamma_bw_state env le (bw_write_hc intern env m keys upd) cs'.
Proof.
  intros A intern env le m keys upd cs cs' b0 a0 Hintern [Hwm Hbm] Hk Hg Ha Hb0 Hl0 Hl0' Hv Hf0 Ht Ho.
  destruct (bw_live_lookup env le m cs b0 Hg Hb0 Hl0 Hv) as [om0 [E0 G0]].
  destruct (Ht om0 E0 G0) as [om0' [U0 G0']].
  unfold bw_write_hc.
  assert (Hnb : bw_write_nb env m keys upd = true).
  { unfold bw_write_nb. apply existsb_exists. exists (b0, a0). split.
    - apply (am_find_In _ _ _ _ Hk). exact Hf0.
    - simpl. rewrite E0, U0. reflexivity. }
  rewrite Hnb.
  destruct (bw_update_keys_hc_spec intern env m keys upd Hintern Hwm Hk) as [_ Hfind].
  intros b Hb. unfold bw_find_or_default. rewrite Hfind.
  destruct (Z.eq_dec b b0) as [-> | Hne].
  - rewrite Hf0. unfold bw_find_or_default in E0.
    destruct (pt_find b0 m) as [o1 |] eqn:Em0.
    + inversion E0; subst o1. rewrite U0.
      destruct (om_is_all_top om0').
      * destruct (Hbm b0 om0 Em0) as (_ & _ & Hz0).
        assert (Ed : bw_default_offsetmap (env b0) = Value (om_create_isotropic (om_size om0) vou_top))
          by (unfold bw_default_offsetmap; rewrite Hz0; reflexivity).
        rewrite Ed, Hl0'. apply gamma_base_value_live. eapply bw_default_offsetmap_sound; exact Ed.
      * rewrite Hl0'. apply gamma_base_value_live; exact G0'.
    + destruct (bw_default_offsetmap (env b0)) as [| d] eqn:Ed; [discriminate |].
      inversion E0; subst d. rewrite U0.
      destruct (om_is_all_top om0').
      * rewrite Hl0'. apply gamma_base_value_live. eapply bw_default_offsetmap_sound; exact Ed.
      * rewrite Hl0'. apply gamma_base_value_live; exact G0'.
  - destruct (Ha b Hne) as [Hl Hm].
    apply (gamma_base_agree _ _ _ cs cs' b Hl Hm).
    destruct (am_find b keys) as [a |] eqn:Ek;
      [| specialize (Hg b Hb); unfold bw_find_or_default in Hg; exact Hg].
    refine (gamma_base_mono _ _ _ _ _ _ _ (Hg b Hb)). intros om E _ G.
    pose proof E as Efod. unfold bw_find_or_default in E.
    destruct (pt_find b m) as [o1 |] eqn:Em.
    + inversion E; subst o1. destruct (upd b a om) as [| om'] eqn:Eu.
      * exists om; split; [reflexivity | exact G].
      * destruct (om_is_all_top om').
        -- destruct (Hbm b om Em) as (_ & _ & Hz).
           assert (Ed : bw_default_offsetmap (env b) = Value (om_create_isotropic (om_size om) vou_top))
             by (unfold bw_default_offsetmap; rewrite Hz; reflexivity).
           exists (om_create_isotropic (om_size om) vou_top); split;
             [exact Ed | eapply bw_default_offsetmap_sound; exact Ed].
        -- exists om'; split; [reflexivity | exact (Ho b a om om' Hne Hb Ek Efod Eu G)].
    + rewrite E. destruct (upd b a om) as [| om'] eqn:Eu.
      * exists om; split; [reflexivity | exact G].
      * destruct (om_is_all_top om').
        -- exists om; split; [reflexivity | exact G].
        -- exists om'; split; [reflexivity | exact (Ho b a om om' Hne Hb Ek Efod Eu G)].
Qed.

Fixpoint bw_remove_list_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (bs : list base_id) (m : ptree offsetmap) : ptree offsetmap :=
  match bs with
  | [] => m
  | b :: rest => bw_remove_list_hc intern rest (pt_remove_hc intern b m)
  end.

Lemma bw_remove_list_hc_spec : forall intern bs m,
  (forall t, intern t = t) -> wf_ptree m ->
  wf_ptree (bw_remove_list_hc intern bs m) /\
  forall b, pt_find b (bw_remove_list_hc intern bs m) =
            if existsb (Z.eqb b) bs then None else pt_find b m.
Proof.
  intros intern bs m Hintern Hwm.
  revert m Hwm. induction bs as [| k0 rest IH]; intros m Hwm.
  - simpl. split; [exact Hwm | reflexivity].
  - assert (Hwm' : wf_ptree (pt_remove_hc intern k0 m)) by (apply wf_pt_remove_hc; assumption).
    destruct (IH (pt_remove_hc intern k0 m) Hwm') as [Hwf Hfind].
    split; [exact Hwf |].
    intro b. simpl. rewrite Hfind, pt_find_remove_hc by assumption.
    destruct (Z.eqb b k0); simpl; [destruct (existsb (Z.eqb b) rest); reflexivity | reflexivity].
Qed.

Definition bw_kill_bases_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (_env : model_env) (addr : addr_bits) (st : bw_state) : bw_state :=
  match st with
  | BWBottom => BWBottom
  | BWTop => BWTop
  | BWMap m =>
      if addr_top_all addr then BWTop
      else BWMap (bw_remove_list_hc intern (map fst (loc_keys addr)) m)
  end.

Definition bw_kill_bases (env : model_env) (addr : addr_bits) (st : bw_state) : bw_state :=
  bw_kill_bases_hc (fun t => t) env addr st.

Lemma bw_kill_bases_hc_wf : forall intern env addr st,
  (forall t, intern t = t) ->
  wf_bw_state env st -> wf_bw_state env (bw_kill_bases_hc intern env addr st).
Proof.
  intros intern env addr [| | m] Hintern Hw; simpl; try exact Hw.
  destruct (addr_top_all addr); [exact Logic.I |].
  destruct Hw as [Hwm Hbm].
  destruct (bw_remove_list_hc_spec intern (map fst (loc_keys addr)) m Hintern Hwm) as [Hw' Hfind].
  split; [exact Hw' |].
  intros b om H. rewrite Hfind in H.
  destruct (existsb (Z.eqb b) (map fst (loc_keys addr))); [discriminate | exact (Hbm b om H)].
Qed.

Lemma bw_kill_bases_hc_sound : forall intern env le addr st cs b M',
  (forall t, intern t = t) ->
  wf_env env -> wf_bw_state env st -> wf_addr addr ->
  gamma_bw_state env le st cs ->
  0 <= b -> bi_validity (env b) <> VInvalid ->
  (forall o, gamma_addr addr b o -> Logic.True) ->
  (exists o, gamma_addr addr b o) ->
  gamma_bw_state env le (bw_kill_bases_hc intern env addr st) (cs_set_mem cs b M').
Proof.
  intros intern env le addr [| | m] cs b M' Hintern He Hst Hwa Hg Hb _ _ [o Hga];
    simpl; try contradiction; try exact Logic.I.
  destruct Hst as [Hwm Hbm].
  destruct (addr_top_all addr) eqn:Et; [exact Logic.I |].
  destruct (loc_keys_hit _ _ _ Hwa Hga Et) as [iv [Ek _]].
  pose proof (loc_keys_ok _ Hwa) as [Hk _].
  destruct (bw_remove_list_hc_spec intern (map fst (loc_keys addr)) m Hintern Hwm) as [_ Hfind].
  intros b' Hb'. unfold cs_set_mem; simpl.
  destruct (Z.eq_dec b' b) as [-> | Hne].
  - rewrite Z.eqb_refl.
    assert (Hfl : existsb (Z.eqb b) (map fst (loc_keys addr)) = true).
    { apply existsb_exists. exists b. split; [| apply Z.eqb_refl].
      apply in_map_iff. exists (b, iv). split; [reflexivity |].
      apply (am_find_In _ _ _ _ Hk). exact Ek. }
    unfold bw_find_or_default. rewrite Hfind, Hfl.
    pose proof (Hg b Hb) as Hgb. pose proof (wf_env_validity env b He Hb) as Hwb.
    unfold gamma_base in Hgb.
    destruct (bi_validity (env b)) eqn:Hv;
      [unfold gamma_base; rewrite Hv; exact Logic.I | ..];
      (destruct Hgb as [Hkl _];
       apply bw_gamma_base_default;
       [exact Hwb | intros _ Hnk; exact (Hkl Hnk)]).
  - replace (Z.eqb b' b) with false by (symmetry; apply Z.eqb_neq; exact Hne).
    pose proof (Hg b' Hb') as Hgb. pose proof (wf_env_validity env b' He Hb') as Hwb'.
    unfold bw_find_or_default in Hgb |- *. rewrite Hfind.
    destruct (existsb (Z.eqb b') (map fst (loc_keys addr))).
    + unfold gamma_base in Hgb.
      destruct (bi_validity (env b')) eqn:Hv';
        [unfold gamma_base; rewrite Hv'; exact Logic.I | ..];
        (destruct Hgb as [Hkl _];
         apply bw_gamma_base_default;
         [exact Hwb' | intros _ Hnk; exact (Hkl Hnk)]).
    + exact Hgb.
Qed.

Definition bw_paste_offsetmap_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (env : model_env) (le exact : bool) (st : bw_state)
    (from : offsetmap) (dst : addr_bits) (size : Z) : bw_state :=
  match st with
  | BWBottom => BWBottom
  | BWTop => BWTop
  | BWMap m =>
      if size <=? 0 then st
      else if addr_top_all dst then BWTop
      else if addr_is_map dst then
        bw_write_hc intern env m (loc_keys dst)
          (upd_paste env (exact && single_key (loc_keys dst)) from size)
      else
        bw_kill_bases_hc intern env dst st
  end.

Definition bw_paste_offsetmap (env : model_env) (le exact : bool) (st : bw_state)
  (from : offsetmap) (dst : addr_bits) (size : Z) : bw_state :=
  bw_paste_offsetmap_hc (fun t => t) env le exact st from dst size.

Lemma bw_paste_offsetmap_hc_wf : forall intern env le exact st from dst n,
  (forall t, intern t = t) ->
  wf_bw_state env st -> wf_addr dst -> wf_offsetmap from ->
  wf_bw_state env (bw_paste_offsetmap_hc intern env le exact st from dst n).
Proof.
  intros intern env le exact [| | m] from dst n Hintern Hw Hwa Hwf;
    unfold bw_paste_offsetmap_hc; try exact Logic.I.
  destruct (n <=? 0) eqn:En; [exact Hw |].
  destruct (addr_top_all dst); [exact Logic.I |].
  destruct (addr_is_map dst) eqn:Em.
  - pose proof (loc_keys_ok _ Hwa) as [Hk Hf].
    apply bw_write_hc_wf;
      [exact Hintern | exact Hw | exact Hk
       | apply Forall_impl with (P := fun kv => 0 <= fst kv /\ wf_ival_in (snd kv)); [tauto | exact Hf] |].
    intros b a om om' Hb [_ [Hwo Hz]] Hu. unfold upd_paste in Hu.
    destruct (om_paste_slice_wf _ _ _ _ _ _ _ Hwf Hwo Hu) as [Hw' Hz'].
    split; [exact Hb | split; [exact Hw' | rewrite Hz'; exact Hz]].
  - apply bw_kill_bases_hc_wf; assumption.
Qed.

Lemma bw_paste_offsetmap_hc_sound : forall intern env le exact st from dst n cs Msrc b o,
  (forall t, intern t = t) ->
  wf_env env -> wf_bw_state env st -> wf_addr dst ->
  wf_offsetmap from -> om_size from = n -> gamma_offsetmap le from Msrc ->
  gamma_bw_state env le st cs -> gamma_addr dst b o -> cs_live cs b = true ->
  valid_access (env_validity env b) o n ->
  gamma_bw_state env le (bw_paste_offsetmap_hc intern env le exact st from dst n)
    (cs_set_mem cs b (mem_write_slice (cs_mem cs b) o n (mem_read_slice Msrc 0))).
Proof.
  intros intern env le exact st from dst n cs Msrc b o Hintern He Hw Hwa Hwf Hzf Hgf Hg Hga Hl Hva.
  pose proof (gamma_addr_nonneg _ _ _ Hwa Hga) as Hb.
  assert (Hn : 0 < n) by (destruct Hva; assumption).
  destruct st as [| | m]; [contradiction | exact Logic.I |].
  unfold bw_paste_offsetmap_hc.
  replace (n <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hn).
  destruct (addr_top_all dst) eqn:Et; [exact Logic.I |].
  destruct (addr_is_map dst) eqn:Em.
  - pose proof (loc_keys_ok _ Hwa) as Hk.
    destruct (loc_keys_hit _ _ _ Hwa Hga Et) as [iv [Ek Giv]].
    destruct (keys_find_ok _ _ _ Hk Ek) as [_ Hwiv].
    pose proof (valid_access_not_invalid _ _ _ Hva) as Hvi.
    apply (bw_write_hc_sound _ intern env le m _ _ cs _ b iv);
      try assumption; try exact (proj1 Hk); try apply cs_set_mem_agree.
    + intros om E G. rewrite cs_set_mem_same.
      destruct (bw_fod_wf _ _ _ _ Hw E) as [Hwo Hz].
      destruct (valid_access_bounds _ _ _ _ (wf_env_validity env b He Hb) Hz Hva) as (_ & Ho & Hon).
      unfold upd_paste.
      exact (om_paste_slice_sound le (env_validity env b) _ from n iv om Msrc (cs_mem cs b) o
               Hwf Hwo Hwiv (wf_env_validity env b He Hb) Hzf Hgf G Giv Hva Ho Hon).
    + intros b' a om om' Hne Hb' Ek' E Eu G.
      destruct (bw_fod_wf _ _ _ _ Hw E) as [Hwo _].
      unfold upd_paste in Eu.
      destruct (single_key (loc_keys dst)) eqn:Es.
      * exfalso. apply Hne. exact (single_key_unique _ _ _ _ _ _ Es Ek' Ek).
      * rewrite andb_false_r in Eu.
        exact (om_paste_slice_weak_unchanged le _ from n a om om' _ Hwf Hwo Eu G).
  - apply bw_kill_bases_hc_sound; try assumption.
    + apply valid_access_not_invalid with o n; exact Hva.
    + intros; exact Logic.I.
    + exists o. exact Hga.
Qed.

(** Sparse kill helper: leaves unbound bases untouched (zero allocation) and
    removes bases that become all-top after pasting [top_offsetmap sz]. *)
Fixpoint bw_kill_keys_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (env : model_env) (sz : Z) (m : ptree offsetmap)
    (keys : list (base_id * ival_in)) : ptree offsetmap :=
  match keys with
  | [] => m
  | (b, iv) :: rest =>
      let m' :=
        match pt_find b m with
        | None => m
        | Some om =>
            match upd_paste env false (top_offsetmap sz) sz b iv om with
            | Value om' =>
                if om_is_all_top om' then pt_remove_hc intern b m
                else pt_add_hc intern b om' m
            | Bottom => pt_remove_hc intern b m
            end
        end
      in
      bw_kill_keys_hc intern env sz m' rest
  end.

Lemma bw_kill_keys_hc_spec : forall intern env sz m keys,
  (forall t, intern t = t) ->
  wf_ptree m -> sorted_keys keys ->
  wf_ptree (bw_kill_keys_hc intern env sz m keys) /\
  forall b,
    pt_find b (bw_kill_keys_hc intern env sz m keys) =
    match am_find b keys with
    | None => pt_find b m
    | Some iv =>
        match pt_find b m with
        | None => None
        | Some om =>
            match upd_paste env false (top_offsetmap sz) sz b iv om with
            | Value om' => if om_is_all_top om' then None else Some om'
            | Bottom => None
            end
        end
    end.
Proof.
  intros intern env sz m keys Hintern Hwm Hsk.
  revert m Hwm. induction keys as [| [k0 iv0] rest IH]; intros m Hwm.
  - simpl. split; [exact Hwm | reflexivity].
  - pose proof Hsk as Hsk0.
    apply sorted_keys_cons_iff in Hsk. destruct Hsk as [Hgt Hsk_r].
    set (m1 :=
      match pt_find k0 m with
      | None => m
      | Some om =>
          match upd_paste env false (top_offsetmap sz) sz k0 iv0 om with
          | Value om' =>
              if om_is_all_top om' then pt_remove_hc intern k0 m
              else pt_add_hc intern k0 om' m
          | Bottom => pt_remove_hc intern k0 m
          end
      end).
    assert (Hwm1 : wf_ptree m1).
    { unfold m1. destruct (pt_find k0 m) as [om|]; [| exact Hwm].
      destruct (upd_paste env false (top_offsetmap sz) sz k0 iv0 om) as [| om'].
      - apply wf_pt_remove_hc; assumption.
      - destruct (om_is_all_top om'); [apply wf_pt_remove_hc | apply wf_pt_add_hc]; assumption. }
    assert (Hf1 : forall b,
              pt_find b m1 =
              if Z.eqb b k0 then
                match pt_find k0 m with
                | None => None
                | Some om =>
                    match upd_paste env false (top_offsetmap sz) sz k0 iv0 om with
                    | Value om' => if om_is_all_top om' then None else Some om'
                    | Bottom => None
                    end
                end
              else pt_find b m).
    { intro b. unfold m1.
      destruct (pt_find k0 m) as [om|] eqn:Ek0.
      - destruct (upd_paste env false (top_offsetmap sz) sz k0 iv0 om) as [| om'].
        + rewrite pt_find_remove_hc by assumption. reflexivity.
        + destruct (om_is_all_top om');
            [rewrite pt_find_remove_hc | rewrite pt_find_add_hc]; auto.
      - destruct (Z.eqb_spec b k0) as [-> | _]; [exact Ek0 | reflexivity]. }
    destruct (IH Hsk_r m1 Hwm1) as [Hwf Hfind].
    split; [exact Hwf |].
    intro b. simpl. fold m1. rewrite Hfind, Hf1.
    destruct (Z.eqb_spec b k0) as [-> | Hne].
    + rewrite (sorted_keys_head_not_in_tail k0 iv0 rest Hsk0). rewrite Z.eqb_refl. reflexivity.
    + destruct (Z.eqb_spec k0 b) as [| _]; [lia |].
      destruct (b <? k0) eqn:Hlt; [| reflexivity].
      assert (Hnone : am_find b rest = None).
      { destruct (am_find b rest) as [a'|] eqn:Ef; [| reflexivity].
        apply am_find_some_in in Ef.
        specialize (Hgt b (in_map fst _ _ Ef)). simpl in Hgt. apply Z.ltb_lt in Hlt. lia. }
      rewrite Hnone. reflexivity.
Qed.

Definition bw_kill_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (env : model_env) (_le : bool) (loc : location) (st : bw_state) : bw_state :=
  match loc_size loc with
  | STop => bw_kill_bases_hc intern env (loc_addr loc) st
  | SValue sz =>
      if sz <=? 0 then st
      else
        match st with
        | BWBottom => BWBottom
        | BWTop => BWTop
        | BWMap m =>
            if addr_top_all (loc_addr loc) then BWTop
            else if addr_is_map (loc_addr loc) then
              BWMap (bw_kill_keys_hc intern env sz m (loc_keys (loc_addr loc)))
            else
              bw_kill_bases_hc intern env (loc_addr loc) st
        end
  end.

Definition bw_kill (env : model_env) (le : bool) (loc : location) (st : bw_state) : bw_state :=
  bw_kill_hc (fun t => t) env le loc st.

Theorem bw_kill_hc_wf : forall intern env le loc st,
  (forall t, intern t = t) ->
  wf_bw_state env st -> wf_loc loc ->
  wf_bw_state env (bw_kill_hc intern env le loc st).
Proof.
  intros intern env le loc st Hintern Hw [Hwa Hws]. unfold bw_kill_hc.
  destruct (loc_size loc) as [sz |]; [| apply bw_kill_bases_hc_wf; assumption].
  destruct (sz <=? 0) eqn:Hsz; [exact Hw |].
  destruct st as [| | m]; try exact Logic.I.
  destruct (addr_top_all (loc_addr loc)); [exact Logic.I |].
  destruct (addr_is_map (loc_addr loc)); [| apply bw_kill_bases_hc_wf; assumption].
  destruct Hw as [Hwm Hbm].
  pose proof (loc_keys_ok _ Hwa) as [Hk _].
  destruct (bw_kill_keys_hc_spec intern env sz m (loc_keys (loc_addr loc)) Hintern Hwm Hk)
    as [Hw' Hfind].
  split; [exact Hw' |].
  intros b om H. rewrite Hfind in H.
  destruct (am_find b (loc_keys (loc_addr loc))) as [iv|]; [| exact (Hbm b om H)].
  destruct (pt_find b m) as [o|] eqn:Em; [| discriminate].
  destruct (upd_paste env false (top_offsetmap sz) sz b iv o) as [| o'] eqn:Eu; [discriminate |].
  destruct (om_is_all_top o'); [discriminate |].
  inversion H; subst om.
  destruct (Hbm b o Em) as (Hb & Hwo & Hz).
  unfold upd_paste in Eu.
  destruct (om_paste_slice_wf _ _ _ _ _ _ _ (om_create_isotropic_wf sz vou_top vou_top_wf) Hwo Eu) as [Hwo' Hz'].
  split; [exact Hb | split; [exact Hwo' | rewrite Hz'; exact Hz]].
Qed.

Theorem bw_kill_wf : forall env le loc st,
  wf_bw_state env st -> wf_loc loc -> wf_bw_state env (bw_kill env le loc st).
Proof.
  intros env le loc st Hw Hloc. apply bw_kill_hc_wf; auto.
Qed.

Lemma mem_read_slice_0 : forall M k, mem_read_slice M 0 k = M k.
Proof. intros M k. unfold mem_read_slice. rewrite Z.add_0_l. reflexivity. Qed.

Lemma gamma_top_offsetmap : forall le sz M,
  0 < sz -> gamma_offsetmap le (top_offsetmap sz) M.
Proof.
  intros le sz M Hsz. unfold top_offsetmap.
  apply om_create_isotropic_sound; [exact vou_top_wf | exact Hsz | intros; apply gamma_bit_top].
Qed.

Lemma bw_gamma_state_mem_ext : forall env le st cs1 cs2,
  (forall b, 0 <= b -> cs_live cs1 b = cs_live cs2 b /\ forall p, cs_mem cs1 b p = cs_mem cs2 b p) ->
  gamma_bw_state env le st cs1 -> gamma_bw_state env le st cs2.
Proof.
  intros env le [| | m] cs1 cs2 Hext Hg; simpl in *; try contradiction; try exact Logic.I.
  intros b Hb. destruct (Hext b Hb) as [Hl Hm].
  exact (gamma_base_agree _ _ _ cs1 cs2 b (eq_sym Hl) (fun p => eq_sym (Hm p)) (Hg b Hb)).
Qed.

Theorem bw_kill_hc_sound : forall intern env le loc st cs b o M' cw,
  (forall t, intern t = t) ->
  wf_env env -> wf_bw_state env st -> wf_loc loc ->
  gamma_bw_state env le st cs -> gamma_loc loc b o -> cs_live cs b = true ->
  (match loc_size loc with
   | SValue sz => sz <= 0 \/ valid_access (env_validity env b) o sz
   | STop => bi_validity (env b) <> VInvalid
   end) ->
  (match loc_size loc with
   | SValue sz => if sz <=? 0 then M' = cs_mem cs b else M' = mem_write_slice (cs_mem cs b) o sz cw
   | STop => True
   end) ->
  gamma_bw_state env le (bw_kill_hc intern env le loc st) (cs_set_mem cs b M').
Proof.
  intros intern env le loc st cs b o M' cw Hintern He Hw [Hwa Hws] Hg Hgl Hl Hva HM.
  unfold bw_kill_hc. destruct (loc_size loc) as [sz |] eqn:Esz.
  - destruct (Z.leb_spec sz 0) as [Hle | Hgt]; simpl in HM.
    + subst M'. apply (bw_gamma_state_mem_ext _ _ _ cs); [| exact Hg].
      intros b' _; split; [reflexivity |].
      intros p. simpl. destruct (Z.eqb_spec b' b); [subst b' |]; reflexivity.
    + subst M'. destruct Hva as [Hle | Hva]; [lia |].
      destruct st as [| | m]; [contradiction | exact Logic.I |].
      destruct (addr_top_all (loc_addr loc)) eqn:Et; [exact Logic.I |].
      destruct (addr_is_map (loc_addr loc)) eqn:Em.
      * destruct Hw as [Hwm Hbm].
        pose proof (loc_keys_ok _ Hwa) as Hk.
        destruct (loc_keys_hit _ _ _ Hwa Hgl Et) as [iv [Ek Giv]].
        destruct (keys_find_ok _ _ _ Hk Ek) as [_ Hwiv].
        destruct (bw_kill_keys_hc_spec intern env sz m (loc_keys (loc_addr loc)) Hintern Hwm (proj1 Hk))
          as [_ Hfind].
        intros b' Hb'. unfold cs_set_mem; simpl.
        unfold bw_find_or_default. rewrite Hfind.
        destruct (Z.eq_dec b' b) as [-> | Hne].
        -- rewrite Z.eqb_refl, Ek.
           destruct (pt_find b m) as [om|] eqn:Em0.
           ++ destruct (Hbm b om Em0) as (_ & Hwo & Hz).
              pose proof (Hg b Hb') as Hgb. unfold bw_find_or_default in Hgb. rewrite Em0 in Hgb.
              assert (Gom : gamma_offsetmap le om (cs_mem cs b)).
              { unfold gamma_base in Hgb.
                pose proof (valid_access_not_invalid _ _ _ Hva) as Hvi.
                unfold env_validity in Hvi.
                destruct (bi_validity (env b)); [contradiction | ..];
                  destruct Hgb as [_ G]; destruct (G Hl) as [om0 [Eom0 Gom0]];
                  inversion Eom0; subst om0; exact Gom0. }
              destruct (valid_access_bounds _ _ _ _ (wf_env_validity env b He Hb') Hz Hva)
                as (_ & Ho & Hon).
              destruct (om_paste_slice_sound le (env_validity env b) false (top_offsetmap sz) sz iv om
                          cw (cs_mem cs b) o
                          (om_create_isotropic_wf sz vou_top vou_top_wf) Hwo Hwiv (wf_env_validity env b He Hb')
                          (om_create_isotropic_size sz vou_top ltac:(lia))
                          (gamma_top_offsetmap le sz cw Hgt) Gom Giv Hva Ho Hon)
                as [om' [Eu Gom']].
              unfold upd_paste. rewrite Eu.
              destruct (om_is_all_top om').
              ** assert (Ed : bw_default_offsetmap (env b) = Value (om_create_isotropic (om_size om) vou_top))
                   by (unfold bw_default_offsetmap; rewrite Hz; reflexivity).
                 rewrite Ed, Hl. apply gamma_base_value_live. eapply bw_default_offsetmap_sound; exact Ed.
              ** rewrite Hl. apply gamma_base_value_live.
                 eapply gamma_offsetmap_ext; [| exact Gom'].
                 intro p. unfold mem_write_slice.
                 destruct ((o <=? p) && (p <? o + sz)); [rewrite mem_read_slice_0 |]; reflexivity.
           ++ pose proof (wf_env_validity env b He Hb') as Hwb.
              apply bw_gamma_base_default; [exact Hwb | intros _ _; exact Hl].
        -- replace (Z.eqb b' b) with false by (symmetry; apply Z.eqb_neq; exact Hne).
           pose proof (Hg b' Hb') as Hgb. unfold bw_find_or_default in Hgb.
           destruct (am_find b' (loc_keys (loc_addr loc))) as [iv'|] eqn:Ek'; [| exact Hgb].
           destruct (pt_find b' m) as [om|] eqn:Em'; [| exact Hgb].
           destruct (Hbm b' om Em') as (_ & Hwo & Hz).
           assert (Ed : bw_default_offsetmap (env b') = Value (om_create_isotropic (om_size om) vou_top))
             by (unfold bw_default_offsetmap; rewrite Hz; reflexivity).
           destruct (upd_paste env false (top_offsetmap sz) sz b' iv' om) as [| om'] eqn:Eu.
           ++ eapply bw_gamma_base_of_default_val; [exact Ed | exact Hgb].
           ++ destruct (om_is_all_top om').
              ** eapply bw_gamma_base_of_default_val; [exact Ed | exact Hgb].
              ** refine (gamma_base_mono _ _ _ _ _ _ _ Hgb).
                 intros om0 Eom0 _ G0. inversion Eom0; subst om0.
                 exists om'; split; [reflexivity |].
                 unfold upd_paste in Eu.
                 exact (om_paste_slice_weak_unchanged le _ (top_offsetmap sz) sz iv' om om' _
                          (om_create_isotropic_wf sz vou_top vou_top_wf) Hwo Eu G0).
      * apply bw_kill_bases_hc_sound; try assumption.
        -- apply gamma_addr_nonneg with (loc_addr loc) o; assumption.
        -- apply valid_access_not_invalid with o sz; exact Hva.
        -- intros; exact Logic.I.
        -- exists o; exact Hgl.
  - apply bw_kill_bases_hc_sound; try assumption.
    + apply gamma_addr_nonneg with (loc_addr loc) o; assumption.
    + intros; exact Logic.I.
    + exists o; exact Hgl.
Qed.

Theorem bw_kill_sound : forall env le loc st cs b o M' cw,
  wf_env env -> wf_bw_state env st -> wf_loc loc ->
  gamma_bw_state env le st cs -> gamma_loc loc b o -> cs_live cs b = true ->
  (match loc_size loc with
   | SValue sz => sz <= 0 \/ valid_access (env_validity env b) o sz
   | STop => bi_validity (env b) <> VInvalid
   end) ->
  (match loc_size loc with
   | SValue sz => if sz <=? 0 then M' = cs_mem cs b else M' = mem_write_slice (cs_mem cs b) o sz cw
   | STop => True
   end) ->
  gamma_bw_state env le (bw_kill env le loc st) (cs_set_mem cs b M').
Proof.
  intros. eapply bw_kill_hc_sound; try eassumption; auto.
Qed.

Definition bw_store_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (env : model_env) (le exact : bool) (dst : location)
    (v : offsm_or_top) (st : bw_state) : bw_state :=
  match loc_size dst with
  | STop => bw_kill_hc intern env le dst st
  | SValue sz =>
      if sz <=? 0 then st
      else
        match v with
        | O src =>
            if om_size src =? sz then bw_paste_offsetmap_hc intern env le exact st src (loc_addr dst) sz
            else bw_kill_hc intern env le dst st
        | Top => bw_kill_hc intern env le dst st
        end
  end.

Definition bw_store (env : model_env) (le exact : bool) (dst : location)
  (v : offsm_or_top) (st : bw_state) : bw_state :=
  bw_store_hc (fun t => t) env le exact dst v st.

Definition bw_assign_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (env : model_env) (le exact : bool) (dst : location)
    (v : offsm_or_top) (st : bw_state) : bw_state :=
  bw_store_hc intern env le exact dst v st.

Definition bw_assign (env : model_env) (le exact : bool) (dst : location)
  (v : offsm_or_top) (st : bw_state) : bw_state :=
  bw_store env le exact dst v st.

Theorem bw_store_hc_wf : forall intern env le exact dst wv v st,
  (forall t, intern t = t) ->
  wf_bw_state env st -> wf_loc dst -> wf_offsm_val wv v ->
  wf_bw_state env (bw_store_hc intern env le exact dst v st).
Proof.
  intros intern env le exact dst wv v st Hintern Hw Hloc Hwv.
  unfold bw_store_hc. destruct (loc_size dst) as [sz |].
  - destruct (sz <=? 0) eqn:Ez; [exact Hw |].
    destruct v as [src |].
    + destruct (om_size src =? sz).
      * apply bw_paste_offsetmap_hc_wf;
          [exact Hintern | exact Hw | exact (proj1 Hloc) | exact (proj1 (proj2 Hwv))].
      * apply bw_kill_hc_wf; [exact Hintern | exact Hw | exact Hloc].
    + apply bw_kill_hc_wf; [exact Hintern | exact Hw | exact Hloc].
  - apply bw_kill_hc_wf; [exact Hintern | exact Hw | exact Hloc].
Qed.

Theorem bw_store_hc_sound : forall intern env le exact dst sz v st cs M' b o cw,
  (forall t, intern t = t) ->
  wf_env env -> wf_bw_state env st -> wf_loc dst ->
  0 < sz -> wf_offsm_val sz v ->
  gamma_bw_state env le st cs ->
  gamma_loc dst b o -> cs_live cs b = true ->
  gamma_offsm_val le sz v cw ->
  (match loc_size dst with
   | SValue szd => szd <= 0 \/ (szd = sz /\ valid_access (env_validity env b) o szd)
   | STop => bi_validity (env b) <> VInvalid
   end) ->
  (match loc_size dst with
   | SValue szd => if szd <=? 0 then M' = cs_mem cs b else M' = mem_write_slice (cs_mem cs b) o szd cw
   | STop => True
   end) ->
  gamma_bw_state env le (bw_store_hc intern env le exact dst v st) (cs_set_mem cs b M').
Proof.
  intros intern env le exact dst sz v st cs M' b o cw Hintern He Hw [Hwa Hws] Hsz Hwv Hg Hgl Hl Hgv Hva HM.
  unfold bw_store_hc. destruct (loc_size dst) as [szd |] eqn:Esz.
  - destruct (Z.leb_spec szd 0) as [Hle | Hgt].
    + simpl in HM. subst M'.
      apply (bw_gamma_state_mem_ext _ _ _ cs); [| exact Hg].
      intros b' _; split; [reflexivity |].
      intros p. simpl. destruct (Z.eqb_spec b' b); [subst b' |]; reflexivity.
    + destruct Hva as [Hva0 | [<- Hva]]; [lia |]. simpl in HM. subst M'.
      destruct v as [src |].
      * destruct Hwv as (_ & Hwsr & Hzs).
        replace (om_size src =? szd) with true by (symmetry; apply Z.eqb_eq; exact Hzs).
        eapply bw_gamma_state_mem_ext;
          [| exact (bw_paste_offsetmap_hc_sound intern env le exact st src (loc_addr dst) szd cs
                      (fun k => if (0 <=? k) && (k <? szd) then cw k else CB_bit false)
                      b o Hintern He Hw Hwa Hwsr Hzs ltac:(unfold gamma_offsm_val in Hgv; exact Hgv) Hg Hgl Hl Hva) ].
        intros b' _; split; [reflexivity |].
        intros p. simpl. destruct (Z.eqb_spec b' b); [subst b' | reflexivity].
        unfold mem_write_slice. destruct ((o <=? p) && (p <? o + szd)) eqn:Ep; [| reflexivity].
        apply andb_true_iff in Ep. destruct Ep as [Hp1%Z.leb_le Hp2%Z.ltb_lt].
        try unfold mem_read_slice; try rewrite Z.add_0_l.
        replace ((0 <=? p - o) && (p - o <? szd)) with true
          by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        reflexivity.
      * eapply (bw_kill_hc_sound intern env le dst st cs b o
                  (mem_write_slice (cs_mem cs b) o szd cw) cw Hintern He Hw
                  ltac:(unfold wf_loc; rewrite Esz; split; assumption) Hg Hgl Hl);
          rewrite Esz.
        -- right. exact Hva.
        -- replace (szd <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hgt). reflexivity.
  - eapply (bw_kill_hc_sound intern env le dst st cs b o M' cw Hintern He Hw
              ltac:(unfold wf_loc; rewrite Esz; split; assumption) Hg Hgl Hl);
      rewrite Esz; [exact Hva | exact Logic.I].
Qed.

Theorem bw_store_wf : forall env le exact dst wv v st,
  wf_bw_state env st -> wf_loc dst -> wf_offsm_val wv v ->
  wf_bw_state env (bw_store env le exact dst v st).
Proof.
  intros. eapply bw_store_hc_wf; try eassumption; auto.
Qed.

Theorem bw_store_sound : forall env le exact dst sz v st cs M' b o cw,
  wf_env env -> wf_bw_state env st -> wf_loc dst ->
  0 < sz -> wf_offsm_val sz v ->
  gamma_bw_state env le st cs ->
  gamma_loc dst b o -> cs_live cs b = true ->
  gamma_offsm_val le sz v cw ->
  (match loc_size dst with
   | SValue szd => szd <= 0 \/ (szd = sz /\ valid_access (env_validity env b) o szd)
   | STop => bi_validity (env b) <> VInvalid
   end) ->
  (match loc_size dst with
   | SValue szd => if szd <=? 0 then M' = cs_mem cs b else M' = mem_write_slice (cs_mem cs b) o szd cw
   | STop => True
   end) ->
  gamma_bw_state env le (bw_store env le exact dst v st) (cs_set_mem cs b M').
Proof.
  intros. eapply bw_store_hc_sound; try eassumption; auto.
Qed.

Theorem bw_assign_wf : forall env le exact dst wv v st,
  wf_bw_state env st -> wf_loc dst -> wf_offsm_val wv v ->
  wf_bw_state env (bw_assign env le exact dst v st).
Proof. exact bw_store_wf. Qed.

Theorem bw_assign_sound : forall env le exact dst sz v st cs M' b o cw,
  wf_env env -> wf_bw_state env st -> wf_loc dst ->
  0 < sz -> wf_offsm_val sz v ->
  gamma_bw_state env le st cs ->
  gamma_loc dst b o -> cs_live cs b = true ->
  gamma_offsm_val le sz v cw ->
  (match loc_size dst with
   | SValue szd => szd <= 0 \/ (szd = sz /\ valid_access (env_validity env b) o szd)
   | STop => bi_validity (env b) <> VInvalid
   end) ->
  (match loc_size dst with
   | SValue szd => if szd <=? 0 then M' = cs_mem cs b else M' = mem_write_slice (cs_mem cs b) o szd cw
   | STop => True
   end) ->
  gamma_bw_state env le (bw_assign env le exact dst v st) (cs_set_mem cs b M').
Proof. exact bw_store_sound. Qed.

(** ========================================================================= *)
(** Section 4: Lookup and Expression Extraction ([extract_lval], [extract_expr]) *)
(** ========================================================================= *)

Definition bw_copy_keys (env : model_env) (m : ptree offsetmap)
  (keys : list (base_id * ival_in)) (size : Z) : or_bottom offsetmap :=
  ob_join_list (map (fun kv => match bw_find_or_default env (fst kv) m with
                               | Value om => copy_one (env_validity env (fst kv)) (snd kv) size om
                               | Bottom => Bottom
                               end) keys).

Definition bw_find_loc (env : model_env) (le : bool) (st : bw_state) (loc : location) : offsm_or_top :=
  match st with
  | BWBottom | BWTop => Top
  | BWMap m =>
      match loc_size loc with
      | STop => Top
      | SValue sz =>
          if sz <=? 0 then Top
          else if addr_top_all (loc_addr loc) then Top
          else
            match bw_copy_keys env m (loc_keys (loc_addr loc)) sz with
            | Value om => O om
            | Bottom => Top
            end
      end
  end.

Definition bw_extract_lval (env : model_env) (le : bool) (st : bw_state) (loc : location)
  : offsm_or_top :=
  bw_find_loc env le st loc.

Theorem bw_find_loc_wf : forall env le st loc sz,
  wf_bw_state env st ->
  loc_size loc = SValue sz -> 0 < sz ->
  wf_offsm_val sz (bw_find_loc env le st loc).
Proof.
  intros env le [| | m] loc sz Hw Esz Hsz; simpl; try (rewrite ?Hsz; lia).
  rewrite Esz. replace (sz <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hsz).
  destruct (addr_top_all (loc_addr loc)); [simpl; lia |].
  assert (Hall : Forall (ob_ok sz)
            (map (fun kv => match bw_find_or_default env (fst kv) m with
                            | Value om => copy_one (env_validity env (fst kv)) (snd kv) sz om
                            | Bottom => Bottom
                            end) (loc_keys (loc_addr loc)))).
  { apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
    destruct Hx as [[b iv] [<- _]]. simpl.
    destruct (bw_find_or_default env b m) as [| om] eqn:E; [exact Logic.I |].
    apply copy_one_ok; [exact (proj1 (bw_fod_wf _ _ _ _ Hw E)) | exact Hsz]. }
  unfold bw_copy_keys. pose proof (ob_join_list_ok sz _ Hall) as Hok.
  destruct (ob_join_list _) as [| om]; [simpl; lia |].
  destruct Hok as [Hwo Hzo]. split; [exact Hsz | split; assumption].
Qed.

Theorem bw_find_loc_sound : forall env le st loc sz cs b o,
  wf_env env -> wf_bw_state env st -> wf_loc loc ->
  loc_size loc = SValue sz -> 0 < sz ->
  gamma_bw_state env le st cs ->
  gamma_loc loc b o -> cs_live cs b = true ->
  valid_access (env_validity env b) o sz ->
  gamma_offsm_val le sz (bw_find_loc env le st loc) (fun p => cs_mem cs b (o + p)).
Proof.
  intros env le st loc sz cs b o He Hw [Hwa Hws] Esz Hsz Hg Hga Hl Hva.
  destruct st as [| | m]; [contradiction | simpl; exact Logic.I |].
  simpl. rewrite Esz. replace (sz <=? 0) with false by (symmetry; apply Z.leb_gt; exact Hsz).
  destruct (addr_top_all (loc_addr loc)) eqn:Et; [exact Logic.I |].
  pose proof (gamma_addr_nonneg _ _ _ Hwa Hga) as Hb.
  destruct (loc_keys_hit _ _ _ Hwa Hga Et) as [iv [Ek Giv]].
  destruct (keys_find_ok _ _ _ (loc_keys_ok _ Hwa) Ek) as [_ Hwiv].
  destruct (bw_live_lookup env le m cs b Hg Hb Hl (valid_access_not_invalid _ _ _ Hva))
    as [om [E G]].
  destruct (bw_fod_wf _ _ _ _ Hw E) as [Hwo Hz].
  destruct (valid_access_bounds _ _ _ _ (wf_env_validity env b He Hb) Hz Hva) as (_ & Ho & Hon).
  destruct (copy_one_sound le _ iv sz om _ o Hwo Hwiv (wf_env_validity env b He Hb) G Giv Hva Ho Hon)
    as [r [Er Gr]].
  assert (Hall : Forall (ob_ok sz)
            (map (fun kv => match bw_find_or_default env (fst kv) m with
                            | Value om => copy_one (env_validity env (fst kv)) (snd kv) sz om
                            | Bottom => Bottom
                            end) (loc_keys (loc_addr loc)))).
  { apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
    destruct Hx as [[b' iv'] [<- _]]. simpl.
    destruct (bw_find_or_default env b' m) as [| o'] eqn:E'; [exact Logic.I |].
    apply copy_one_ok; [exact (proj1 (bw_fod_wf _ _ _ _ Hw E')) | exact Hsz]. }
  unfold bw_copy_keys.
  destruct (ob_join_list_sound le sz _ r (fun p => cs_mem cs b (o + p)) Hall) as [r' [Er' Gr']].
  - apply in_map_iff. exists (b, iv). split; [simpl; rewrite E; exact Er |].
    apply am_find_some_in. exact Ek.
  - exact Gr.
  - rewrite Er'.
    pose proof (ob_join_list_ok sz _ Hall) as Hok.
    rewrite Er' in Hok. destruct Hok as [Hwr' Hzr'].
    unfold gamma_offsm_val.
    eapply gamma_offsetmap_ext_bounds; [exact Hwr' | exact Hzr' | | exact Gr'].
    intros p Hp.
    replace ((0 <=? p) && (p <? sz)) with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
    reflexivity.
Qed.

Inductive bw_expr : Type :=
| BELval (loc : location) (w : Z) (sg : bool)
| BEConst (z : Z) (w : Z)
| BEUnop (op : bw_unop) (e : bw_expr) (w : Z)
| BEBinop (op : bw_binop) (e1 e2 : bw_expr) (w : Z)
| BECast (e : bw_expr) (old_t new_t : scalar_type).

Definition bw_expr_width (e : bw_expr) : Z :=
  match e with
  | BELval _ w _ => w
  | BEConst _ w => w
  | BEUnop _ _ w => w
  | BEBinop _ _ _ w => w
  | BECast _ _ dst => scalar_bits dst
  end.

Fixpoint bw_extract_expr (env : model_env) (le : bool) (st : bw_state) (e : bw_expr) : offsm_or_top :=
  match e with
  | BELval loc _ _ => bw_extract_lval env le st loc
  | BEConst z w =>
      if 0 <? w then O (ov_inject w (vou_singleton z)) else Top
  | BEUnop op e1 _ => ov_forward_unop op (bw_extract_expr env le st e1)
  | BEBinop op e1 e2 _ =>
      ov_forward_binop le op (bw_extract_expr env le st e1) (bw_extract_expr env le st e2)
  | BECast e1 src_t dst_t =>
      ov_forward_cast le src_t dst_t (bw_extract_expr env le st e1)
  end.

Theorem bw_extract_expr_wf_unop : forall op w o,
  wf_offsm_val w o -> wf_offsm_val w (ov_forward_unop op o).
Proof. intros op w o H. apply ov_forward_unop_wf. exact H. Qed.

Theorem bw_extract_expr_wf_binop : forall le op w o1 o2,
  wf_offsm_val w o1 -> wf_offsm_val w o2 -> wf_offsm_val w (ov_forward_binop le op o1 o2).
Proof. intros le op w o1 o2 H1 H2. apply ov_forward_binop_wf; assumption. Qed.

Theorem bw_extract_expr_wf_cast : forall le w1 w2 s1 s2 o,
  0 < w2 -> wf_offsm_val w1 o ->
  wf_offsm_val w2 (ov_forward_cast le (STInt w1 s1) (STInt w2 s2) o).
Proof.
  intros le w1 w2 s1 s2 o Hw2 H1. unfold ov_forward_cast.
  destruct o as [m |]; [cbn [ov_forward_cast] | simpl; lia].
  pose proof (ov_cast_wf le w1 w2 s1 m (proj1 (proj2 H1))) as Hc.
  replace (Z.max 0 w2) with w2 in Hc by lia.
  exact Hc.
Qed.

(** ========================================================================= *)
(** Section 5: [assume], Scope, Call Lifecycle, and Memexec Shape Ops         *)
(** ========================================================================= *)

Definition bw_filter_base_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (f : base_id -> bool) (st : bw_state) : bw_state :=
  match st with
  | BWMap m => BWMap (pt_filter_hc intern (fun b _ => f b) m)
  | _ => st
  end.

Definition bw_filter_base (f : base_id -> bool) (st : bw_state) : bw_state :=
  bw_filter_base_hc (fun t => t) f st.

Definition bw_filter_shape_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (shape : pset) (st : bw_state) : bw_state :=
  match st with
  | BWMap m => BWMap (pt_inter_with_shape_hc intern shape m)
  | _ => st
  end.

Definition bw_overwrite_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (fast_eq : ptree offsetmap -> ptree offsetmap -> bool)
    (shape : pset) (on_st by_st : bw_state) : bw_state :=
  match by_st, on_st with
  | BWBottom, _ | _, BWBottom => BWBottom
  | BWTop, _ | _, BWTop => BWTop
  | BWMap m_by, BWMap m_on =>
      let kept := pt_diff_with_shape_hc intern shape m_on in
      BWMap (pt_merge_hc intern fast_eq true
               (fun _ _ o2 => Some o2) HEA_Neutral HEA_Neutral kept m_by)
  end.

Definition bw_remove_variables_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (bs : list base_id) (st : bw_state) : bw_state :=
  match st with
  | BWMap m => BWMap (bw_remove_list_hc intern bs m)
  | _ => st
  end.

Definition bw_remove_variables (bs : list base_id) (st : bw_state) : bw_state :=
  bw_remove_variables_hc (fun t => t) bs st.

Theorem bw_filter_base_wf : forall env f st,
  wf_bw_state env st -> wf_bw_state env (bw_filter_base f st).
Proof.
  intros env f [| | m] Hw; simpl; try exact Logic.I.
  destruct Hw as [Hwm Hbm].
  split; [apply wf_pt_filter; exact Hwm |].
  intros b o H. unfold bw_filter_base, bw_filter_base_hc in H.
  change (pt_filter_hc (fun t => t) (fun b0 _ => f b0) m) with (pt_filter (fun b0 _ => f b0) m) in H.
  rewrite pt_find_filter in H by exact Hwm.
  destruct (pt_find b m) eqn:E; [| discriminate].
  destruct (f b); [inversion H; subst; exact (Hbm b o E) | discriminate].
Qed.

Theorem bw_filter_base_sound : forall env le f st cs cs',
  wf_bw_state env st ->
  gamma_bw_state env le st cs -> cs_agree_outside (fun b => f b = false) cs cs' ->
  (forall b, 0 <= b -> f b = false ->
     gamma_base le (env b) (bw_default_offsetmap (env b)) (cs_live cs' b) (cs_mem cs' b)) ->
  gamma_bw_state env le (bw_filter_base f st) cs'.
Proof.
  intros env le f [| | m] cs cs' Hw Hg Ha Hd; simpl in *; try contradiction; try exact Logic.I.
  destruct Hw as [Hwm Hbm].
  intros b Hb. unfold bw_find_or_default.
  change (pt_filter_hc (fun t => t) (fun b0 _ => f b0) m) with (pt_filter (fun b0 _ => f b0) m).
  rewrite pt_find_filter by exact Hwm.
  destruct (f b) eqn:Efb.
  - destruct (Ha b ltac:(congruence)) as [Hl Hm].
    pose proof (gamma_base_agree _ _ _ cs cs' b Hl Hm (Hg b Hb)) as Hgb.
    unfold bw_find_or_default in Hgb. destruct (pt_find b m); exact Hgb.
  - destruct (pt_find b m); apply Hd; assumption.
Qed.

Theorem bw_filter_shape_hc_wf : forall intern env shape st,
  (forall t, intern t = t) ->
  wf_pset shape -> wf_bw_state env st ->
  wf_bw_state env (bw_filter_shape_hc intern shape st).
Proof.
  intros intern env shape [| | m] Hintern Hs Hst; simpl; try exact Logic.I.
  destruct Hst as [Hwm Hbm].
  unfold pt_inter_with_shape_hc.
  assert (Hres : wf_ptree (pt_generic_merge_hc intern (fun _ _ => None)
                             (fun _ => Empty) (fun _ => Empty) (fun _ _ b => Some b) shape m) /\
                 forall k, pt_find k (pt_generic_merge_hc intern (fun _ _ => None)
                             (fun _ => Empty) (fun _ => Empty) (fun _ _ b => Some b) shape m) =
                           merge_spec (fun _ _ => None) (fun _ _ => None) (fun _ _ b => Some b)
                             k (pt_find k shape) (pt_find k m)).
  { apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity. }
  destruct Hres as [Hw' Hfind].
  split; [exact Hw' |].
  intros b o H. rewrite Hfind in H. unfold merge_spec in H.
  destruct (pt_find b shape), (pt_find b m) as [o0|] eqn:Em; try discriminate.
  inversion H; subst o0. exact (Hbm b o Em).
Qed.

Theorem bw_overwrite_hc_wf : forall intern fast_eq env shape on_st by_st,
  (forall t, intern t = t) ->
  (forall a b, fast_eq a b = true -> forall k, pt_find k a = pt_find k b) ->
  wf_pset shape -> wf_bw_state env on_st -> wf_bw_state env by_st ->
  wf_bw_state env (bw_overwrite_hc intern fast_eq shape on_st by_st).
Proof.
  intros intern fast_eq env shape [| | m_on] [| | m_by] Hintern Hfeq Hs H1 H2;
    simpl; try exact Logic.I.
  destruct H1 as [Hw_on Hb_on]. destruct H2 as [Hw_by Hb_by].
  assert (Hkept : wf_ptree (pt_diff_with_shape_hc intern shape m_on) /\
                  forall k, pt_find k (pt_diff_with_shape_hc intern shape m_on) =
                            merge_spec (fun _ _ => None) (fun _ v => Some v) (fun _ _ _ => None)
                              k (pt_find k shape) (pt_find k m_on)).
  { unfold pt_diff_with_shape_hc.
    apply pt_generic_merge_hc_spec; try assumption; try discriminate.
    - intros x _. split; [constructor |]. intro k. destruct (pt_find k x); reflexivity.
    - intros x Hx. split; [exact Hx |]. intro k. destruct (pt_find k x); reflexivity. }
  destruct Hkept as [Hw_k Hf_k].
  destruct (pt_merge_hc_spec intern fast_eq true (fun _ _ o2 => Some o2)
              HEA_Neutral HEA_Neutral Hintern Hfeq (fun _ _ _ => eq_refl) _ _ Hw_k Hw_by)
    as [Hw_m Hf_m].
  split; [exact Hw_m |].
  intros b o H. rewrite Hf_m in H. unfold merge_spec, hea_spec in H.
  rewrite Hf_k in H. unfold merge_spec in H.
  destruct (pt_find b m_by) as [ob|] eqn:Eby.
  - destruct (pt_find b shape), (pt_find b m_on); inversion H; subst ob; exact (Hb_by b o Eby).
  - destruct (pt_find b shape), (pt_find b m_on) as [oo|] eqn:Eon; try discriminate.
    inversion H; subst oo. exact (Hb_on b o Eon).
Qed.

Definition bw_enter_scope_hc (intern : ptree offsetmap -> ptree offsetmap)
    (vars : list base_id) (st : bw_state) : bw_state :=
  bw_remove_variables_hc intern vars st.

Definition bw_leave_scope_hc (intern : ptree offsetmap -> ptree offsetmap)
    (vars : list base_id) (st : bw_state) : bw_state :=
  bw_remove_variables_hc intern vars st.

Definition bw_finalize_call_hc (intern : ptree offsetmap -> ptree offsetmap)
    (callee_vars : list base_id) (st : bw_state) : bw_state :=
  bw_remove_variables_hc intern callee_vars st.

Definition bw_enter_scope (vars : list base_id) (st : bw_state) : bw_state :=
  bw_remove_variables vars st.

Definition bw_leave_scope (vars : list base_id) (st : bw_state) : bw_state :=
  bw_remove_variables vars st.

Definition bw_start_call_hc (intern : ptree offsetmap -> ptree offsetmap)
    (formals : list (base_id * location * offsm_or_top))
    (env : model_env) (le : bool) (st : bw_state) : bw_state :=
  fold_left (fun acc item =>
    let '(_, loc, v) := item in bw_store_hc intern env le true loc v acc) formals st.

Definition bw_start_call (formals : list (base_id * location * offsm_or_top))
  (env : model_env) (le : bool) (st : bw_state) : bw_state :=
  bw_start_call_hc (fun t => t) formals env le st.

Definition bw_finalize_call (callee_vars : list base_id) (st : bw_state) : bw_state :=
  bw_remove_variables callee_vars st.

Theorem bw_remove_variables_wf : forall env bs st,
  wf_bw_state env st -> wf_bw_state env (bw_remove_variables bs st).
Proof.
  intros env bs [| | m] Hw; simpl; try exact Logic.I.
  destruct Hw as [Hwm Hbm].
  destruct (bw_remove_list_hc_spec (fun t => t) bs m (fun _ => eq_refl) Hwm) as [Hw' Hfind].
  split; [exact Hw' |].
  intros b o H. rewrite Hfind in H.
  destruct (existsb (Z.eqb b) bs); [discriminate | exact (Hbm b o H)].
Qed.

Theorem bw_remove_variables_sound : forall env le bs st cs cs',
  wf_env env -> wf_bw_state env st ->
  gamma_bw_state env le st cs -> cs_agree_outside (fun b => In b bs) cs cs' ->
  cs_static_live env cs' ->
  gamma_bw_state env le (bw_remove_variables bs st) cs'.
Proof.
  intros env le bs [| | m] cs cs' He Hst Hg Ha Hlive; simpl in *; try contradiction; try exact Logic.I.
  destruct Hst as [Hwm Hbm].
  destruct (bw_remove_list_hc_spec (fun t => t) bs m (fun _ => eq_refl) Hwm) as [_ Hfind].
  intros b Hb. unfold bw_find_or_default. rewrite Hfind.
  destruct (existsb (Z.eqb b) bs) eqn:Ex.
  - apply bw_gamma_base_default; [exact (wf_env_validity env b He Hb) | apply Hlive; exact Hb].
  - assert (Hnin : ~ In b bs).
    { intro Hin. apply existsb_eqb_in in Hin. congruence. }
    destruct (Ha b Hnin) as [Hl Hm].
    exact (gamma_base_agree _ _ _ cs cs' b Hl Hm (Hg b Hb)).
Qed.

Theorem bw_enter_scope_wf : forall env vars st,
  wf_bw_state env st -> wf_bw_state env (bw_enter_scope vars st).
Proof. exact bw_remove_variables_wf. Qed.

Theorem bw_enter_scope_sound : forall env le vars st cs cs',
  wf_env env -> wf_bw_state env st ->
  gamma_bw_state env le st cs -> cs_agree_outside (fun b => In b vars) cs cs' ->
  cs_static_live env cs' ->
  gamma_bw_state env le (bw_enter_scope vars st) cs'.
Proof. exact bw_remove_variables_sound. Qed.

Theorem bw_leave_scope_wf : forall env vars st,
  wf_bw_state env st -> wf_bw_state env (bw_leave_scope vars st).
Proof. exact bw_remove_variables_wf. Qed.

Theorem bw_leave_scope_sound : forall env le vars st cs cs',
  wf_env env -> wf_bw_state env st ->
  gamma_bw_state env le st cs -> cs_agree_outside (fun b => In b vars) cs cs' ->
  cs_static_live env cs' ->
  gamma_bw_state env le (bw_leave_scope vars st) cs'.
Proof. exact bw_remove_variables_sound. Qed.

Theorem bw_finalize_call_wf : forall env callee_vars st,
  wf_bw_state env st -> wf_bw_state env (bw_finalize_call callee_vars st).
Proof. exact bw_remove_variables_wf. Qed.

Theorem bw_finalize_call_sound : forall env le callee_vars st cs cs',
  wf_env env -> wf_bw_state env st ->
  gamma_bw_state env le st cs -> cs_agree_outside (fun b => In b callee_vars) cs cs' ->
  cs_static_live env cs' ->
  gamma_bw_state env le (bw_finalize_call callee_vars st) cs'.
Proof. exact bw_remove_variables_sound. Qed.

Theorem bw_start_call_wf : forall env le formals st,
  wf_bw_state env st ->
  Forall (fun item => let '(_, loc, v) := item in
                      wf_loc loc /\ exists wv, wf_offsm_val wv v) formals ->
  wf_bw_state env (bw_start_call formals env le st).
Proof.
  intros env le formals. induction formals as [| [[? loc] v] tl IH]; intros st Hw Hf; simpl.
  - exact Hw.
  - inversion Hf as [| ? ? Hhd Htl]; subst. simpl in Hhd. destruct Hhd as [Hloc [wv Hwv]].
    apply IH; [eapply bw_store_wf; [exact Hw | exact Hloc | exact Hwv] | exact Htl].
Qed.

Definition bw_assume_hc
    (intern : ptree offsetmap -> ptree offsetmap)
    (env : model_env) (le : bool) (loc : location) (expected : offsm_or_top)
    (st : bw_state) : bw_state :=
  match expected with
  | Top => st
  | O om_exp =>
      match loc_size loc with
      | STop => st
      | SValue sz =>
          if negb (om_size om_exp =? sz) || (sz <=? 0) then st
          else
            match loc_addr loc with
            | ABMap [(b, IRange (Some lo) (Some hi) r m)] =>
                if lo =? hi then
                  bw_paste_offsetmap_hc intern env le true st om_exp
                    (ABMap [(b, IRange (Some lo) (Some hi) r m)]) sz
                else st
            | _ => st
            end
      end
  end.

Definition bw_assume (env : model_env) (le : bool) (loc : location) (expected : offsm_or_top)
  (st : bw_state) : bw_state :=
  bw_assume_hc (fun t => t) env le loc expected st.

Theorem bw_assume_wf : forall env le loc wv expected st,
  wf_bw_state env st -> wf_loc loc -> wf_offsm_val wv expected ->
  wf_bw_state env (bw_assume env le loc expected st).
Proof.
  intros env le loc wv [om_exp |] st Hw Hloc Hwv; simpl; [| exact Hw].
  destruct (loc_size loc) as [sz |]; [| exact Hw].
  destruct (negb (om_size om_exp =? sz) || (sz <=? 0)); [exact Hw |].
  destruct (loc_addr loc) as [bs org | [| [b [| [lo |] [hi |] r m]] [| ? ?]]] eqn:Ea; try exact Hw.
  destruct (lo =? hi); [| exact Hw].
  apply bw_paste_offsetmap_hc_wf; [auto | exact Hw | rewrite <- Ea; exact (proj1 Hloc) | exact (proj1 (proj2 Hwv))].
Qed.

Theorem bw_assume_sound : forall env le loc sz expected st cs b o,
  wf_env env -> wf_bw_state env st -> wf_loc loc ->
  0 < sz -> wf_offsm_val sz expected ->
  gamma_bw_state env le st cs ->
  gamma_loc loc b o -> cs_live cs b = true ->
  loc_size loc = SValue sz ->
  valid_access (env_validity env b) o sz ->
  gamma_offsm_val le sz expected (fun p => cs_mem cs b (o + p)) ->
  gamma_bw_state env le (bw_assume env le loc expected st) cs.
Proof.
  intros env le loc sz [om_exp |] st cs b o He Hw [Hwa Hws] Hsz Hwv Hg Hgl Hl Esz Hva Hge;
    simpl; [| exact Hg].
  rewrite Esz.
  destruct Hwv as (_ & Hwo & Hzo).
  replace (negb (om_size om_exp =? sz) || (sz <=? 0)) with false
    by (rewrite Hzo, Z.eqb_refl; simpl; symmetry; apply Z.leb_gt; exact Hsz).
  destruct (loc_addr loc) as [bs org | [| [b0 [| [lo |] [hi |] r m]] [| ? ?]]] eqn:Ea; try exact Hg.
  destruct (Z.eqb_spec lo hi) as [Elh | _]; [| exact Hg].
  subst hi.
  unfold gamma_loc in Hgl. rewrite Ea in Hgl. simpl in Hgl. destruct Hgl as [iv [Efk Hiv]].
  simpl in Efk. destruct (Z.eqb_spec b0 b); [| destruct (b <? b0); discriminate].
  subst b0. inversion Efk; subst iv.
  assert (Ho_lo : o = lo) by (simpl in Hiv; lia).
  subst lo.
  assert (Hga' : gamma_addr (ABMap [(b, IRange (Some o) (Some o) r m)]) b o).
  { simpl. exists (IRange (Some o) (Some o) r m).
    split; [rewrite Z.eqb_refl; reflexivity | exact Hiv]. }
  pose proof (bw_paste_offsetmap_hc_sound (fun t => t) env le true st om_exp
                (ABMap [(b, IRange (Some o) (Some o) r m)]) sz cs
                (fun k => if (0 <=? k) && (k <? sz) then cs_mem cs b (o + k) else CB_bit false) b o
                (fun _ => eq_refl) He Hw Hwa Hwo Hzo
                ltac:(unfold gamma_offsm_val in Hge; exact Hge) Hg Hga' Hl Hva) as Hp.
  eapply bw_gamma_state_mem_ext; [| exact Hp].
  intros b' _; split; [reflexivity |].
  intros p. unfold cs_set_mem; simpl.
  destruct (Z.eqb_spec b' b); [subst b' | reflexivity].
  unfold mem_write_slice.
  destruct ((o <=? p) && (p <? o + sz)) eqn:Er; [| reflexivity].
  apply andb_true_iff in Er. destruct Er as [Hp1%Z.leb_le Hp2%Z.ltb_lt].
  try unfold mem_read_slice; try rewrite Z.add_0_l.
  replace ((0 <=? p - o) && (p - o <? sz)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  f_equal. lia.
Qed.

(** ========================================================================= *)
(** Section 6: Faithful [_upstream] Bug Models (#40 and #17)                  *)
(** ========================================================================= *)

(** Issue #40: upstream [offsm_domain.ml] calls [Int_Base.project loc.size]
    in store/assign without guarding [Top], raising [Abstract_interp.Error_Top].
    Modeled faithfully as returning [None] (crash) on [STop]. *)
Definition bw_store_top_size_upstream (env : model_env) (le exact : bool)
  (dst : location) (v : offsm_or_top) (st : bw_state) : option bw_state :=
  match loc_size dst with
  | STop => None
  | SValue _ => Some (bw_store env le exact dst v st)
  end.

(** Issue #17: upstream size-0 store on garbled destination base(s) produces a
    corrupted bottom/erased state rather than preserving [st]. *)
Definition bw_store_size0_garbled_upstream (_env : model_env) (_le _exact : bool)
  (dst : location) (_v : offsm_or_top) (st : bw_state) : bw_state :=
  match loc_size dst, loc_addr dst with
  | SValue sz, ABTop _ _ => if sz <=? 0 then BWBottom else st
  | _, _ => st
  end.
